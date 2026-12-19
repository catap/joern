package io.joern.dataflowengineoss.queryengine.condition

import io.joern.x2cpg.passes.controlflow.cfgcreation.{Cfg, CfgCreator, CfgEdge}
import io.joern.x2cpg.passes.controlflow.cfgcreation.Cfg.*
import io.shiftleft.codepropertygraph.Cpg
import io.shiftleft.codepropertygraph.generated.{ControlStructureTypes, DispatchTypes, ModifierTypes, Operators}
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.semanticcpg.language.*
import io.shiftleft.semanticcpg.language.{ICallResolver, NoResolve}

import scala.collection.mutable

final case class ConditionMatch(
  call: Call,
  arguments: Vector[ScalarValue],
  origins: Vector[Set[Call]],
  uncertain: Boolean,
  path: Vector[Call],
  context: Int,
  provenanceUnknown: Vector[Boolean]
)

final case class ConditionContext(id: Int, method: Method, arguments: Vector[ScalarValue], widened: Boolean)
final case class ConditionCallEdge(from: Int, call: Call, to: Int, uncertain: Boolean)
final case class ConditionResult(
  matches: Vector[ConditionMatch],
  unknownCalls: Vector[Call],
  contexts: Vector[ConditionContext],
  edges: Vector[ConditionCallEdge]
)

/** @param fixedGlobals
  *   Global integer values assumed constant throughout traversal, including opaque effects. Known contradictory writes
  *   reject the assumption.
  */
final class ConditionAwareReachability(
  cpg: Cpg,
  integerTypes: Map[String, (Int, Boolean)] = Map("int" -> (32, true), "unsigned int" -> (32, false)),
  source: Call => Boolean = _ => true,
  fixedGlobals: Map[Declaration, BigInt] = Map.empty,
  intrinsics: Call => Option[ConditionIntrinsic] = _ => None,
  postconditions: Call => Vector[ConditionPostcondition] = _ => Vector.empty
) {
  private lazy val evaluation                      = new ScalarEvaluation(integerTypes, typeAliases)
  private implicit val callResolver: ICallResolver = NoResolve
  private val sharedStorage                        = new SharedStorage(cpg)
  private val aggregateInitializers                = new AggregateInitializers(cpg)
  private val sharedDeclarations                   = mutable.Map.empty[SharedStorageKey, Declaration]
  private type SharedFacts = Map[SharedStorageKey, Boolean]
  private type Memory      = Map[MemoryAddress, Tracked]
  private case class MethodPlan(
    cfg: Cfg,
    successors: Map[Long, List[CfgEdge]],
    conditions: Set[Long],
    switches: Set[Long],
    escaped: Set[Long],
    parameters: Vector[MethodParameterIn],
    locals: Vector[Local]
  )
  private val plans               = mutable.Map.empty[Method, MethodPlan]
  private val expandedLiterals    = mutable.Map.empty[Long, Boolean]
  private val literals            = mutable.Map.empty[Long, Tracked]
  private val consumedExpressions = mutable.Map.empty[Long, Set[Long]]
  private val sharedLocals        = mutable.Map.empty[Long, Boolean]
  private val stableDeclarations  = mutable.Map.empty[Long, Option[Declaration]]
  private val stableTypes         = mutable.Map.empty[String, Boolean]
  private val purePredicates      = mutable.Map.empty[Long, Boolean]
  private val intrinsicModels     = mutable.Map.empty[Long, Option[ConditionIntrinsic]]
  private val modeledTypes        = mutable.Map.empty[String, String]
  private lazy val typeAliases    = cpg.typeDecl
    .filter(_.aliasTypeFullName.nonEmpty)
    .toVector
    .groupMap(declaration =>
      declaration.tag.nameExact("ORIGINAL_FULL_NAME").value.headOption.getOrElse(declaration.fullName)
    )(_.aliasTypeFullName.get)
  private val unknown = Tracked(ScalarValue.Unknown)

  private case class Tracked(
    value: ScalarValue,
    origins: Set[Call] = Set.empty,
    provenanceUnknown: Boolean = false,
    observedTruth: Option[Boolean] = None,
    pointer: Option[MemoryAddress] = None,
    functions: Set[Method] = Set.empty,
    unknownFunction: Boolean = true
  ) {
    def truth: Option[Boolean] = value.truth.orElse(observedTruth).orElse(Option.when(pointer.nonEmpty)(true))

    def unresolvedFunction: Boolean = unknownFunction && !truth.contains(false)

    def join(other: Tracked): Tracked =
      if (this == other) this
      else {
        val joined = value.join(other.value)
        Tracked(
          joined,
          origins ++ other.origins,
          provenanceUnknown || other.provenanceUnknown,
          if (joined.truth.nonEmpty) None else truth.filter(other.truth.contains),
          pointer.filter(other.pointer.contains),
          functions ++ other.functions,
          unresolvedFunction || other.unresolvedFunction
        )
      }
  }

  private case class State(
    locals: Map[Long, Tracked],
    values: Map[Long, Tracked] = Map.empty,
    returned: Option[Tracked] = None,
    uncertain: Boolean = false,
    truths: Map[Long, Boolean] = Map.empty,
    sharedTruths: SharedFacts = Map.empty,
    memory: Memory = Map.empty,
    frame: Int = -1,
    opaqueEffects: Boolean = false
  ) {
    def updated(ids: Iterable[Long], update: Tracked => Tracked): State = {
      var next = locals
      ids.foreach { id =>
        next.get(id).foreach { previous =>
          val value = update(previous)
          if (value != previous) next = next.updated(id, value)
        }
      }
      val remaining     = truths -- ids
      val updatedMemory = memory.map { case (cell, value) =>
        cell.root match {
          case MemoryObject.FrameObject(owner, declaration)
              if owner == frame && cell.path.isEmpty && ids.exists(_ == declaration.id) =>
            cell -> update(value)
          case _ => cell -> value
        }
      }
      if ((next eq locals) && remaining == truths && updatedMemory == memory) this
      else copy(locals = next, truths = remaining, memory = updatedMemory)
    }

    def join(other: State): State = {
      def merged(a: Map[Long, Tracked], b: Map[Long, Tracked]): Map[Long, Tracked] = {
        if (a eq b) a
        else {
          var result = a
          a.foreach { case (key, value) =>
            if (!b.contains(key)) {
              val joined = value.join(unknown)
              if (joined != value) result = result.updated(key, joined)
            }
          }
          b.foreach { case (key, value) =>
            val joined = a.getOrElse(key, unknown).join(value)
            if (!a.get(key).contains(joined)) result = result.updated(key, joined)
          }
          result
        }
      }
      State(
        merged(locals, other.locals),
        other.values.foldLeft(values) { case (cached, (id, value)) =>
          cached.updated(id, cached.get(id).map(_.join(value)).getOrElse(value))
        },
        (returned, other.returned) match {
          case (Some(a), Some(b)) => Some(a.join(b))
          case (None, None)       => None
          case _                  => Some(unknown)
        },
        uncertain || other.uncertain,
        truths.filter((id, value) => other.truths.get(id).contains(value)),
        commonFacts(sharedTruths, other.sharedTruths),
        commonMemory(memory, other.memory),
        frame,
        opaqueEffects || other.opaqueEffects
      )
    }
  }

  private val fixedGlobalValues = fixedGlobals.toVector
    .map { (declaration, value) =>
      val key = sharedStorage.key(declaration)
      require(key.nonEmpty, s"Fixed global is not shared storage: ${declaration.name}")
      val converted = evaluation.convert(ScalarValue.exact(value), declarationType(declaration))
      require(converted.constant.nonEmpty, s"Fixed global must have an integer type: ${declaration.name}")
      sharedDeclarations.getOrElseUpdate(key.get, declaration)
      key.get -> Tracked(converted)
    }
    .groupMap(_._1)(_._2)
    .map { (key, values) =>
      require(values.distinct.size == 1, s"Conflicting fixed values for global: $key")
      key -> values.head
    }

  private def fixedGlobal(address: MemoryAddress): Option[Tracked] = address.root match {
    case MemoryObject.SharedObject(key) if address.path.isEmpty => fixedGlobalValues.get(key)
    case _                                                      => None
  }

  private def intrinsic(call: Call): Option[ConditionIntrinsic] =
    intrinsicModels.getOrElseUpdate(
      call.id, {
        val model = intrinsics(call)
        if (model.nonEmpty && call.dispatchType == DispatchTypes.INLINED) {
          require(
            call.argument.isEmpty && Set(call.name, call.name + "()")(call.code),
            s"Intrinsic requires a complete zero-argument macro invocation: ${call.code}"
          )
        }
        model
      }
    )

  private def modeledAddress(target: ConditionObject): MemoryAddress = {
    val previous = modeledTypes.getOrElseUpdate(target.name, target.typeFullName)
    require(previous == target.typeFullName, s"Conflicting modeled object types: ${target.name}")
    MemoryAddress(MemoryObject.ModeledObject(target.name, target.typeFullName))
  }

  private def intrinsicValue(call: Call): Tracked = intrinsic(call) match {
    case Some(ConditionIntrinsic.StablePointer(target)) =>
      unknown.copy(pointer = Some(modeledAddress(target)), observedTruth = Some(true), unknownFunction = false)
    case _ => unknown
  }

  private def plan(method: Method): MethodPlan = plans.getOrElseUpdate(
    method, {
      val cfg =
        new CfgCreator(
          method,
          io.shiftleft.codepropertygraph.generated.Cpg.newDiffGraphBuilder,
          forExecution = true,
          modeled = call => intrinsic(call).nonEmpty
        )
          .build()
      MethodPlan(
        cfg,
        cfg.edges.groupBy(_.src.id),
        method.controlStructure.condition.map(_.id).toSet,
        method.controlStructure.isSwitch.condition.map(_.id).toSet,
        method.call.nameExact(Operators.addressOf).argument(1).flatMap(escapedSlot).toSet,
        method.parameter.toVector.sortBy(_.index),
        method.local.toVector
      )
    }
  )

  private def escapedSlot(expression: Expression): Set[Long] = expression match {
    case identifier: Identifier                                   => identifier.refsTo.map(_.id).toSet
    case call: Call if call.dispatchType == DispatchTypes.INLINED =>
      call.macroExpansion
        .collect { case expanded: Expression => expanded }
        .toVector
        .lastOption
        .map(escapedSlot)
        .getOrElse(Set.empty)
    case call: Call if call.name == Operators.fieldAccess =>
      call.argumentOption(1).map(escapedSlot).getOrElse(Set.empty)
    case call: Call
        if Set(
          Operators.indirectFieldAccess,
          Operators.indirection,
          Operators.indexAccess,
          Operators.indirectIndexAccess
        )(call.name) =>
      Set.empty
    case block: Block => AccessPathHandling.lastExpressionInBlock(block).map(escapedSlot).getOrElse(Set.empty)
    case _            => expression.ast.isIdentifier.refsTo.map(_.id).toSet
  }

  def value(expression: Expression): ScalarValue = read(expression, State(Map.empty), Set.empty).value

  private def shared(local: Local): Boolean = sharedLocals.getOrElseUpdate(local.id, sharedStorage.key(local).nonEmpty)

  private def commonFacts(left: SharedFacts, right: SharedFacts): SharedFacts =
    left.filter((key, value) => right.get(key).contains(value))

  private def commonMemory(left: Memory, right: Memory): Memory =
    left.flatMap { case (address, value) => right.get(address).map(other => address -> value.join(other)) }

  private def address(declaration: Declaration, state: State): Option[MemoryAddress] =
    sharedStorage.key(declaration) match {
      case Some(key) =>
        sharedDeclarations.getOrElseUpdate(key, declaration)
        Some(MemoryAddress(MemoryObject.SharedObject(key)))
      case None if state.frame >= 0 =>
        declaration match {
          case _: Local | _: MethodParameterIn =>
            Some(MemoryAddress(MemoryObject.FrameObject(state.frame, declaration)))
          case _ => None
        }
      case _ => None
    }

  private def location(expression: Expression, state: State, seen: Set[Long]): Option[MemoryAddress] =
    MemoryLocations.location(
      expression,
      address(_, state),
      read(_, state, seen).pointer,
      read(_, state, seen).value.constant
    )

  private def initialValue(field: AggregateInitializers.Field, state: State, seen: Set[Long]): Tracked =
    field.value match {
      case AggregateInitializers.ExpressionValue(expression) =>
        val value     = read(expression, state, seen)
        val converted = evaluation.convert(value.value, field.member.typeFullName)
        val scalar    =
          if (converted.constant.nonEmpty) converted
          else
            value.value.constant
              .filter(number => number == 0 || number == 1)
              .map(ScalarValue.exact(_))
              .getOrElse(converted)
        val compatible = samePointerType(expressionType(expression), field.member.typeFullName)
        val function   = value.functions.nonEmpty && canonicalType(field.member.typeFullName).exists(_.contains("*"))
        value.copy(
          value = scalar,
          observedTruth = value.truth.filter(truth => !truth || compatible || function),
          pointer = value.pointer.filter(_ => compatible),
          functions = if (compatible || function) value.functions else Set.empty,
          unknownFunction = if (compatible || function) value.unknownFunction else true
        )
      case AggregateInitializers.ZeroValue =>
        if (field.member.typeFullName.contains("*"))
          Tracked(ScalarValue.Unknown, observedTruth = Some(false), unknownFunction = false)
        else {
          val zero      = evaluation.convert(ScalarValue.exact(0), field.member.typeFullName)
          val character = canonicalType(field.member.typeFullName).exists(name =>
            Set("char", "signedchar", "unsignedchar", "charsigned", "charunsigned")(name.replaceAll("\\s+", ""))
          )
          if (zero.constant.nonEmpty) Tracked(zero, unknownFunction = false)
          else if (character) Tracked(ScalarValue.exact(0), unknownFunction = false)
          else unknown
        }
    }

  private def stored(address: MemoryAddress, state: State, seen: Set[Long]): Option[Tracked] = {
    if (!address.isExact || cellType(address).forall(name => !observableType(name))) None
    else
      fixedGlobal(address).orElse(state.memory.get(address)).orElse {
        address.root match {
          case MemoryObject.SharedObject(key) =>
            for {
              declaration <- sharedDeclarations.get(key)
              snapshot    <- aggregateInitializers.snapshot(declaration)
              name        <- address.path match {
                case Vector(MemoryElement.Field(name)) => Some(name)
                case _                                 => None
              }
              field <- snapshot.fields.get(name)
            } yield initialValue(field, state, seen)
          case _ => None
        }
      }
  }

  private def cellType(address: MemoryAddress): Option[String] = {
    val typeName = address.root match {
      case MemoryObject.FrameObject(_, declaration) => Some(declarationType(declaration))
      case MemoryObject.SharedObject(key)           => sharedDeclarations.get(key).map(declarationType)
      case MemoryObject.ModeledObject(_, name)      => Some(name)
    }
    address.path.foldLeft(typeName) { (current, element) =>
      element match {
        case MemoryElement.Field(name) =>
          for {
            owner   <- current
            members <- aggregateInitializers.members(owner)
            field   <- members.find(_.name == name)
          } yield field.typeFullName
        case _ => None
      }
    }
  }

  private def overlaps(left: MemoryAddress, right: MemoryAddress): Boolean = {
    if (!left.overlaps(right)) false
    else if (left.root != right.root) true
    else {
      val prefix = left.path.zip(right.path).takeWhile((a, b) => a == b).map(_._1)
      (left.path.lift(prefix.size), right.path.lift(prefix.size)) match {
        case (Some(MemoryElement.Field(a)), Some(MemoryElement.Field(b))) =>
          val distinct = for {
            owner   <- cellType(left.copy(path = prefix))
            members <- aggregateInitializers.members(owner)
            first   <- members.find(_.name == a)
            second  <- members.find(_.name == b)
          } yield Vector(first, second).forall { member =>
            canonicalType(member.typeFullName).exists { name =>
              !name.contains("[")
            }
          }
          !distinct.contains(true)
        case _ => true
      }
    }
  }

  private val readOnlyOperators = Set(
    Operators.plus,
    Operators.minus,
    Operators.addition,
    Operators.subtraction,
    Operators.multiplication,
    Operators.division,
    Operators.modulo,
    Operators.and,
    Operators.or,
    Operators.xor,
    Operators.not,
    Operators.shiftLeft,
    Operators.arithmeticShiftRight,
    Operators.logicalShiftRight,
    Operators.logicalNot,
    Operators.logicalAnd,
    Operators.logicalOr,
    Operators.equals,
    Operators.notEquals,
    Operators.lessThan,
    Operators.lessEqualsThan,
    Operators.greaterThan,
    Operators.greaterEqualsThan,
    Operators.cast,
    Operators.conditional,
    Operators.addressOf,
    Operators.indirection,
    Operators.fieldAccess,
    Operators.indirectFieldAccess,
    Operators.indirectIndexAccess,
    Operators.indexAccess,
    Operators.arrayInitializer,
    Operators.sizeOf
  )

  private def declarationType(declaration: Declaration): String = declaration match {
    case local: Local                 => local.typeFullName
    case parameter: MethodParameterIn => parameter.typeFullName
    case member: Member               => member.typeFullName
    case _                            => "ANY"
  }

  private def expressionType(expression: Expression): String = expression match {
    case node: Identifier => node.typeFullName
    case node: Call       =>
      intrinsic(node) match {
        case Some(ConditionIntrinsic.StablePointer(target)) => target.typeFullName + "*"
        case _                                              => node.typeFullName
      }
    case node: Literal   => node.typeFullName
    case node: MethodRef => node.typeFullName
    case node: Block     => node.typeFullName
    case _               => "ANY"
  }

  private def canonicalType(name: String, seen: Set[String] = Set.empty): Option[String] = {
    if (seen(name)) None
    else
      typeAliases.get(name) match {
        case Some(aliases) =>
          aliases.distinct match {
            case Seq(alias) => canonicalType(alias, seen + name)
            case _          => None
          }
        case _ => Some(name)
      }
  }

  private def samePointerType(from: String, to: String): Boolean =
    canonicalType(from).filter(_.contains("*")).exists(value => canonicalType(to).contains(value))

  private def observableType(name: String, seen: Set[String] = Set.empty): Boolean =
    name != "ANY" && !seen(name) && !name.split("\\W+").contains("volatile") &&
      typeAliases.get(name).forall(_.forall(observableType(_, seen + name)))

  private def stableDeclaration(identifier: Identifier): Option[Declaration] = stableDeclarations.getOrElseUpdate(
    identifier.id,
    identifier.refsTo.toVector match {
      case Vector(declaration) if stableType(declarationType(declaration)) => Some(declaration)
      case _                                                               => None
    }
  )

  private def stableType(name: String): Boolean = stableTypes.getOrElseUpdate(
    name, {
      def check(tpe: String, seen: Set[String]): Boolean = {
        if (seen(tpe) || tpe.split("\\W+").contains("volatile")) false
        else
          typeAliases.get(tpe) match {
            case Some(aliases) => aliases.forall(check(_, seen + tpe))
            case None          => tpe.contains("*") || evaluation.convert(ScalarValue.exact(0), tpe).constant.nonEmpty
          }
      }
      check(name, Set.empty)
    }
  )

  private def purePredicate(expression: Expression): Boolean = purePredicates.getOrElseUpdate(
    expression.id,
    expression.ast.isCall.forall { call =>
      call.dispatchType == DispatchTypes.INLINED || (call.dispatchType != DispatchTypes.DYNAMIC_DISPATCH && Set(
        Operators.logicalNot,
        Operators.logicalAnd,
        Operators.logicalOr,
        Operators.equals,
        Operators.notEquals,
        Operators.cast,
        Operators.and,
        Operators.fieldAccess,
        Operators.indirectFieldAccess,
        Operators.indirection,
        Operators.indexAccess,
        Operators.indirectIndexAccess
      )(call.name))
    }
  )

  private def identifierValue(identifier: Identifier, state: State, seen: Set[Long]): Tracked = {
    val declaration = stableDeclaration(identifier)
    val referenced  = identifier.refsTo.toVector
    val previous    = referenced match {
      case Vector(local: Local) if shared(local) => unknown
      case Vector(value) if declaration.nonEmpty => state.locals.getOrElse(value.id, unknown)
      case _                                     => unknown
    }
    val cell = referenced match {
      case Vector(value) => address(value, state)
      case _             => None
    }
    val tracked =
      if (identifier.typeFullName.endsWith("]") && referenced.exists(_.isInstanceOf[Local]))
        unknown.copy(pointer = cell, unknownFunction = false)
      else if (observableType(identifier.typeFullName)) cell.flatMap(stored(_, state, seen)).getOrElse(previous)
      else previous
    tracked.copy(observedTruth =
      declaration
        .flatMap { value =>
          sharedStorage.key(value) match {
            case Some(key) => state.sharedTruths.get(key)
            case None      => state.truths.get(value.id)
          }
        }
        .orElse(tracked.observedTruth)
    )
  }

  private def literal(node: Literal): Tracked = literals.getOrElseUpdate(
    node.id,
    Tracked(
      evaluation.literal(node),
      provenanceUnknown = expandedLiterals.getOrElseUpdate(
        node.id,
        Iterator(node: AstNode)
          .repeat(_._astIn)(_.emit.dedup)
          .collect { case call: Call if call.dispatchType == DispatchTypes.INLINED => call }
          .nonEmpty
      )
    )
  )

  private def completed(call: Call, state: State, value: Tracked): State = {
    val consumed = consumedExpressions.getOrElseUpdate(call.id, call.argument.ast.map(_.id).toSet)
    val values   = state.values.removedAll(consumed)
    val used     = call.astParent match {
      case block: Block =>
        block.astParent match {
          case parent: Call if parent.dispatchType == DispatchTypes.INLINED => true
          case _                                                            => false
        }
      case _ => true
    }
    state.copy(values = if (used) values.updated(call.id, value) else values - call.id)
  }

  private def constant(member: Member, seen: Set[Long]): Tracked = {
    if (
      seen(member.id) || member.astChildren
        .collect { case modifier: Modifier => modifier }
        .forall(_.modifierType != ModifierTypes.FINAL)
    ) unknown
    else {
      val initializers = member.astParent.astChildren
        .collect { case method: Method if method.name == "<clinit>" => method }
        .flatMap(_.call.nameExact(Operators.assignment))
        .filter(assignment => Iterator(assignment.argument(1)).isCall.referencedMember.contains(member))
        .map(_.argument(2))
        .toVector
      initializers match {
        case Vector(expression) => read(expression, State(Map.empty), seen + member.id)
        case _                  => unknown
      }
    }
  }

  private def read(expression: Expression, state: State, seen: Set[Long]): Tracked = {
    if (seen(expression.id)) unknown
    else if (expression.isInstanceOf[Call] && intrinsic(expression.asInstanceOf[Call]).nonEmpty)
      intrinsicValue(expression.asInstanceOf[Call])
    else if (expression.isInstanceOf[Call] && expression.asInstanceOf[Call].dispatchType == DispatchTypes.INLINED) {
      val call  = expression.asInstanceOf[Call]
      val style = call.tag.nameExact("MACRO_STYLE").value.toVector
      call.macroExpansion
        .collect { case node: Expression => node }
        .toVector
        .lastOption
        .map(node => read(node, state, seen + expression.id))
        .map(result =>
          result.copy(
            origins = if (source(call)) result.origins + call else result.origins,
            provenanceUnknown = result.provenanceUnknown && style != Vector("object")
          )
        )
        .getOrElse(unknown)
    } else {
      val fixed = expression match {
        case identifier: Identifier if fixedGlobals.nonEmpty =>
          identifier.refsTo.toVector match {
            case Vector(declaration) => address(declaration, state).flatMap(fixedGlobal)
            case _                   => None
          }
        case _ => None
      }
      fixed
        .orElse(state.values.get(expression.id))
        .getOrElse(expression match {
          case node: Literal          => literal(node)
          case identifier: Identifier => identifierValue(identifier, state, seen)
          case reference: MethodRef   =>
            val methods = cpg.method.fullNameExact(reference.methodFullName).isNotStub.filterNot(_.isExternal).toSet
            Tracked(
              ScalarValue.Unknown,
              observedTruth = Some(true),
              functions = methods,
              unknownFunction = methods.isEmpty
            )
          case call: Call
              if call.name.startsWith("<operator") && call.dispatchType != DispatchTypes.DYNAMIC_DISPATCH &&
                !call.name.startsWith("<operator>.assignment") =>
            val arguments = call.argument.toVector.sortBy(_.argumentIndex).map(read(_, state, seen + expression.id))
            operator(call, arguments, state, seen + expression.id)
          case _ => unknown
        })
    }
  }

  private def operator(call: Call, arguments: Vector[Tracked], state: State, seen: Set[Long]): Tracked = {
    val evaluated = evaluation.operator(call, arguments.map(_.value))
    val truths    = arguments.map(_.truth)
    val predicate = call.name match {
      case Operators.logicalNot => truths.headOption.flatten.map(!_)
      case Operators.logicalAnd =>
        if (truths.contains(Some(false))) Some(false)
        else Option.when(truths.size == 2 && truths.forall(_.contains(true)))(true)
      case Operators.logicalOr =>
        if (truths.contains(Some(true))) Some(true)
        else Option.when(truths.size == 2 && truths.forall(_.contains(false)))(false)
      case Operators.equals | Operators.notEquals if arguments.size == 2 =>
        val equal =
          if (truths.head.contains(false)) truths(1).map(!_)
          else if (truths(1).contains(false)) truths.head.map(!_)
          else None
        equal.map(value => if (call.name == Operators.equals) value else !value)
      case _ => None
    }
    val result  = predicate.map(ScalarValue.boolean).getOrElse(evaluated)
    val sources = call.name match {
      case Operators.equals | Operators.notEquals | Operators.lessThan | Operators.lessEqualsThan |
          Operators.greaterThan | Operators.greaterEqualsThan | Operators.logicalAnd | Operators.logicalOr |
          Operators.logicalNot =>
        Set.empty[Call]
      case Operators.assignment  => arguments.lift(1).map(_.origins).getOrElse(Set.empty)
      case Operators.conditional =>
        arguments.headOption.flatMap(_.value.truth) match {
          case Some(true)  => arguments.lift(1).map(_.origins).getOrElse(Set.empty)
          case Some(false) => arguments.lift(2).map(_.origins).getOrElse(Set.empty)
          case None        => arguments.drop(1).flatMap(_.origins).toSet
        }
      case _ => arguments.flatMap(_.origins).toSet
    }
    val provenanceUnknown = call.name match {
      case Operators.equals | Operators.notEquals | Operators.lessThan | Operators.lessEqualsThan |
          Operators.greaterThan | Operators.greaterEqualsThan | Operators.logicalAnd | Operators.logicalOr |
          Operators.logicalNot =>
        false
      case Operators.assignment  => arguments.lift(1).exists(_.provenanceUnknown)
      case Operators.conditional =>
        arguments.headOption.flatMap(_.value.truth) match {
          case Some(true)  => arguments.lift(1).exists(_.provenanceUnknown)
          case Some(false) => arguments.lift(2).exists(_.provenanceUnknown)
          case None        => arguments.drop(1).exists(_.provenanceUnknown)
        }
      case _ => arguments.exists(_.provenanceUnknown)
    }
    val observedTruth = Option.when(
      call.name == Operators.cast && call.typeFullName.contains("*") && arguments.lastOption
        .exists(_.truth.contains(false))
    )(false)
    val scalar = Tracked(result, sources, provenanceUnknown, observedTruth)
    call.name match {
      case Operators.assignment | Operators.cast =>
        val source =
          if (call.name == Operators.assignment) call.argumentOption(2)
          else call.argument.toVector.sortBy(_.argumentIndex).lastOption
        val targetType =
          if (call.name == Operators.assignment)
            call.argumentOption(1).map(expressionType).getOrElse(call.typeFullName)
          else call.typeFullName
        arguments.lastOption
          .map { value =>
            val compatible = source.exists(expression => samePointerType(expressionType(expression), targetType))
            val function   = value.functions.nonEmpty && canonicalType(targetType).exists(_.contains("*"))
            val assigned   =
              if (
                call.name == Operators.assignment && !stableType(targetType) &&
                !result.constant.exists(number => number == 0 || number == 1)
              ) ScalarValue.Unknown
              else result
            scalar.copy(
              value = assigned,
              observedTruth = observedTruth.orElse(value.truth.filter(truth => !truth || compatible || function)),
              pointer = value.pointer.filter(_ => compatible),
              functions = if (compatible || function) value.functions else Set.empty,
              unknownFunction = if (compatible || function) value.unknownFunction else true
            )
          }
          .getOrElse(scalar)
      case Operators.addressOf =>
        val target = call.argument.headOption.flatMap(location(_, state, seen))
        if (target.nonEmpty) scalar.copy(pointer = target, observedTruth = Some(true), unknownFunction = false)
        else arguments.headOption.filter(_.functions.nonEmpty).getOrElse(scalar)
      case Operators.fieldAccess if call.argumentOption(1).exists(_.isInstanceOf[TypeRef]) =>
        call.referencedMember.map(constant(_, seen)).reduceOption(_.join(_)).getOrElse(scalar)
      case Operators.fieldAccess | Operators.indirectFieldAccess | Operators.indirection |
          Operators.indirectIndexAccess | Operators.indexAccess =>
        val cell = location(call, state, seen)
        if (call.typeFullName.endsWith("]")) scalar.copy(pointer = cell, unknownFunction = false)
        else if (observableType(call.typeFullName)) cell.flatMap(stored(_, state, seen)).getOrElse(scalar)
        else scalar
      case Operators.conditional =>
        arguments.headOption.flatMap(_.truth) match {
          case Some(true)  => arguments.lift(1).getOrElse(scalar)
          case Some(false) => arguments.lift(2).getOrElse(scalar)
          case None        => arguments.drop(1).reduceOption(_.join(_)).getOrElse(scalar)
        }
      case _ => scalar
    }
  }

  def reachable(root: Method, assumptions: Map[MethodParameterIn, BigInt], sinks: Call => Boolean): ConditionResult =
    reachable(root, assumptions, sinks, _ => false)

  def reachable(
    root: Method,
    assumptions: Map[MethodParameterIn, BigInt],
    sinks: Call => Boolean,
    terminates: Call => Boolean
  ): ConditionResult =
    reachable(root, assumptions, (call, _) => sinks(call), (call, _) => terminates(call))

  def reachable(
    root: Method,
    assumptions: Map[MethodParameterIn, BigInt],
    sinks: (Call, Vector[ScalarValue]) => Boolean,
    terminates: (Call, Vector[ScalarValue]) => Boolean
  ): ConditionResult = {
    require(assumptions.keys.forall(_.method.id == root.id))
    case class Key(
      method: Method,
      inputs: Vector[Tracked],
      sharedFacts: SharedFacts = Map.empty,
      memory: Memory = Map.empty,
      recursive: Boolean = false
    )
    class Context(val id: Int, val key: Key, var inputs: Vector[Tracked], val spine: Vector[Call]) {
      var result: Option[Tracked]                = None
      var resultSharedFacts: Option[SharedFacts] = None
      var resultMemory: Option[Memory]           = None
      var resultOpaqueEffects                    = false
      var resultUncertain                        = false
      val parents                                = mutable.Set.empty[Int]
      var uncertain                              = key.recursive
      val matches                                = mutable.Map.empty[Long, ConditionMatch]
    }
    val contexts     = mutable.ArrayBuffer.empty[Context]
    val indexed      = mutable.Map.empty[Key, Context]
    val pending      = mutable.LinkedHashSet.empty[Int]
    val edges        = mutable.LinkedHashMap.empty[(Int, Long, Int), ConditionCallEdge]
    val unknownCalls = mutable.LinkedHashSet.empty[Call]

    def context(key: Key, inputs: Vector[Tracked], spine: Vector[Call], uncertain: Boolean): Context = {
      val result = indexed.getOrElseUpdate(
        key, {
          val created = new Context(contexts.size, key, inputs, spine)
          contexts += created
          pending += created.id
          created
        }
      )
      val joined = result.inputs.zip(inputs).map((a, b) => a.join(b))
      if (joined != result.inputs || (uncertain && !result.uncertain)) {
        result.inputs = joined
        result.uncertain ||= uncertain
        pending += result.id
      }
      result
    }

    val rootInputs = root.parameter.toVector.sortBy(_.index).map { parameter =>
      val value = assumptions.get(parameter).map(ScalarValue.exact(_)).getOrElse(ScalarValue.Unknown)
      Tracked(evaluation.convert(value, parameter.typeFullName))
    }
    context(Key(root, rootInputs), rootInputs, Vector.empty, false)

    def ancestor(current: Context, method: Method): Option[Context] = {
      val visited = mutable.Set.empty[Int]
      val queue   = mutable.Queue(current.id)
      var found   = Option.empty[Context]
      while (queue.nonEmpty && found.isEmpty) {
        val next = queue.dequeue()
        if (visited.add(next)) {
          val candidate = contexts(next)
          if (candidate.key.method == method) found = Some(candidate)
          else queue ++= candidate.parents
        }
      }
      found
    }

    def invoke(
      owner: Context,
      call: Call,
      method: Method,
      inputs: Vector[Tracked],
      sharedFacts: SharedFacts,
      memory: Memory,
      uncertain: Boolean
    ): Context = {
      def stablePointer(value: Tracked): Boolean = value.pointer.exists { address =>
        (address.root.isInstanceOf[MemoryObject.SharedObject] ||
          address.root.isInstanceOf[MemoryObject.ModeledObject]) &&
        address.path.forall(_.isInstanceOf[MemoryElement.Field])
      }
      val sameMethod = ancestor(owner, method)
      val parameters = plan(method).parameters.zip(inputs).map((parameter, value) => parameter.index -> value).toMap
      val constantArguments = call.argument.forall { argument =>
        argument.ast.isIdentifier.isEmpty || parameters
          .get(argument.argumentIndex)
          .exists(stablePointer)
      }
      val entryFacts     = sharedFacts
      val entryMemory    = if (sameMethod.nonEmpty) Map.empty[MemoryAddress, Tracked] else memory
      val (key, initial) = sameMethod match {
        case Some(previous) if previous.inputs != inputs && !constantArguments =>
          val specialization = inputs.map(value => if (stablePointer(value)) value else unknown)
          Key(method, specialization, sharedFacts = entryFacts, recursive = true) -> previous.inputs.zip(inputs).map {
            (previous, actual) =>
              if (stablePointer(actual)) actual else previous.join(actual)
          }
        case _ => Key(method, inputs, entryFacts, entryMemory) -> inputs
      }
      val target = context(key, initial, owner.spine :+ call, uncertain || key.recursive)
      if (target.parents.add(owner.id)) pending += target.id
      edges.update(
        (owner.id, call.id, target.id),
        ConditionCallEdge(owner.id, call, target.id, uncertain || target.uncertain)
      )
      target
    }

    def invalidate(state: State, ids: Set[Long]): State =
      state.updated(ids, _ => unknown.copy(provenanceUnknown = true))

    def invalidateEffects(state: State, ids: Set[Long]): State =
      invalidate(state, ids).copy(
        truths = Map.empty,
        sharedTruths = Map.empty,
        memory = Map.empty,
        opaqueEffects = true
      )

    def memoryFor(inputs: Vector[Tracked], state: State): Memory = {
      var roots = inputs.flatMap(_.pointer.map(_.root)).toSet ++
        state.memory.keys.collect {
          case cell
              if cell.root.isInstanceOf[MemoryObject.SharedObject] ||
                cell.root.isInstanceOf[MemoryObject.ModeledObject] =>
            cell.root
        }
      var previous = Set.empty[MemoryObject]
      while (previous != roots) {
        previous = roots
        roots ++= state.memory.iterator
          .filter((cell, _) => roots(cell.root))
          .flatMap((_, value) => value.pointer.map(_.root))
      }
      state.memory.filter((cell, _) => roots(cell.root))
    }

    def store(state: State, cell: MemoryAddress, value: Tracked, escaped: Set[Long]): State = {
      fixedGlobal(cell).foreach { expected =>
        require(
          !value.value.matchesBits(expected.value.mask, expected.value.constant.get).contains(false),
          s"Write contradicts fixed global: $cell"
        )
      }
      val unresolved = cell.root match {
        case MemoryObject.SharedObject(_: SharedStorageKey.DeclarationKey) => true
        case _                                                             => false
      }
      if (unresolved) invalidateEffects(state, escaped)
      else {
        val modified = cell.root match {
          case MemoryObject.FrameObject(owner, declaration) if owner == state.frame =>
            state.updated(Set(declaration.id), _ => if (cell.path.isEmpty) value else unknown)
          case _ => state
        }
        val shared = cell.root match {
          case MemoryObject.SharedObject(key) => modified.sharedTruths - key
          case _: MemoryObject.ModeledObject  => Map.empty[SharedStorageKey, Boolean]
          case _                              => modified.sharedTruths
        }
        val remaining = modified.memory.filterNot((address, _) => overlaps(cell, address))
        modified.copy(
          sharedTruths = shared,
          memory =
            if (cell.isExact && cellType(cell).exists(observableType(_))) remaining.updated(cell, value)
            else remaining
        )
      }
    }

    def applyPostconditions(call: Call, arguments: Vector[ScalarValue], state: State): State =
      postconditions(call).foldLeft(state) { (current, postcondition) =>
        postcondition
          .value(arguments)
          .map { value =>
            val cell =
              modeledAddress(postcondition.target).copy(path = Vector(MemoryElement.Field(postcondition.field)))
            val typeName = cellType(cell)
            require(typeName.exists(observableType(_)), s"Unresolved postcondition field: $cell")
            val expected = evaluation.convert(value, typeName.get)
            val previous = stored(cell, current, Set(call.id)).getOrElse(unknown)
            val actual   = evaluation.convert(previous.value, typeName.get)
            require(
              (actual.knownZero & expected.knownOne) == 0 && (actual.knownOne & expected.knownZero) == 0,
              s"Postcondition contradicts the returned state: $cell"
            )
            val refined = previous.copy(value =
              ScalarValue(actual.knownZero | expected.knownZero, actual.knownOne | expected.knownOne, actual.width)
            )
            current.copy(memory = current.memory.updated(cell, refined))
          }
          .getOrElse(current)
      }

    def designator(call: Call): Boolean = call.astParent match {
      case block: Block =>
        block.astParent match {
          case initializer: Call => initializer.name == Operators.arrayInitializer
          case _                 => false
        }
      case _ => false
    }

    def inputsFor(method: Method, call: Call, arguments: Vector[Tracked]): Vector[Tracked] = {
      val actuals = call.argument.toVector
        .sortBy(_.argumentIndex)
        .zip(arguments)
        .map((node, value) => node.argumentIndex -> (node, value))
        .toMap
      plan(method).parameters.map { parameter =>
        val source     = actuals.get(parameter.index)
        val actual     = source.map(_._2).getOrElse(unknown)
        val compatible =
          source.exists((expression, _) => samePointerType(expressionType(expression), parameter.typeFullName))
        val callable = canonicalType(parameter.typeFullName).exists(_.contains("*"))
        actual.copy(
          value = evaluation.convert(actual.value, parameter.typeFullName),
          observedTruth = actual.truth.filter(value => !value || compatible),
          pointer = actual.pointer.filter(_ => compatible),
          functions = if (callable) actual.functions else Set.empty,
          unknownFunction = if (callable) actual.unknownFunction else true
        )
      }
    }

    def refine(expression: Expression, state: State, truth: Boolean): State = {
      def remember(identifier: Identifier, current: State, nonzero: Boolean): State =
        stableDeclaration(identifier) match {
          case Some(declaration) =>
            sharedStorage.key(declaration) match {
              case Some(key) => current.copy(sharedTruths = current.sharedTruths.updated(key, nonzero))
              case None      => current.copy(truths = current.truths.updated(declaration.id, nonzero))
            }
          case _ => current
        }

      if (!purePredicate(expression)) state
      else
        expression match {
          case identifier: Identifier =>
            val refined =
              if (truth) state
              else
                stableDeclaration(identifier) match {
                  case Some(declaration) =>
                    val zero = evaluation.convert(ScalarValue.exact(0), declarationType(declaration))
                    state.updated(Set(declaration.id), _.copy(value = zero, observedTruth = None))
                  case _ => state
                }
            remember(identifier, refined, truth)
          case call: Call if call.dispatchType == DispatchTypes.INLINED =>
            call.macroExpansion
              .collect { case node: Expression => node }
              .toVector
              .lastOption
              .map(refine(_, state, truth))
              .getOrElse(state)
          case call: Call if call.name == Operators.logicalNot =>
            call.argument.headOption.map(refine(_, state, !truth)).getOrElse(state)
          case call: Call if call.name == Operators.and => refineBits(call, state, truth)
          case call: Call if call.name == Operators.logicalAnd || call.name == Operators.logicalOr =>
            val arguments   = call.argument.toVector.sortBy(_.argumentIndex)
            val conjunction = call.name == Operators.logicalAnd
            if (truth == conjunction) arguments.foldLeft(state)((current, argument) => refine(argument, current, truth))
            else
              arguments.zip(arguments.reverse).foldLeft(state) { case (current, (argument, other)) =>
                if (read(other, state, Set.empty).truth.contains(conjunction)) refine(argument, current, truth)
                else current
              }
          case call: Call if call.name == Operators.equals || call.name == Operators.notEquals =>
            val equal     = truth == (call.name == Operators.equals)
            val arguments = call.argument.toVector.sortBy(_.argumentIndex)
            arguments.zip(arguments.reverse).foldLeft(state) {
              case (current, (target: Identifier, actual)) =>
                val value   = read(actual, state, Set.empty)
                val refined =
                  if (!equal || value.value.constant.isEmpty) current
                  else
                    stableDeclaration(target) match {
                      case Some(declaration) =>
                        val converted = evaluation.convert(value.value, declarationType(declaration))
                        if (converted.constant.nonEmpty)
                          current.updated(Set(declaration.id), _.copy(value = converted, observedTruth = None))
                        else current
                      case _ => current
                    }
                if (value.truth.contains(false)) remember(target, refined, !equal) else refined
              case (current, (target: Call, actual)) if read(actual, state, Set.empty).truth.contains(false) =>
                refine(target, current, !equal)
              case (current, _) => current
            }
          case _ => state
        }
    }

    def refineBits(call: Call, state: State, truth: Boolean): State = {
      val arguments = call.argument.toVector.sortBy(_.argumentIndex)
      arguments.zip(arguments.reverse).foldLeft(state) {
        case (result, (target, mask)) if observableType(expressionType(target)) =>
          read(mask, result, Set.empty).value.constant.filter(bits => !truth || bits.bitCount == 1) match {
            case Some(bits) =>
              location(target, result, Set.empty)
                .filter(_.isExact)
                .map { cell =>
                  val tracked  = read(target, result, Set.empty)
                  val value    = tracked.value
                  val selected = bits & value.mask
                  val refined  = tracked.copy(value =
                    if (truth) ScalarValue(value.knownZero & ~selected, value.knownOne | selected, value.width)
                    else ScalarValue(value.knownZero | selected, value.knownOne & ~selected, value.width)
                  )
                  val locals = target match {
                    case identifier: Identifier => result.updated(identifier.refsTo.map(_.id).toSet, _ => refined)
                    case _                      => result
                  }
                  locals.copy(memory = locals.memory.updated(cell, refined))
                }
                .getOrElse(result)
            case _ => result
          }
        case (result, _) => result
      }
    }

    def refineEdge(edge: CfgEdge, state: State, truth: Boolean): State = edge.src match {
      case expression: Expression => refine(expression, state, truth)
      case _                      => state
    }

    def caseExpression(node: CfgNode): Option[Expression] = node match {
      case label: JumpTarget if label.name != "default" =>
        label.astParent.astChildren.filter(_.order == label.order + 1).collectFirst { case expr: Expression => expr }
      case _ => None
    }

    while (pending.nonEmpty) {
      val current = contexts(pending.head)
      pending -= current.id
      val method           = current.key.method
      val procedure        = plan(method)
      val cfg              = procedure.cfg
      val successors       = procedure.successors
      val switchConditions = procedure.switches
      val escapedIds       = procedure.escaped
      val states           = mutable.Map.empty[Long, State]
      val work             = mutable.LinkedHashMap.empty[Long, CfgNode]
      val parameters       = procedure.parameters
      val initialLocals    = procedure.locals
        .map(local => local.id -> Tracked(evaluation.convert(ScalarValue.Unknown, local.typeFullName)))
        .toMap ++
        parameters.zip(current.inputs).map((parameter, input) => parameter.id -> input)
      var returned            = Option.empty[Tracked]
      var returnedSharedFacts = Option.empty[SharedFacts]
      var returnedMemory      = Option.empty[Memory]
      var returnOpaqueEffects = false
      var returnUncertain     = false

      def enqueue(node: CfgNode, state: State): Unit = {
        val joined = states.get(node.id).map(_.join(state)).getOrElse(state)
        if (!states.get(node.id).contains(joined)) {
          states.update(node.id, joined)
          work.update(node.id, node)
        }
      }

      cfg.entryNode.foreach(node =>
        enqueue(
          node,
          State(
            initialLocals,
            uncertain = current.uncertain,
            sharedTruths = current.key.sharedFacts,
            memory = current.key.memory,
            frame = current.id
          )
        )
      )

      while (work.nonEmpty) {
        val (nodeId, node) = work.head
        work -= nodeId
        val before               = states(nodeId)
        val after: Option[State] = node match {
          case identifier: Identifier =>
            val tracked = identifierValue(identifier, before, Set.empty)
            Some(before.copy(values = before.values.updated(node.id, tracked)))
          case _: Literal => Some(before)
          case call: Call =>
            val actualNodes    = call.argument.toVector.sortBy(_.argumentIndex)
            val actuals        = actualNodes.map(read(_, before, Set.empty))
            val argumentValues = actuals.map(_.value)
            if (terminates(call, argumentValues)) None
            else if (sinks(call, argumentValues)) {
              val next = ConditionMatch(
                call,
                argumentValues,
                actuals.map(_.origins),
                before.uncertain,
                current.spine :+ call,
                current.id,
                actuals.map(_.provenanceUnknown)
              )
              current.matches.updateWith(call.id) {
                case Some(previous) =>
                  Some(
                    previous.copy(
                      arguments = previous.arguments.zip(next.arguments).map((a, b) => a.join(b)),
                      origins = previous.origins.zip(next.origins).map(_ ++ _),
                      provenanceUnknown = previous.provenanceUnknown.zip(next.provenanceUnknown).map(_ || _),
                      uncertain = previous.uncertain || next.uncertain
                    )
                  )
                case None => Some(next)
              }
              Some(completed(call, invalidateEffects(before, escapedIds), unknown))
            } else if (intrinsic(call).nonEmpty) {
              Some(applyPostconditions(call, argumentValues, completed(call, before, intrinsicValue(call))))
            } else if (call.dispatchType == DispatchTypes.INLINED) {
              Some(before)
            } else if (call.name.startsWith("<operator") && call.dispatchType != DispatchTypes.DYNAMIC_DISPATCH) {
              val result     = operator(call, actuals, before, Set(call.id))
              val assignment = call.name.startsWith("<operator>.assignment") ||
                call.name.startsWith("<operators>.assignment")
              val increment =
                Set(Operators.preIncrement, Operators.postIncrement, Operators.preDecrement, Operators.postDecrement)(
                  call.name
                )
              val next =
                if (assignment && designator(call)) before
                else if (assignment || increment) {
                  actualNodes.headOption.flatMap(location(_, before, Set(call.id))) match {
                    case Some(cell) =>
                      require(!increment || fixedGlobal(cell).isEmpty, s"Increment contradicts fixed global: $cell")
                      val storedValue = if (increment) unknown else result
                      val modified    = store(before, cell, storedValue, escapedIds)
                      val initialized = for {
                        target      <- actualNodes.headOption
                        initializer <- actualNodes.lift(1)
                        fields      <- aggregateInitializers.fields(expressionType(target), initializer)
                      } yield fields.map { case (name, field) =>
                        cell.copy(path = cell.path :+ MemoryElement.Field(name)) -> initialValue(
                          field,
                          before,
                          Set(call.id)
                        )
                      }
                      initialized
                        .filter(_ => cell.isExact)
                        .map(fields => modified.copy(memory = (modified.memory - cell) ++ fields))
                        .getOrElse(modified)
                    case _ => invalidateEffects(before, escapedIds)
                  }
                } else if (!readOnlyOperators(call.name)) invalidateEffects(before, escapedIds)
                else before
              Some(completed(call, next, result))
            } else {
              val receiver = call.receiver.toVector match {
                case Vector(expression) => Some(read(expression, before, Set(call.id)))
                case _                  => None
              }
              val dynamic = call.dispatchType == DispatchTypes.DYNAMIC_DISPATCH
              val targets =
                if (dynamic && receiver.exists(_.functions.nonEmpty))
                  receiver.toVector.flatMap(_.functions).toVector.sortBy(_.id)
                else call.callee.isNotStub.filterNot(_.isExternal).toVector.distinct
              val opaque      = targets.isEmpty || (dynamic && receiver.exists(_.unresolvedFunction))
              val invalidated = invalidateEffects(before, escapedIds)
              if (opaque) unknownCalls += call
              if (targets.isEmpty)
                Some(
                  applyPostconditions(
                    call,
                    argumentValues,
                    completed(call, invalidated, unknown).copy(uncertain = true)
                  )
                )
              else {
                val entryMemory = memoryFor(actuals, before)
                val invoked     = targets.map { target =>
                  invoke(
                    current,
                    call,
                    target,
                    inputsFor(target, call, actuals),
                    before.sharedTruths,
                    entryMemory,
                    before.uncertain || targets.size != 1
                  )
                }
                val returning     = invoked.filter(_.result.nonEmpty)
                val results       = invoked.flatMap(_.result) ++ Option.when(opaque)(unknown)
                val sharedResults = invoked
                  .filter(_.result.nonEmpty)
                  .map(_.resultSharedFacts.getOrElse(Map.empty))
                  .reduceOption(commonFacts)
                  .getOrElse(Map.empty)
                val returnedMemory = returning
                  .map(_.resultMemory.getOrElse(Map.empty))
                  .reduceOption(commonMemory)
                  .getOrElse(Map.empty)
                val opaqueResult = opaque || returning.exists(_.resultOpaqueEffects)
                val transferred  = entryMemory.keys.map(_.root).toSet ++ actuals.flatMap(_.pointer.map(_.root))
                val remaining    =
                  if (opaqueResult) Map.empty[MemoryAddress, Tracked]
                  else before.memory.filterNot((cell, _) => transferred(cell.root))
                results
                  .reduceOption(_.join(_))
                  .map(result =>
                    applyPostconditions(
                      call,
                      argumentValues,
                      completed(
                        call,
                        invalidated.copy(
                          sharedTruths = if (opaque) Map.empty else sharedResults,
                          memory = remaining ++ (if (opaque) Map.empty else returnedMemory),
                          opaqueEffects = before.opaqueEffects || opaqueResult
                        ),
                        result
                      ).copy(uncertain =
                        invalidated.uncertain || targets.size != 1 ||
                          invoked.exists(target => target.resultUncertain || target.result.isEmpty)
                      )
                    )
                  )
              }
            }
          case ret: Return =>
            val expression = ret.astChildren.collectFirst { case expression: Expression => expression }
            val value      = expression.map(read(_, before, Set.empty)).getOrElse(unknown)
            val compatible =
              expression.exists(node => samePointerType(expressionType(node), method.methodReturn.typeFullName))
            val callable = canonicalType(method.methodReturn.typeFullName).exists(_.contains("*"))
            Some(
              before.copy(returned =
                Some(
                  value.copy(
                    value = evaluation.convert(value.value, method.methodReturn.typeFullName),
                    observedTruth = value.truth.filter(truth => !truth || compatible),
                    pointer = value.pointer.filter(_ => compatible),
                    functions = if (callable) value.functions else Set.empty,
                    unknownFunction = if (callable) value.unknownFunction else true
                  )
                )
              )
            )
          case _: MethodReturn =>
            val value = before.returned.getOrElse(unknown)
            returned = Some(returned.map(_.join(value)).getOrElse(value))
            returnedSharedFacts = Some(
              returnedSharedFacts
                .map(commonFacts(_, before.sharedTruths))
                .getOrElse(before.sharedTruths)
            )
            val exported = before.memory.filterNot { case (cell, _) =>
              cell.root match {
                case MemoryObject.FrameObject(owner, _) => owner == current.id
                case _                                  => false
              }
            }
            returnedMemory = Some(returnedMemory.map(commonMemory(_, exported)).getOrElse(exported))
            returnOpaqueEffects ||= before.opaqueEffects
            returnUncertain ||= before.uncertain
            None
          case _: Unknown => Some(invalidateEffects(before, before.locals.keySet).copy(uncertain = true))
          case control: ControlStructure
              if control.controlStructureType == ControlStructureTypes.GOTO &&
                successors.getOrElse(node.id, List.empty).size > 1 =>
            Some(before.copy(uncertain = true))
          case _ => Some(before)
        }

        after.foreach { state =>
          val outgoing = successors.getOrElse(node.id, List.empty)
          val selector = node match {
            case expression: Expression => read(expression, state, Set.empty)
            case _                      => unknown
          }
          val cases      = outgoing.filter(_.edgeType == CaseEdge)
          val caseValues = cases.flatMap(edge => caseExpression(edge.dst).map(read(_, state, Set.empty).value))
          val equalsCase = caseValues.map(value => for (a <- selector.value.constant; b <- value.constant) yield a == b)
          outgoing.foreach { edge =>
            val selected: Option[Boolean] = edge.edgeType match {
              case TrueEdge                               => selector.truth
              case FalseEdge if switchConditions(node.id) =>
                if (equalsCase.exists(_.contains(true))) Some(false)
                else Option.when(equalsCase.forall(_.contains(false)))(true)
              case FalseEdge => selector.truth.map(!_)
              case CaseEdge  =>
                caseExpression(edge.dst) match {
                  case Some(expression) =>
                    for {
                      a <- selector.value.constant
                      b <- read(expression, state, Set.empty).value.constant
                    } yield a == b
                  case None =>
                    if (equalsCase.exists(_.contains(true))) Some(false)
                    else Option.when(equalsCase.forall(_.contains(false)))(true)
                }
              case _ => Some(true)
            }
            if (!selected.contains(false)) {
              val refined = edge.edgeType match {
                case TrueEdge                                => refineEdge(edge, state, true)
                case FalseEdge if !switchConditions(node.id) => refineEdge(edge, state, false)
                case _                                       => state
              }
              val values = if (procedure.conditions(node.id)) refined.values - node.id else refined.values
              enqueue(edge.dst, refined.copy(values = values, uncertain = refined.uncertain || selected.isEmpty))
            }
          }
        }
      }
      val joined = (current.result, returned) match {
        case (Some(a), Some(b)) => Some(a.join(b))
        case (None, value)      => value
        case (value, None)      => value
      }
      val joinedSharedFacts = (current.resultSharedFacts, returnedSharedFacts) match {
        case (Some(left), Some(right)) => Some(commonFacts(left, right))
        case (None, value)             => value
        case (value, None)             => value
      }
      val joinedMemory = (current.resultMemory, returnedMemory) match {
        case (Some(left), Some(right)) => Some(commonMemory(left, right))
        case (None, value)             => value
        case (value, None)             => value
      }
      if (
        joined != current.result || joinedSharedFacts != current.resultSharedFacts ||
        joinedMemory != current.resultMemory || (returnOpaqueEffects && !current.resultOpaqueEffects) ||
        (returnUncertain && !current.resultUncertain)
      ) {
        current.result = joined
        current.resultSharedFacts = joinedSharedFacts
        current.resultMemory = joinedMemory
        current.resultOpaqueEffects ||= returnOpaqueEffects
        current.resultUncertain ||= returnUncertain
        pending ++= current.parents
      }
    }

    ConditionResult(
      contexts.toVector.flatMap(_.matches.values).sortBy(result => (result.context, result.call.id)),
      unknownCalls.toVector,
      contexts.toVector.map(ctx =>
        ConditionContext(ctx.id, ctx.key.method, ctx.inputs.map(_.value), ctx.key.recursive)
      ),
      edges.values.toVector
    )
  }
}
