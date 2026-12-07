package io.joern.dataflowengineoss.queryengine.condition

import io.shiftleft.codepropertygraph.Cpg
import io.shiftleft.codepropertygraph.generated.{ModifierTypes, Operators}
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.semanticcpg.language.*

import scala.collection.mutable

private[condition] object AggregateInitializers {
  sealed trait InitialValue
  final case class ExpressionValue(expression: Expression) extends InitialValue
  case object ZeroValue                                    extends InitialValue
  final case class Field(member: Member, value: InitialValue)
  final case class Snapshot(declaration: Local, typeName: String, fields: Map[String, Field])
}

private[condition] final class AggregateInitializers(cpg: Cpg) {
  import AggregateInitializers.*

  private val storage    = new SharedStorage(cpg)
  private val snapshots  = mutable.Map.empty[SharedStorageKey, Option[Snapshot]]
  private val layouts    = mutable.Map.empty[String, Option[Vector[Member]]]
  private lazy val types = cpg.typeDecl.toVector.groupBy { declaration =>
    declaration.tag.nameExact("ORIGINAL_FULL_NAME").value.headOption.getOrElse(declaration.fullName)
  }
  private lazy val definitions = cpg.local
    .filter(immutable)
    .flatMap(local => storage.key(local).map(_ -> local))
    .toVector
    .groupMap(_._1)(_._2)

  def snapshot(declaration: Declaration): Option[Snapshot] = storage.key(declaration).flatMap { key =>
    snapshots.getOrElseUpdate(
      key, {
        val initialized = definitions.getOrElse(key, Vector.empty).flatMap { local =>
          val expressions = local.referencingIdentifiers
            .flatMap { reference =>
              Iterator(reference).inCall
                .nameExact(Operators.assignment)
                .filter(_.argument(1).id == reference.id)
                .map(_.argument(2))
            }
            .toVector
            .distinct
          expressions match {
            case Vector(initializer: Call) if initializer.name == Operators.arrayInitializer =>
              fields(local.typeFullName, initializer).map(Snapshot(local, local.typeFullName, _))
            case _ => None
          }
        }
        initialized match {
          case Vector(value) => Some(value)
          case _             => None
        }
      }
    )
  }

  def fields(typeName: String, initializer: Expression): Option[Map[String, Field]] = initializer match {
    case call: Call if call.name == Operators.arrayInitializer =>
      members(typeName).flatMap { members =>
        values(call, members).map(values =>
          members.map(member => member.name -> Field(member, values(member.name))).toMap
        )
      }
    case _ => None
  }

  private def immutable(local: Local): Boolean =
    local.astChildren.collect { case modifier: Modifier => modifier.modifierType }.contains(ModifierTypes.FINAL)

  def members(typeName: String): Option[Vector[Member]] =
    layouts.getOrElseUpdate(typeName, resolveMembers(typeName, Set.empty))

  private def resolveMembers(typeName: String, seen: Set[String]): Option[Vector[Member]] = {
    if (seen(typeName)) None
    else {
      val declarations = types.getOrElse(typeName, Vector.empty)
      val aggregates   = declarations.filter(_.tag.nameExact("AGGREGATE_KIND").nonEmpty)
      if (aggregates.nonEmpty) {
        if (!aggregates.forall(_.tag.nameExact("AGGREGATE_KIND").value.toSet == Set("struct"))) None
        else {
          val variants =
            aggregates.map(_.astChildren.collect { case member: Member => member }.toVector.sortBy(_.order))
          val signatures = variants.map(_.map(member => (member.name, member.typeFullName))).distinct
          if (
            signatures.size != 1 || variants.exists(_.exists(_.tag.nameExact("BIT_FIELD").nonEmpty)) ||
            variants.head.exists(member =>
              member.name.isEmpty || member.typeFullName == "ANY" || volatileType(member.typeFullName, Set.empty)
            ) ||
            variants.head.map(_.name).distinct.size != variants.head.size
          ) None
          else Some(variants.head)
        }
      } else {
        declarations.flatMap(_.aliasTypeFullName).distinct match {
          case Vector(alias) => resolveMembers(alias, seen + typeName)
          case _             => None
        }
      }
    }
  }

  private def volatileType(typeName: String, seen: Set[String]): Boolean =
    seen(typeName) || typeName.split("\\W+").contains("volatile") ||
      types
        .getOrElse(typeName, Vector.empty)
        .flatMap(_.aliasTypeFullName)
        .exists(alias => volatileType(alias, seen + typeName))

  private def values(initializer: Call, fields: Vector[Member]): Option[Map[String, InitialValue]] = {
    val positions = fields.zipWithIndex.map((member, index) => member.name -> index).toMap
    val initial   = fields.map(_.name -> (ZeroValue: InitialValue)).toMap
    val clauses   = initializer.argument.toVector.sortBy(_.argumentIndex)
    clauses
      .foldLeft(Option((initial, 0))) { (state, clause) =>
        state.flatMap { case (current, position) =>
          clause match {
            case block: Block =>
              block.astChildren.toVector match {
                case Vector(assignment: Call) if assignment.name == Operators.assignment =>
                  assignment.argument.toVector.sortBy(_.argumentIndex) match {
                    case Vector(field: Identifier, expression) =>
                      positions
                        .get(field.name)
                        .map(index => (current.updated(field.name, ExpressionValue(expression)), index + 1))
                    case _ => None
                  }
                case _ => None
              }
            case literal: Literal if literal.typeFullName == "ANY" => None
            case expression if position < fields.size              =>
              val name = fields(position).name
              Some((current.updated(name, ExpressionValue(expression)), position + 1))
            case _ => None
          }
        }
      }
      .map(_._1)
  }
}
