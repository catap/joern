package io.joern.dataflowengineoss.queryengine.condition

import io.shiftleft.codepropertygraph.generated.{DispatchTypes, Operators}
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.semanticcpg.language.*

private[condition] sealed trait MemoryObject

private[condition] object MemoryObject {
  final case class FrameObject(context: Int, declaration: Declaration) extends MemoryObject
  final case class SharedObject(key: SharedStorageKey)                 extends MemoryObject
  final case class ModeledObject(name: String, typeFullName: String)   extends MemoryObject
}

private[condition] sealed trait MemoryElement

private[condition] object MemoryElement {
  final case class Field(name: String)  extends MemoryElement
  final case class Index(value: BigInt) extends MemoryElement
  case object UnknownIndex              extends MemoryElement
}

private[condition] final case class MemoryAddress(root: MemoryObject, path: Vector[MemoryElement] = Vector.empty) {
  def isExact: Boolean = !path.contains(MemoryElement.UnknownIndex)

  def overlaps(other: MemoryAddress): Boolean = root == other.root || ((root, other.root) match {
    case (_: MemoryObject.ModeledObject, _: MemoryObject.FrameObject)            => false
    case (_: MemoryObject.FrameObject, _: MemoryObject.ModeledObject)            => false
    case (_: MemoryObject.ModeledObject, _) | (_, _: MemoryObject.ModeledObject) => true
    case _                                                                       => false
  })
}

private[condition] object MemoryLocations {
  import MemoryElement.*

  def location(
    expression: Expression,
    declaration: Declaration => Option[MemoryAddress],
    pointer: Expression => Option[MemoryAddress],
    constant: Expression => Option[BigInt]
  ): Option[MemoryAddress] = {
    def field(call: Call): Option[Field] =
      call.argumentOption(2).collect {
        case field: FieldIdentifier if field.canonicalName.nonEmpty =>
          Field(field.canonicalName)
      }

    def arrayObject(expression: Expression, seen: Set[Long]): Option[MemoryAddress] = expression match {
      case identifier: Identifier =>
        identifier.refsTo.toVector match {
          case Vector(local: Local) if local.typeFullName.endsWith("]") => locate(identifier, seen)
          case _                                                        => None
        }
      case call: Call if call.name == Operators.fieldAccess || call.name == Operators.indirectFieldAccess =>
        val arrayField = call._refOut.collect { case member: Member => member }.exists(_.typeFullName.endsWith("]"))
        if (arrayField) locate(call, seen) else None
      case _ => None
    }

    def indexed(base: Expression, index: Expression, seen: Set[Long]): Option[MemoryAddress] =
      pointer(base).orElse(arrayObject(base, seen)).map { address =>
        address.copy(path = address.path :+ constant(index).map(Index.apply).getOrElse(UnknownIndex))
      }

    def locate(current: Expression, seen: Set[Long]): Option[MemoryAddress] = {
      if (seen(current.id)) None
      else {
        val next = seen + current.id
        current match {
          case identifier: Identifier =>
            identifier.refsTo.toVector match {
              case Vector(target) => declaration(target)
              case _              => None
            }
          case call: Call if call.dispatchType == DispatchTypes.INLINED =>
            call.macroExpansion
              .collect { case expanded: Expression => expanded }
              .toVector
              .lastOption
              .flatMap(locate(_, next))
          case call: Call if call.dispatchType != DispatchTypes.DYNAMIC_DISPATCH =>
            call.name match {
              case Operators.fieldAccess =>
                for {
                  owner  <- call.argumentOption(1).flatMap(locate(_, next))
                  member <- field(call)
                } yield owner.copy(path = owner.path :+ member)
              case Operators.indirectFieldAccess =>
                for {
                  owner  <- call.argumentOption(1).flatMap(pointer)
                  member <- field(call)
                } yield owner.copy(path = owner.path :+ member)
              case Operators.indirection                                 => call.argumentOption(1).flatMap(pointer)
              case Operators.indexAccess | Operators.indirectIndexAccess =>
                for {
                  base    <- call.argumentOption(1)
                  index   <- call.argumentOption(2)
                  address <- indexed(base, index, next).orElse(indexed(index, base, next))
                } yield address
              case _ => None
            }
          case block: Block => AccessPathHandling.lastExpressionInBlock(block).flatMap(locate(_, next))
          case _            => None
        }
      }
    }

    locate(expression, Set.empty)
  }
}
