package io.joern.dataflowengineoss.queryengine.condition

import io.shiftleft.codepropertygraph.Cpg
import io.shiftleft.codepropertygraph.generated.EvaluationStrategies
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.semanticcpg.language.*
import io.shiftleft.semanticcpg.language.types.structure.NamespaceTraversal

import scala.annotation.tailrec
import scala.collection.mutable

private[condition] sealed trait SharedStorageKey

private[condition] object SharedStorageKey {
  final case class DeclarationKey(id: Long)                    extends SharedStorageKey
  final case class ExternalKey(name: String)                   extends SharedStorageKey
  final case class InternalKey(filename: String, name: String) extends SharedStorageKey
}

private[condition] final class SharedStorage(cpg: Cpg) {
  import SharedStorageKey.*

  private val keys          = mutable.Map.empty[Long, Option[SharedStorageKey]]
  private lazy val bindings = cpg.closureBinding.toVector
    .flatMap(binding => binding.closureBindingId.map(_ -> binding))
    .groupMap(_._1)(_._2)

  def key(declaration: Declaration): Option[SharedStorageKey] = keys.getOrElseUpdate(
    declaration.id,
    canonical(declaration, Set.empty).flatMap { case (root, captured) =>
      root match {
        case local: Local =>
          val linkage = (local.tag.nameExact("C_LINKAGE").value ++
            local.referencingIdentifiers.tag.nameExact("C_LINKAGE").value).toSet
          scope(local).flatMap { ancestors =>
            linkage match {
              case values if values == Set("external") => Some(ExternalKey(local.name))
              case values if values == Set("internal") =>
                ancestors.collectFirst { case namespace: NamespaceBlock =>
                  InternalKey(namespace.filename, local.name)
                }
              case _ =>
                val storage = local.tag.nameExact("STORAGE_CLASS").value.toSet
                Option.when(captured || global(ancestors) || storage("static") || storage("extern"))(
                  DeclarationKey(root.id)
                )
            }
          }
        case _: MethodParameterIn if captured => Some(DeclarationKey(root.id))
        case _                                => None
      }
    }
  )

  private def canonical(declaration: Declaration, seen: Set[Long]): Option[(Declaration, Boolean)] = {
    if (seen(declaration.id)) None
    else {
      declaration match {
        case local: Local if local.closureBindingId.nonEmpty =>
          bindings.getOrElse(local.closureBindingId.get, Vector.empty) match {
            case Vector(binding) if binding.evaluationStrategy == EvaluationStrategies.BY_REFERENCE =>
              binding._refOut.collect { case target: Declaration => target }.toVector match {
                case Vector(target) => canonical(target, seen + declaration.id).map { case (root, _) => (root, true) }
                case _              => None
              }
            case Vector(_) => Some((local, true))
            case _         => None
          }
        case root => Some((root, false))
      }
    }
  }

  private def scope(declaration: Local): Option[Vector[AstNode]] = {
    @tailrec
    def parents(current: AstNode, seen: Set[Long], ancestors: Vector[AstNode]): Option[Vector[AstNode]] =
      current._astIn.collect { case parent: AstNode => parent }.toVector match {
        case Vector()                           => Some(ancestors)
        case Vector(parent) if !seen(parent.id) =>
          parents(parent, seen + parent.id, ancestors :+ parent)
        case _ => None
      }

    parents(declaration, Set(declaration.id), Vector.empty)
  }

  private def global(ancestors: Vector[AstNode]): Boolean =
    ancestors
      .collectFirst {
        case method: Method     => method.name == NamespaceTraversal.globalNamespaceName
        case typeDecl: TypeDecl => typeDecl.name == NamespaceTraversal.globalNamespaceName
        case _: NamespaceBlock  => true
      }
      .contains(true)
}
