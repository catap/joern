package io.joern.dataflowengineoss.queryengine.condition

/** An object outside all analyzed stack frames; distinct names do not prove disjointness from other external storage.
  */
final case class ConditionObject(name: String, typeFullName: String)

/** Explicit semantics that replace a function body or a complete zero-argument macro invocation. */
sealed trait ConditionIntrinsic

object ConditionIntrinsic {
  case object ReadOnly                                    extends ConditionIntrinsic
  final case class StablePointer(target: ConditionObject) extends ConditionIntrinsic
}

/** A field fact applied after normal return; the callee body is still analyzed. */
final case class ConditionPostcondition(
  target: ConditionObject,
  field: String,
  value: Vector[ScalarValue] => Option[ScalarValue]
)
