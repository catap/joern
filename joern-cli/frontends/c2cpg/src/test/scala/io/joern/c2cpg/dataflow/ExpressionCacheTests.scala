package io.joern.c2cpg.dataflow

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.joern.dataflowengineoss.queryengine.condition.ConditionAwareReachability
import io.shiftleft.codepropertygraph.Cpg
import io.shiftleft.semanticcpg.language.*

class ExpressionCacheTests extends C2CpgSuite {

  private val declarations = """
    |#define DVACT_RESUME 2
    |#define M_WAITOK 1
    |void *malloc(unsigned long size, int type, int flags);
    |extern int selected;
    |struct mode { int enabled; };
    |""".stripMargin

  private def calls(cpg: Cpg, name: String): Set[String] = {
    val root = cpg.method.nameExact(name).filterNot(_.isExternal).head
    val act  = root.parameter.index(2).head
    new ConditionAwareReachability(cpg)
      .reachable(root, Map(act -> BigInt(2)), _.name == "malloc")
      .matches
      .map(_.call.code)
      .toSet
  }

  "Condition-aware expression caches" should {

    "retain a known field when a short-circuit OR skips its read" in {
      val cpg = code(declarations + """
        |void or_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct mode mode;
        |  mode.enabled = 1;
        |  if ((selected & 1) || mode.enabled)
        |    mode.enabled = 1;
        |  else
        |    malloc(16, 0, M_WAITOK);
        |  malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      calls(cpg, "or_activate") shouldBe Set("malloc(32, 0, M_WAITOK)")
    }

    "retain false and true field alternatives through short-circuit AND" in {
      val cpg = code(declarations + """
        |void disabled_and_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct mode mode;
        |  mode.enabled = 0;
        |  if ((selected & 1) && mode.enabled)
        |    malloc(16, 0, M_WAITOK);
        |  malloc(32, 0, M_WAITOK);
        |}
        |void enabled_and_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct mode mode;
        |  mode.enabled = 1;
        |  if ((selected & 1) && mode.enabled)
        |    malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      calls(cpg, "disabled_and_activate") shouldBe Set("malloc(32, 0, M_WAITOK)")
      calls(cpg, "enabled_and_activate") shouldBe Set("malloc(64, 0, M_WAITOK)")
    }

    "join evaluated conditional alternatives without weakening equal fields" in {
      val cpg = code(declarations + """
        |void equal_conditional_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct mode mode;
        |  mode.enabled = 1;
        |  int value = selected ? mode.enabled : mode.enabled;
        |  if (value != 1)
        |    malloc(16, 0, M_WAITOK);
        |  malloc(32, 0, M_WAITOK);
        |}
        |void different_conditional_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  int value = selected ? 0 : 1;
        |  if (value)
        |    malloc(64, 0, M_WAITOK);
        |  else
        |    malloc(128, 0, M_WAITOK);
        |}
        |""".stripMargin)

      calls(cpg, "equal_conditional_activate") shouldBe Set("malloc(32, 0, M_WAITOK)")
      calls(cpg, "different_conditional_activate") shouldBe
        Set("malloc(64, 0, M_WAITOK)", "malloc(128, 0, M_WAITOK)")
    }

    "keep an evaluated dereference when a later operand changes its pointer" in {
      val cpg = code(declarations + """
        |int move_pointer(int **pointer, int *next, int result) {
        |  *pointer = next;
        |  return result;
        |}
        |void loaded_true_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  int enabled = 1, disabled = 0;
        |  int *pointer = &enabled;
        |  if (*pointer && move_pointer(&pointer, &disabled, 1))
        |    malloc(16, 0, M_WAITOK);
        |}
        |void loaded_false_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  int enabled = 1, disabled = 0;
        |  int *pointer = &disabled;
        |  if (*pointer || move_pointer(&pointer, &enabled, 0))
        |    malloc(32, 0, M_WAITOK);
        |  malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      calls(cpg, "loaded_true_activate") shouldBe Set("malloc(16, 0, M_WAITOK)")
      calls(cpg, "loaded_false_activate") shouldBe Set("malloc(64, 0, M_WAITOK)")
    }

    "refresh a field read after a loop changes its value" in {
      val cpg = code(declarations + """
        |void loop_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct mode mode;
        |  mode.enabled = 1;
        |  while (selected) {
        |    if (!mode.enabled)
        |      malloc(16, 0, M_WAITOK);
        |    mode.enabled = 0;
        |  }
        |}
        |""".stripMargin)

      calls(cpg, "loop_activate") shouldBe Set("malloc(16, 0, M_WAITOK)")
    }

    "keep local values conservative when control-flow branches assign different values" in {
      val cpg = code(declarations + """
        |extern int input;
        |void changed_local_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  int value;
        |  if (selected)
        |    value = 0;
        |  else
        |    value = 1;
        |  if (value)
        |    malloc(16, 0, M_WAITOK);
        |  else
        |    malloc(32, 0, M_WAITOK);
        |}
        |void partially_changed_local_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  int value = input;
        |  if (selected)
        |    value = 0;
        |  if (value & 1)
        |    malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      calls(cpg, "changed_local_activate") shouldBe
        Set("malloc(16, 0, M_WAITOK)", "malloc(32, 0, M_WAITOK)")
      calls(cpg, "partially_changed_local_activate") shouldBe Set("malloc(64, 0, M_WAITOK)")
    }
  }
}
