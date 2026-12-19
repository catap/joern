package io.joern.c2cpg.dataflow

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.joern.dataflowengineoss.queryengine.condition.{ConditionAwareReachability, ConditionResult}
import io.shiftleft.codepropertygraph.Cpg
import io.shiftleft.semanticcpg.language.*

class GuardPrecisionTests extends C2CpgSuite {

  private val declarations = """
    |#define DVACT_RESUME 2
    |#define M_WAITOK 1
    |void *malloc(unsigned long size, int type, int flags);
    |int ready;
    |""".stripMargin

  private def reach(cpg: Cpg, name: String): ConditionResult = {
    val root   = cpg.method.nameExact(name).filterNot(_.isExternal).head
    val action = root.parameter.index(2).head
    new ConditionAwareReachability(cpg).reachable(root, Map(action -> BigInt(2)), _.name == "malloc")
  }

  "Condition-aware guard precision" should {

    "retain paths when inline assembly overwrites a local output" in {
      val cpg = code(declarations + """
        |void assembly_output_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  int value = 0;
        |  __asm__ volatile ("mov $1, %0" : "=r" (value));
        |  if (value)
        |    malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "assembly_output_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
    }

    "retain paths after a helper returns an inline assembly pointer output" in {
      val cpg = code(declarations + """
        |void *read_pointer(void) {
        |  void *value = 0;
        |  __asm__ volatile ("mrs %0, tpidr_el1" : "=r" (value));
        |  return value;
        |}
        |void assembly_pointer_activate(void *self, int act) {
        |  if (act == DVACT_RESUME && read_pointer())
        |    malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "assembly_pointer_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
    }
    "retain a shared guard through a recursive call with constant arguments" in {
      val cpg = code(declarations + """
        |void recurse(int step) {
        |  if (step) {
        |    recurse(0);
        |    return;
        |  }
        |  if (!ready)
        |    malloc(16, 0, M_WAITOK);
        |}
        |void recursive_guard_activate(void *self, int act) {
        |  if (act == DVACT_RESUME && ready)
        |    recurse(1);
        |}
        |""".stripMargin)

      reach(cpg, "recursive_guard_activate").matches shouldBe empty
    }

    "retain a shared guard when recursive arguments are widened" in {
      val cpg = code(declarations + """
        |void recurse(int step) {
        |  if (step == 0) {
        |    if (!ready)
        |      malloc(16, 0, M_WAITOK);
        |    return;
        |  }
        |  recurse(step - 1);
        |}
        |void widened_guard_activate(void *self, int act) {
        |  if (act == DVACT_RESUME && ready)
        |    recurse(1);
        |}
        |""".stripMargin)

      reach(cpg, "widened_guard_activate").matches shouldBe empty
    }

    "invalidate a shared guard when a recursive caller changes its storage" in {
      val cpg = code(declarations + """
        |void recurse(int step) {
        |  if (step) {
        |    ready = 0;
        |    recurse(0);
        |    return;
        |  }
        |  if (!ready)
        |    malloc(16, 0, M_WAITOK);
        |}
        |void changed_recursive_activate(void *self, int act) {
        |  if (act == DVACT_RESUME && ready)
        |    recurse(1);
        |}
        |""".stripMargin)

      reach(cpg, "changed_recursive_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
    }

    "retain an empty queue head when another pointer field is initialized" in {
      val cpg = code(declarations + """
        |struct queue { int *first; int **last; };
        |void queue_guard_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct queue queue;
        |  queue.first = 0;
        |  queue.last = &queue.first;
        |  if (queue.first)
        |    malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "queue_guard_activate").matches shouldBe empty
    }

    "retain an empty queue head initialized and read through helpers" in {
      val cpg = code(declarations + """
        |struct queue { int *first; int **last; };
        |void initialize(struct queue *queue) {
        |  queue->first = 0;
        |  queue->last = &queue->first;
        |}
        |int populated(struct queue *queue) { return queue->first != 0; }
        |void helper_queue_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct queue queue;
        |  initialize(&queue);
        |  if (populated(&queue))
        |    malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "helper_queue_activate").matches shouldBe empty
    }

    "retain allocations when union pointer fields can overlap" in {
      val cpg = code(declarations + """
        |union aliases { int *first; int *last; };
        |void union_guard_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  int value;
        |  union aliases aliases;
        |  aliases.first = 0;
        |  aliases.last = &value;
        |  if (aliases.first)
        |    malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "union_guard_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
    }
  }
}
