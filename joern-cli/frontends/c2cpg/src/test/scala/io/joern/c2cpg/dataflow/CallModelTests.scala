package io.joern.c2cpg.dataflow

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.joern.dataflowengineoss.queryengine.condition.{
  ConditionAwareReachability,
  ConditionIntrinsic,
  ConditionObject,
  ConditionPostcondition,
  ConditionResult,
  ScalarValue
}
import io.shiftleft.codepropertygraph.Cpg
import io.shiftleft.codepropertygraph.generated.nodes.Call
import io.shiftleft.semanticcpg.language.*

class CallModelTests extends C2CpgSuite {

  private val thread        = ConditionObject("current-thread", "process")
  private val other         = ConditionObject("other-thread", "process")
  private val interruptible = BigInt(0x80)
  private val catchSignals  = BigInt(0x100)

  private val declarations = """
    |#define DVACT_RESUME 2
    |#define M_WAITOK 1
    |#define P_SINTR 0x80
    |#define PCATCH 0x100
    |#define BARRIER() __asm__ volatile ("" ::: "memory")
    |#define MODELED(value) do { __asm__ volatile ("" ::: "memory"); (void)(value); } while (0)
    |#define curproc current()
    |#define otherproc other_current()
    |struct process { int flags; };
    |struct process *current(void);
    |struct process *other_current(void);
    |void *malloc(unsigned long size, int type, int flags);
    |void panic(const char *);
    |void prepare(void *unused, int priority) {
    |  struct process *p = curproc;
    |  if (p->flags & P_SINTR)
    |    panic("stale interruptible flag");
    |  __asm__ volatile ("" ::: "memory");
    |  if (priority & PCATCH)
    |    p->flags |= P_SINTR;
    |}
    |""".stripMargin

  private def intrinsic(call: Call): Option[ConditionIntrinsic] = call.name match {
    case "curproc" if call.code == "curproc"                 => Some(ConditionIntrinsic.StablePointer(thread))
    case "otherproc" if call.code == "otherproc"             => Some(ConditionIntrinsic.StablePointer(other))
    case "BARRIER" | "MODELED" | "READONLY" | "READONLY_PTR" => Some(ConditionIntrinsic.ReadOnly)
    case _                                                   => None
  }

  private def postconditions(call: Call): Vector[ConditionPostcondition] = {
    if (!Set("prepare", "prepare_bad", "prepare_stale", "prepare_wrong")(call.name)) Vector.empty
    else
      Vector(
        ConditionPostcondition(
          thread,
          "flags",
          values =>
            values
              .lift(1)
              .filter(_.matchesBits(catchSignals, BigInt(0)).contains(true))
              .map(_ => ScalarValue(interruptible, BigInt(0), 32))
        )
      )
  }

  private def reach(cpg: Cpg, name: String): ConditionResult = {
    val root   = cpg.method.nameExact(name).filterNot(_.isExternal).head
    val action = root.parameter.index(2).head
    new ConditionAwareReachability(cpg, intrinsics = intrinsic, postconditions = postconditions)
      .reachable(root, Map(action -> BigInt(2)), _.name == "malloc", _.name == "panic")
  }

  "Condition-aware call models" should {

    "preserve a partial normal-return fact through modeled accessors and barriers" in {
      val cpg = code(declarations + """
        |void noncatch_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  prepare(self, 0);
        |  BARRIER();
        |  struct process *p = curproc;
        |  if (p->flags & P_SINTR)
        |    malloc(16, 0, M_WAITOK);
        |  if (p->flags & 0x40)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "noncatch_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
    }

    "retain allocations when interruptible or unknown priorities do not establish the fact" in {
      val cpg = code(declarations + """
        |extern int priority;
        |void catch_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  prepare(self, PCATCH);
        |  struct process *p = curproc;
        |  if (p->flags & P_SINTR)
        |    malloc(16, 0, M_WAITOK);
        |}
        |void unknown_priority_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  prepare(self, priority);
        |  struct process *p = curproc;
        |  if (p->flags & P_SINTR)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "catch_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)")
      reach(cpg, "unknown_priority_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
    }

    "analyze a postcondition callee before applying its return fact" in {
      val cpg = code(declarations + """
        |void prepare_bad(void *unused, int priority) {
        |  malloc(16, 0, M_WAITOK);
        |  struct process *p = curproc;
        |  p->flags &= ~P_SINTR;
        |}
        |void body_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  prepare_bad(self, 0);
        |  struct process *p = curproc;
        |  if (p->flags & P_SINTR)
        |    malloc(32, 0, M_WAITOK);
        |  malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "body_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)", "malloc(64, 0, M_WAITOK)")
    }

    "invalidate mutable facts after an unmodeled call without transferring them to another object" in {
      val cpg = code(declarations + """
        |void opaque(void);
        |void opaque_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  prepare(self, 0);
        |  opaque();
        |  struct process *p = curproc;
        |  if (p->flags & P_SINTR)
        |    malloc(16, 0, M_WAITOK);
        |}
        |void other_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  prepare(self, 0);
        |  struct process *p = otherproc;
        |  if (p->flags & P_SINTR)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "opaque_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)")
      reach(cpg, "other_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
    }

    "evaluate modeled function arguments once before applying the intrinsic" in {
      val cpg = code(declarations + """
        |void READONLY(int value);
        |void READONLY_PTR(void *value);
        |int step(int *count) {
        |  *count += 1;
        |  return *count;
        |}
        |void argument_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  int count = 0;
        |  READONLY(step(&count));
        |  if (count != 1)
        |    malloc(32, 0, M_WAITOK);
        |  READONLY_PTR(malloc(16, 0, M_WAITOK));
        |  malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      val result = reach(cpg, "argument_activate")
      result.matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)", "malloc(64, 0, M_WAITOK)")
      result.matches.count(_.call.code == "malloc(16, 0, M_WAITOK)") shouldBe 1
    }

    "apply no postcondition when a stale flag causes the callee to panic" in {
      val cpg = code(declarations + """
        |void prepare_stale(void *unused, int priority) {
        |  struct process *p = curproc;
        |  p->flags = P_SINTR;
        |  if (p->flags & P_SINTR)
        |    panic("stale interruptible flag");
        |}
        |void stale_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  prepare_stale(self, 0);
        |  malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "stale_activate").matches shouldBe empty
    }

    "retain possible aliases with other modeled and global objects" in {
      val cpg = code(declarations + """
        |struct process global_process;
        |void alias_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  prepare(self, 0);
        |  struct process *p = curproc;
        |  struct process *q = otherproc;
        |  q->flags = P_SINTR;
        |  if (p->flags & P_SINTR)
        |    malloc(16, 0, M_WAITOK);
        |  prepare(self, 0);
        |  global_process.flags = P_SINTR;
        |  if (p->flags & P_SINTR)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "alias_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)", "malloc(32, 0, M_WAITOK)")
    }

    "invalidate a shared guard after a write through a possibly aliased modeled pointer" in {
      val cpg = code(declarations + """
        |int global_flag;
        |int *modeled_counter(void);
        |void shared_guard_activate(void *self, int act) {
        |  if (act != DVACT_RESUME || global_flag)
        |    return;
        |  *modeled_counter() = 1;
        |  if (global_flag)
        |    malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      val counter = ConditionObject("counter", "int")
      val root    = cpg.method.nameExact("shared_guard_activate").filterNot(_.isExternal).head
      val action  = root.parameter.index(2).head
      val result  = new ConditionAwareReachability(
        cpg,
        intrinsics = call =>
          if (call.name == "modeled_counter") Some(ConditionIntrinsic.StablePointer(counter)) else intrinsic(call)
      ).reachable(root, Map(action -> BigInt(2)), _.name == "malloc", _.name == "panic")

      result.matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
    }

    "reject a postcondition that contradicts a known returned value" in {
      val cpg = code(declarations + """
        |void prepare_wrong(void *unused, int priority) {
        |  struct process *p = curproc;
        |  p->flags = P_SINTR;
        |}
        |void contradictory_activate(void *self, int act) {
        |  if (act == DVACT_RESUME)
        |    prepare_wrong(self, 0);
        |}
        |""".stripMargin)

      intercept[IllegalArgumentException] {
        reach(cpg, "contradictory_activate")
      }
    }

    "reject a macro intrinsic when its original argument cannot be modeled safely" in {
      val cpg = code(declarations + """
        |void macro_argument_activate(void *self, int act) {
        |  if (act == DVACT_RESUME)
        |    MODELED(malloc(16, 0, M_WAITOK));
        |}
        |""".stripMargin)

      intercept[IllegalArgumentException] {
        reach(cpg, "macro_argument_activate")
      }
    }
  }
}
