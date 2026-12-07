package io.joern.c2cpg.dataflow

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.joern.dataflowengineoss.queryengine.condition.{ConditionAwareReachability, ConditionResult}
import io.shiftleft.codepropertygraph.Cpg
import io.shiftleft.semanticcpg.language.*

class StoragePrecisionTests extends C2CpgSuite {

  private val declarations = """
    |#define DVACT_RESUME 2
    |#define M_WAITOK 1
    |void *malloc(unsigned long size, int type, int flags);
    |""".stripMargin

  private def reach(cpg: Cpg, name: String): ConditionResult = {
    val root = cpg.method.nameExact(name).filterNot(_.isExternal).head
    val act  = root.parameter.index(2).head
    new ConditionAwareReachability(cpg).reachable(root, Map(act -> BigInt(2)), _.name == "malloc")
  }

  "Condition-aware storage precision" should {

    "retain stored flags across volatile, pointer and character sibling writes" in {
      val cpg = code(declarations + """
        |struct state {
        |  int flags;
        |  volatile int owner;
        |  void *link;
        |  char status;
        |};
        |void stored_siblings_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct state state;
        |  state.flags = 2;
        |  state.owner = 1;
        |  state.link = &state;
        |  state.status = 1;
        |  if ((state.flags & 2) == 0)
        |    malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "stored_siblings_activate").matches shouldBe empty
    }

    "retain guarded flag bits without constraining other bits across sibling writes" in {
      val cpg = code(declarations + """
        |extern int incoming_flags;
        |struct state {
        |  int flags;
        |  volatile int owner;
        |  void *link;
        |  char status;
        |};
        |void guarded_siblings_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct state state;
        |  state.flags = incoming_flags;
        |  if ((state.flags & 2) == 0)
        |    return;
        |  state.owner = 1;
        |  state.link = &state;
        |  state.status = 1;
        |  if ((state.flags & 2) == 0)
        |    malloc(16, 0, M_WAITOK);
        |  if (state.flags & 4)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "guarded_siblings_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
    }

    "read ordinary immutable fields without freezing volatile siblings" in {
      val cpg = code(declarations + """
        |struct state { int flags; volatile int owner; };
        |const struct state initial = { .flags = 2, .owner = 0 };
        |void immutable_siblings_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  if ((initial.flags & 2) == 0)
        |    malloc(16, 0, M_WAITOK);
        |  if (initial.owner)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "immutable_siblings_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
    }

    "replace established flag facts after direct and alias writes to the same field" in {
      val cpg = code(declarations + """
        |struct state { int flags; int other; };
        |void clear_flags(struct state *state) { state->flags = 0; }
        |void direct_field_write_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct state state;
        |  state.flags = 2;
        |  state.flags = 0;
        |  if ((state.flags & 2) == 0)
        |    malloc(16, 0, M_WAITOK);
        |}
        |void alias_field_write_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct state state;
        |  state.flags = 2;
        |  clear_flags(&state);
        |  if ((state.flags & 2) == 0)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "direct_field_write_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)")
      reach(cpg, "alias_field_write_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
    }

    "preserve a pointer parameter when a helper receives an address inside its pointee" in {
      val cpg = code(declarations + """
        |struct state { int flags; int other; };
        |void touch(int *value) { *value = 1; }
        |void inspect(struct state *pointer) {
        |  touch(&pointer->other);
        |  if ((pointer->flags & 2) == 0)
        |    malloc(16, 0, M_WAITOK);
        |}
        |void pointee_address_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct state state;
        |  state.flags = 2;
        |  state.other = 0;
        |  inspect(&state);
        |}
        |""".stripMargin)

      reach(cpg, "pointee_address_activate").matches shouldBe empty
    }

    "use the replacement object when a helper receives the pointer variable address" in {
      val cpg = code(declarations + """
        |struct state { int flags; int other; };
        |void replace(struct state **slot, struct state *replacement) {
        |  *slot = replacement;
        |}
        |void inspect_replaced(struct state *pointer, struct state *replacement) {
        |  replace(&pointer, replacement);
        |  if ((pointer->flags & 2) == 0)
        |    malloc(32, 0, M_WAITOK);
        |}
        |void pointer_address_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct state original, replacement;
        |  original.flags = 2;
        |  replacement.flags = 0;
        |  inspect_replaced(&original, &replacement);
        |}
        |""".stripMargin)

      reach(cpg, "pointer_address_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
    }

    "retain allocations after overlapping union writes and bitfield truncation" in {
      val cpg = code(declarations + """
        |union aliases { unsigned int flags; char status; };
        |struct bits { unsigned int flags : 1; unsigned int other : 1; };
        |void union_storage_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  union aliases state;
        |  state.flags = 0;
        |  state.status = 1;
        |  if (state.flags)
        |    malloc(16, 0, M_WAITOK);
        |}
        |void bitfield_storage_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct bits state;
        |  state.flags = 2;
        |  state.other = 0;
        |  if (!state.flags)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "union_storage_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)")
      reach(cpg, "bitfield_storage_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
    }
  }
}
