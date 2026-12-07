package io.joern.c2cpg.dataflow

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.joern.dataflowengineoss.queryengine.condition.{ConditionAwareReachability, ConditionResult}
import io.shiftleft.codepropertygraph.Cpg
import io.shiftleft.codepropertygraph.generated.nodes.Declaration
import io.shiftleft.semanticcpg.language.*

class GlobalInvariantTests extends C2CpgSuite {

  private val declarations = """
    |#define DVACT_RESUME 2
    |#define M_WAITOK 1
    |void *malloc(unsigned long size, int type, int flags);
    |int cold;
    |""".stripMargin

  private def external(cpg: Cpg, name: String): Declaration =
    cpg.local
      .nameExact(name)
      .filter { local =>
        (local.tag.nameExact("C_LINKAGE").value ++
          local.referencingIdentifiers.tag.nameExact("C_LINKAGE").value).contains("external")
      }
      .head

  private def fixed(cpg: Cpg, value: Int = 2): Map[Declaration, BigInt] =
    Map(external(cpg, "cold") -> BigInt(value))

  private def reach(cpg: Cpg, name: String, globals: Map[Declaration, BigInt] = Map.empty): ConditionResult = {
    val root = cpg.method.nameExact(name).filterNot(_.isExternal).head
    val act  = root.parameter.index(2).head
    new ConditionAwareReachability(cpg, fixedGlobals = globals)
      .reachable(root, Map(act -> BigInt(2)), _.name == "malloc")
  }

  "Condition-aware global invariants" should {

    "retain a fixed global through unknown calls and assembly without hiding other allocations" in {
      val cpg = code(declarations + """
        |void opaque(void);
        |void opaque_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  opaque();
        |  __asm__ volatile ("" ::: "memory");
        |  if (cold != 2)
        |    malloc(16, 0, M_WAITOK);
        |  malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "opaque_activate", fixed(cpg)).matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
      reach(cpg, "opaque_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)", "malloc(32, 0, M_WAITOK)")
    }

    "retain a fixed global when a short-circuit branch skips its evaluation" in {
      val cpg = code(declarations + """
        |extern int flags;
        |extern int selected;
        |void opaque(void);
        |void short_circuit_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  if ((flags & 1) || cold) {
        |    opaque();
        |    __asm__ volatile ("" ::: "memory");
        |  } else if (selected) {
        |    malloc(16, 0, M_WAITOK);
        |  } else {
        |    malloc(32, 0, M_WAITOK);
        |  }
        |  malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "short_circuit_activate", fixed(cpg)).matches.map(_.call.code).toSet shouldBe
        Set("malloc(64, 0, M_WAITOK)")
      reach(cpg, "short_circuit_activate").matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)", "malloc(32, 0, M_WAITOK)", "malloc(64, 0, M_WAITOK)")
    }

    "retain paths for zero and unspecified global values" in {
      val cpg = code(declarations + """
        |void guarded_activate(void *self, int act) {
        |  if (act == DVACT_RESUME && !cold)
        |    malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "guarded_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
      reach(cpg, "guarded_activate", fixed(cpg, 0)).matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)")
      reach(cpg, "guarded_activate", fixed(cpg)).matches shouldBe empty
    }

    "resolve external declarations and indirect reads across translation units" in {
      val cpg = code(
        """
          |#include "shared.h"
          |int cold;
          |void indirect_activate(void *self, int act) {
          |  if (act == DVACT_RESUME)
          |    inspect(&cold);
          |}
          |""".stripMargin,
        "caller.c"
      ).moreCode(
        """
          |#include "shared.h"
          |void inspect(int *value) {
          |  if (*value != 2 || cold != 2)
          |    malloc(16, 0, M_WAITOK);
          |  if (*value == 2 && cold == 2)
          |    malloc(32, 0, M_WAITOK);
          |}
          |""".stripMargin,
        "callee.c"
      ).moreCode(
        """
          |#define DVACT_RESUME 2
          |#define M_WAITOK 1
          |extern int cold;
          |void *malloc(unsigned long size, int type, int flags);
          |void inspect(int *);
          |""".stripMargin,
        "shared.h"
      )

      reach(cpg, "indirect_activate", fixed(cpg)).matches.map(_.call.code).toSet shouldBe
        Set("malloc(32, 0, M_WAITOK)")
    }

    "keep shadowing locals and unrelated static globals independent" in {
      val cpg = code(
        declarations + """
          |void local_activate(void *self, int act) {
          |  int cold = 0;
          |  if (act == DVACT_RESUME && !cold)
          |    malloc(16, 0, M_WAITOK);
          |}
          |void external_activate(void *self, int act) {
          |  if (act == DVACT_RESUME && !cold)
          |    malloc(32, 0, M_WAITOK);
          |}
          |""".stripMargin,
        "external.c"
      ).moreCode(
        """
          |#define DVACT_RESUME 2
          |#define M_WAITOK 1
          |void *malloc(unsigned long size, int type, int flags);
          |static int cold;
          |void static_activate(void *self, int act) {
          |  if (act != DVACT_RESUME)
          |    return;
          |  cold = 0;
          |  if (!cold)
          |    malloc(64, 0, M_WAITOK);
          |}
          |""".stripMargin,
        "static.c"
      )

      val globals = fixed(cpg)
      reach(cpg, "local_activate", globals).matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
      reach(cpg, "static_activate", globals).matches.map(_.call.code).toSet shouldBe Set("malloc(64, 0, M_WAITOK)")
      reach(cpg, "external_activate", globals).matches shouldBe empty
    }

    "reject a direct write that contradicts a fixed global" in {
      val cpg = code(declarations + """
        |void direct_write_activate(void *self, int act) {
        |  if (act == DVACT_RESUME)
        |    cold = 0;
        |}
        |""".stripMargin)

      intercept[IllegalArgumentException] {
        reach(cpg, "direct_write_activate", fixed(cpg))
      }
    }

    "reject a contradictory write through a pointer passed to a helper" in {
      val cpg = code(declarations + """
        |void clear(int *value) { *value = 0; }
        |void alias_write_activate(void *self, int act) {
        |  if (act == DVACT_RESUME)
        |    clear(&cold);
        |}
        |""".stripMargin)

      intercept[IllegalArgumentException] {
        reach(cpg, "alias_write_activate", fixed(cpg))
      }
    }

    "reject an increment of a fixed global" in {
      val cpg = code(declarations + """
        |void increment_activate(void *self, int act) {
        |  if (act == DVACT_RESUME)
        |    cold++;
        |}
        |""".stripMargin)

      intercept[IllegalArgumentException] {
        reach(cpg, "increment_activate", fixed(cpg))
      }
    }

    "allow writes that preserve a fixed global" in {
      val cpg = code(declarations + """
        |void preserving_write_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  cold = 2;
        |  if (cold == 2)
        |    malloc(16, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "preserving_write_activate", fixed(cpg)).matches.map(_.call.code).toSet shouldBe
        Set("malloc(16, 0, M_WAITOK)")
    }

    "reject conflicting declarations and unsupported global assumptions" in {
      val cpg = code(
        declarations + """
          |double measurement;
          |void validation_activate(void *self, int act) {
          |  int local = 0;
          |  if (act == DVACT_RESUME && !cold)
          |    malloc(16, 0, M_WAITOK);
          |}
          |""".stripMargin,
        "definition.c"
      ).moreCode(
        """
          |extern int cold;
          |int read_cold(void) { return cold; }
          |""".stripMargin,
        "reference.c"
      )

      val cold  = external(cpg, "cold")
      val other = cpg.local
        .nameExact("cold")
        .filter { local =>
          local.id != cold.id &&
          (local.tag.nameExact("C_LINKAGE").value ++
            local.referencingIdentifiers.tag.nameExact("C_LINKAGE").value).contains("external")
        }
        .head
      intercept[IllegalArgumentException] {
        reach(cpg, "validation_activate", Map(cold -> BigInt(2), other -> BigInt(0)))
      }
      intercept[IllegalArgumentException] {
        reach(cpg, "validation_activate", Map(cpg.local.nameExact("local").head -> BigInt(2)))
      }
      intercept[IllegalArgumentException] {
        reach(cpg, "validation_activate", Map(external(cpg, "measurement") -> BigInt(2)))
      }
    }
  }
}
