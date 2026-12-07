package io.joern.c2cpg.passes.ast

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.shiftleft.codepropertygraph.generated.nodes.Local
import io.shiftleft.semanticcpg.language.*

class QualifiedCTypeTests extends C2CpgSuite {

  "Qualified C variable types" should {
    "retain the struct type of a const variable declared in a header" in {
      val cpg = code(
        """
          |#include "modes.h"
          |int read_mode(void) { return modes.enabled; }
          |""".stripMargin,
        "reader.c"
      ).moreCode(
        """
          |#include "modes.h"
          |const struct modes modes = { .enabled = 1 };
          |""".stripMargin,
        "storage.c"
      ).moreCode(
        """
          |struct modes { int enabled; };
          |extern const struct modes modes;
          |""".stripMargin,
        "modes.h"
      )
      val reference   = cpg.method.nameExact("read_mode").ast.isIdentifier.nameExact("modes").head
      val declaration = reference.refsTo.collect { case local: Local => local }.head

      reference.typeFullName shouldBe "modes"
      declaration.typeFullName shouldBe "modes"
    }
  }
}
