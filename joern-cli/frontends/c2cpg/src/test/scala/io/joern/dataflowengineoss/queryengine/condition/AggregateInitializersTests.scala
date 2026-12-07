package io.joern.dataflowengineoss.queryengine.condition

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.joern.dataflowengineoss.queryengine.condition.AggregateInitializers.*
import io.shiftleft.codepropertygraph.generated.{ModifierTypes, Operators}
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.semanticcpg.language.*

class AggregateInitializersTests extends C2CpgSuite {

  private def finalLocal(local: Local): Boolean =
    local.astChildren.collect { case modifier: Modifier => modifier.modifierType }.contains(ModifierTypes.FINAL)

  "C aggregate initializers" should {
    "retain native top level const qualification without freezing pointees or volatile storage" in {
      val cpg = code("""
        |const int fixed = 1;
        |int *const fixed_pointer = 0;
        |const int *mutable_pointer = 0;
        |const volatile int changing = 0;
        |""".stripMargin)

      finalLocal(cpg.local.nameExact("fixed").head) shouldBe true
      finalLocal(cpg.local.nameExact("fixed_pointer").head) shouldBe true
      finalLocal(cpg.local.nameExact("mutable_pointer").head) shouldBe false
      finalLocal(cpg.local.nameExact("changing").head) shouldBe false
    }

    "expand simple designated and positional initializers with omitted field zeros" in {
      val cpg = code("""
        |struct modes { int first; int second; int third; };
        |const struct modes designated = { .second = 7 };
        |const struct modes positional = { 1, 2 };
        |const struct modes mixed = { .second = 3, 4 };
        |""".stripMargin)
      val initializers             = new AggregateInitializers(cpg)
      def fields(name: String)     = initializers.snapshot(cpg.local.nameExact(name).head).get.fields
      def expression(field: Field) = field.value.asInstanceOf[ExpressionValue].expression.code

      val designated = fields("designated")
      designated("first").value shouldBe ZeroValue
      expression(designated("second")) shouldBe "7"
      designated("third").value shouldBe ZeroValue
      designated("second").member.name shouldBe "second"
      val positional = fields("positional")
      expression(positional("first")) shouldBe "1"
      expression(positional("second")) shouldBe "2"
      positional("third").value shouldBe ZeroValue
      val mixed = fields("mixed")
      mixed("first").value shouldBe ZeroValue
      expression(mixed("second")) shouldBe "3"
      expression(mixed("third")) shouldBe "4"
    }

    "find an immutable definition behind a declaration included from a header" in {
      val cpg = code(
        """
        |#include "modes.h"
        |int read_mode(void) { return modes.enabled; }
        |""".stripMargin,
        "reader.c"
      )
        .moreCode(
          """
          |#include "modes.h"
          |const struct modes modes = { .enabled = 1 };
          |""".stripMargin,
          "storage.c"
        )
        .moreCode(
          """
          |struct modes { int enabled; int unused; };
          |extern const struct modes modes;
          |""".stripMargin,
          "modes.h"
        )
      val reference   = cpg.method.nameExact("read_mode").ast.isIdentifier.nameExact("modes").head
      val declaration = reference.refsTo.collect { case local: Local => local }.head

      reference.typeFullName shouldBe "modes"
      declaration.typeFullName shouldBe "modes"
      val snapshot = new AggregateInitializers(cpg).snapshot(declaration).get
      snapshot.fields("enabled").value.asInstanceOf[ExpressionValue].expression.code shouldBe "1"
      snapshot.fields("unused").value shouldBe ZeroValue
    }

    "expand an automatic initializer only when explicitly requested" in {
      val cpg = code("""
        |struct modes { int enabled; int unused; };
        |void use(void) { const struct modes local = { .enabled = 1 }; }
        |""".stripMargin)
      val local       = cpg.local.nameExact("local").head
      val initializer = cpg.method
        .nameExact("use")
        .call
        .nameExact(Operators.assignment)
        .filter(_.argument(1).isInstanceOf[Identifier])
        .filter(_.argument(1).asInstanceOf[Identifier].name == "local")
        .head
        .argument(2)
      val initializers = new AggregateInitializers(cpg)

      initializers.snapshot(local) shouldBe None
      val fields = initializers.fields(local.typeFullName, initializer).get
      fields("unused").value shouldBe ZeroValue
    }

    "leave mutable globals, unions and unsupported nested designators unresolved" in {
      val cpg = code("""
        |struct modes { int enabled; int unused; };
        |struct modes mutable = { .enabled = 1 };
        |union choice { int first; int second; };
        |const union choice selected = { .second = 1 };
        |struct nested { struct modes inner; int unused; };
        |const struct nested nested = { .inner.enabled = 1 };
        |""".stripMargin)
      val initializers = new AggregateInitializers(cpg)

      List("mutable", "selected", "nested").foreach { name =>
        initializers.snapshot(cpg.local.nameExact(name).head) shouldBe None
      }
    }

    "leave bit field truncation unresolved" in {
      val cpg = code("""
        |struct modes { unsigned int enabled : 1; int unused; };
        |const struct modes modes = { .enabled = 2 };
        |""".stripMargin)

      cpg.member.nameExact("enabled").tag.nameExact("BIT_FIELD").value.toSet shouldBe Set("true")
      new AggregateInitializers(cpg).snapshot(cpg.local.nameExact("modes").head) shouldBe None
    }

    "leave volatile fields unresolved through typedefs" in {
      val cpg = code("""
        |typedef volatile int changing_t;
        |struct modes { changing_t enabled; int unused; };
        |const struct modes modes = { .enabled = 1 };
        |""".stripMargin)

      new AggregateInitializers(cpg).snapshot(cpg.local.nameExact("modes").head) shouldBe None
    }

    "reject conflicting layouts whose type declarations received unique names" in {
      val cpg = code(
        """
        |struct modes { int first; int second; };
        |const struct modes first = { 0, 1 };
        |""".stripMargin,
        "first.c"
      )
        .moreCode(
          """
          |struct modes { int second; int first; };
          |const struct modes second = { 0, 1 };
          |""".stripMargin,
          "second.c"
        )
      val initializers = new AggregateInitializers(cpg)

      cpg.typeDecl.nameExact("modes").tag.nameExact("ORIGINAL_FULL_NAME").value.toSet shouldBe Set("modes")
      initializers.members("modes") shouldBe None
      initializers.snapshot(cpg.local.nameExact("second").head) shouldBe None
    }

    "retain volatile alias alternatives after type declarations receive unique names" in {
      val cpg = code(
        """
        |typedef int member_t;
        |struct modes { member_t enabled; };
        |const struct modes first = { 1 };
        |""".stripMargin,
        "first.c"
      )
        .moreCode(
          """
          |typedef volatile int member_t;
          |struct modes { member_t enabled; };
          |const struct modes second = { 1 };
          |""".stripMargin,
          "second.c"
        )
      val initializers = new AggregateInitializers(cpg)

      initializers.snapshot(cpg.local.nameExact("second").head) shouldBe None
    }

    "reject ambiguous external definitions" in {
      val cpg = code(
        """
        |struct modes { int enabled; };
        |const struct modes modes = { 1 };
        |""".stripMargin,
        "first.c"
      )
        .moreCode(
          """
          |struct modes { int enabled; };
          |const struct modes modes = { 0 };
          |""".stripMargin,
          "second.c"
        )
      val initializers = new AggregateInitializers(cpg)

      cpg.local.nameExact("modes").foreach(local => initializers.snapshot(local) shouldBe None)
    }

    "leave C++ aggregate initialization unchanged" in {
      val cpg = code(
        """
        |struct modes { int enabled; };
        |const modes modes = { 1 };
        |""".stripMargin,
        "modes.cpp"
      )

      cpg.tag.nameExact("AGGREGATE_KIND") shouldBe empty
      new AggregateInitializers(cpg).snapshot(cpg.local.nameExact("modes").head) shouldBe None
    }
  }
}
