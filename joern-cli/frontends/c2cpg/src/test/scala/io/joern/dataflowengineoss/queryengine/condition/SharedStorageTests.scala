package io.joern.dataflowengineoss.queryengine.condition

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.shiftleft.semanticcpg.language.*

class SharedStorageTests extends C2CpgSuite {

  "Shared storage identity" should {
    "distinguish copied captures from references to their source" in {
      val cpg = code(
        """
          |int global_state;
          |void owner(int ready) {
          |  static int persistent;
          |  int automatic;
          |  auto copy = [ready]() { return ready; };
          |  auto alias = [&ready]() { return ready; };
          |}
          |""".stripMargin,
        "capture.cpp"
      )
      val storage    = new SharedStorage(cpg)
      val owner      = cpg.method.nameExact("owner").head
      val source     = owner.parameter.nameExact("ready").head
      val copied     = cpg.method.nameExact("<lambda>0").local.nameExact("ready").head
      val referenced = cpg.method.nameExact("<lambda>1").local.nameExact("ready").head

      storage.key(copied) shouldBe Some(SharedStorageKey.DeclarationKey(copied.id))
      storage.key(referenced) shouldBe Some(SharedStorageKey.DeclarationKey(source.id))
      storage.key(owner.local.nameExact("automatic").head) shouldBe None
      val persistent = storage.key(owner.local.nameExact("persistent").head)
      val global     = storage.key(cpg.local.nameExact("global_state").head)
      persistent should not be empty
      global should not be empty
      persistent should not be global
    }
  }
}
