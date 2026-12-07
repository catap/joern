package io.joern.c2cpg.dataflow

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.joern.dataflowengineoss.queryengine.condition.{ConditionAwareReachability, ConditionResult}
import io.shiftleft.codepropertygraph.Cpg
import io.shiftleft.semanticcpg.language.*

class MemoryReachabilityTests extends C2CpgSuite {

  private val declarations = """
    |#define DVACT_RESUME 2
    |#define DVACT_WAKEUP 3
    |#define M_WAITOK 1
    |void *malloc(unsigned long size, int type, int flags);
    |int cold;
    |void entry(void) {
    |  if (!cold)
    |    malloc(16, 0, M_WAITOK);
    |}
    |""".stripMargin

  private def reach(cpg: Cpg, name: String, phase: Int = 2): ConditionResult = {
    val root = cpg.method.nameExact(name).filterNot(_.isExternal).head
    val act  = root.parameter.index(2).head
    new ConditionAwareReachability(cpg).reachable(root, Map(act -> BigInt(phase)), _.name == "malloc")
  }

  "Condition-aware memory reachability" should {

    "propagate character mode fields declared in a header" in {
      val cpg = code(
        """
        |#include "modes.h"
        |void character_mode_activate(void *self, int act) {
        |  if (act == 2)
        |    allocate_character_mode(&page_mode);
        |  if (act == 3)
        |    allocate_character_mode(&virtual_only);
        |  if (act == 4)
        |    allocate_character_mode(&waiting);
        |}
        |""".stripMargin,
        "caller.c"
      ).moreCode(
        """
        |#include "modes.h"
        |const struct mode page_mode = { .single_page = 1 };
        |const struct mode virtual_only = { 0 };
        |const struct mode waiting = { .wait = 1 };
        |void *malloc(unsigned long, int, int);
        |void allocate_character_mode(const struct mode *mode) {
        |  if (mode->single_page)
        |    return;
        |  if (mode->wait)
        |    malloc(32, 0, 1);
        |}
        |""".stripMargin,
        "implementation.c"
      ).moreCode(
        """
        |struct mode { void **map; unsigned long align; char wait; char single_page; };
        |extern const struct mode page_mode;
        |extern const struct mode virtual_only;
        |extern const struct mode waiting;
        |void allocate_character_mode(const struct mode *);
        |""".stripMargin,
        "modes.h"
      )

      reach(cpg, "character_mode_activate", 2).matches shouldBe empty
      reach(cpg, "character_mode_activate", 3).matches shouldBe empty
      reach(cpg, "character_mode_activate", 4).matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, 1)")
    }

    "treat array parameters as pointers to caller storage" in {
      val cpg = code(declarations + """
        |void clear_array(int values[1]) { values[0] = 0; }
        |void array_parameter_activate(void *self, int act) {
        |  if (act == DVACT_RESUME && cold) {
        |    clear_array(&cold);
        |    entry();
        |  }
        |}
        |""".stripMargin)

      reach(cpg, "array_parameter_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
    }

    "widen recursive pointers that advance through a global array" in {
      val cpg = code(declarations + """
        |int values[4];
        |volatile int more;
        |void advance(int *value) {
        |  if (more)
        |    advance(&value[1]);
        |  malloc(32, 0, M_WAITOK);
        |}
        |void indexed_recursive_activate(void *self, int act) {
        |  if (act == DVACT_RESUME)
        |    advance(&values[0]);
        |}
        |""".stripMargin)

      reach(cpg, "indexed_recursive_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
    }
    "retain distinct constant aggregate arguments across recursive calls" in {
      val cpg = code(declarations + """
        |extern int unknown_size;
        |struct mode { int direct; int nested; };
        |const struct mode outer_mode = { .direct = 0, .nested = 0 };
        |const struct mode inner_mode = { .direct = 1, .nested = 1 };
        |const struct mode unsafe_mode = { .direct = 0, .nested = 1 };
        |void allocate_mode(int size, const struct mode *mode) {
        |  if (mode->direct)
        |    return;
        |  if (!mode->nested) {
        |    allocate_mode(size, &inner_mode);
        |    return;
        |  }
        |  malloc(32, 0, M_WAITOK);
        |}
        |void recursive_mode_activate(void *self, int act) {
        |  if (act == DVACT_RESUME)
        |    allocate_mode(unknown_size, &outer_mode);
        |  if (act == DVACT_WAKEUP)
        |    allocate_mode(unknown_size, &unsafe_mode);
        |}
        |""".stripMargin)

      reach(cpg, "recursive_mode_activate").matches shouldBe empty
      reach(cpg, "recursive_mode_activate", 3).matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
    }

    "keep same-named static callback targets in different translation units separate" in {
      val cpg = code(
        """
          |#include "operations.h"
          |static void run(void) { return; }
          |void readonly_static_activate(void *self, int act) {
          |  if (act != DVACT_RESUME || !cold)
          |    return;
          |  struct operations operations;
          |  operations.run = run;
          |  invoke(&operations);
          |}
          |""".stripMargin,
        "readonly.c"
      ).moreCode(
        """
          |#include "operations.h"
          |static void run(void) { cold = 0; }
          |void mutating_static_activate(void *self, int act) {
          |  if (act != DVACT_RESUME || !cold)
          |    return;
          |  struct operations operations;
          |  operations.run = run;
          |  invoke(&operations);
          |}
          |""".stripMargin,
        "mutating.c"
      ).moreCode(
        """
          |#include "operations.h"
          |int cold;
          |void entry(void) {
          |  if (!cold)
          |    malloc(16, 0, M_WAITOK);
          |}
          |void invoke(struct operations *operations) {
          |  if (operations->run)
          |    operations->run();
          |  entry();
          |}
          |""".stripMargin,
        "shared.c"
      ).moreCode(
        """
          |#define DVACT_RESUME 2
          |#define M_WAITOK 1
          |extern int cold;
          |void *malloc(unsigned long size, int type, int flags);
          |struct operations { void (*run)(void); };
          |void entry(void);
          |void invoke(struct operations *operations);
          |""".stripMargin,
        "operations.h"
      )

      reach(cpg, "readonly_static_activate").matches shouldBe empty
      reach(cpg, "mutating_static_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
    }

    "retain allocations when constant and mutable bitfields truncate their values" in {
      val cpg = code(declarations + """
        |struct bits { unsigned int value : 1; };
        |const struct bits constant_bits = { .value = 2 };
        |void constant_bits_activate(void *self, int act) {
        |  if (act == DVACT_RESUME && !constant_bits.value)
        |    malloc(32, 0, M_WAITOK);
        |}
        |void mutable_bits_activate(void *self, int act) {
        |  struct bits local_bits;
        |  local_bits.value = 2;
        |  if (act == DVACT_RESUME && !local_bits.value)
        |    malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "constant_bits_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
      reach(cpg, "mutable_bits_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(64, 0, M_WAITOK)")
    }

    "convert explicit aggregate fields before using their truth values" in {
      val cpg = code(declarations + """
        |struct mode { unsigned char value; };
        |const struct mode constant_mode = { .value = 256 };
        |void truncated_constant_activate(void *self, int act) {
        |  if (act == DVACT_RESUME && !constant_mode.value)
        |    malloc(32, 0, M_WAITOK);
        |}
        |void truncated_local_activate(void *self, int act) {
        |  struct mode local_mode = { .value = 256 };
        |  if (act == DVACT_RESUME && !local_mode.value)
        |    malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "truncated_constant_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
      reach(cpg, "truncated_local_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(64, 0, M_WAITOK)")
    }

    "retain allocations after truncating a negative value to an unsupported integer width" in {
      val cpg = code(declarations + """
        |void negative_byte_activate(void *self, int act) {
        |  unsigned char value = -256;
        |  if (act == DVACT_RESUME && !value)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "negative_byte_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
    }

    "invalidate a partial write when an argument changes the pointer's access type" in {
      val cpg = code(declarations + """
        |void *as_void(unsigned int *value) { return value; }
        |void write_byte(unsigned char *value) { *value = 0; }
        |void argument_byte_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  unsigned int flags = 0x101;
        |  write_byte(as_void(&flags));
        |  if (flags)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "argument_byte_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
    }

    "retain uncertain reads of volatile aggregate fields after a write" in {
      val cpg = code(declarations + """
        |struct observation { volatile int value; };
        |void volatile_field_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  struct observation observation;
        |  observation.value = 0;
        |  if (observation.value)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "volatile_field_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
    }

    "retain allocations after partial byte writes and reinterpreted loads" in {
      val cpg = code(declarations + """
        |void byte_store_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  unsigned int flags = 0x101;
        |  unsigned char *byte = (unsigned char *)&flags;
        |  *byte = 0;
        |  if (flags)
        |    malloc(32, 0, M_WAITOK);
        |}
        |void byte_load_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  unsigned int flags = 0x101;
        |  unsigned char *byte = (unsigned char *)&flags;
        |  if (*byte != flags)
        |    malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "byte_store_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
      reach(cpg, "byte_load_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(64, 0, M_WAITOK)")
    }

    "retain allocations after integer truncation without carrying the original truth value" in {
      val cpg = code(declarations + """
        |void truncated_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  unsigned char value = 256;
        |  if (!value)
        |    malloc(32, 0, M_WAITOK);
        |}
        |void unchanged_byte_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  unsigned char value = 1;
        |  if (!value)
        |    malloc(64, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "truncated_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
      reach(cpg, "unchanged_byte_activate").matches shouldBe empty
    }

    "retain uncertain reads of volatile scalar storage after a write" in {
      val cpg = code(declarations + """
        |volatile int status;
        |void volatile_store_activate(void *self, int act) {
        |  if (act != DVACT_RESUME)
        |    return;
        |  status = 0;
        |  if (status)
        |    malloc(32, 0, M_WAITOK);
        |}
        |""".stripMargin)

      reach(cpg, "volatile_store_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(32, 0, M_WAITOK)")
    }

    "retain a shared guard across writes to local fields and array elements" in {
      val cpg = code(declarations + """
        |struct queue {
        |  void *first;
        |  void **last;
        |  int entries[2];
        |};
        |void local_queue_activate(void *self, int act) {
        |  if (act != DVACT_RESUME || !cold)
        |    return;
        |  struct queue queue;
        |  queue.first = 0;
        |  queue.last = &queue.first;
        |  queue.entries[0] = 1;
        |  queue.entries[1] = 2;
        |  entry();
        |}
        |""".stripMargin)

      reach(cpg, "local_queue_activate").matches shouldBe empty
    }

    "retain a shared guard when a helper initializes a local queue through an alias" in {
      val cpg = code(declarations + """
        |struct queue { void *first; void **last; };
        |void initialize(struct queue *head) {
        |  struct queue *alias = head;
        |  alias->first = 0;
        |  alias->last = &alias->first;
        |}
        |void initialize_queue_activate(void *self, int act) {
        |  if (act != DVACT_RESUME || !cold)
        |    return;
        |  struct queue queue;
        |  initialize(&queue);
        |  entry();
        |}
        |""".stripMargin)

      reach(cpg, "initialize_queue_activate").matches shouldBe empty
    }

    "invalidate a shared guard after writes through its address or an unknown pointer" in {
      val cpg = code(declarations + """
        |void clear(int *value) { *value = 0; }
        |void clear_global_activate(void *self, int act) {
        |  if (act != DVACT_RESUME || !cold)
        |    return;
        |  clear(&cold);
        |  entry();
        |}
        |void unknown_store_activate(int *value, int act) {
        |  if (act != DVACT_RESUME || !cold)
        |    return;
        |  clear(value);
        |  entry();
        |}
        |""".stripMargin)

      for (name <- List("clear_global_activate", "unknown_store_activate")) {
        reach(cpg, name).matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
      }
    }

    "propagate explicit and omitted constant fields through helper arguments" in {
      val cpg = code(declarations + """
        |struct mode { int no_memory; int pageable; };
        |const struct mode virtual_only = { .no_memory = 1 };
        |const struct mode allocating = { .no_memory = 0, .pageable = 1 };
        |void allocate_mode(const struct mode *mode) {
        |  if (mode->pageable)
        |    malloc(32, 0, M_WAITOK);
        |  if (!mode->no_memory)
        |    malloc(64, 0, M_WAITOK);
        |}
        |void forward_mode(const struct mode *mode) { allocate_mode(mode); }
        |void constant_mode_activate(void *self, int act) {
        |  if (act == DVACT_RESUME)
        |    forward_mode(&virtual_only);
        |  if (act == DVACT_WAKEUP)
        |    forward_mode(&allocating);
        |}
        |""".stripMargin)

      reach(cpg, "constant_mode_activate").matches shouldBe empty
      reach(cpg, "constant_mode_activate", 3).matches.map(_.call.code).toSet shouldBe Set(
        "malloc(32, 0, M_WAITOK)",
        "malloc(64, 0, M_WAITOK)"
      )
    }

    "distinguish null callbacks from a different object's mutating callback" in {
      val cpg = code(declarations + """
        |struct operations { void (*run)(void); };
        |void clear_cold(void) { cold = 0; }
        |void invoke(struct operations *operations) {
        |  if (operations->run)
        |    operations->run();
        |  entry();
        |}
        |void object_callback_activate(void *self, int act) {
        |  struct operations quiet;
        |  struct operations changing;
        |  quiet.run = 0;
        |  changing.run = clear_cold;
        |  if (act == DVACT_RESUME && cold)
        |    invoke(&quiet);
        |  if (act == DVACT_WAKEUP && cold)
        |    invoke(&changing);
        |}
        |""".stripMargin)

      reach(cpg, "object_callback_activate").matches shouldBe empty
      reach(cpg, "object_callback_activate", 3).matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
    }

    "preserve a shared guard through a known callback and invalidate it for an unknown callback" in {
      val cpg = code(declarations + """
        |struct operations { void (*run)(void); };
        |void unchanged(void) { return; }
        |void invoke(struct operations *operations) {
        |  if (operations->run)
        |    operations->run();
        |  entry();
        |}
        |void readonly_callback_activate(void *self, int act) {
        |  struct operations operations;
        |  operations.run = unchanged;
        |  if (act == DVACT_RESUME && cold)
        |    invoke(&operations);
        |}
        |void unknown_callback_activate(void (*callback)(void), int act) {
        |  struct operations operations;
        |  operations.run = callback;
        |  if (act == DVACT_RESUME && cold)
        |    invoke(&operations);
        |}
        |""".stripMargin)

      reach(cpg, "readonly_callback_activate").matches shouldBe empty
      reach(cpg, "unknown_callback_activate").matches.map(_.call.code).toSet shouldBe Set("malloc(16, 0, M_WAITOK)")
    }
  }
}
