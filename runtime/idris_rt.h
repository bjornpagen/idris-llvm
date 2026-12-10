// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* The runtime's C interface: the layouts lowered code and the runtime
 * share, which idr-lower writes constants of into static data; the ownership
 * rules every entry point keeps; the ABI's constants; and the prototypes of
 * the functions lowered code does not call. idris_rt_ops.h, generated from
 * the dialect's specification, declares every function idr-lower calls. A function's
 * meaning is documented beside its definition, in runtime/.
 *
 * Every function the runtime exports is named by a C identifier, with no
 * `$`: each name the compiler reserves for a symbol of its own has a `$`
 * followed by a letter, so none of them is a runtime function's.
 *
 * A program inlines the runtime's bitcode where that pays and links the rest
 * natively, so what a program does not call is not in its executable.
 * idris-llvm links the same code natively, built for its many threads: the
 * folders of the string and big ops call it, so a primitive has one
 * implementation at compile time and at runtime. */
#ifndef IDRIS_RT_H
#define IDRIS_RT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* What C and C++ spell apart, named once here, so that every function and
 * assertion below is written once for both: a function that never returns;
 * the linkage of a function the header defines, C++'s inline, one function
 * every unit shares, and C's static inline, which no unit defines outside;
 * the bytes right after a record, by the cast each language's build takes
 * (C++'s refuses C's); and a static assertion, with the alignment it
 * reads. */
#ifdef __cplusplus
#define IDRIS_RT_NORETURN [[noreturn]]
#define IDRIS_RT_INLINE inline
#define IDRIS_RT_PAST(type, record) reinterpret_cast<type>((record) + 1)
#define IDRIS_RT_STATIC_ASSERT static_assert
#define IDRIS_RT_ALIGNOF alignof
extern "C" {
#else
#define IDRIS_RT_NORETURN _Noreturn
#define IDRIS_RT_INLINE static inline
#define IDRIS_RT_PAST(type, record) ((type)((record) + 1))
#define IDRIS_RT_STATIC_ASSERT _Static_assert
#define IDRIS_RT_ALIGNOF _Alignof
#endif

/* A function that gives a fresh block of the bytes its first parameter
 * gives: no pointer live at the call reaches it, and it is never null. The
 * specification marks each such function (HelperAllocates), which the
 * generated prototypes print. */
#define IDRIS_RT_FRESH __attribute__((malloc, returns_nonnull, alloc_size(1)))

/* The records lowered code and the runtime share, each laid out by the
 * compiler as the C here reads it: the header every heap object starts
 * with (idris_rt_header), a string (idris_rt_str), a big outside the small
 * range (idris_rt_bignum), an array cell whose element holds no reference
 * (idris_rt_array) and one whose element holds one (idris_rt_object_array),
 * a text of the program's static data (idris_rt_text), what the lowering
 * knows of the program (idris_rt_program, and idris_rt_checked_program for the
 * checked runtime) and what only the driver knows of it
 * (idris_rt_built). Declared from the dialect's specification, which the
 * compiler's description of each is printed from too and checked against
 * these structs when the compiler is built. */
#include "idris_rt_records.h"

/* A word: a pointer, an object slot, the header. The compiler places object
 * slots by the target's data layout, and the runtime and the compiler, which
 * includes this header, are compiled for the target entry's triple, so a
 * target whose pointers are not words of this size fails to build at the
 * assertion below: every target, Linux and macOS, x86_64 and arm64, is
 * LP64. */
#define IDRIS_RT_WORD_BYTES 8u
IDRIS_RT_STATIC_ASSERT(sizeof(void *) == IDRIS_RT_WORD_BYTES &&
                           IDRIS_RT_ALIGNOF(void *) == IDRIS_RT_WORD_BYTES,
                       "an object slot is a pointer of one word");
IDRIS_RT_STATIC_ASSERT(sizeof(idris_rt_header) == IDRIS_RT_WORD_BYTES,
                       "the header is one word, so the object slots after it are aligned");

/* The tags a header's info word holds: a constructor's within its group,
 * below this limit. A sum of more constructors keeps its group's first tag
 * in a word right after the header. */
#define IDRIS_RT_TAG_LIMIT 0x10000u

/* The UTF-8 bytes of s, right after its lengths, valid as long as s is.
 * Inline, since every string operation reads them. */
IDRIS_RT_INLINE const char *idris_rt_str_bytes(const idris_rt_str *s) {
  return IDRIS_RT_PAST(const char *, s);
}

/* A big is one 64-bit word. An odd word holds a 63-bit integer
 * shifted left by one; an even word points to an idris_rt_bignum, which holds
 * any integer outside that range. A value is small exactly when it fits, so
 * each integer has one representation. */
typedef int64_t idris_rt_big;

/* The small range, the integers an odd word holds: 63 bits of two's
 * complement, from -2^62 to 2^62 - 1. The runtime's bigs and the compiler's
 * ranges read these two, so the bound a value is narrowed by is the one the
 * runtime holds it small by. */
#define IDRIS_RT_SMALL_MIN (-(INT64_C(1) << 62))
#define IDRIS_RT_SMALL_MAX ((INT64_C(1) << 62) - 1)

/* Whether a word is small, by its low bit, and the value a small one holds:
 * a small value's word is 2v + 1 (idris_rt_small_word, the function of
 * idr.big.small), and a large big's is even. */
IDRIS_RT_INLINE bool idris_rt_word_is_small(idris_rt_big word) { return (word & 1) != 0; }
IDRIS_RT_INLINE int64_t idris_rt_small_value(idris_rt_big word) { return word >> 1; }

/* The bytes of a byte array (a Data.Buffer), right after its header. A byte
 * array passes as its cell; every span an entry point reads or writes lies in
 * it, idr.check.range having tested it before the call, and an address in it
 * need not be aligned. */
IDRIS_RT_INLINE char *idris_rt_array_bytes(idris_rt_array *cell) {
  return IDRIS_RT_PAST(char *, cell);
}

/* A memref's descriptor, as LLVM lays one out for a memref of rank R: the
 * allocated pointer, the cell; the aligned pointer, always the cell's first
 * element, right after its header (and an object array's length); the
 * offset of the view's first element from the aligned pointer; then R sizes
 * and R strides, int64_t each, right
 * after these three words. The offset, the sizes and the strides count
 * elements. */
typedef struct idris_rt_memref {
  idris_rt_array *allocated;
  char *aligned;
  int64_t offset;
} idris_rt_memref;

/* A box is the header (the constructor's tag), then the constructor's
 * fields, object slots first (after its group's word, in a sum of more
 * constructors than the tag holds). A thunk is laid out the same: the tag of
 * the state it is in, then that state's fields, in a cell as large as its
 * largest state. A cell holds no code address. Their field layouts are
 * idr-lower's. */

/* The bytes of a text, right after its length. */
IDRIS_RT_INLINE const char *idris_rt_text_bytes(const idris_rt_text *text) {
  return IDRIS_RT_PAST(const char *, text);
}

/* What only the driver knows of the program: the one constant of the
 * object it compiles after the program's, which every executable links. */
extern const idris_rt_built idris_rt_program_built;
/* Its name, which the driver defines it by. */
#define IDRIS_RT_PROGRAM_BUILT_NAME "idris_rt_program_built"

/* A lifetime the program allocates into by a bump: a chain of chunks, and a
 * cursor, the first free byte of its newest chunk, which compiled code
 * threads from one cell to the next: idris_rt_arena_chunk gives where a cell
 * goes, and the next cursor is that plus the cell's bytes, a multiple of the
 * word. Its cells carry no count (their headers' count is 0) and die with
 * it: closing the chain gives every chunk back (idris_rt_arena_close), and a
 * stack lifetime's end gives back the chunks taken since its mark, the
 * cursor when it opened (idris_rt_stack_reset).
 *
 * The thread's frame stack, where a recursion on a cycle of calls keeps its
 * depth: frames contiguous within chunks, each its fields and its tag with
 * no header and no link, pushed once by its size (idris_rt_frame_push), read
 * below where the top frame ends (idris_rt_frame_top), and popped by its
 * size (idris_rt_frame_pop), which gives back a chunk it empties and keeps
 * one as the spare, so a push and a pop alternating at a chunk's edge call
 * the allocator at most once. */

/* The functions idr-lower calls, the ops' runtime functions and the helpers
 * no op names (the cell, array, counting, token, string-building, crash,
 * lifetime, frame-stack, account and entry functions), declared from the
 * dialect's specification, each pointer with the C type it points to, so
 * that a definition in runtime/ that does not take what lowered code passes
 * and give what it expects fails to compile. */
#include "idris_rt_ops.h"

/* The runtime a unit is compiled for, which its archive's IDRIS_RT_CHECKED
 * names (runtime/CMakeLists.txt: a unit of the runtime is told it, and a
 * test reads it from the flags the build writes beside the archive it
 * links): the record of what the lowering knows of the program, and the
 * start @main calls with it. Each runtime defines its own start alone
 * (Start/Entry.cpp, through these), so a unit compiled for one runtime
 * links with no other; both are the declarations above, which a pairing
 * that drifted from them does not compile against. A unit compiled for no
 * runtime, the compiler's, names neither. */
#ifdef IDRIS_RT_CHECKED
#if IDRIS_RT_CHECKED
typedef idris_rt_checked_program idris_rt_joined_program;
#define idris_rt_joined_start idris_rt_start_checked
#else
typedef idris_rt_program idris_rt_joined_program;
#define idris_rt_joined_start idris_rt_start
#endif
#endif

/* Counting has one increment and one decrement for each kind of word a
 * counted reference may be: a cell, a cell or NULL, a cell or a small value,
 * or any of the three. The lowering calls the one its type says, so each
 * tests exactly what the kind leaves open and nothing it rules out; a static
 * or saturated count is left as it is (count 0 and UINT32_MAX, above). A
 * reuse token's memory is freed with no test of its count: one proved
 * exclusive with no test at all, one that may be null testing that alone.
 *
 * Ownership at the other entry points. A primitive (the string, big, output,
 * show and parse operations, which the folders call too) borrows its
 * arguments: it neither releases nor keeps them. A primitive that returns an
 * object returns an owned reference, fresh: a new object (count 1) or a
 * static one, never one of its arguments, even where its value is one (an
 * empty string appended, a shift of no places), so its result's identity is
 * its own. The Nat of an Integer alone gives back a large argument that is
 * not negative, with one more reference: it writes a count.
 *
 * Strings are immutable; each operation borrows its arguments and returns an
 * owned string: a new one, or a static one (the empty string).
 *
 * Bigs: Integer, and the Nat-like types. Each operation borrows its
 * arguments and returns an owned result: a small word, or a new bignum.
 *
 * Base's files, directories, process, terminal, errors and clocks
 * (System.File, System.Directory, System, System.Term, System.Errno,
 * System.Clock) borrow their arguments, and a string they return is new. */

/* A pointer of base is a handle, an int64_t: null, every bit set, which
 * numbers no slot; standard input, output and error, the first slots of the
 * handle table, made with it and never freed; or a slot the program opened.
 * The specification gives null's handle and the streams' (idr::handles). A
 * string handle read from a file or naming the current directory is the
 * program's, which frees it; one of the environment or of a directory's
 * entries is the runtime's, as getenv's and readdir's bytes are the C
 * library's: the next call of its kind, or closing its directory, releases
 * it, and freeing its handle does nothing.
 *
 * An OSClock is a reading, its seconds shifted past its nanoseconds, or the
 * mark of a clock that could not be read, as the specification encodes them
 * (idr::clocks).
 *
 * A failing call sets the runtime's saved errno, which base's errno and
 * file errors read. */

/* The mark of what runs before the processor test (the page-size check, the
 * test, and what they write and how they end the process): idris-llvm finds
 * a function annotated with it by this name, and keeps it compiled for the
 * target's baseline, where every other takes the program's CPU. */
#define IDRIS_RT_BASELINE_MARK "idris-rt-baseline"
#define IDRIS_RT_BASELINE __attribute__((annotate(IDRIS_RT_BASELINE_MARK)))

/* The mark of the function the kernel calls on a fault, on the signal
 * stack: idris-llvm finds it by this name and sizes the signal stack by the
 * deepest path of calls from it, as it sizes the stack by the program's. */
#define IDRIS_RT_HANDLER_MARK "idris-rt-handler"
#define IDRIS_RT_HANDLER __attribute__((annotate(IDRIS_RT_HANDLER_MARK)))

/* What a reserved stack is to hold, for the runner: the bytes of the deepest
 * path of calls the code run on it can make, its largest frame, which the
 * guard below it is at least, and the bytes the fault handler's path takes on
 * the signal stack. The runner adds to both stacks what outside code takes
 * (the target's one margin) and what the host's own thread and signal
 * delivery take, which it reads at start, and rounds each to pages. */
typedef struct idris_rt_stack_plan {
  uint64_t stack_bytes;
  uint64_t frame_bytes;
  uint64_t signal_bytes;
} idris_rt_stack_plan;

/* How a run on a reserved stack went: the function ran and returned, or the
 * system refused the memory the runner asked for (its stacks, the heap's
 * page map), which is the process running out of memory. */
typedef enum idris_rt_ran { IDRIS_RT_RAN, IDRIS_RT_REFUSED } idris_rt_ran;

/* The functions lowered code does not call: idris-llvm calls them natively
 * (its folders, its tools, idr-lower's static data), and so do the runtime's
 * tests. The tools run on idris_rt_run_on_stack, as a program runs on
 * idris_rt_start's runner: it passes the same startup check (the page, and
 * the IDRIS_RT_CPU_FEATURES bits of the program CPU's features, which the
 * runtime's native code a tool links needs), then sets up the heap and GMP's
 * allocation once, before anything else of the runtime runs, so every other
 * function here is called from inside fn. A tool's own allocator that runs
 * out ends the process through idris_rt_out_of_memory, as lowered code
 * does. */
idris_rt_ran idris_rt_run_on_stack(void (*fn)(void *), void *arg, const idris_rt_stack_plan *plan,
                                   const char *name, size_t name_bytes);
/* The bytes of the stack the runner gave fn's thread, the plan's with the
 * host's own part, in pages: a tool gives each of its threads as many.
 * This and idris_rt_start_thread are the tools' runtime's alone
 * (libidris_rt_threads.a, whose heap serves many threads): a program runs
 * on one thread, and the runtime it links defines neither. */
uint64_t idris_rt_thread_stack_bytes(void);
/* Run first on each other thread a tool starts, on it: a signal stack as
 * fn's thread has, given back as the thread ends; its stack's guard known
 * to the fault handler, so reaching it is the tool's internal error; and
 * the heap adopted, the thread's allocator made before it runs anything. */
void idris_rt_start_thread(void);
/* What a process may still commit before its host kills it, as a Linux
 * host's cgroup files under root state it: "" for this host's own, or a
 * directory where a test planted a host's proc/self/cgroup,
 * proc/self/mountinfo, proc/meminfo and the cgroup hierarchy they name;
 * UINT64_MAX where no limit holds. The same reader on every target. */
uint64_t idris_rt_commit_limit(const char *root);
const idris_rt_str *idris_rt_str_from_utf8(const char *p, size_t n);
const idris_rt_str *idris_rt_str_from_bytes(const char *p, size_t n);
size_t idris_rt_utf8_count(const char *p, size_t n);

/* The spellings above were for this header's own definitions alone. */
#undef IDRIS_RT_ALIGNOF
#undef IDRIS_RT_STATIC_ASSERT
#undef IDRIS_RT_PAST
#undef IDRIS_RT_INLINE

#ifdef __cplusplus
}
#endif

#endif /* IDRIS_RT_H */
