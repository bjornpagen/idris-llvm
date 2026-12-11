// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Runtime C ABI record layouts shared by lowered code and runtime/.
#ifndef IDRIS_RT_RECORDS_H
#define IDRIS_RT_RECORDS_H

#include <stdint.h>

// Every heap object starts with this header.
//
// count is how many owned references the object has, or one of two marks:
// - 0: not counted. Static data, and every cell of a lexical lifetime
//   (freed with its lifetime, never by a count), are never counted and never
//   freed by one; static data may be read-only.
// - 1 to UINT32_MAX - 1: owned references, counted with plain arithmetic,
//   since a program is single-threaded. 1 is the one reference: a cell of
//   count 1 is exclusive.
// - UINT32_MAX: saturated. A count that would overflow stops there, and the
//   object is never decremented or freed: an overflow leaks the object
//   instead of freeing it while it is still in use.
// Both marks are one unsigned comparison away from a counted value, so the
// test that keeps a saturated count saturated is the one that leaves static
// data alone, and costs nothing more.
//
// info is the cell's tag, below IDRIS_RT_TAG_LIMIT: a box's constructor
// tag within its group (a sum of more constructors keeps its group's first
// tag in the word right after the header), a thunk's state (the
// constructor of its memo sum it holds); 0 for a string, a bignum and an
// array. A live cell's info is its tag alone, its upper half zero: a dying
// cell's upper half holds its link to the next while its type's release
// frees the cells it reaches, and the checked runtime marks a freed cell's,
// so neither is ever a live cell's. No header describes what its cell
// holds: a dead cell is freed by its type's release, which the compiler
// generates and which knows its type. idr-lower builds every word it writes
// through its CellInfo, which exists only for a tag taken within its group.
//
// An object slot holds a counted reference: a pointer to an object, NULL (an
// unused pointer slot of an unboxed sum), or an odd word (a small Integer or
// Nat, as idris_rt_big has them). Which of those a slot may hold is its
// type's, and the counting entry the lowering calls for it is that kind's.
typedef struct idris_rt_header {
  // owned references, or one of the two marks
  uint32_t count;
  // the tag; a dying cell's link above it
  uint32_t info;
} idris_rt_header;

// A string: the header (a cell of fields, tag 0, no object slot), the byte
// length, the number of scalar values, then the UTF-8 bytes, in the same
// allocation. Every scalar takes at least one byte and only an ASCII one
// takes exactly one, so a string is ASCII exactly when its two lengths are
// equal: no flag says it again.
typedef struct idris_rt_str {
  // the header every heap object starts with
  idris_rt_header header;
  // the length in bytes
  uint64_t bytes;
  // the number of scalar values
  uint64_t scalars;
  // then, in the same memory: the UTF-8 bytes
} idris_rt_str;

// A big outside the small range: the header (a cell of fields, tag 0, no
// object slot), the signed number of limbs (GMP's convention: its sign is
// the integer's, its magnitude the count), then the limbs, least
// significant first, in the same cell. A big never changes, so its digits
// live with it, one load from its word, and the cell owns nothing else.
// The word of a large big is exactly the cell's address, with no tag bit:
// a prefetcher that follows values shaped like pointers reaches the
// digits.
typedef struct idris_rt_bignum {
  // the header every heap object starts with
  idris_rt_header header;
  // the number of limbs, signed by the integer's sign
  int64_t size;
  // then, in the same memory: the limbs, least significant first
} idris_rt_bignum;

// An array cell whose element holds no reference, the memory behind every
// memref of such elements: the header (tag 0), then the elements, each laid
// out as idr-lower lays out a cell's fields, every one in place whatever
// its size. An IORef is a cell of one element, and a byte array (a
// Data.Buffer) is one of bytes. The cell holds no fact of its elements:
// their size is their type's, and their number its memref's descriptor's
// (idris_rt_memref), which may view part of a cell; its release frees it
// and reads nothing in it. The cell's maker writes every element whole
// before anything reads it.
//
// A constant array is one static cell laid out as every other: a persistent
// header (count 0), then its data, of elements that hold no reference. No
// entry point writes a header whose count is 0, so the whole cell may be
// read-only.
typedef struct idris_rt_array {
  // the header every heap object starts with
  idris_rt_header header;
  // then, in the same memory: the elements
} idris_rt_array;

// An array cell whose element holds a reference, an object slot: the
// header (tag 0), the number of elements the cell holds, then the elements,
// laid out as an array cell's (idris_rt_array). The length is the cell's
// own: written once, when the cell is made, and read only by the cell's
// release, which gives up every element's references when the cell dies,
// since a memref may view part of a cell and so no descriptor says how many
// it holds. The cell's maker writes every element whole before anything
// reads, releases or frees it; from then on every object slot of every
// element holds NULL, an odd word or a counted reference for as long as the
// cell lives.
typedef struct idris_rt_object_array {
  // the header every heap object starts with
  idris_rt_header header;
  // the number of elements the cell holds
  uint64_t length;
  // then, in the same memory: the elements
} idris_rt_object_array;

// A text of the program's static data, which the runtime only writes out:
// a source file's name or a function's in a crash site, shared by every
// site that names it. Its length, then its bytes, with no padding between,
// since bytes need none. C++ has no flexible array member to name the
// bytes, so they are read past the struct (idris_rt_text_bytes), as a
// string's and an array's are.
typedef struct idris_rt_text {
  // the number of bytes
  uint32_t length;
  // then, in the same memory: the bytes
} idris_rt_text;

// What the lowering knows of a program that links the runtime every
// shipped program links, one constant @main passes to idris_rt_start: the
// body, the IO root, which takes and gives nothing; and the
// IDRIS_RT_CPU_FEATURES bits (cpu_features.h) of the features its target
// enables, which the processor must have.
typedef struct idris_rt_program {
  // the IO root, which takes and gives nothing
  void (*body)(void);
  // the IDRIS_RT_CPU_FEATURES bits the processor must have
  uint64_t cpu_features;
} idris_rt_program;

// What the lowering knows of a program that links the checked runtime, one
// constant @main passes to idris_rt_start_checked: the body and the CPU
// features, as a shipped program's record holds them; and the release of
// its program-level cells, one static memo cell per suspension of the
// program, whose forced values the program holds until it ends: a
// procedure the lowering builds, which drops what each cell's state holds
// by the cell's type, and which the checked runtime calls before it counts
// what is still live. Only the checked runtime counts, so only its record
// holds the release, and only its program has the procedure.
typedef struct idris_rt_checked_program {
  // the IO root, which takes and gives nothing
  void (*body)(void);
  // the IDRIS_RT_CPU_FEATURES bits the processor must have
  uint64_t cpu_features;
  // gives back what every program-level cell holds, each by its type
  void (*release_cells)(void);
} idris_rt_checked_program;

// What only the driver knows of the program, once code generation has given
// each function's frame: one constant of an object the driver compiles
// after the program's, which every executable links. The bytes of the
// deepest path of calls the program's code can make, every frame on it its
// own size as code generation laid it out, the runtime's frames included;
// the largest single frame, which the guard below the stack is at least, so
// no frame can step over it; the bytes of the deepest path the fault
// handler's code can take on the signal stack; and the program's name, the
// executable's as the driver built it, which every message begins with.
// Calls into code outside the program (the C library, GMP) are the
// runtime's margin for it, a fact of the target's entry.
typedef struct idris_rt_built {
  // the bytes of the deepest path of calls
  uint64_t stack_bytes;
  // the largest single frame
  uint64_t frame_bytes;
  // the bytes of the fault handler's deepest path
  uint64_t signal_bytes;
  // the program's name
  const char *name;
  // the bytes of its name
  uint64_t name_bytes;
} idris_rt_built;

// A string being built, as the lowering holds it: four words, each a
// component, in registers or each in its own slot of a frame or an answer.
// Its cell, null until its first growth; the bytes
// and the scalar values written; and the bytes of text its cell's block holds,
// which its last growth gave it. The runtime takes its words, never the whole.
typedef struct idris_rt_builder {
  // the string's cell, null until its first growth
  idris_rt_str *cell;
  // the bytes written
  int64_t bytes;
  // the scalar values written
  int64_t scalars;
  // the bytes of text its cell's block holds
  int64_t room;
} idris_rt_builder;

// the count a header starts with, which its cell's maker writes.
// the mark of a cell no count is kept of, which no count frees
#define IDRIS_RT_START_UNCOUNTED 0u
// the one owned reference of a new counted cell, which is exclusive
#define IDRIS_RT_START_COUNTED 1u

// The info word of a cell in no constructor (a string, a bignum, an array, the null cell).
#define IDRIS_RT_INFO_UNTAGGED 0u

#endif // IDRIS_RT_RECORDS_H
