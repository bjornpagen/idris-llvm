// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// rt::rc: reference counting over the header's count. A cell that dies is
// released by its type: the compiler generates one release per strongly
// connected component of the program's cell types, which asks the runtime
// only whether a reference was the last (`last`) and how a dying cell links
// to the next (`dyingPush`, `dyingNext`), the worklist threaded through the
// dead cells themselves, as Lean's runtime frees (lean_del_core), so freeing
// a structure of any depth takes no recursion, no allocation and constant
// stack. Nothing here reads what a cell holds.
//
// What a word and a cell's header say to counting, and giving up one
// reference, are inline here: they inline into every caller.
#pragma once

#include "Alloc/Alloc.h"
#include "idris_rt.h"

#include <concepts>
#include <stdint.h>

namespace rt::rc {

inline constexpr uint32_t saturated = UINT32_MAX;

// The checked runtime's test of a cell a count operation is about to touch
// (rt::alloc::checked): a heap cell that died ends the program, as the
// runtime's internal error. Out of line: it is never on a shipped path.
void checkLive(const idris_rt_header *cell);

// The checked runtime's test of a cell a release puts on a dying list
// (dyingPush), before the link is written into it: one that died by its
// last reference, or by a claim, holds the count 1 either leaves; any other
// count, static data's 0 among them, is a claim that reached a cell no
// claim covers, the runtime's internal error. Out of line: it is never on a
// shipped path.
void checkDying(const idris_rt_header *cell);

// Every count operation's cell passes here first: nothing in the runtime
// as it is built for programs, the test in the checked one.
inline void touch(const idris_rt_header *cell) {
  if constexpr (rt::alloc::checked)
    checkLive(cell);
}

// What a word that holds a counted reference may be besides a cell, two
// facts its type fixes when the lowering picks the entry that counts it:
// NULL (an unused slot of an unboxed sum), and a small value (a big's odd
// word). The kinds of counted word are the specification's (WordKind),
// each a Kind of these two facts, generated with every counting entry
// (idris_rt_counting.h).
enum class Null : uint8_t { Never, Maybe };
enum class Small : uint8_t { Never, Maybe };

template <Null N, Small S>
struct Kind {
  static constexpr Null null = N;
  static constexpr Small small = S;
};

template <class K>
concept WordKind = requires {
  { K::null } -> std::convertible_to<Null>;
  { K::small } -> std::convertible_to<Small>;
};

} // namespace rt::rc

#include "idris_rt_counting.h"

namespace rt::rc {

// Whether a word of the kind holds a cell: exactly what the kind leaves
// open is tested, so a cell's word tests nothing. A word is never both
// nullable and small-tagged.
template <WordKind K>
[[gnu::always_inline]] inline bool holdsCell(const void *o) {
  static_assert(!(K::null == Null::Maybe && K::small == Small::Maybe),
                "no counted word kind is both nullable and small-tagged");
  auto word = reinterpret_cast<uintptr_t>(o);
  if constexpr (K::null == Null::Maybe)
    return word != 0;
  else if constexpr (K::small == Small::Maybe)
    return !idris_rt_word_is_small(static_cast<idris_rt_big>(word));
  else
    return true;
}

inline idris_rt_header *headerOf(void *o) { return static_cast<idris_rt_header *>(o); }

// Neither static (0) nor saturated: one unsigned comparison for both, so
// keeping a saturated count is what leaves static data alone, and a value
// that only a function receiving both counted and static data meets, past
// the specialization by hold, costs no test more.
inline bool isCounted(uint32_t count) { return count - 1 < saturated - 1; }

// A counted cell that holds the only reference to itself.
inline bool isExclusive(const idris_rt_header *cell) {
  touch(cell);
  return cell->count == 1;
}

// One reference more to a cell, which the caller holds as one. Strings and
// bigs are held as pointers to const: the count is the one field a
// reference may change, and only here. Static data is never written, so it
// may be read-only.
inline void incCell(const void *o) {
  idris_rt_header *cell = headerOf(const_cast<void *>(o));
  touch(cell);
  if (isCounted(cell->count))
    ++cell->count;
}

// One reference less to a cell, which the caller holds as one: true when it
// was the last, the cell then dead, its count left at 1 and nothing it holds
// released, which its type's release does; false where another reference
// holds it, or it is static or saturated, which no count frees.
inline bool lastCell(const void *o) {
  idris_rt_header *cell = headerOf(const_cast<void *>(o));
  touch(cell);
  uint32_t count = cell->count;
  if (!isCounted(count))
    return false;
  if (count == 1)
    return true;
  cell->count = count - 1;
  return false;
}

// One reference more, or less, to a word of the kind: the less true where it
// was the last reference to a cell.
template <WordKind K>
inline void inc(const void *o) {
  if (holdsCell<K>(o))
    incCell(o);
}

template <WordKind K>
inline bool last(const void *o) {
  return holdsCell<K>(o) && lastCell(o);
}

// One reference less to a word of the kind whose cell holds no reference
// (a string's, a bignum's): the cell freed with its last. The runtime's own
// drops of what it holds for the program; the compiler's drops are its
// types' releases.
template <WordKind K>
inline void dropLeaf(const void *o) {
  if (last<K>(o))
    rt::alloc::freeCell(const_cast<void *>(o));
}

// The dying list a typed release threads through the cells it frees, one
// list per cell type of a component: a dead cell's count holds the low 32
// bits of the next cell's address, and its info word's upper half the high
// ones, which a live cell's info leaves zero; its tag is
// kept, since a release reads a dying cell's constructor. Every cell that
// dies is a counted heap cell, whose
// address has no more bits than the heap's span reaches (rt::alloc): a
// cell of a lexical lifetime, or static data, is never counted, so it never
// dies by a count.
inline constexpr unsigned linkLowBits = 32;
inline constexpr unsigned linkHighBits = 16;
inline constexpr uint32_t infoTagField = IDRIS_RT_TAG_LIMIT - 1u;
static_assert(IDRIS_RT_TAG_LIMIT == (1u << (32 - linkHighBits)),
              "the tag is the info word's lower half, the link's high bits the upper");
static_assert(rt::alloc::heapAddressBits <= linkLowBits + linkHighBits,
              "a heap address fits a count and the info word's upper half");

// `cell` on top of the list whose top was `top`, null for an empty list:
// the new top.
inline idris_rt_header *dyingPush(idris_rt_header *cell, idris_rt_header *top) {
  if constexpr (rt::alloc::checked)
    checkDying(cell);
  auto next = reinterpret_cast<uintptr_t>(top);
  cell->count = static_cast<uint32_t>(next);
  cell->info = (cell->info & infoTagField) |
               static_cast<uint32_t>(next >> linkLowBits) << (32 - linkHighBits);
  return cell;
}

// The cell below `cell`, a list's top, or null at its end: the link read out
// and cleared, so the cell is read as a dead cell its type frees, its info
// its tag. The checked runtime's free reads the header besides: the 1 a
// claim promises, and that it holds no freed mark. LLVM is told the free
// ends the cell (idris_rt_free_token), so a store to the cell just before
// it is dead there; the checked runtime gives the count and the info back
// by volatile stores, which nothing deletes. The runtime programs link
// reads no dead cell's count, and writes none.
inline idris_rt_header *dyingNext(idris_rt_header *cell) {
  uintptr_t next = uintptr_t{cell->count} |
                   static_cast<uintptr_t>(cell->info >> (32 - linkHighBits)) << linkLowBits;
  if constexpr (rt::alloc::checked) {
    volatile idris_rt_header &kept = *cell;
    kept.count = IDRIS_RT_START_COUNTED;
    kept.info = kept.info & infoTagField;
  } else {
    cell->info &= infoTagField;
  }
  return reinterpret_cast<idris_rt_header *>(next);
}

} // namespace rt::rc
