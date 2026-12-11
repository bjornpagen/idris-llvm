// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The C ABI's reference counting, over rt::rc's inline counting: one
// increment and one decrement per kind of word, each testing exactly what
// its kind leaves open, the decrement saying whether it was the last; the
// dying list's link; the test of exclusivity; and the two frees of a dead
// cell's memory, which read no count of the cell they are given. A
// saturated count is not counted, so an increment reaches UINT32_MAX at
// most and stays there.
#include "Alloc/Alloc.h"
#include "End/End.h"
#include "Rc/Rc.h"
#include "idris_rt.h"

namespace {

// A word as counting reads it: the address it may be, of a big's word or
// of a pointer's.
const void *wordOf(idris_rt_big word) { return reinterpret_cast<const void *>(word); }
const void *wordOf(const void *word) { return word; }

} // namespace

namespace rt::rc {

// A cell that died is marked (rt::alloc::freedInfo) and kept, so a count
// operation on it is a release once too often or a reference that outlived
// its cell: the runtime's internal error, of the program as the compiler
// counted it.
[[gnu::noinline]] void checkLive(const idris_rt_header *cell) {
  if (cell->info == rt::alloc::freedInfo) [[unlikely]]
    rt::end::end(rt::end::CountOfDeadCell{});
}

// A cell freed by a claim: the compiler emitted its free where its type
// promised the only reference, a count of 1, so any other count means a
// reference to the cell outlives it. Static data (0) is never freed, and is
// not in question. The checked runtime ends the program at the violating
// release, which the cells' memory, kept and marked, cannot show by a later
// count operation alone: a load or a store through the second reference
// counts nothing.
[[gnu::noinline]] void checkClaimed(const idris_rt_header *cell) {
  if (cell->count != 1 && cell->count != 0) [[unlikely]]
    rt::end::end(rt::end::ClaimedCellReferenced{});
}

// A dying cell's count is the 1 its death left, by its last reference or
// by a claim; static data, which no count frees and which may be
// read-only, is reported here before a link is written into it.
[[gnu::noinline]] void checkDying(const idris_rt_header *cell) {
  if (cell->count != 1) [[unlikely]]
    rt::end::end(rt::end::ClaimedCellReferenced{});
}

// Every free by a claim passes here after touch: nothing in the runtime as
// it is built for programs, the test in the checked one.
inline void claimed(const idris_rt_header *cell) {
  if constexpr (rt::alloc::checked)
    checkClaimed(cell);
}

} // namespace rt::rc

// One more owned reference, and one less, the less true when it was the
// last: the cell is then dead, its count left at 1, and nothing it holds is
// released here. The compiler's release of the cell's type releases it, a
// worklist threaded through the dying cells themselves (dying_push,
// dying_next), so freeing takes constant stack however deep the structure
// is. A word's kind is its type's: a cell; a cell or NULL; a cell or a small
// value; or any of the three. Every entry is one line of the generated list
// (idris_rt_counting.h), its symbol, word type and kind together, defined
// here against its prototype, so no entry counts a word of another kind.
#define IDRIS_RT_COUNTING_ENTRY(Gives, symbol, Word, count, Kind)                                 \
  extern "C" Gives symbol(Word word) { return rt::rc::count<rt::rc::Kind>(wordOf(word)); }
IDRIS_RT_COUNTING_ENTRIES(IDRIS_RT_COUNTING_ENTRY)
#undef IDRIS_RT_COUNTING_ENTRY

// A dead cell put on a dying list, and the next cell of one, the link
// threaded through the dead cell's count and its info word's upper half: the
// one encoding of a typed release's worklist (rt::rc::dyingPush).
extern "C" idris_rt_header *idris_rt_dying_push(idris_rt_header *cell, idris_rt_header *top) {
  return rt::rc::dyingPush(cell, top);
}
extern "C" idris_rt_header *idris_rt_dying_next(idris_rt_header *cell) {
  return rt::rc::dyingNext(cell);
}

// Whether a counted cell holds the only reference to itself: its count is
// 1. A static cell (0) and a saturated one are never exclusive. Asked only
// of a value exclusivity proved nothing of; a value proved exclusive asks
// nothing.
extern "C" bool idris_rt_is_unique(const idris_rt_header *cell) {
  return rt::rc::isExclusive(cell);
}

// One reference less to a cell the test of exclusivity found shared, given
// up after the shared path (count.match_unique), which is never its last:
// its count was not 1, the shared path only adds references, and a field is
// never its own cell, so nothing is tested and nothing freed. A count of 1
// here would leave the cell live, which the checked runtime's count of the
// cells held at the end reports (CellsLeaked).
extern "C" void idris_rt_unshare(idris_rt_header *cell) {
  rt::rc::touch(cell);
  if (rt::rc::isCounted(cell->count))
    --cell->count;
}

// Frees the memory of a dead cell: a reuse token whose cell was found or
// proved exclusive, its fields moved out, which the caller reuses for a cell
// of its size or frees here; or a cell its type's release has released,
// which died by its last reference or by a claim. The checked runtime
// confirms its count is the 1 a claim promises, which a cell that died by
// its count keeps and a dying cell is given back (rt::rc::dyingNext). One
// that may be null, from a take of a cell exclusivity proved nothing of,
// tests that alone. Never inlined while a program is optimized, so that
// every pass sees the free LLVM is told of at its call, the end of the
// cell's block; the driver inlines both after them.
extern "C" void idris_rt_free_cell_sized(void *cell, size_t size);

extern "C" [[gnu::noinline]] void idris_rt_free_token(idris_rt_header *cell) {
  rt::rc::touch(cell);
  rt::rc::claimed(cell);
  rt::alloc::freeCell(cell);
}

extern "C" [[gnu::noinline]] void idris_rt_free_sized(idris_rt_header *cell, int64_t size) {
  rt::rc::touch(cell);
  rt::rc::claimed(cell);
  idris_rt_free_cell_sized(cell, static_cast<size_t>(size));
}

extern "C" [[gnu::noinline]] void idris_rt_free_maybe_token(idris_rt_header *cell) {
  if (cell == nullptr)
    return;
  rt::rc::touch(cell);
  rt::alloc::freeCell(cell);
}

