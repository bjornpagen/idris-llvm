// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Counted word kinds and reference-counting entry table for Rc/Counting.cpp.
#ifndef IDRIS_RT_COUNTING_H
#define IDRIS_RT_COUNTING_H

// Each kind of word a count is kept of, as what it may be beside a cell's address:
// null, and a small value.
namespace rt::rc {

// a pointer to a cell, never null
using CellWord = Kind<Null::Never, Small::Never>;

// a pointer to a cell, or null where a constructor leaves the slot empty
using MaybeCellWord = Kind<Null::Maybe, Small::Never>;

// a big's word: a small integer or a cell's address
using BigWord = Kind<Null::Never, Small::Maybe>;

} // namespace rt::rc

// Every counting entry: what it gives, its symbol, its word's C type, its count
// (one more reference, or one less and whether it was the last) and its word's kind.
#define IDRIS_RT_COUNTING_ENTRIES(X) \
  X(void, idris_rt_inc_cell, idris_rt_header *, inc, CellWord) \
  X(void, idris_rt_inc_maybe_cell, idris_rt_header *, inc, MaybeCellWord) \
  X(void, idris_rt_inc_big, idris_rt_big, inc, BigWord) \
  X(bool, idris_rt_last_cell, idris_rt_header *, last, CellWord) \
  X(bool, idris_rt_last_maybe_cell, idris_rt_header *, last, MaybeCellWord) \
  X(bool, idris_rt_last_big, idris_rt_big, last, BigWord)

#endif // IDRIS_RT_COUNTING_H
