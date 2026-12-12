// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The copy between two views of array cells, the memory behind every
// memref, that no memcpy covers: a view that strides, of elements that hold
// no reference.
// The compiler makes every array cell itself, in a block idris_rt_cell
// gives, writing its header, reads and writes elements through a memref's
// descriptor, with the layout it chose, and frees the cell by its type's
// release; the runtime copies the bytes of elements where a copy strides. A
// copy of elements that hold references is no copy of the runtime's:
// bufferization makes it loads and exchanges, which counting counts.
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>
#include <string.h>

// The descriptor is the prefix of the struct LLVM gives a ranked memref
// descriptor on every target: two pointers and an offset, one word each.
static_assert(sizeof(idris_rt_memref) == 3 * IDRIS_RT_WORD_BYTES);
static_assert(offsetof(idris_rt_memref, aligned) == IDRIS_RT_WORD_BYTES);
static_assert(offsetof(idris_rt_memref, offset) == 2 * IDRIS_RT_WORD_BYTES);

namespace {

// A descriptor's sizes, then its strides, right after its three words.
const int64_t *shapeOf(const idris_rt_memref *view) {
  return reinterpret_cast<const int64_t *>(view + 1);
}

// The two views of a copy, dimension by dimension, and the bytes of each
// element, a word or a few, which the compiler passes.
struct Walk {
  const int64_t *sizes;
  const int64_t *fromStrides;
  const int64_t *toStrides;
  size_t rank;
  ptrdiff_t bytes;
};

// Copies one row, the last dimension, from the element at `from` to the
// one at `to`: its bytes at once when they lie together on both sides, else
// element by element. A view copied onto itself is the one overlap a copy
// meets, which memmove keeps as it was.
void copyRow(const Walk &walk, char *to, const char *from) {
  size_t last = walk.rank - 1;
  int64_t size = walk.sizes[last];
  if (size <= 0)
    return;
  ptrdiff_t bytes = walk.bytes;
  ptrdiff_t fromStep = static_cast<ptrdiff_t>(walk.fromStrides[last]) * bytes;
  ptrdiff_t toStep = static_cast<ptrdiff_t>(walk.toStrides[last]) * bytes;
  if (fromStep == bytes && toStep == bytes) {
    memmove(to, from, static_cast<size_t>(size) * static_cast<size_t>(bytes));
    return;
  }
  for (int64_t i = 0; i < size; ++i)
    memmove(to + static_cast<ptrdiff_t>(i) * toStep,
            from + static_cast<ptrdiff_t>(i) * fromStep, static_cast<size_t>(bytes));
}

// Copies every row, in row-major order: row r's place in each outer
// dimension is r's digit in the mixed radix of their sizes, taken from the
// innermost out, so the walk keeps no counter per dimension and recurses on
// nothing. A dimension of size 0 copies nothing.
void copyAll(const Walk &walk, char *to, const char *from) {
  if (walk.rank == 0) {
    memmove(to, from, static_cast<size_t>(walk.bytes));
    return;
  }
  size_t outer = walk.rank - 1;
  uint64_t rows = 1;
  for (size_t d = 0; d < outer; ++d)
    rows *= static_cast<uint64_t>(walk.sizes[d]);
  ptrdiff_t bytes = walk.bytes;
  for (uint64_t r = 0; r < rows; ++r) {
    ptrdiff_t fromOffset = 0, toOffset = 0;
    uint64_t rest = r;
    for (size_t d = outer; d-- > 0;) {
      auto size = static_cast<uint64_t>(walk.sizes[d]);
      auto at = static_cast<ptrdiff_t>(rest % size);
      rest /= size;
      fromOffset += at * static_cast<ptrdiff_t>(walk.fromStrides[d]) * bytes;
      toOffset += at * static_cast<ptrdiff_t>(walk.toStrides[d]) * bytes;
    }
    copyRow(walk, to + toOffset, from + fromOffset);
  }
}

// A view's first element.
char *firstOf(const idris_rt_memref *view, ptrdiff_t bytes) {
  return view->aligned + static_cast<ptrdiff_t>(view->offset) * bytes;
}

} // namespace

// memref.copy of elements that hold no reference that no memcpy covers, a
// view that strides: each element of the view `from` written over the same
// place of the view `to`, in row-major order. Both have rank `rank` and
// from's sizes. Each element is `stride` bytes, as the compiler laid it
// out, so no cell's header is read and nothing is counted: a copy of
// elements that hold references is loads and exchanges, never this. A view
// copied onto itself, the one overlap allowed, is left as it was.
extern "C" void idris_rt_memref_copy(int64_t rank, int32_t stride, const idris_rt_memref *from,
                                     const idris_rt_memref *to) {
  auto bytes = static_cast<ptrdiff_t>(static_cast<uint32_t>(stride));
  auto dims = static_cast<size_t>(rank);
  const int64_t *sizes = shapeOf(from);
  Walk walk{sizes, sizes + dims, shapeOf(to) + dims, dims, bytes};
  copyAll(walk, firstOf(to, bytes), firstOf(from, bytes));
}
