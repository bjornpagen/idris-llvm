// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The parts generated code writes into a string it allocated, of the
// exact size of a text's pieces (idris_rt_str_alloc), or into a builder's
// cell: each piece's characters and strings after the last; and a
// builder's cell, grown and made its string.
#include "Alloc/Alloc.h"
#include "Strings/Strings.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>
#include <string.h>

// A character's UTF-8 written into a string being built
// (idris_rt_str_alloc), at an offset, giving the next offset.
extern "C" int64_t idris_rt_str_put_char(idris_rt_str *s, int64_t offset, int32_t c) {
  char *at = rt::strings::mutableBytes(s) + offset;
  return offset + static_cast<int64_t>(rt::strings::encodeUtf8(c, at));
}

// A string's bytes written into a string being built, at an offset, giving
// the next offset. An empty part copies nothing: both pointers are valid,
// its own bytes and the string's end, so the copy needs no test.
extern "C" int64_t idris_rt_str_put_str(idris_rt_str *s, int64_t offset, const idris_rt_str *part) {
  return rt::strings::WriteAt{s, offset}(idris_rt_str_bytes(part), part->bytes);
}

// A builder's cell grown to hold `bytes` bytes of text, its text so far
// kept: reallocate keeps the block where its size class holds the new size,
// so growth by the allocator's classes is amortized linear with no constant
// of ours. A builder with no cell yet, the empty one, gets a new string
// cell. The bytes of text the block now holds, its size class's less the
// string's header, are written where the string's byte count will be,
// which nothing reads until freeze writes the count: the builder reads its
// room there and carries it, so a growth is one call and no write asks the
// allocator.
extern "C" idris_rt_str *idris_rt_str_grow(idris_rt_str *s, int64_t bytes) {
  size_t size = sizeof(idris_rt_str) + static_cast<size_t>(bytes);
  auto *grown =
      static_cast<idris_rt_str *>(s ? rt::alloc::reallocate(s, size) : rt::alloc::newCell(size));
  grown->bytes = rt::alloc::classSize(size) - sizeof(idris_rt_str);
  return grown;
}

// The string a builder built, of `bytes` bytes and `scalars` scalar values
// of text: its cell with its header written; the persistent empty string
// where it wrote nothing, which a builder that never grew has no cell for.
extern "C" const idris_rt_str *idris_rt_str_freeze(idris_rt_str *s, int64_t bytes,
                                                   int64_t scalars) {
  if (!s)
    return &rt::strings::emptyString;
  s->bytes = static_cast<uint64_t>(bytes);
  s->scalars = static_cast<uint64_t>(scalars);
  return s;
}
