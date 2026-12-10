// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Bytes gathered on the heap before they become a string, and a string's
// bytes as the C library takes them, with a NUL after them: what the
// input and output entries hold for the length of a call.
#include "Alloc/Alloc.h"
#include "End/End.h"
#include "Io/Io.h"
#include "idris_rt.h"

#include <stddef.h>
#include <string.h>

namespace rt::io {

Gathered::~Gathered() {
  if (block != nullptr)
    rt::alloc::release(block);
}

// The block grows to at least twice what it held, and to whatever its size
// class holds past that, so gathering is amortized linear, and a block that
// already holds the room stays where it is.
char *Gathered::room(size_t n) {
  if (capacity - length < n) {
    size_t needed;
    if (__builtin_add_overflow(length, n, &needed))
      rt::end::end(rt::end::OutOfMemory{});
    size_t grown = capacity * 2 > needed ? capacity * 2 : needed;
    block = static_cast<char *>(block == nullptr ? rt::alloc::allocate(grown)
                                                 : rt::alloc::reallocate(block, grown));
    capacity = rt::alloc::classSize(grown);
  }
  return block + length;
}

CText::CText(const idris_rt_str *s) {
  size_t n = static_cast<size_t>(s->bytes);
  text = static_cast<char *>(rt::alloc::allocate(n + 1));
  memcpy(text, idris_rt_str_bytes(s), n);
  text[n] = '\0';
}

CText::~CText() { rt::alloc::release(text); }

} // namespace rt::io
