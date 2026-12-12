// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Arena open/close runtime entry points backed by snmalloc chunks.
#include "Alloc/Alloc.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

// Opens a chunk of at least `size_hint` bytes, or null for a hint of 0.
extern "C" char *idris_rt_arena_open(int64_t size_hint) {
  if (size_hint <= 0)
    return nullptr;
  return static_cast<char *>(
      rt::alloc::allocate(rt::alloc::chunkBytes(0, static_cast<size_t>(size_hint), 0)));
}

// Releases a chunk returned by idris_rt_arena_open; null does nothing.
extern "C" void idris_rt_arena_close(char *cursor) {
  if (cursor != nullptr)
    rt::alloc::release(cursor);
}
