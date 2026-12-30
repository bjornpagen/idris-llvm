// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Checked-runtime test helpers shared by C and C++ runtime tests.
#ifndef IDRIS_LLVM_PROP_CHECKED_H
#define IDRIS_LLVM_PROP_CHECKED_H

#ifndef IDRIS_RT_CHECKED
#define IDRIS_RT_CHECKED 1
#endif

#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
#include <string.h>

extern "C" {
#endif

uint64_t prop_held(void);

#ifdef __cplusplus
}

inline void *prop_cell(size_t bytes, uint32_t tag) {
  idris_rt_header *cell = idris_rt_cell(static_cast<int64_t>(bytes));
  cell->count = IDRIS_RT_START_COUNTED;
  cell->info = tag;
  return cell;
}

inline idris_rt_array *prop_array(uint64_t bytes) {
  auto *a = static_cast<idris_rt_array *>(
      prop_cell(sizeof(idris_rt_array) + static_cast<size_t>(bytes), IDRIS_RT_INFO_UNTAGGED));
  a->length = bytes;
  return a;
}

inline void prop_drop_cell(const void *o) {
  auto *h = static_cast<idris_rt_header *>(const_cast<void *>(o));
  if (idris_rt_last_cell(h))
    idris_rt_free_token(h);
}

inline void prop_drop_big(idris_rt_big b) {
  if (!idris_rt_word_is_small(b))
    prop_drop_cell(idris_rt_big_ptr(b));
}

inline void prop_drop_any(const void *o) {
  auto w = reinterpret_cast<uintptr_t>(o);
  if (w != 0 && (w & 1u) == 0)
    prop_drop_cell(o);
}

namespace prop {

struct Str {
  const idris_rt_str *s;
  explicit Str(const idris_rt_str *p) : s(p) {}
  ~Str() { prop_drop_cell(s); }
  Str(const Str &) = delete;
  Str &operator=(const Str &) = delete;
  const idris_rt_str *get() const { return s; }
  const char *bytes() const { return idris_rt_str_bytes(s); }
  size_t length() const { return s->bytes; }
};

inline uint32_t bigRefCount(idris_rt_big b) {
  if (idris_rt_word_is_small(b))
    return 0;
  idris_rt_header h;
  memcpy(&h, idris_rt_big_ptr(b), sizeof h);
  return h.count;
}

inline uint32_t refCount(const void *o) {
  auto w = reinterpret_cast<uintptr_t>(o);
  if (w == 0 || (w & 1u) != 0)
    return 0;
  idris_rt_header h;
  memcpy(&h, o, sizeof h);
  return h.count;
}

} // namespace prop
#else
static inline void *prop_cell(size_t bytes, uint32_t tag) {
  idris_rt_header *cell = idris_rt_cell((int64_t)bytes);
  cell->count = IDRIS_RT_START_COUNTED;
  cell->info = tag;
  return cell;
}

static inline idris_rt_array *prop_array(uint64_t bytes) {
  idris_rt_array *a = prop_cell(sizeof(*a) + (size_t)bytes, IDRIS_RT_INFO_UNTAGGED);
  a->length = bytes;
  return a;
}

static inline void prop_drop_cell(const void *o) {
  idris_rt_header *h = (idris_rt_header *)(uintptr_t)o;
  if (idris_rt_last_cell(h))
    idris_rt_free_token(h);
}

static inline void prop_drop_big(idris_rt_big b) {
  if (!idris_rt_word_is_small(b))
    prop_drop_cell(idris_rt_big_ptr(b));
}

static inline void prop_drop_any(const void *o) {
  uintptr_t w = (uintptr_t)o;
  if (w != 0 && (w & 1u) == 0)
    prop_drop_cell(o);
}
#endif

#endif /* IDRIS_LLVM_PROP_CHECKED_H */
