// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Helpers that materialize runtime text pieces (s, u, big, f64) into owned strings.
#ifndef IDRIS_LLVM_PROP_TEXT_H
#define IDRIS_LLVM_PROP_TEXT_H

#include "idris_rt.h"

#include <stdint.h>

#ifdef __cplusplus
#define PROP_TEXT_INLINE inline
#else
#define PROP_TEXT_INLINE static inline
#endif

PROP_TEXT_INLINE const idris_rt_str *prop_text_s(int64_t value) {
  int64_t n = idris_rt_text_bytes_s(value);
  idris_rt_str *s = idris_rt_str_alloc(n, n);
  idris_rt_str_put_s(s, 0, value);
  return s;
}

PROP_TEXT_INLINE const idris_rt_str *prop_text_u(uint64_t value) {
  int64_t n = idris_rt_text_bytes_u(value);
  idris_rt_str *s = idris_rt_str_alloc(n, n);
  idris_rt_str_put_u(s, 0, value);
  return s;
}

PROP_TEXT_INLINE const idris_rt_str *prop_text_big(idris_rt_big value) {
  int64_t n = idris_rt_text_bytes_big(value);
  idris_rt_str *s = idris_rt_str_alloc(n, n);
  idris_rt_str_put_big(s, 0, value);
  return s;
}

PROP_TEXT_INLINE const idris_rt_str *prop_text_f64(double value) {
  int64_t n = idris_rt_text_bytes_f64(value);
  idris_rt_str *s = idris_rt_str_alloc(n, n);
  idris_rt_str_put_f64(s, 0, value);
  return s;
}

#undef PROP_TEXT_INLINE

#endif /* IDRIS_LLVM_PROP_TEXT_H */
