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

#define PROP_TEXT_FN(SUFFIX, TYPE)                                                                 \
  PROP_TEXT_INLINE const idris_rt_str *prop_text_##SUFFIX(TYPE value) {                            \
    int64_t n = idris_rt_text_bytes_##SUFFIX(value);                                               \
    idris_rt_str *s = idris_rt_str_alloc(n, n);                                                    \
    idris_rt_str_put_##SUFFIX(s, 0, value);                                                        \
    return s;                                                                                      \
  }

PROP_TEXT_FN(s, int64_t)
PROP_TEXT_FN(u, uint64_t)
PROP_TEXT_FN(big, idris_rt_big)
PROP_TEXT_FN(f64, double)

#undef PROP_TEXT_FN
#undef PROP_TEXT_INLINE

#endif /* IDRIS_LLVM_PROP_TEXT_H */
