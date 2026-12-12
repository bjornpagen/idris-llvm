// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The order of two strings.
#include "idris_rt.h"

#include <stdint.h>
#include <string.h>

// -1, 0 or 1 as the first string is before, equal to or after the second in
// the order of their scalar values, Unicode's code point order. UTF-8's byte
// order is that order, and memcmp compares bytes as unsigned char, the C
// library's vectorized loop. Equal common bytes leave the shorter string
// first.
extern "C" int32_t idris_rt_str_cmp(const idris_rt_str *a, const idris_rt_str *b) {
  if (a == b)
    return 0;
  uint64_t n = a->bytes < b->bytes ? a->bytes : b->bytes;
  if (n != 0) {
    const char *pa = idris_rt_str_bytes(a);
    const char *pb = idris_rt_str_bytes(b);
    auto a0 = static_cast<unsigned char>(pa[0]);
    auto b0 = static_cast<unsigned char>(pb[0]);
    if (a0 != b0)
      return a0 < b0 ? -1 : 1;
    if (n > 1) {
      int c = memcmp(pa + 1, pb + 1, n - 1);
      if (c != 0)
        return c < 0 ? -1 : 1;
    }
  }
  return static_cast<int32_t>(a->bytes > b->bytes) - static_cast<int32_t>(a->bytes < b->bytes);
}
