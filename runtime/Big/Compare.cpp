// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The order of two bigs.
#include "Big/Big.h"
#include "idris_rt.h"

#include <stdint.h>

#include <gmp.h>

using namespace rt::big;

// Two large ones are compared directly over their normalized limbs, out of line
// (Big/Big.h): differing signed sizes decide without reading any limb.
[[gnu::noinline]] int32_t rt::big::cmpLarge(idris_rt_big a, idris_rt_big b) {
  if (a == b)
    return 0;
  const idris_rt_bignum *x = bignum(a);
  const idris_rt_bignum *y = bignum(b);
  int64_t xs = x->size;
  int64_t ys = y->size;
  if (xs != ys)
    return xs < ys ? -1 : 1;
  int c = mpn_cmp(limbsOf(x), limbsOf(y), static_cast<mp_size_t>(xs < 0 ? -xs : xs));
  return xs < 0 ? -c : c;
}

// The order of two bigs, or two naturals: -1, 0 or 1 as the first is less
// than, equal to or greater than the second. Tagging keeps the order:
// 2x + 1 < 2y + 1 exactly when x < y. Each integer
// has one representation, so a large big lies outside the small range:
// against a small one its sign alone decides, and is never 0, so an
// equality test with one small operand folds to the words' equality once
// this is inlined, with no load. Always inlined (Big/Big.h).
extern "C" [[gnu::always_inline]] int32_t idris_rt_big_cmp(idris_rt_big a, idris_rt_big b) {
  if (bothSmall(a, b)) [[likely]]
    return static_cast<int32_t>(a > b) - static_cast<int32_t>(a < b);
  if (idris_rt_word_is_small(a))
    return -signOfLarge(b);
  if (idris_rt_word_is_small(b))
    return signOfLarge(a);
  return cmpLarge(a, b);
}
