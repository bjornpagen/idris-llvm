// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Bigs from and to machine integers and doubles.
#include "Big/Big.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

#include <gmp.h>

using namespace rt::big;

// A signed or an unsigned integer as a big, and a big as one, are always
// inlined, their small paths as Big/Big.h says. A narrower integer, extended
// to 64 bits, is always small, which the inlined range test then shows.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_from_int_s(int64_t value) {
  return ofInt64(value);
}

extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_from_int_u(uint64_t value) {
  if (value <= static_cast<uint64_t>(IDRIS_RT_SMALL_MAX)) [[likely]]
    return smallWord(static_cast<int64_t>(value));
  return fromUnsignedLarge(value);
}

// The value modulo 2^64, which idr-lower wraps to the op's width. Inline
// whole: a large big's low 64 bits are one load from its cell.
extern "C" [[gnu::always_inline]] int64_t idris_rt_big_to_int(idris_rt_big a) {
  if (idris_rt_word_is_small(a)) [[likely]]
    return idris_rt_small_value(a);
  // The low limb and the sign, read from the cell: a large big has a limb.
  const idris_rt_bignum *b = bignum(a);
  uint64_t low = limbsOf(b)[0];
  return static_cast<int64_t>(b->size < 0 ? 0 - low : low);
}

// A double truncated toward zero. It is finite: idr-lower checks it first.
extern "C" idris_rt_big idris_rt_big_from_double(double x) {
  if (x > -smallBound && x < smallBound) [[likely]]
    return smallWord(static_cast<int64_t>(x));
  Result r;
  mpz_set_d(r.get(), x);
  return r.finish();
}

// IEEE 754's conversion under its default rounding: the nearest double,
// ties to even, and an infinity past the largest. GMP's mpz_get_d
// truncates instead, as RefC's cast does. Every large bignum is normalized
// (top limb nonzero), so more than 1024 / 64 = 16 limbs guarantees |a| >= 2^1024,
// unconditionally past the overflow threshold 2^1024 - 2^970, avoiding both
// scanning millions of limbs and narrowing shift >= 2^31 to int. Within 16
// limbs, the top 64 bits of |a| with a sticky bit for any bit below them
// convert with one correct rounding, and scaling by 2^shift (shift <= 960)
// is exact or overflows to infinity.
extern "C" double idris_rt_big_to_double(idris_rt_big a) {
  if (idris_rt_word_is_small(a)) [[likely]]
    return static_cast<double>(idris_rt_small_value(a));
  const idris_rt_bignum *b = bignum(a);
  int64_t size = b->size;
  bool negative = size < 0;
  size_t un = static_cast<size_t>(negative ? 0 - static_cast<uint64_t>(size)
                                           : static_cast<uint64_t>(size));
  static_assert(1024 % GMP_NUMB_BITS == 0, "binary64 overflow threshold is whole limbs");
  constexpr size_t maxFiniteLimbs = 1024 / GMP_NUMB_BITS;
  if (un > maxFiniteLimbs) [[unlikely]]
    return negative ? -__builtin_huge_val() : __builtin_huge_val();
  const mp_limb_t *limbs = limbsOf(b);
  if (un == 1) {
    auto magnitude = static_cast<double>(limbs[0]);
    return negative ? -magnitude : magnitude;
  }
  unsigned lz = static_cast<unsigned>(__builtin_clzll(limbs[un - 1]));
  size_t bits = un * GMP_NUMB_BITS - lz;
  size_t shift = bits - 64;
  size_t limb = shift / 64;
  unsigned offset = static_cast<unsigned>(shift % 64);
  uint64_t top = limbs[limb] >> offset;
  if (offset != 0)
    top |= limbs[limb + 1] << (64 - offset);
  bool sticky = offset != 0 && (limbs[limb] & ((uint64_t{1} << offset) - 1)) != 0;
  for (size_t i = 0; i < limb && !sticky; ++i)
    sticky = limbs[i] != 0;
  double magnitude = __builtin_ldexp(static_cast<double>(top | (sticky ? 1u : 0u)),
                                     static_cast<int>(shift));
  return negative ? -magnitude : magnitude;
}
