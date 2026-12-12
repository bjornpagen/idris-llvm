// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The bitwise operations of bigs and their shifts: those of the infinite
// two's complement representation, as upstream Idris's test suite requires
// of every backend (its integers test of Chez, RefC and Node).
#include "Big/Big.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include <utility>

#include <gmp.h>

using namespace rt::big;

namespace {

// How many places a shift moves, saturated: a large amount moves any big
// out entirely, or past what any integer can hold.
uint64_t places(idris_rt_big amount) {
  if (!idris_rt_word_is_small(amount))
    return UINT64_MAX;
  int64_t v = idris_rt_small_value(amount);
  return v < 0 ? 0 - static_cast<uint64_t>(v) : static_cast<uint64_t>(v);
}

// x * 2^k for a small word 2x + 1 and k < 63: shift the untagged even word
// 2x left by k and verify round-trip arithmetic right shift (exact iff no
// signed bit was shifted out), then re-apply the tag bit.
bool smallUp(idris_rt_big a, uint64_t k, idris_rt_big &result) {
  if (k >= 63)
    return false;
  int64_t even = a - 1;
  int64_t shifted = static_cast<int64_t>(static_cast<uint64_t>(even) << k);
  if ((shifted >> k) != even)
    return false;
  result = shifted | 1;
  return true;
}

// floor(x / 2^k) for a small word 2x + 1: 2 floor(x / 2^k) plus one bit,
// which the tag replaces; from 63 places on only the sign is left.
idris_rt_big smallDown(idris_rt_big a, uint64_t k) { return (a >> (k < 63 ? k : 63)) | 1; }

// a * 2^k, written straight into its cell via mpn_lshift: a move of 0 places
// copies a large a, since the result is fresh and never the argument. Made
// checks reach before allocating, so a shift past limbLimit is out-of-memory.
// 0 moved any number of places is 0.
idris_rt_big up(idris_rt_big a, uint64_t k) {
  if (signOf(a) == 0)
    return a;
  idris_rt_big product;
  if (idris_rt_word_is_small(a) && smallUp(a, k, product))
    return product;
  Operand x(a);
  mp_size_t us = x.size();
  mp_size_t un = us < 0 ? -us : us;
  uint64_t whole = k / GMP_NUMB_BITS;
  unsigned bits = static_cast<unsigned>(k % GMP_NUMB_BITS);
  size_t room = static_cast<size_t>(un) + static_cast<size_t>(whole) + (bits != 0 ? 1u : 0u);
  Made made(room);
  mp_limb_t *wp = made.limbs();
  if (whole != 0)
    memset(wp, 0, static_cast<size_t>(whole) * sizeof(mp_limb_t));
  mp_size_t wn = un + static_cast<mp_size_t>(whole);
  if (bits == 0) {
    mpn_copyi(wp + whole, x.limbs(), un);
  } else {
    mp_limb_t top = mpn_lshift(wp + whole, x.limbs(), un, bits);
    if (top != 0)
      wp[wn++] = top;
  }
  return made.finish(us < 0 ? -wn : wn);
}

// floor(a / 2^k): written straight into its cell via mpn_rshift, adding 1 to
// the magnitude when a < 0 and any shifted-out bit is nonzero. A quotient past
// a large one's limbs is 0 or -1.
idris_rt_big down(idris_rt_big a, uint64_t k) {
  if (idris_rt_word_is_small(a))
    return smallDown(a, k);
  Operand x(a);
  mp_size_t us = x.size();
  mp_size_t un = us < 0 ? -us : us;
  uint64_t whole = k / GMP_NUMB_BITS;
  if (whole >= static_cast<uint64_t>(un))
    return smallWord(us < 0 ? -1 : 0);
  unsigned bits = static_cast<unsigned>(k % GMP_NUMB_BITS);
  const mp_limb_t *xp = x.limbs();
  mp_size_t w = static_cast<mp_size_t>(whole);
  mp_size_t rn = un - w;
  reach(static_cast<size_t>(rn) + 1);
  if (rn == 1) {
    mp_limb_t val = bits == 0 ? xp[w] : (xp[w] >> bits);
    mp_limb_t out = bits == 0 ? 0 : (xp[w] & ((mp_limb_t{1} << bits) - 1));
    if (us < 0 && (out != 0 || (w > 0 && !mpn_zero_p(xp, w)))) {
      if (val == ~mp_limb_t{0}) {
        Made made(2);
        mp_limb_t *wp = made.limbs();
        wp[0] = 0;
        wp[1] = 1;
        return made.finish(-2);
      }
      ++val;
    }
    return ofLimb(val, us < 0);
  }
  // Carry out of rn limbs is only possible when bits == 0, w > 0, and every
  // kept limb is all-ones (so rn + 1 <= un <= limbLimit).
  bool carryPossible = us < 0 && bits == 0 && w > 0;
  Made made(static_cast<size_t>(rn) + (carryPossible ? 1u : 0u));
  mp_limb_t *wp = made.limbs();
  mp_limb_t out = 0;
  if (bits == 0)
    mpn_copyi(wp, xp + w, rn);
  else
    out = mpn_rshift(wp, xp + w, rn, bits);
  if (us < 0 && (out != 0 || (w > 0 && !mpn_zero_p(xp, w)))) {
    mp_limb_t carry = mpn_add_1(wp, wp, rn, 1);
    if (carry != 0)
      wp[rn++] = carry;
  }
  mp_size_t wn = trimLimbs(wp, rn);
  return made.finish(us < 0 ? -wn : wn);
}

// Two's-complement bitwise ops when at least one operand is negative, left to
// GMP's mpz layer so the negative borrow/complement cases stay in one place.
template <typename Op> idris_rt_big mpzBitwise(const Operand &x, const Operand &y, Op op) {
  mp_size_t xn = x.size() < 0 ? -x.size() : x.size();
  mp_size_t yn = y.size() < 0 ? -y.size() : y.size();
  reach(static_cast<size_t>(xn > yn ? xn : yn) + 1);
  Result r;
  op(r.get(), x.get(), y.get());
  return r.finish();
}

// The way a shift moves a value by an amount that is not negative; a
// negative amount moves it the other way.
enum class Toward : uint8_t { Left, Right };

idris_rt_big shift(idris_rt_big a, idris_rt_big amount, Toward toward) {
  uint64_t k = places(amount);
  Toward moves = signOf(amount) >= 0 ? toward : toward == Toward::Left ? Toward::Right : Toward::Left;
  return moves == Toward::Left ? up(a, k) : down(a, k);
}

} // namespace

// The split ops (Big/Big.h). On small words the bitwise ones are tagged:
// the tag bit is 1 in both, so and and or keep it, and xor clears it, which
// the result sets again. A shift by a small amount that is not negative
// moves a small value as up() and down() do, its range tested on its word,
// since tagged words order as their values.
namespace rt::big {

struct And {
  static bool small(idris_rt_big a, idris_rt_big b, idris_rt_big &result) {
    result = a & b;
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big b) {
    Operand x(a), y(b);
    if (x.size() < 0 || y.size() < 0)
      return mpzBitwise(x, y, mpz_and);
    mp_size_t n = x.size() < y.size() ? x.size() : y.size();
    if (n == 0)
      return smallWord(0);
    if (n == 1)
      return ofLimb(x.limbs()[0] & y.limbs()[0], false);
    Made made(static_cast<size_t>(n));
    mp_limb_t *wp = made.limbs();
    mpn_and_n(wp, x.limbs(), y.limbs(), n);
    return made.finish(trimLimbs(wp, n));
  }
};

struct Or {
  static bool small(idris_rt_big a, idris_rt_big b, idris_rt_big &result) {
    result = a | b;
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big b) {
    Operand x(a), y(b);
    if (x.size() < 0 || y.size() < 0)
      return mpzBitwise(x, y, mpz_ior);
    const mp_limb_t *xp = x.limbs();
    const mp_limb_t *yp = y.limbs();
    mp_size_t xn = x.size();
    mp_size_t yn = y.size();
    if (xn < yn) {
      std::swap(xp, yp);
      std::swap(xn, yn);
    }
    if (xn == 0)
      return smallWord(0);
    if (xn == 1)
      return ofLimb(yn == 0 ? xp[0] : (xp[0] | yp[0]), false);
    Made made(static_cast<size_t>(xn));
    mp_limb_t *wp = made.limbs();
    if (yn != 0)
      mpn_ior_n(wp, xp, yp, yn);
    if (xn > yn)
      mpn_copyi(wp + yn, xp + yn, xn - yn);
    return made.finish(xn);
  }
};

struct Xor {
  static bool small(idris_rt_big a, idris_rt_big b, idris_rt_big &result) {
    result = (a ^ b) | 1;
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big b) {
    Operand x(a), y(b);
    if (x.size() < 0 || y.size() < 0)
      return mpzBitwise(x, y, mpz_xor);
    const mp_limb_t *xp = x.limbs();
    const mp_limb_t *yp = y.limbs();
    mp_size_t xn = x.size();
    mp_size_t yn = y.size();
    if (xn < yn) {
      std::swap(xp, yp);
      std::swap(xn, yn);
    }
    if (xn == 0)
      return smallWord(0);
    if (xn == 1)
      return ofLimb(yn == 0 ? xp[0] : (xp[0] ^ yp[0]), false);
    Made made(static_cast<size_t>(xn));
    mp_limb_t *wp = made.limbs();
    if (yn != 0)
      mpn_xor_n(wp, xp, yp, yn);
    if (xn > yn)
      mpn_copyi(wp + yn, xp + yn, xn - yn);
    return made.finish(trimLimbs(wp, xn));
  }
};

struct Shl {
  // Negative small shift counts wrap to >= 2^63 as uint64_t, so smallUp's
  // k >= 63 check rejects negative and overflowing counts in one test.
  static bool small(idris_rt_big a, idris_rt_big n, idris_rt_big &result) {
    return smallUp(a, static_cast<uint64_t>(idris_rt_small_value(n)), result);
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big amount) {
    return shift(a, amount, Toward::Left);
  }
};

struct Shr {
  static bool small(idris_rt_big a, idris_rt_big n, idris_rt_big &result) {
    if (n < smallWord(0))
      return false;
    result = smallDown(a, static_cast<uint64_t>(idris_rt_small_value(n)));
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big amount) {
    return shift(a, amount, Toward::Right);
  }
};

} // namespace rt::big

// The bitwise and, or and xor.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_and(idris_rt_big a, idris_rt_big b) {
  return split<And>(a, b);
}

extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_or(idris_rt_big a, idris_rt_big b) {
  return split<Or>(a, b);
}

extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_xor(idris_rt_big a, idris_rt_big b) {
  return split<Xor>(a, b);
}

// A value moved `amount` places left, the other way when the amount is
// negative, as Scheme's ash moves it: value * 2^amount, and for a negative
// amount the floor of value / 2^-amount, so it fills with the sign. A shift
// toward zero, and any shift of 0, is defined for every amount. A left shift
// whose result no integer can hold (more than 2^31 - 1 limbs) ends the
// process as exhausted memory does.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_shl(idris_rt_big a, idris_rt_big n) {
  return split<Shl>(a, n);
}

// A value moved `amount` places right, as idris_rt_big_shl moves it left:
// the floor of value / 2^amount, filling with the sign.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_shr(idris_rt_big a, idris_rt_big n) {
  return split<Shr>(a, n);
}
