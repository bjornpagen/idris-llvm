// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Sums, differences, products, quotients and remainders of bigs, negation,
// and the Nat of an Integer.
#include "Big/Big.h"
#include "Numeric/Inline.h"
#include "Numeric/Small.h"
#include "idris_rt.h"

#include <stdint.h>

#include <utility>

#include <gmp.h>

using namespace rt::big;

using idr::numeric::Smalls;

// The small integers are the domain of Euclidean division's one meaning
// whose quotient of IDRIS_RT_SMALL_MIN by -1 is the least large Integer,
// which ofInt64 gives back as one.
static_assert(idr::numeric::euclid<idr::numeric::Part::Quotient>(Smalls{}, IDRIS_RT_SMALL_MIN, -1) ==
              IDRIS_RT_SMALL_MAX + 1);

// The small paths compute on the tagged words themselves. A small word is
// 2x + 1, and the small range is exactly the 63-bit integers, so a result
// computed in tagged form overflows 64 bits exactly when the integer leaves
// the small range: the overflow flag is the one test, the result is tagged
// already, and the integers that do not fit go to the large path as any
// GMP operand does. b - 1 is even and never overflows. Each op is split
// (Big/Big.h): its small path inline in its entry, its large path out of
// line.

namespace {

using rt::big::Made;
using rt::big::Operand;

// Whether a sum adds its second operand or takes it away.
enum class Variation : uint8_t { Add, Subtract };

// The limbs of a nonzero result, to its top limb that is not zero.
mp_size_t normalized(const mp_limb_t *limbs, mp_size_t count) {
  while (limbs[count - 1] == 0)
    --count;
  return count;
}

// A sum or a difference, made in its cell by mpz_add's and mpz_sub's own
// steps over the operands' limbs (GMP's mpz/aors.h): the wider operand
// first, then its magnitude and the other's added where their signs agree,
// else the lesser taken from the greater, the result's sign the greater's;
// room for one limb more than the wider, the carry.
template <Variation V>
idris_rt_big sum(idris_rt_big a, idris_rt_big b) {
  Operand x(a), y(b);
  const mp_limb_t *up = x.limbs();
  const mp_limb_t *vp = y.limbs();
  mp_size_t us = x.size();
  mp_size_t vs = V == Variation::Add ? y.size() : -y.size();
  mp_size_t un = us < 0 ? -us : us;
  mp_size_t vn = vs < 0 ? -vs : vs;
  if (un < vn) {
    std::swap(up, vp);
    std::swap(us, vs);
    std::swap(un, vn);
  }
  Made made(static_cast<size_t>(un) + 1);
  mp_limb_t *wp = made.limbs();
  if ((us ^ vs) >= 0) {
    mp_limb_t carry = mpn_add(wp, up, un, vp, vn);
    wp[un] = carry;
    mp_size_t wn = un + static_cast<mp_size_t>(carry);
    return made.finish(us < 0 ? -wn : wn);
  }
  int order = un != vn ? 1 : mpn_cmp(up, vp, un);
  if (order == 0)
    return made.finish(0);
  if (order > 0) {
    mpn_sub(wp, up, un, vp, vn);
    mp_size_t wn = normalized(wp, un);
    return made.finish(us < 0 ? -wn : wn);
  }
  mpn_sub_n(wp, vp, up, un);
  mp_size_t wn = normalized(wp, un);
  return made.finish(us < 0 ? wn : -wn);
}

} // namespace

namespace rt::big {

// (2x + 1) + 2y = 2(x + y) + 1.
struct Add {
  static bool small(idris_rt_big a, idris_rt_big b, idris_rt_big &result) {
    return !__builtin_add_overflow(a, b - 1, &result);
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big b) {
    return sum<Variation::Add>(a, b);
  }
};

// (2x + 1) - 2y = 2(x - y) + 1.
struct Sub {
  static bool small(idris_rt_big a, idris_rt_big b, idris_rt_big &result) {
    return !__builtin_sub_overflow(a, b - 1, &result);
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big b) {
    return sum<Variation::Subtract>(a, b);
  }
};

// x * 2y = 2xy, then the tag: an even product below 2^63 takes it without
// overflow. A large product is made in its cell by mpn_mul over the
// operands' limbs, the wider first: room for both operands' limbs, the top
// one not zero but where the product's top limb is; the sign the operands'
// signs' product. A product with 0 is 0.
struct Mul {
  static bool small(idris_rt_big a, idris_rt_big b, idris_rt_big &result) {
    if (__builtin_mul_overflow(idris_rt_small_value(a), b - 1, &result))
      return false;
    result += 1;
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big b) {
    Operand x(a), y(b);
    const mp_limb_t *up = x.limbs();
    const mp_limb_t *vp = y.limbs();
    mp_size_t us = x.size();
    mp_size_t vs = y.size();
    mp_size_t un = us < 0 ? -us : us;
    mp_size_t vn = vs < 0 ? -vs : vs;
    if (un == 0 || vn == 0)
      return idris_rt_small_word(0);
    if (un < vn) {
      std::swap(up, vp);
      std::swap(un, vn);
    }
    Made made(static_cast<size_t>(un + vn));
    mp_limb_t top = mpn_mul(made.limbs(), up, un, vp, vn);
    mp_size_t wn = un + vn - (top == 0 ? 1 : 0);
    return made.finish((us ^ vs) < 0 ? -wn : wn);
  }
};

// Division and modulus are Euclidean: the remainder is in [0, |b|), and the
// quotient the one that leaves it. That is Idris's own meaning of div and mod
// on Integer: upstream's test suite requires it of every backend (its
// integers test of Chez, RefC and Node), and each computes it its own way.
// The divisor is not zero: idr-lower checks it first.
//
// The quotient of two small integers is small, but for IDRIS_RT_SMALL_MIN
// / -1, which ofInt64 makes large.
struct Div {
  static bool small(idris_rt_big a, idris_rt_big b, idris_rt_big &result) {
    result = ofInt64(idr::numeric::euclid<idr::numeric::Part::Quotient>(
        Smalls{}, idris_rt_small_value(a), idris_rt_small_value(b)));
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big b) {
    return binary<Reach::Quotient>(a, b, signOf(b) > 0 ? mpz_fdiv_q : mpz_cdiv_q);
  }
};

// The remainder, below the divisor's magnitude, so small when both are.
struct Mod {
  static bool small(idris_rt_big a, idris_rt_big b, idris_rt_big &result) {
    result = idris_rt_small_word(idr::numeric::euclid<idr::numeric::Part::Remainder>(
        Smalls{}, idris_rt_small_value(a), idris_rt_small_value(b)));
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a, idris_rt_big b) {
    return binary<Reach::Modulus>(a, b, mpz_mod);
  }
};

// 2 - (2x + 1) = 2(-x) + 1, which overflows for IDRIS_RT_SMALL_MIN alone.
struct Neg {
  static bool small(idris_rt_big a, idris_rt_big &result) {
    return !__builtin_sub_overflow(idris_rt_big{2}, a, &result);
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a) {
    Operand x(a);
    Result r;
    mpz_neg(r.get(), x.get());
    return r.finish();
  }
};

// A small word's order is its value's, so a small one is the larger of its
// word and the word of 0. A large Integer is no small 0: a negative one is
// the natural 0, any other itself, with one more reference, since the
// result is owned.
struct NatFromBig {
  static bool small(idris_rt_big a, idris_rt_big &result) {
    result = a > idris_rt_small_word(0) ? a : idris_rt_small_word(0);
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a) {
    return signOf(a) < 0 ? idris_rt_small_word(0) : owned(a);
  }
};

} // namespace rt::big

// The sum of two bigs, or two naturals.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_add(idris_rt_big a, idris_rt_big b) {
  return split<Add>(a, b);
}

// The difference of two bigs.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_sub(idris_rt_big a, idris_rt_big b) {
  return split<Sub>(a, b);
}

// The value minus 1, for a natural that is not zero: it never leaves the
// small range when the natural is small.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_pred(idris_rt_big a) {
  return split<Sub>(a, idris_rt_small_word(1));
}

// An Integer as a natural: 0 if it is negative, else itself, as Idris's
// integerToNat.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_nat_from_big(idris_rt_big a) {
  return split<NatFromBig>(a);
}

// The product of two bigs, or two naturals.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_mul(idris_rt_big a, idris_rt_big b) {
  return split<Mul>(a, b);
}

// The Euclidean quotient and remainder.
extern "C" idris_rt_big idris_rt_big_div(idris_rt_big a, idris_rt_big b) {
  return split<Div>(a, b);
}

extern "C" idris_rt_big idris_rt_big_mod(idris_rt_big a, idris_rt_big b) {
  return split<Mod>(a, b);
}

// The negation of a big.
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_neg(idris_rt_big a) {
  return split<Neg>(a);
}
