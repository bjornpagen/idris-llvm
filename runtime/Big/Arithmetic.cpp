// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Sums, differences, products, quotients and remainders of bigs, negation,
// and the Nat of an Integer.
#include "Alloc/Alloc.h"
#include "Big/Big.h"
#include "Numeric/Inline.h"
#include "Numeric/Small.h"
#include "idris_rt.h"

#include <stddef.h>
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

// A fresh big holding the normalized magnitude `{up, un}` with sign `negative`.
// Always allocates a fresh cell when large so no borrowed operand aliases the
// returned reference.
idris_rt_big copyFresh(const mp_limb_t *up, mp_size_t un, bool negative) {
  if (un == 0)
    return smallWord(0);
  if (un == 1)
    return ofLimb(up[0], negative);
  Made made(static_cast<size_t>(un));
  mpn_copyi(made.limbs(), up, un);
  return made.finish(negative ? -un : un);
}

// Temporary limb buffer for mpn_tdiv_qr's discarded output (remainder in Div,
// quotient in Mod): lives on the stack up to `stackLimbs` limbs so small
// buffers allocate nothing, and falls back to raw allocator memory above that.
class Scratch {
public:
  static constexpr mp_size_t stackLimbs = 64;

  explicit Scratch(mp_size_t count)
      : ptr(count <= stackLimbs
                ? buf
                : static_cast<mp_limb_t *>(
                      rt::alloc::allocate(static_cast<size_t>(count) * sizeof(mp_limb_t)))) {}
  ~Scratch() {
    if (ptr != buf)
      rt::alloc::release(ptr);
  }
  Scratch(const Scratch &) = delete;
  Scratch &operator=(const Scratch &) = delete;

  mp_limb_t *limbs() { return ptr; }

private:
  mp_limb_t buf[stackLimbs];
  mp_limb_t *ptr;
};

// Top-63-bit quotient interval check for multi-limb divisions where `un` is
// `vn` or `vn + 1` (`vn >= 2`, and `up[un - 1] >= vp[vn - 1]` when `un == vn`).
// Shifting both U and V right by s = bitlen(U) - 63 puts u0 in [2^62, 2^63 - 1]
// and v0 in [0, 2^63 - 1] (so v0 + 1 <= 2^63 cannot overflow). Since
// u0 * 2^s <= U < (u0 + 1) * 2^s and v0 * 2^s <= V < (v0 + 1) * 2^s, we have
// floor(u0 / (v0 + 1)) <= floor(U / V) <= floor(u0 / v0). Whenever both bounds
// equal q, q * V < U < (q + 1) * V holds strictly, fixing floor(U / V) == q
// and proving remainder R > 0 in O(1) without touching the lower limbs.
inline bool tryTopQuotient(const mp_limb_t *up, mp_size_t un, const mp_limb_t *vp, mp_size_t vn,
                           uint64_t &qOut) {
  mp_limb_t uHigh = up[un - 1];
  mp_limb_t uMid = up[un - 2];
  mp_limb_t vHigh = un == vn ? vp[vn - 1] : mp_limb_t{0};
  mp_limb_t vMid = vp[un - 2];
  unsigned uLz = static_cast<unsigned>(__builtin_clzll(uHigh));
  uint64_t u0, v0;
  if (uLz == 0) {
    u0 = uHigh >> 1;
    v0 = vHigh >> 1;
  } else if (uLz == 1) {
    u0 = uHigh;
    v0 = vHigh;
  } else {
    unsigned l = uLz - 1;
    unsigned r = 64 - l;
    u0 = (uHigh << l) | (uMid >> r);
    v0 = (vHigh << l) | (vMid >> r);
  }
  if (v0 == 0)
    return false;
  uint64_t qHi = u0 / v0;
  uint64_t qLo = u0 / (v0 + 1);
  if (qLo != qHi)
    return false;
  qOut = qLo;
  return true;
}

// Compute Euclidean quotient magnitude limbs into `qp` (room for un - vn + 1,
// plus 1 limb when `uNeg`) using `rp` (room for `vn` limbs) for the remainder.
mp_size_t euclidQuotientLimbs(mp_limb_t *qp, mp_limb_t *rp, const mp_limb_t *up, mp_size_t un,
                              const mp_limb_t *vp, mp_size_t vn, bool uNeg) {
  mp_size_t qn = un - vn + 1;
  mpn_tdiv_qr(qp, rp, 0, up, un, vp, vn);
  mp_size_t wn = qn;
  if (uNeg && !mpn_zero_p(rp, vn)) {
    mp_limb_t carry = mpn_add_1(qp, qp, qn, 1);
    if (carry != 0)
      qp[wn++] = carry;
  }
  return trimLimbs(qp, wn);
}

// A sum or a difference, made straight in its cell over the operands' limbs:
// the wider operand first, then single-limb mpn_add_1 / mpn_sub_1 fast paths
// when the narrower fits one limb, else mpn_add / mpn_sub / mpn_sub_n.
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
  if (vn == 0)
    return copyFresh(up, un, us < 0);
  reach(static_cast<size_t>(un) + 1);
  if ((us ^ vs) >= 0) {
    if (un == 1) {
      mp_limb_t lo;
      if (!__builtin_add_overflow(up[0], vp[0], &lo))
        return ofLimb(lo, us < 0);
      Made made(2);
      mp_limb_t *wp = made.limbs();
      wp[0] = lo;
      wp[1] = 1;
      return made.finish(us < 0 ? -2 : 2);
    }
    Made made(static_cast<size_t>(un) + 1);
    mp_limb_t *wp = made.limbs();
    mp_limb_t carry = vn == 1 ? mpn_add_1(wp, up, un, vp[0]) : mpn_add(wp, up, un, vp, vn);
    wp[un] = carry;
    mp_size_t wn = un + static_cast<mp_size_t>(carry);
    return made.finish(us < 0 ? -wn : wn);
  }
  if (un == 1) {
    mp_limb_t u = up[0], v = vp[0];
    return ofLimb(u > v ? u - v : v - u, (us < 0) != (u < v));
  }
  if (vn == 1) {
    // un >= 2 and vn == 1 guarantees |u| > |v|, so mpn_sub_1 cannot borrow out.
    Made made(static_cast<size_t>(un));
    mp_limb_t *wp = made.limbs();
    mpn_sub_1(wp, up, un, vp[0]);
    mp_size_t wn = trimLimbs(wp, un);
    return made.finish(us < 0 ? -wn : wn);
  }
  int order = un != vn ? 1 : mpn_cmp(up, vp, un);
  if (order == 0)
    return smallWord(0);
  Made made(static_cast<size_t>(un));
  mp_limb_t *wp = made.limbs();
  if (order > 0) {
    mpn_sub(wp, up, un, vp, vn);
    mp_size_t wn = trimLimbs(wp, un);
    return made.finish(us < 0 ? -wn : wn);
  }
  mpn_sub_n(wp, vp, up, un);
  mp_size_t wn = trimLimbs(wp, un);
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
      return smallWord(0);
    if (un < vn) {
      std::swap(up, vp);
      std::swap(un, vn);
    }
    bool neg = (us ^ vs) < 0;
    if (vn == 1) {
      mp_limb_t v = vp[0];
      if (un == 1) {
        __extension__ using uint128_t = unsigned __int128;
        uint128_t prod = static_cast<uint128_t>(up[0]) * v;
        mp_limb_t lo = static_cast<mp_limb_t>(prod);
        mp_limb_t hi = static_cast<mp_limb_t>(prod >> 64);
        if (hi == 0)
          return ofLimb(lo, neg);
        Made made(2);
        mp_limb_t *wp = made.limbs();
        wp[0] = lo;
        wp[1] = hi;
        return made.finish(neg ? -2 : 2);
      }
      Made made(static_cast<size_t>(un) + 1);
      mp_limb_t *wp = made.limbs();
      mp_limb_t top = mpn_mul_1(wp, up, un, v);
      wp[un] = top;
      mp_size_t wn = un + static_cast<mp_size_t>(top != 0);
      return made.finish(neg ? -wn : wn);
    }
    Made made(static_cast<size_t>(un) + static_cast<size_t>(vn));
    mp_limb_t top = mpn_mul(made.limbs(), up, un, vp, vn);
    mp_size_t wn = un + vn - static_cast<mp_size_t>(top == 0);
    return made.finish(neg ? -wn : wn);
  }
};

// Division and modulus are Euclidean: the remainder is in [0, |b|), and the
// quotient the one that leaves it. Writing |a| = |b| * Q + R with 0 <= R < |b|
// collapses all four sign combinations to one rule: let adjust = (a < 0 && R != 0),
// then q = sign(a)*sign(b) * (Q + adjust) and r = adjust ? (|b| - R) : R.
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
    Operand x(a), y(b);
    const mp_limb_t *up = x.limbs();
    const mp_limb_t *vp = y.limbs();
    mp_size_t us = x.size();
    mp_size_t vs = y.size();
    mp_size_t un = us < 0 ? -us : us;
    mp_size_t vn = vs < 0 ? -vs : vs;
    if (un == 0)
      return smallWord(0);
    bool qNeg = (us ^ vs) < 0;
    if (un < vn)
      return us < 0 ? smallWord(qNeg ? -1 : 1) : smallWord(0);
    reach(static_cast<size_t>(un - vn) + 2);
    if (vn == 1) {
      mp_limb_t v = vp[0];
      if (un == 1) {
        mp_limb_t u = up[0];
        mp_limb_t q = u / v;
        // r != 0 implies v >= 2, so q <= 2^63 - 1 and q + 1 never overflows.
        q += static_cast<mp_limb_t>(us < 0 && (u % v) != 0);
        return ofLimb(q, qNeg);
      }
      Made made(static_cast<size_t>(un));
      mp_limb_t *qp = made.limbs();
      mp_limb_t rem = mpn_divrem_1(qp, 0, up, un, v);
      // rem != 0 implies v >= 2, so Q < 2^(64*un - 1) and +1 cannot carry out.
      if (us < 0 && rem != 0)
        mpn_add_1(qp, qp, un, 1);
      mp_size_t qn = trimLimbs(qp, un);
      return made.finish(qNeg ? -qn : qn);
    }
    if (un == vn && up[un - 1] < vp[vn - 1])
      return us < 0 ? smallWord(qNeg ? -1 : 1) : smallWord(0);
    if (un <= vn + 1) {
      uint64_t q;
      if (tryTopQuotient(up, un, vp, vn, q))
        return ofLimb(q + static_cast<uint64_t>(us < 0), qNeg);
    }
    if (un == vn) {
      int order = mpn_cmp(up, vp, un);
      if (order < 0)
        return us < 0 ? smallWord(qNeg ? -1 : 1) : smallWord(0);
      if (order == 0)
        return smallWord(qNeg ? -1 : 1);
    }
    mp_size_t qn = un - vn + 1;
    Scratch rScratch(vn);
    if (qn <= 2) {
      mp_limb_t qBuf[3];
      mp_size_t wn = euclidQuotientLimbs(qBuf, rScratch.limbs(), up, un, vp, vn, us < 0);
      return copyFresh(qBuf, wn, qNeg);
    }
    Made made(static_cast<size_t>(qn) + (us < 0 ? 1u : 0u));
    mp_size_t wn = euclidQuotientLimbs(made.limbs(), rScratch.limbs(), up, un, vp, vn, us < 0);
    return made.finish(qNeg ? -wn : wn);
  }
};

// The remainder, below the divisor's magnitude, so small when both are.
struct Mod {
  static bool small(idris_rt_big a, idris_rt_big b, idris_rt_big &result) {
    result = smallWord(idr::numeric::euclid<idr::numeric::Part::Remainder>(
        Smalls{}, idris_rt_small_value(a), idris_rt_small_value(b)));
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
    if (un == 0)
      return smallWord(0);
    reach(static_cast<size_t>(vn) + 1);
    if (vn == 1) {
      mp_limb_t v = vp[0];
      mp_limb_t rem = un == 1 ? up[0] % v : mpn_mod_1(up, un, v);
      rem = (us < 0 && rem != 0) ? v - rem : rem;
      return ofLimb(rem, false);
    }
    int order = un < vn ? -1 : un > vn ? 1 : mpn_cmp(up, vp, un);
    if (order == 0)
      return smallWord(0);
    if (order < 0) {
      if (us > 0)
        return copyFresh(up, un, false);
      Made made(static_cast<size_t>(vn));
      mp_limb_t *wp = made.limbs();
      if (un == 1)
        mpn_sub_1(wp, vp, vn, up[0]);
      else
        mpn_sub(wp, vp, vn, up, un);
      return made.finish(trimLimbs(wp, vn));
    }
    mp_size_t qn = un - vn + 1;
    Scratch qScratch(qn);
    Made made(static_cast<size_t>(vn));
    mp_limb_t *rp = made.limbs();
    mpn_tdiv_qr(qScratch.limbs(), rp, 0, up, un, vp, vn);
    mp_size_t rn = trimLimbs(rp, vn);
    if (rn == 0)
      return made.finish(0);
    if (us < 0) {
      if (rn == 1) {
        mp_limb_t r0 = rp[0];
        mpn_sub_1(rp, vp, vn, r0);
      } else {
        mpn_sub(rp, vp, vn, rp, rn);
      }
      rn = trimLimbs(rp, vn);
    }
    return made.finish(rn);
  }
};

// 2 - (2x + 1) = 2(-x) + 1, which overflows for IDRIS_RT_SMALL_MIN alone.
struct Neg {
  static bool small(idris_rt_big a, idris_rt_big &result) {
    return !__builtin_sub_overflow(idris_rt_big{2}, a, &result);
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a) {
    Operand x(a);
    mp_size_t us = x.size();
    return copyFresh(x.limbs(), us < 0 ? -us : us, us > 0);
  }
};

// Predecessor of a natural: on small words, clamping at smallWord(0) keeps
// the fast path free of signed-overflow checks while matching saturating pred
// for every non-positive value and returning a - 2 for every positive small
// natural without leaving the small range.
struct Pred {
  static bool small(idris_rt_big a, idris_rt_big &result) {
    result = a > smallWord(0) ? a - 2 : smallWord(0);
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a) {
    return signOfLarge(a) < 0 ? smallWord(0) : sum<Variation::Subtract>(a, smallWord(1));
  }
};

// A small word's order is its value's, so a small one is the larger of its
// word and the word of 0. A large Integer is no small 0: a negative one is
// the natural 0, any other itself, with one more reference, since the
// result is owned.
struct NatFromBig {
  static bool small(idris_rt_big a, idris_rt_big &result) {
    result = a > smallWord(0) ? a : smallWord(0);
    return true;
  }
  [[gnu::noinline]] static idris_rt_big large(idris_rt_big a) {
    return signOfLarge(a) < 0 ? smallWord(0) : ownedLarge(a);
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

// The value minus 1, for a natural (clamped at 0 for non-positive inputs).
extern "C" [[gnu::always_inline]] idris_rt_big idris_rt_big_pred(idris_rt_big a) {
  return split<Pred>(a);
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
