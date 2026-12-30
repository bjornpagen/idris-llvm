// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Property and edge-box suite for runtime/Big against GMP arithmetic and canonical layout.
#include "bigmodel.h"
#include "checked.h"
#include "prop.h"
#include "runtime.h"
#include "text.h"

#include <float.h>
#include <gmp.h>
#include <limits.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

namespace {

using bigmodel::explainValues;
using bigmodel::low64;
using bigmodel::Operand;
using bigmodel::Q;
using bigmodel::Result;
using bigmodel::Z;

bool is(const char *what, const Result &r, mpz_srcptr got, mpz_srcptr want) {
  bool shaped = bigmodel::canonical(r.word());
  bool equal = mpz_cmp(got, want) == 0;
  if (!shaped || !equal)
    explainValues("%s gives %#Zx, where %#Zx is the integer", what, got, want);
  return shaped && equal;
}
bool is(const char *what, const Result &r, mpz_srcptr want) { return is(what, r, r.value(), want); }

bool same(const char *what, idris_rt_big x, idris_rt_big y) {
  Z xv, yv;
  bigmodel::value(x, xv);
  bigmodel::value(y, yv);
  bool shaped = bigmodel::canonical(x) && bigmodel::canonical(y);
  bool equal = mpz_cmp(xv, yv) == 0;
  if (!shaped || !equal)
    explainValues("%s: %#Zx and %#Zx", what, static_cast<mpz_srcptr>(xv), static_cast<mpz_srcptr>(yv));
  return shaped && equal;
}

int signOf(long c) { return (c > 0) - (c < 0); }

void drawBig(FuzzedDataProvider &p, uint64_t mask, mpz_ptr out, const char *name) {
  bigmodel::draw(p, prop::pick(p, mask), out);
  explainValues("%s = %#Zx", name, static_cast<mpz_srcptr>(out));
}

using Binary = idris_rt_big (*)(idris_rt_big, idris_rt_big);
using Unary = idris_rt_big (*)(idris_rt_big);

constexpr prop::Mutant missedOverflow{"misses the overflow of a small add, sub or mul, wrapping it to 63 bits"};
constexpr prop::Mutant truncatedDivision{"divides as C does, the quotient toward zero and the remainder with a's sign"};
constexpr prop::Mutant magnitudeBits{"takes and, or and xor of the magnitudes, with the operation on the signs"};
constexpr prop::Mutant shrTowardZero{"shifts a negative value down toward zero"};
constexpr prop::Mutant cmpOfWords{"compares two bigs by their low 64 bits"};
constexpr prop::Mutant unsignedAsSigned{"reads from_int_u's word as signed"};
constexpr prop::Mutant toDoubleTruncates{"rounds to_double toward zero"};
constexpr prop::Mutant fromDoubleFloors{"rounds from_double down, not toward zero"};
constexpr prop::Mutant andIdentity{"takes 2^62 - 1, the small range's top, for and's identity"};
constexpr prop::Mutant shlKeepsWord{"keeps a left shift's low 64 bits"};
constexpr prop::Mutant overflowAtTop{"tests a small add's overflow past 2^62 and not at it, so 2^62 wraps to -2^62"};
constexpr prop::Mutant smallShlKeepsWord{"shifts a small value left as a 64-bit word does"};
constexpr prop::Mutant leaksResult{"leaks every large result's cell"};
constexpr prop::Mutant topQuotientDropsEuclidAdjust{
    "drops the +1 Euclidean adjustment when tryTopQuotient hits a negative dividend with R > 0"};
constexpr prop::Mutant topQuotientWrongExact{
    "adds +1 on a negative dividend when qLo + 1 == qHi even though R == 0"};
constexpr prop::Mutant scratchHeapSpillCorruptsMod{
    "corrupts negative Euclidean mod when Scratch spills past 64 limbs and mpn_sub aliases rp"};
constexpr prop::Mutant toDoubleFiniteAtThreshold{
    "rounds 2^1024 - 2^970 down to DBL_MAX instead of infinity"};
constexpr prop::Mutant toDoubleShiftWraps{
    "wraps shift to int32 on bignums past INT_MAX + 64 bits, returning 0.0 instead of infinity"};
constexpr prop::Mutant highLimbCarryDrop{
    "corrupts a high-limb (>= 64L) multiplication or division result past algorithmic crossover"};
constexpr prop::Mutant decPowerOffByOne{
    "miscomputes exact decimal text or length at a 10^k +/- 1 boundary"};

void wrapSmall(mpz_srcptr v, mpz_ptr out) {
  Z half;
  mpz_setbit(half, 62);
  mpz_add(out, v, half);
  mpz_fdiv_r_2exp(out, out, 63);
  mpz_sub(out, out, half);
}

void wrapWord(mpz_srcptr v, mpz_ptr out) { mpz_set_si(out, static_cast<long>(low64(v))); }
bool isSmall(mpz_srcptr v) { return mpz_cmp_si(v, IDRIS_RT_SMALL_MIN) >= 0 && mpz_cmp_si(v, IDRIS_RT_SMALL_MAX) <= 0; }

struct Arithmetic { const char *name; Binary entry; void (*integer)(mpz_ptr, mpz_srcptr, mpz_srcptr); };
constexpr Arithmetic arithmetic[] = {
    {"add", idris_rt_big_add, mpz_add}, {"sub", idris_rt_big_sub, mpz_sub}, {"mul", idris_rt_big_mul, mpz_mul}};

struct Bitwise { const char *name; Binary entry; int (*bit)(int, int); };
constexpr Bitwise bitwise[] = {
    {"and", idris_rt_big_and, [](int x, int y) { return x & y; }},
    {"or", idris_rt_big_or, [](int x, int y) { return x | y; }},
    {"xor", idris_rt_big_xor, [](int x, int y) { return x ^ y; }}};

struct Shift { const char *name; Binary entry; long way; };
constexpr Shift shifts[] = {{"shl", idris_rt_big_shl, 1}, {"shr", idris_rt_big_shr, -1}};

struct Single { const char *name; Unary entry; };
constexpr Single singles[] = {{"neg", idris_rt_big_neg}, {"nat_from_big", idris_rt_nat_from_big}};

bool sums(const Operand &a, const Operand &b) {
  bool ok = true, smallOps = isSmall(a.value()) && isSmall(b.value());
  for (const Arithmetic &op : arithmetic) {
    Result r(op.entry(a.word(), b.word()));
    Z want, got;
    op.integer(want, a.value(), b.value());
    mpz_set(got, r.value());
    if (smallOps && prop::planted(missedOverflow))
      wrapSmall(got, got);
    if (smallOps && op.integer == mpz_add && mpz_sgn(want) > 0 && mpz_scan1(want, 0) == 62 &&
        mpz_sizeinbase(want, 2) == 63 && prop::planted(overflowAtTop))
      mpz_set_si(got, IDRIS_RT_SMALL_MIN);
    ok &= is(op.name, r, got, want);
  }
  return ok;
}

void divisorOf(mpz_srcptr drawn, mpz_ptr out) {
  mpz_set(out, drawn);
  mpz_add_ui(out, out, mpz_sgn(out) == 0);
}

bool division(const Operand &a, const Operand &drawn) {
  Z d;
  divisorOf(drawn.value(), d);
  Operand b(d);
  Result q(idris_rt_big_div(a.word(), b.word())), r(idris_rt_big_mod(a.word(), b.word()));
  bool shaped = bigmodel::canonical(q.word()) && bigmodel::canonical(r.word());
  Z qv, rv, sum, magnitude;
  mpz_set(qv, q.value());
  mpz_set(rv, r.value());
  if (prop::planted(truncatedDivision))
    mpz_tdiv_qr(qv, rv, a.value(), b.value());
  mpz_mul(sum, qv, b.value());
  mpz_add(sum, sum, rv);
  mpz_abs(magnitude, b.value());
  bool euclidean = mpz_cmp(sum, a.value()) == 0 && mpz_sgn(rv) >= 0 && mpz_cmp(rv, magnitude) < 0;
  if (!shaped || !euclidean)
    explainValues("div and mod by %#Zx give %#Zx and %#Zx", b.value(), static_cast<mpz_srcptr>(qv),
                  static_cast<mpz_srcptr>(rv));
  return shaped && euclidean;
}

bool bits(const Operand &a, const Operand &b) {
  bool ok = true;
  for (const Bitwise &op : bitwise) {
    Result r(op.entry(a.word(), b.word()));
    ok &= bigmodel::canonical(r.word());
    Z got;
    mpz_set(got, r.value());
    if (prop::planted(magnitudeBits)) {
      Z x, y;
      mpz_abs(x, a.value());
      mpz_abs(y, b.value());
      (op.entry == idris_rt_big_and ? mpz_and : op.entry == idris_rt_big_or ? mpz_ior : mpz_xor)(got, x, y);
      if (op.bit(mpz_sgn(a.value()) < 0, mpz_sgn(b.value()) < 0) != 0)
        mpz_neg(got, got);
    }
    size_t w1 = mpz_sizeinbase(a.value(), 2), w2 = mpz_sizeinbase(b.value(), 2), w3 = mpz_sizeinbase(got, 2);
    size_t width = w1 > w2 ? w1 : w2;
    if (w3 > width) width = w3;
    for (mp_bitcnt_t i = 0; i < width + 2; ++i)
      if (mpz_tstbit(got, i) != op.bit(mpz_tstbit(a.value(), i), mpz_tstbit(b.value(), i))) {
        explainValues("%s gives %#Zx, bit %lu mismatch", op.name, static_cast<mpz_srcptr>(got), i);
        ok = false;
        break;
      }
    bool negative = op.bit(mpz_sgn(a.value()) < 0, mpz_sgn(b.value()) < 0) != 0;
    if ((mpz_sgn(got) < 0) != negative) {
      explainValues("%s gives %#Zx, sign mismatch", op.name, static_cast<mpz_srcptr>(got));
      ok = false;
    }
  }
  return ok;
}

constexpr unsigned long upLimit = 200;

bool moved(const char *what, const Result &r, mpz_srcptr got, mpz_srcptr a, mpz_srcptr e) {
  unsigned long p = mpz_sgn(e) > 0 && mpz_sgn(a) != 0 ? mpz_get_ui(e) : 0;
  Z down, unit, low, high, scaled;
  mpz_neg(down, e);
  unsigned long width = mpz_sizeinbase(a, 2) + 1;
  unsigned long m = mpz_sgn(down) <= 0 ? 0 : mpz_cmp_ui(down, width) > 0 ? width : mpz_get_ui(down);
  mpz_ui_pow_ui(unit, 2, m);
  mpz_mul(low, got, unit);
  mpz_add_ui(high, got, 1);
  mpz_mul(high, high, unit);
  mpz_ui_pow_ui(scaled, 2, p);
  mpz_mul(scaled, scaled, a);
  bool shaped = bigmodel::canonical(r.word());
  bool floor = mpz_cmp(low, scaled) <= 0 && mpz_cmp(scaled, high) < 0;
  if (!shaped || !floor)
    explainValues("%s by 2^%Zd gives %#Zx", what, e, got);
  return shaped && floor;
}

template <typename Each> void definedShifts(mpz_srcptr a, mpz_srcptr amount, Each each) {
  for (const Shift &op : shifts) {
    Z e;
    mpz_mul_si(e, amount, op.way);
    if (mpz_cmp_ui(e, upLimit) <= 0 || mpz_sgn(a) == 0)
      each(op, static_cast<mpz_srcptr>(e));
  }
}

bool shiftsBy(const Operand &a, const Operand &amount) {
  bool ok = true;
  definedShifts(a.value(), amount.value(), [&](const Shift &op, mpz_srcptr e) {
    Result r(op.entry(a.word(), amount.word()));
    Z got;
    mpz_set(got, r.value());
    if (op.way < 0 && mpz_sgn(e) < 0 && mpz_sgn(a.value()) < 0 && prop::planted(shrTowardZero)) {
      Z places;
      mpz_neg(places, e);
      mpz_tdiv_q_2exp(got, a.value(), mpz_fits_ulong_p(places) ? mpz_get_ui(places) : ~0ul);
    }
    if (op.way > 0 && mpz_sgn(e) > 0 && isSmall(a.value()) && prop::planted(smallShlKeepsWord))
      wrapWord(got, got);
    ok &= moved(op.name, r, got, a.value(), e);
  });
  return ok;
}

constexpr unsigned shiftFamilies = 5;
void drawShift(FuzzedDataProvider &p, unsigned family, mpz_ptr out) {
  switch (family) {
  case 0: mpz_set_ui(out, p.ConsumeIntegralInRange<unsigned long>(0, 62)); break;
  case 1: mpz_set_ui(out, p.ConsumeIntegralInRange<unsigned long>(60, 66)); break;
  case 2:
    mpz_set_ui(out, p.ConsumeIntegralInRange<unsigned long>(0, upLimit));
    mpz_mul_si(out, out, p.ConsumeBool() ? -1 : 1);
    break;
  case 3: mpz_set_si(out, -p.ConsumeIntegralInRange<long>(1, upLimit)); break;
  default:
    bigmodel::draw(p, p.ConsumeIntegralInRange<unsigned>(0, bigmodel::families - 1), out);
    mpz_abs(out, out);
    mpz_setbit(out, 62);
    mpz_mul_si(out, out, p.ConsumeBool() ? -1 : 1);
    break;
  }
  explainValues("amount = %Zd", static_cast<mpz_srcptr>(out));
}

bool order(const Operand &a, const Operand &b) {
  Result negated(idris_rt_big_neg(a.word()));
  Z minus;
  mpz_neg(minus, a.value());
  bool ok = is("neg", negated, minus);
  int compared = idris_rt_big_cmp(a.word(), b.word());
  if (prop::planted(cmpOfWords)) {
    auto x = static_cast<int64_t>(low64(a.value())), y = static_cast<int64_t>(low64(b.value()));
    compared = (x > y) - (x < y);
  }
  if (signOf(compared) != signOf(mpz_cmp(a.value(), b.value()))) {
    prop::explain("cmp gives %d", compared);
    ok = false;
  }
  Result natural(idris_rt_nat_from_big(a.word()));
  Z clamped, nv, less;
  mpz_mul_ui(clamped, a.value(), mpz_sgn(a.value()) > 0);
  ok &= is("nat_from_big", natural, clamped);
  mpz_abs(nv, a.value());
  mpz_add_ui(nv, nv, mpz_sgn(nv) == 0);
  Operand n(nv);
  Result before(idris_rt_big_pred(n.word()));
  mpz_sub_ui(less, n.value(), 1);
  ok &= is("pred", before, less);
  return ok;
}

bool machine(const Operand &a) {
  uint64_t u = low64(a.value());
  auto x = static_cast<int64_t>(u);
  Result s(idris_rt_big_from_int_s(x)), n(idris_rt_big_from_int_u(u));
  Z signedValue(x), unsignedValue, gotUnsigned;
  mpz_set_ui(unsignedValue, u);
  mpz_set(gotUnsigned, n.value());
  if (prop::planted(unsignedAsSigned))
    mpz_set_si(gotUnsigned, x);
  bool ok = is("from_int_s", s, signedValue);
  ok &= is("from_int_u", n, gotUnsigned, unsignedValue);
  int64_t wrapped = idris_rt_big_to_int(a.word());
  if (static_cast<uint64_t>(wrapped) != u) {
    prop::explain("to_int gives %lld", static_cast<long long>(wrapped));
    ok = false;
  }
  return ok;
}

void exactly(double x, mpq_ptr out) {
  if (isinf(x)) {
    Z power;
    bigmodel::nearPower(power, x < 0 ? -1 : 1, 1024, 0);
    mpq_set_z(out, power);
  } else {
    mpq_set_d(out, x);
  }
}

void gap(mpq_ptr out, mpq_srcptr a, double x) {
  exactly(x, out);
  mpq_sub(out, a, out);
  mpq_abs(out, out);
}

bool nearest(idris_rt_big word) {
  Q a;
  {
    Z v;
    bigmodel::value(word, v);
    mpq_set_z(a, v);
  }
  double d = idris_rt_big_to_double(word);
  if (d == d && prop::planted(toDoubleTruncates)) {
    Q dq, ad, aa;
    exactly(d, dq);
    mpq_abs(ad, dq);
    mpq_abs(aa, a);
    if (mpq_cmp(ad, aa) > 0)
      d = nextafter(d, 0.0);
  }
  if (d != d) {
    prop::explain("to_double gives NaN");
    return false;
  }
  Q off;
  gap(off, a, d);
  bool near = true, tie = false;
  for (double dir : {-INFINITY, INFINITY}) {
    double neighbour = nextafter(d, dir);
    Q other;
    gap(other, a, neighbour);
    int c = mpq_cmp(off, other);
    near &= c <= 0;
    tie |= c == 0 && neighbour != d;
  }
  bool even = (__builtin_bit_cast(uint64_t, d) & 1) == 0;
  if (!near || (tie && !even))
    prop::explain("to_double gives %a, not nearest%s", d, near ? " even" : "");
  return near && (!tie || even);
}

constexpr unsigned wideFamilies = bigmodel::families + 3;
unsigned long widen(FuzzedDataProvider &p, unsigned family, mpz_ptr c) {
  static constexpr long deltas[] = {0, -1, 1};
  switch (family) {
  case bigmodel::families:
    bigmodel::draw(p, p.ConsumeIntegralInRange<unsigned>(0, bigmodel::families - 1), c);
    mpz_add_ui(c, c, mpz_sgn(c) == 0);
    return p.ConsumeIntegralInRange<unsigned long>(1022, 1025) - mpz_sizeinbase(c, 2);
  case bigmodel::families + 1: {
    unsigned long j = p.ConsumeIntegralInRange<unsigned long>(0, 400);
    bigmodel::nearPower(c, 1, 54 + j, p.PickValueInArray(deltas));
    Z low;
    mpz_setbit(low, j);
    mpz_sub(c, c, low);
    mpz_mul_si(c, c, p.ConsumeBool() ? -1 : 1);
    return 970 - j;
  }
  case bigmodel::families + 2: {
    unsigned long j = p.ConsumeIntegralInRange<unsigned long>(0, 400);
    Z h, delta(p.PickValueInArray(deltas));
    mpz_set_ui(h, p.ConsumeIntegralInRange<unsigned long>(0, (1ul << 52) - 1) << 1 | 1);
    mpz_setbit(h, 53);
    mpz_mul_2exp(c, h, j);
    mpz_add(c, c, delta);
    mpz_mul_si(c, c, p.ConsumeBool() ? -1 : 1);
    return p.ConsumeIntegralInRange<unsigned long>(0, 500);
  }
  default:
    bigmodel::draw(p, family, c);
    return 0;
  }
}

bool truncated(double x) {
  Result r(idris_rt_big_from_double(x));
  Q xq, rq, ax, ar, above, one;
  mpq_set_d(xq, x);
  Z got;
  mpz_set(got, r.value());
  if (prop::planted(fromDoubleFloors))
    mpz_fdiv_q(got, mpq_numref(xq), mpq_denref(xq));
  mpq_set_z(rq, got);
  mpq_abs(ax, xq);
  mpq_abs(ar, rq);
  mpq_set_ui(one, 1, 1);
  mpq_add(above, ar, one);
  bool shaped = bigmodel::canonical(r.word());
  bool within = mpq_cmp(ar, ax) <= 0 && mpq_cmp(ax, above) < 0;
  bool sign = mpz_sgn(got) == 0 || (mpz_sgn(got) < 0) == (x < 0);
  if (!shaped || !within || !sign)
    explainValues("from_double of %a gives %Zd", x, static_cast<mpz_srcptr>(got));
  return shaped && within && sign;
}

double drawDouble(FuzzedDataProvider &p, unsigned family) {
  double mag;
  switch (family) {
  case 0: mag = p.ConsumeIntegralInRange<int>(0, 8000) / 8.0; break;
  case 1: {
    uint64_t exp = p.ConsumeIntegralInRange<uint64_t>(0, 2046);
    uint64_t frac = p.ConsumeIntegral<uint64_t>() & ((uint64_t{1} << 52) - 1);
    mag = __builtin_bit_cast(double, exp << 52 | frac);
    break;
  }
  default: {
    mag = ldexp(1.0, p.ConsumeIntegralInRange<int>(62, 64));
    int steps = p.ConsumeIntegralInRange<int>(-4, 4);
    for (; steps < 0; ++steps) mag = nextafter(mag, 0.0);
    for (; steps > 0; --steps) mag = nextafter(mag, INFINITY);
    break;
  }
  }
  double x = p.ConsumeBool() ? -mag : mag;
  prop::explain("x = %a", x);
  return x;
}

bool laws(const Operand &a, const Operand &b, const Operand &c) {
  struct Monoid { const char *name; Binary op; long id; };
  static constexpr Monoid monoids[] = {
      {"add", idris_rt_big_add, 0}, {"mul", idris_rt_big_mul, 1},
      {"and", idris_rt_big_and, -1}, {"or", idris_rt_big_or, 0}, {"xor", idris_rt_big_xor, 0}};
  struct Dist { const char *name; Binary outer, inner; };
  static constexpr Dist dists[] = {{"mul over add", idris_rt_big_mul, idris_rt_big_add},
                                   {"and over or", idris_rt_big_and, idris_rt_big_or}};
  bool ok = true;
  char what[64];
  for (const Monoid &m : monoids) {
    Result ab(m.op(a.word(), b.word())), ba(m.op(b.word(), a.word()));
    snprintf(what, sizeof what, "%s commutes", m.name);
    ok &= same(what, ab.word(), ba.word());
    Result abc(m.op(ab.word(), c.word())), bc(m.op(b.word(), c.word())), abc2(m.op(a.word(), bc.word()));
    snprintf(what, sizeof what, "%s associates", m.name);
    ok &= same(what, abc.word(), abc2.word());
    Operand id(m.op == idris_rt_big_and && prop::planted(andIdentity) ? IDRIS_RT_SMALL_MAX : m.id);
    Result kept(m.op(a.word(), id.word()));
    snprintf(what, sizeof what, "%s by %ld", m.name, m.id);
    ok &= same(what, kept.word(), a.word());
  }
  for (const Dist &d : dists) {
    Result bc(d.inner(b.word(), c.word())), left(d.outer(a.word(), bc.word()));
    Result ab(d.outer(a.word(), b.word())), ac(d.outer(a.word(), c.word())), right(d.inner(ab.word(), ac.word()));
    ok &= same(d.name, left.word(), right.word());
  }
  Operand zero(0L), one(1L), allOnes(-1L);
  Result neg(idris_rt_big_neg(a.word())), sum(idris_rt_big_add(a.word(), neg.word())),
      diff(idris_rt_big_sub(a.word(), a.word())), self(idris_rt_big_xor(a.word(), a.word())),
      twice(idris_rt_big_neg(neg.word())), comp(idris_rt_big_xor(a.word(), allOnes.word())),
      less(idris_rt_big_sub(neg.word(), one.word()));
  ok &= same("a + neg a", sum.word(), zero.word());
  ok &= same("a - a", diff.word(), zero.word());
  ok &= same("a xor a", self.word(), zero.word());
  ok &= same("neg (neg a)", twice.word(), a.word());
  ok &= same("a xor -1 and -a - 1", comp.word(), less.word());
  return ok;
}

bool undo(const Operand &a, unsigned long j, unsigned long k) {
  Operand jw(static_cast<long>(j)), kw(static_cast<long>(k)), jk(static_cast<long>(j + k)), one(1L);
  Result up(idris_rt_big_shl(a.word(), kw.word()));
  bool wraps = prop::planted(shlKeepsWord);
  Operand wrapped(wraps ? static_cast<long>(low64(up.value())) : 0L);
  idris_rt_big upWord = wraps ? wrapped.word() : up.word();
  Result back(idris_rt_big_shr(upWord, kw.word()));
  Result upJ(idris_rt_big_shl(a.word(), jw.word())), upJK(idris_rt_big_shl(upJ.word(), kw.word())),
      upSum(idris_rt_big_shl(a.word(), jk.word())), power(idris_rt_big_shl(one.word(), kw.word())),
      product(idris_rt_big_mul(a.word(), power.word())), down(idris_rt_big_shr(a.word(), kw.word())),
      quotient(idris_rt_big_div(a.word(), power.word()));
  bool ok = same("shr (shl a k) k and a", back.word(), a.word());
  ok &= same("shl (shl a j) k and shl a (j + k)", upJK.word(), upSum.word());
  ok &= same("shl a k and a * shl 1 k", upWord, product.word());
  ok &= same("shr a k and div a (shl 1 k)", down.word(), quotient.word());
  return ok;
}

struct Edge { long sign; unsigned long exp; long adj; };
class Edges {
public:
  Edges() {
    auto val = [](const Edge &e) { return static_cast<__int128>(e.sign) * (static_cast<__int128>(1) << e.exp) + e.adj; };
    auto add = [&](Edge e) {
      for (uint64_t i = 0; i < count_; ++i)
        if (val(edges_[i]) == val(e)) return;
      edges_[count_++] = e;
    };
    add({0, 0, 0});
    for (unsigned long k = 0; k < 65; ++k)
      for (long sign : {1L, -1L})
        for (long d = -2; d <= 2; ++d) add({sign, k, d});
  }
  uint64_t count() const { return count_; }
  void write(uint64_t i, mpz_ptr out) const {
    const Edge &e = edges_[i];
    if (e.sign == 0) mpz_set_si(out, e.adj);
    else bigmodel::nearPower(out, e.sign, e.exp, e.adj);
    explainValues("edge %#Zx", static_cast<mpz_srcptr>(out));
  }

private:
  Edge edges_[1 + 65 * 2 * 5];
  uint64_t count_ = 0;
};
const Edges edges;

class Amounts {
public:
  Amounts() {
    for (long k = -130; k <= 130; ++k) amounts_[count_++] = k;
    for (int k = 8; k <= 61; ++k)
      for (long s : {1L, -1L}) { amounts_[count_++] = s * (1L << k); amounts_[count_++] = s * ((1L << k) + 1); }
    amounts_[count_++] = IDRIS_RT_SMALL_MAX;
    amounts_[count_++] = -IDRIS_RT_SMALL_MAX;
  }
  uint64_t count() const { return count_; }
  long operator[](uint64_t i) const { return amounts_[i]; }

private:
  long amounts_[261 + 54 * 4 + 2];
  uint64_t count_ = 0;
};
const Amounts amounts;

class Counted {
public:
  explicit Counted(const Operand &c) {
    idris_rt_big once = idris_rt_big_neg(c.word());
    word_ = idris_rt_big_neg(once);
    prop_drop_big(once);
  }
  ~Counted() { prop_drop_big(word_); }
  Counted(const Counted &) = delete;
  Counted &operator=(const Counted &) = delete;
  idris_rt_big word() const { return word_; }

private:
  idris_rt_big word_;
};

constexpr idris_rt_big nothing = 0;

template <typename Call> bool borrows(const char *name, idris_rt_big a, idris_rt_big b, Call call) {
  uint32_t ra = prop::bigRefCount(a), rb = prop::bigRefCount(b);
  uint64_t live = prop::held();
  idris_rt_big r = call();
  bool shaped = bigmodel::canonical(r);
  uint32_t ga = prop::bigRefCount(a), gb = prop::bigRefCount(b);
  bool kept = ga == ra + (r == a && !idris_rt_word_is_small(a)) && gb == rb + (r == b && !idris_rt_word_is_small(b));
  bool leaked = !idris_rt_word_is_small(r) && prop::planted(leaksResult);
  prop_drop_big(r);
  bool freed = prop::held() + leaked == live;
  bool restored = prop::bigRefCount(a) == ra && prop::bigRefCount(b) == rb;
  if (!kept || !freed || !restored)
    prop::explain("%s: refs %u,%u -> %u,%u -> %u,%u; live %llu -> %llu", name, ra, rb, ga, gb,
                  prop::bigRefCount(a), prop::bigRefCount(b),
                  static_cast<unsigned long long>(live), static_cast<unsigned long long>(prop::held()));
  return shaped && kept && freed && restored;
}

bool ownership(const Operand &ca, const Operand &cb, const Operand &cAmount) {
  bool ok = true;
  Z dv, nv;
  divisorOf(cb.value(), dv);
  mpz_abs(nv, ca.value());
  mpz_add_ui(nv, nv, mpz_sgn(nv) == 0);
  Operand cd(dv), cn(nv);
  Counted a(ca), b(cb), amount(cAmount), d(cd), n(cn);
  for (const Arithmetic &op : arithmetic)
    ok &= borrows(op.name, a.word(), b.word(), [&] { return op.entry(a.word(), b.word()); });
  for (const Bitwise &op : bitwise)
    ok &= borrows(op.name, a.word(), b.word(), [&] { return op.entry(a.word(), b.word()); });
  definedShifts(ca.value(), cAmount.value(), [&](const Shift &op, mpz_srcptr) {
    ok &= borrows(op.name, a.word(), amount.word(), [&] { return op.entry(a.word(), amount.word()); });
  });
  for (const Single &op : singles)
    ok &= borrows(op.name, a.word(), a.word(), [&] { return op.entry(a.word()); });
  ok &= borrows("div", a.word(), d.word(), [&] { return idris_rt_big_div(a.word(), d.word()); });
  ok &= borrows("mod", a.word(), d.word(), [&] { return idris_rt_big_mod(a.word(), d.word()); });
  ok &= borrows("pred", n.word(), n.word(), [&] { return idris_rt_big_pred(n.word()); });
  ok &= borrows("cmp", a.word(), b.word(), [&] { (void)idris_rt_big_cmp(a.word(), b.word()); return nothing; });
  ok &= borrows("to_int", a.word(), a.word(), [&] { (void)idris_rt_big_to_int(a.word()); return nothing; });
  double x = idris_rt_big_to_double(a.word());
  ok &= borrows("to_double", a.word(), a.word(), [&] { (void)idris_rt_big_to_double(a.word()); return nothing; });
  uint64_t u = low64(ca.value());
  ok &= borrows("from_int_s", nothing, nothing, [&] { return idris_rt_big_from_int_s(static_cast<int64_t>(u)); });
  ok &= borrows("from_int_u", nothing, nothing, [&] { return idris_rt_big_from_int_u(u); });
  ok &= borrows("from_double", nothing, nothing, [&] { return idris_rt_big_from_double(x); });
  return ok;
}

struct TopBounds { bool valid = false; uint64_t qLo = 0, qHi = 0; };
TopBounds topBoundsOf(mpz_srcptr a, mpz_srcptr b) {
  size_t un = mpz_size(a), vn = mpz_size(b);
  if (vn < 2 || un < vn || un > vn + 1) return {};
  uint64_t uHigh = static_cast<uint64_t>(mpz_getlimbn(a, static_cast<mp_size_t>(un - 1)));
  uint64_t uMid = static_cast<uint64_t>(mpz_getlimbn(a, static_cast<mp_size_t>(un - 2)));
  uint64_t vHigh = un == vn ? static_cast<uint64_t>(mpz_getlimbn(b, static_cast<mp_size_t>(vn - 1))) : 0ULL;
  uint64_t vMid = static_cast<uint64_t>(mpz_getlimbn(b, static_cast<mp_size_t>(un - 2)));
  if (un == vn && uHigh < vHigh) return {};
  unsigned uLz = static_cast<unsigned>(__builtin_clzll(uHigh));
  uint64_t u0 = uLz == 0 ? (uHigh >> 1) : (uLz == 1 ? uHigh : (uHigh << (uLz - 1)) | (uMid >> (65 - uLz)));
  uint64_t v0 = uLz == 0 ? (vHigh >> 1) : (uLz == 1 ? vHigh : (vHigh << (uLz - 1)) | (vMid >> (65 - uLz)));
  return v0 == 0 ? TopBounds{} : TopBounds{true, u0 / (v0 + 1), u0 / v0};
}

bool checkDivModExact(const Operand &a, const Operand &b) {
  uint64_t live = prop::held();
  Result q(idris_rt_big_div(a.word(), b.word())), r(idris_rt_big_mod(a.word(), b.word()));
  bool shaped = bigmodel::canonical(q.word()) && bigmodel::canonical(r.word());
  Z qv, rv, sum, mag;
  mpz_set(qv, q.value());
  mpz_set(rv, r.value());
  TopBounds tb = topBoundsOf(a.value(), b.value());
  if (mpz_sgn(a.value()) < 0 && tb.valid) {
    Z rem;
    mpz_tdiv_r(rem, a.value(), b.value());
    if (tb.qLo == tb.qHi && mpz_sgn(rem) != 0 && prop::planted(topQuotientDropsEuclidAdjust)) {
      if (mpz_sgn(qv) > 0) mpz_sub_ui(qv, qv, 1); else mpz_add_ui(qv, qv, 1);
    }
    if (tb.qLo + 1 == tb.qHi && mpz_sgn(rem) == 0 && prop::planted(topQuotientWrongExact)) {
      if (mpz_sgn(qv) > 0) mpz_add_ui(qv, qv, 1); else mpz_sub_ui(qv, qv, 1);
    }
  }
  if (mpz_sgn(a.value()) < 0 && mpz_size(b.value()) > 64 && prop::planted(scratchHeapSpillCorruptsMod)) {
    Z rem;
    mpz_tdiv_r(rem, a.value(), b.value());
    if (mpz_size(rem) >= 2) mpz_xor(rv, rv, Z(1));
  }
  mpz_mul(sum, qv, b.value());
  mpz_add(sum, sum, rv);
  mpz_abs(mag, b.value());
  bool euclidean = mpz_cmp(sum, a.value()) == 0 && mpz_sgn(rv) >= 0 && mpz_cmp(rv, mag) < 0;
  if (!shaped || !euclidean)
    explainValues("wide div/mod on %zu/%zu limbs failed (q=%#Zx, r=%#Zx)", mpz_size(a.value()),
                  mpz_size(b.value()), static_cast<mpz_srcptr>(qv), static_cast<mpz_srcptr>(rv));
  return shaped && euclidean && live <= prop::held();
}

void makeLimbsWithLz(mpz_ptr out, size_t n, unsigned lz, uint64_t mid, uint64_t low) {
  uint64_t high = lz == 63 ? uint64_t{1}
                           : ((uint64_t{1} << (63 - lz)) | ((mid >> (lz + 1)) & ((uint64_t{1} << (63 - lz)) - 1)));
  mpz_set_ui(out, high);
  mpz_mul_2exp(out, out, static_cast<mp_bitcnt_t>((n - 1) * 64));
  if (n >= 2) {
    Z m;
    mpz_set_ui(m, mid);
    mpz_mul_2exp(m, m, static_cast<mp_bitcnt_t>((n - 2) * 64));
    mpz_add(out, out, m);
  }
  if (n >= 3) mpz_add_ui(out, out, low);
}

constexpr unsigned topLzChoices[] = {0, 1, 2, 3, 62, 63};
constexpr uint64_t topBoxCount = 6 * 2 * 6 * 4;
bool topQuotientBox(uint64_t input) {
  uint64_t signBits = input % 4; input /= 4;
  uint64_t rel = input % 6; input /= 6;
  uint64_t unDelta = input % 2; input /= 2;
  unsigned lz = topLzChoices[input];
  size_t vn = 3, un = vn + static_cast<size_t>(unDelta);
  Z u, v;
  uint64_t uTop = uint64_t{1} << (63 - lz);
  switch (rel) {
  case 0:
    if (unDelta == 0) {
      makeLimbsWithLz(u, un, lz, 0, 123);
      makeLimbsWithLz(v, vn, lz, 0x1000000000000000ULL, 7);
    } else {
      makeLimbsWithLz(u, un, lz, 0x8000000000000000ULL, 55);
      makeLimbsWithLz(v, vn, 0, 0x5555555555555555ULL, 11);
    }
    break;
  case 1:
    makeLimbsWithLz(v, vn, unDelta == 0 ? (lz < 62 ? lz + 1 : 63) : 1, 0x2468ACE013579BDFULL, 17);
    mpz_mul_ui(u, v, unDelta == 0 ? 1UL : 3UL);
    { Z extra; mpz_tdiv_q_2exp(extra, v, 1); mpz_add(u, u, extra); }
    if (unDelta == 0 && lz < 62) {
      mpz_set_ui(u, uTop | (uTop >> 1));
      mpz_mul_2exp(u, u, static_cast<mp_bitcnt_t>((un - 1) * 64));
      mpz_add_ui(u, u, 99);
      mpz_set_ui(v, (uTop >> 1) | (uTop >> 2) | 1);
      mpz_mul_2exp(v, v, static_cast<mp_bitcnt_t>((vn - 1) * 64));
      mpz_add_ui(v, v, 13);
    }
    break;
  case 2:
    mpz_set_ui(v, unDelta == 0 ? (uTop / 7 + 1) : (UINT64_MAX / 5));
    if (mpz_sgn(v) == 0) mpz_set_ui(v, 1);
    mpz_mul_2exp(v, v, static_cast<mp_bitcnt_t>((vn - 1) * 64));
    mpz_add_ui(v, v, 0xABCDEFULL);
    mpz_mul_ui(u, v, 5);
    { Z half; mpz_tdiv_q_2exp(half, v, 1); mpz_add(u, u, half); }
    break;
  default: {
    unsigned long qTarget = unDelta == 0 ? 2UL : 3UL;
    uint64_t vHigh = unDelta == 0 ? (uTop / qTarget) : (uint64_t{1} << 63);
    mpz_set_ui(v, vHigh ? vHigh : 1);
    mpz_mul_2exp(v, v, static_cast<mp_bitcnt_t>((vn - 1) * 64));
    if (unDelta == 1 && lz > 0) {
      mpz_set_ui(u, uTop);
      mpz_mul_2exp(u, u, static_cast<mp_bitcnt_t>((un - 1) * 64));
      mpz_tdiv_q_ui(v, u, qTarget);
      if (mpz_size(v) != vn) {
        mpz_set_ui(v, UINT64_MAX);
        mpz_mul_2exp(v, v, static_cast<mp_bitcnt_t>((vn - 1) * 64));
      }
    }
    mpz_mul_ui(u, v, qTarget);
    if (rel == 4) mpz_sub_ui(u, u, 1);
    else if (rel == 5) mpz_add_ui(u, u, 1);
    break;
  }
  }
  if (signBits & 1u) mpz_neg(u, u);
  if (signBits & 2u) mpz_neg(v, v);
  uint64_t live = prop::held();
  Operand a(u), b(v);
  return checkDivModExact(a, b) && prop::held() == live;
}

void fillLimbs(mpz_ptr out, size_t n, uint64_t seed) {
  std::vector<uint64_t> limbs(n, 0);
  seed |= 1ULL;
  for (size_t i = 0; i < n; ++i) {
    seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
    limbs[i] = seed;
  }
  if (limbs[n - 1] == 0) limbs[n - 1] = 1;
  mpz_import(out, n, -1, sizeof(uint64_t), 0, 0, limbs.data());
}

bool wideScratchAndAlias(FuzzedDataProvider &p) {
  static constexpr size_t widthChoices[] = {2, 3, 63, 64, 65, 128};
  size_t vn = p.PickValueInArray(widthChoices), qn = p.PickValueInArray(widthChoices);

  Z v, qFactor, rem, u;
  if (p.ConsumeBool()) {
    std::vector<uint64_t> vLimbs(vn, 0);
    vLimbs[vn - 1] = p.ConsumeIntegralInRange<uint64_t>(1, UINT64_MAX);
    vLimbs[0] = p.ConsumeIntegralInRange<uint64_t>(2, UINT64_MAX);
    mpz_import(v, vn, -1, sizeof(uint64_t), 0, 0, vLimbs.data());
  } else {
    fillLimbs(v, vn, p.ConsumeIntegral<uint64_t>());
  }
  unsigned remKind = p.ConsumeIntegralInRange<unsigned>(0, 4);
  if (remKind != 4) fillLimbs(qFactor, qn, p.ConsumeIntegral<uint64_t>());
  switch (remKind) {
  case 0: break;
  case 1: mpz_set_ui(rem, p.ConsumeIntegralInRange<uint64_t>(1, UINT64_MAX)); break;
  case 2:
    fillLimbs(rem, vn > 2 ? p.ConsumeIntegralInRange<size_t>(2, vn - 1) : 2, p.ConsumeIntegral<uint64_t>());
    mpz_mod(rem, rem, v);
    break;
  case 3: mpz_sub_ui(rem, v, p.ConsumeIntegralInRange<uint64_t>(1, 15)); break;
  default: mpz_tdiv_q_2exp(rem, v, 1); mpz_add_ui(rem, rem, 1); break;
  }
  mpz_mul(u, v, qFactor);
  mpz_add(u, u, rem);
  if (p.ConsumeIntegralInRange<unsigned>(0, 3) != 0) mpz_neg(u, u);
  if (p.ConsumeBool()) mpz_neg(v, v);
  uint64_t live = prop::held();
  Operand a(u), b(v);
  return checkDivModExact(a, b) && prop::held() == live;
}

struct DoubleEdge { bool huge; unsigned long exp, subExp; long delta; bool expectInf; double expectFinite; };
const DoubleEdge doubleBoundaryEdges[] = {
    {false, 1024, 972, -1, false, nextafter(DBL_MAX, 0.0)},
    {false, 1024, 972, 0, false, nextafter(DBL_MAX, 0.0)},
    {false, 1024, 972, 1, false, nextafter(DBL_MAX, 0.0)},
    {false, 1024, 971, -1, false, DBL_MAX},
    {false, 1024, 971, 0, false, DBL_MAX},
    {false, 1024, 971, 1, false, DBL_MAX},
    {false, 1024, 970, -1, false, DBL_MAX},
    {false, 1024, 970, 0, true, 0.0},
    {false, 1024, 970, 1, true, 0.0},
    {false, 1024, 0, -1, true, 0.0},
    {false, 1024, 0, 0, true, 0.0},
    {false, 1024, 0, 1, true, 0.0},
    {true, 1088, 0, 0, true, 0.0},
    {true, 2048, 0, -1, true, 0.0},
    {true, 2048, 0, 0, true, 0.0},
    {true, 64UL * 4096UL, 0, 12345, true, 0.0},
};
constexpr uint64_t doubleBoundaryCount = 2 * (sizeof doubleBoundaryEdges / sizeof doubleBoundaryEdges[0]);

bool toDoubleBoundaryBox(uint64_t input) {
  bool neg = (input & 1u) != 0;
  const DoubleEdge &e = doubleBoundaryEdges[input >> 1];
  Z v;
  bigmodel::nearPower(v, 1, e.exp, e.delta);
  if (e.subExp != 0) { Z sub; mpz_setbit(sub, e.subExp); mpz_sub(v, v, sub); }
  if (neg) mpz_neg(v, v);
  Operand op(v);
  double got = idris_rt_big_to_double(op.word());
  if (e.subExp == 970 && e.delta == 0 && prop::planted(toDoubleFiniteAtThreshold))
    got = neg ? -DBL_MAX : DBL_MAX;
  if (!e.huge) {
    bool ok = e.expectInf ? (isinf(got) && (signbit(got) != 0) == neg)
                          : (got == (neg ? -e.expectFinite : e.expectFinite));
    if (!ok) {
      prop::explain("to_double boundary case %llu gave %a", static_cast<unsigned long long>(input), got);
      return false;
    }
    return nearest(op.word());
  }
  bool ok = isinf(got) && (signbit(got) != 0) == neg;
  if (!ok) prop::explain("to_double huge case %llu gave %a", static_cast<unsigned long long>(input), got);
  return ok;
}

constexpr uint64_t sparseLimbCounts[] = {
    (uint64_t{1} << 25) + 2, (uint64_t{1} << 26) + 1, static_cast<uint64_t>(INT_MAX)};
constexpr uint64_t sparseDoubleCount = 2 * (sizeof sparseLimbCounts / sizeof sparseLimbCounts[0]);

bool toDoubleSparseHugeBox(uint64_t input) {
  bool neg = (input & 1u) != 0;
  size_t limbs = static_cast<size_t>(sparseLimbCounts[input >> 1]);
  size_t bytes = sizeof(idris_rt_bignum) + limbs * sizeof(uint64_t);
  size_t page = static_cast<size_t>(sysconf(_SC_PAGESIZE));
  bool readableMiddle = (input >> 1) == 0;
  void *raw = mmap(nullptr, bytes, readableMiddle ? (PROT_READ | PROT_WRITE) : PROT_NONE,
                   MAP_PRIVATE | MAP_ANON, -1, 0);
  if (raw == MAP_FAILED) { prop::explain("mmap failed for %zu-limb sparse bignum", limbs); return false; }
  auto *base = static_cast<char *>(raw);
  char *top = base + bytes - sizeof(uint64_t);
  if (!readableMiddle) {
    char *topPage = reinterpret_cast<char *>(reinterpret_cast<uintptr_t>(top) & ~(page - 1));
    if (mprotect(base, page, PROT_READ | PROT_WRITE) != 0 ||
        mprotect(topPage, static_cast<size_t>(base + bytes - topPage), PROT_READ | PROT_WRITE) != 0) {
      munmap(raw, bytes);
      prop::explain("mprotect failed for %zu-limb sparse bignum", limbs);
      return false;
    }
  }
  auto *cell = reinterpret_cast<idris_rt_bignum *>(base);
  cell->header = {IDRIS_RT_START_UNCOUNTED, IDRIS_RT_INFO_UNTAGGED};
  cell->size = neg ? -static_cast<int64_t>(limbs) : static_cast<int64_t>(limbs);
  uint64_t topVal = 1;
  memcpy(top, &topVal, sizeof topVal);
  double got = idris_rt_big_to_double(idris_rt_big_word(cell));
  munmap(raw, bytes);
  if (prop::planted(toDoubleShiftWraps)) got = 0.0;
  bool ok = isinf(got) && (signbit(got) != 0) == neg;
  if (!ok) prop::explain("to_double of %s%zu-limb sparse bignum gave %a", neg ? "-" : "+", limbs, got);
  return ok;
}

void fillPatternLimbs(mpz_ptr out, size_t n, unsigned pattern, uint64_t seed) {
  std::vector<uint64_t> limbs(n, 0);
  switch (pattern) {
  case 0:
    for (size_t i = 0; i < n; ++i) limbs[i] = UINT64_MAX;
    break;
  case 1:
    for (size_t i = 0; i < n; ++i) limbs[i] = (i & 1u) ? 0xAAAAAAAAAAAAAAAAULL : 0x5555555555555555ULL;
    break;
  case 2:
    limbs[0] = (seed & 1u) ? 1ULL : UINT64_MAX;
    limbs[n - 1] = (seed & 2u) ? (uint64_t{1} << 63) : 1ULL;
    if (n >= 3) limbs[n / 2] = UINT64_MAX;
    break;
  default:
    fillLimbs(out, n, seed);
    return;
  }
  mpz_import(out, n, -1, sizeof(uint64_t), 0, 0, limbs.data());
}

struct ThresholdPair { size_t an, bn; unsigned pattern; bool negA, negB; };
class HighLimbThresholds {
public:
  HighLimbThresholds() {
    static constexpr size_t symWidths[] = {
        32, 33, 47, 48, 49, 63, 64, 65, 95, 96, 97, 127, 128, 129, 135, 136, 137, 192, 255, 256, 257, 384, 511, 512};
    for (size_t i = 0; i < sizeof symWidths / sizeof symWidths[0]; ++i) {
      size_t n = symWidths[i];
      for (unsigned pat = 0; pat < 4; ++pat)
        pairs_.push_back({n, n, pat, (pat & 1u) != 0, (pat & 2u) != 0});
    }
    static constexpr size_t hiWidths[] = {64, 65, 96, 128, 136, 137, 192, 255, 256, 257, 384, 511, 512};
    static constexpr size_t loWidths[] = {1, 2, 32, 33, 47, 48, 49, 63, 64, 65, 96, 128, 136, 255, 256, 257};
    for (size_t hi : hiWidths) {
      for (size_t lo : loWidths) {
        if (lo > hi) continue;
        pairs_.push_back({hi, lo, 3u, (hi & 1u) != 0, (lo & 1u) != 0});
        pairs_.push_back({hi, lo, 0u, true, false});
      }
    }
  }
  uint64_t count() const { return static_cast<uint64_t>(pairs_.size()); }
  const ThresholdPair &operator[](uint64_t i) const { return pairs_[static_cast<size_t>(i)]; }

private:
  std::vector<ThresholdPair> pairs_;
};
const HighLimbThresholds highLimbThresholds;

bool highLimbThresholdBox(uint64_t input) {
  const ThresholdPair &tp = highLimbThresholds[input];
  Z av, bv;
  fillPatternLimbs(av, tp.an, tp.pattern, 0x9E3779B97F4A7C15ULL ^ (input * 2654435761ULL));
  fillPatternLimbs(bv, tp.bn, (tp.pattern + 1u) & 3u, 0xBF58476D1CE4E5B9ULL ^ (input * 2246822519ULL));
  if (tp.negA) mpz_neg(av, av);
  if (tp.negB) mpz_neg(bv, bv);
  uint64_t live = prop::held();
  Operand a(av), b(bv);

  bool ok = true;
  {
    Result sum(idris_rt_big_add(a.word(), b.word()));
    Result diff(idris_rt_big_sub(a.word(), b.word()));
    Result prod(idris_rt_big_mul(a.word(), b.word()));
    Z wantAdd, wantSub, wantMul, gotMul;
    mpz_add(wantAdd, av, bv);
    mpz_sub(wantSub, av, bv);
    mpz_mul(wantMul, av, bv);
    mpz_set(gotMul, prod.value());
    if (tp.an >= 64 && tp.bn >= 64 && prop::planted(highLimbCarryDrop)) mpz_xor(gotMul, gotMul, Z(1));
    ok &= is("wide add", sum, wantAdd);
    ok &= is("wide sub", diff, wantSub);
    ok &= is("wide mul", prod, gotMul, wantMul);
  }
  if (tp.an == tp.bn) {
    Result sq(idris_rt_big_mul(a.word(), a.word()));
    Z wantSq;
    mpz_mul(wantSq, av, av);
    ok &= is("wide sqr", sq, wantSq);
  }
  ok &= checkDivModExact(a, b);
  {
    int cmpGot = idris_rt_big_cmp(a.word(), b.word());
    if (signOf(cmpGot) != signOf(mpz_cmp(av, bv))) {
      prop::explain("wide cmp (%zuL vs %zuL) gives %d", tp.an, tp.bn, cmpGot);
      ok = false;
    }
  }
  return ok && prop::held() == live;
}

class DecPowers {
public:
  DecPowers() {
    auto add = [&](unsigned long k) {
      if (k == 0 || k > 10000) return;
      for (unsigned long existing : exps_)
        if (existing == k) return;
      exps_.push_back(k);
    };
    // Dense coverage across small, 1..32 limb, and base-10^19 D&C split boundaries up to 10^10000 (~520L).
    for (unsigned long k = 1; k <= 400; ++k) add(k);
    for (unsigned long split = 19; split <= 10000; split *= 2)
      for (long d = -6; d <= 6; ++d)
        if (static_cast<long>(split) + d > 0) add(static_cast<unsigned long>(static_cast<long>(split) + d));
    for (unsigned long k = 401; k <= 10000; k += 37) add(k);
    for (unsigned long k = 9990; k <= 10000; ++k) add(k);
  }
  uint64_t count() const { return static_cast<uint64_t>(exps_.size()) * 6ULL; }
  unsigned long expAt(uint64_t i) const { return exps_[static_cast<size_t>(i / 6ULL)]; }

private:
  std::vector<unsigned long> exps_;
};
const DecPowers decPowers;

bool decPowerBoundaryBox(uint64_t input) {
  static constexpr long deltas[] = {-1L, 0L, 1L};
  unsigned long k = decPowers.expAt(input);
  uint64_t rem = input % 6ULL;
  long delta = deltas[rem % 3ULL];
  bool neg = rem >= 3ULL;

  Z v;
  mpz_ui_pow_ui(v, 10UL, k);
  if (delta < 0) mpz_sub_ui(v, v, 1UL);
  else if (delta > 0) mpz_add_ui(v, v, 1UL);
  if (neg) mpz_neg(v, v);

  std::vector<char> want(mpz_sizeinbase(v, 10) + 2, '\0');
  mpz_get_str(want.data(), 10, v);
  size_t wantLen = strlen(want.data());

  uint64_t live = prop::held();
  Operand a(v);
  int64_t gotLen = idris_rt_text_bytes_big(a.word());
  if (k >= 19 && delta == 0 && prop::planted(decPowerOffByOne)) gotLen -= 1;
  if (gotLen < 0 || static_cast<size_t>(gotLen) != wantLen) {
    prop::explain("10^%lu%+ld (%s): text_bytes_big gives %lld, want %zu", k, delta, neg ? "-" : "+",
                  static_cast<long long>(gotLen), wantLen);
    return false;
  }
  {
    prop::Str s(prop_text_big(a.word()));
    if (s.get()->bytes != wantLen || s.get()->scalars != wantLen ||
        memcmp(idris_rt_str_bytes(s.get()), want.data(), wantLen) != 0) {
      prop::explain("10^%lu%+ld (%s): str_put_big mismatch (got len %llu, want %zu)", k, delta, neg ? "-" : "+",
                    static_cast<unsigned long long>(s.get()->bytes), wantLen);
      return false;
    }
    Result parsed(idris_rt_big_from_str(s.get()));
    if (!is("10^k from_str", parsed, v)) return false;
  }
  return prop::held() == live;
}

template <class Fn> auto withPair(Fn fn) {
  return [fn](FuzzedDataProvider &p) {
    uint64_t mask = prop::swarm(p, bigmodel::families);
    Z av, bv;
    drawBig(p, mask, av, "a");
    drawBig(p, mask, bv, "b");
    Operand a(av), b(bv);
    return fn(a, b);
  };
}

} // namespace

static int properties(int argc, char **argv) {
  prop::Run run(argc, argv);

  run.property("add, sub, mul: the integer GMP computes", missedOverflow, withPair(sums));
  run.property("div, mod: Euclidean: a = q*b + r and 0 <= r < |b|", truncatedDivision, withPair(division));
  run.property("and, or, xor: two's complement, bit by bit", magnitudeBits, withPair(bits));
  run.property("shl, shr: a * 2^k and floor(a / 2^k), the other way for k < 0", shrTowardZero,
               [](FuzzedDataProvider &p) {
                 Z av, kv;
                 drawBig(p, prop::swarm(p, bigmodel::families), av, "a");
                 drawShift(p, prop::pick(p, prop::swarm(p, shiftFamilies)), kv);
                 Operand a(av), amount(kv);
                 return shiftsBy(a, amount);
               });
  run.property("neg, cmp, nat_from_big, pred", cmpOfWords, withPair(order));
  run.property("from_int_s, from_int_u, to_int: exact, and to_int modulo 2^64", unsignedAsSigned,
               [](FuzzedDataProvider &p) {
                 Z av;
                 drawBig(p, prop::swarm(p, bigmodel::families), av, "a");
                 Operand a(av);
                 return machine(a);
               });
  run.property("to_double: nearest, ties to even, infinity past the largest", toDoubleTruncates,
               [](FuzzedDataProvider &p) {
                 Z cv;
                 unsigned long s = widen(p, prop::pick(p, prop::swarm(p, wideFamilies)), cv);
                 explainValues("a = %#Zx * 2^%lu", static_cast<mpz_srcptr>(cv), s);
                 Operand c(cv), shift(static_cast<long>(s));
                 Result a(idris_rt_big_shl(c.word(), shift.word()));
                 bool ok = bigmodel::canonical(a.word());
                 ok &= nearest(a.word());
                 return ok;
               });
  run.property("from_double: truncated toward zero", fromDoubleFloors, [](FuzzedDataProvider &p) {
    return truncated(drawDouble(p, prop::pick(p, prop::swarm(p, 3))));
  });
  run.property("laws: commutative, associative, distributive, identities, inverses", andIdentity,
               [](FuzzedDataProvider &p) {
                 uint64_t mask = prop::swarm(p, bigmodel::families);
                 Z av, bv, cv;
                 drawBig(p, mask, av, "a");
                 drawBig(p, mask, bv, "b");
                 drawBig(p, mask, cv, "c");
                 Operand a(av), b(bv), c(cv);
                 return laws(a, b, c);
               });
  run.property("laws: shifts compose and undo", shlKeepsWord, [](FuzzedDataProvider &p) {
    Z av, jv, kv;
    drawBig(p, prop::swarm(p, bigmodel::families), av, "a");
    uint64_t mask = prop::swarm(p, shiftFamilies - 1);
    drawShift(p, prop::pick(p, mask), jv);
    drawShift(p, prop::pick(p, mask), kv);
    mpz_abs(jv, jv);
    mpz_abs(kv, kv);
    Operand a(av);
    return undo(a, mpz_get_ui(jv), mpz_get_ui(kv));
  });
  run.box("box: every pair of edge values, every operation", edges.count() * edges.count(), overflowAtTop,
          [](uint64_t input) {
            Z av, bv;
            edges.write(input / edges.count(), av);
            edges.write(input % edges.count(), bv);
            Operand a(av), b(bv);
            bool ok = sums(a, b);
            ok &= division(a, b);
            ok &= bits(a, b);
            ok &= shiftsBy(a, b);
            ok &= order(a, b);
            ok &= machine(a);
            return ok;
          });
  run.box("box: every edge value shifted by every amount of the box", edges.count() * amounts.count(),
          smallShlKeepsWord, [](uint64_t input) {
            Z av;
            edges.write(input / amounts.count(), av);
            long k = amounts[input % amounts.count()];
            prop::explain("amount %ld", k);
            Operand a(av), amount(k);
            return shiftsBy(a, amount);
          });
  run.property("every operation borrows its operands and returns one owned result", leaksResult,
               [](FuzzedDataProvider &p) {
                 uint64_t mask = prop::swarm(p, bigmodel::families);
                 Z av, bv, kv;
                 drawBig(p, mask, av, "a");
                 drawBig(p, mask, bv, "b");
                 drawShift(p, prop::pick(p, prop::swarm(p, shiftFamilies)), kv);
                 Operand a(av), b(bv), amount(kv);
                 uint64_t live = prop::held();
                 bool ok = ownership(a, b, amount);
                 if (prop::held() != live) {
                   prop::explain("live cells %llu -> %llu", static_cast<unsigned long long>(live),
                                 static_cast<unsigned long long>(prop::held()));
                   ok = false;
                 }
                 return ok;
               });
  run.property("div, mod: tryTopQuotient fast path (un == vn or vn + 1, all uLz)",
               topQuotientDropsEuclidAdjust, [](FuzzedDataProvider &p) {
                 static constexpr unsigned lzFams[] = {0, 1, 2, 3, 62, 63};
                 unsigned fam = prop::pick(p, prop::swarm(p, 6));
                 unsigned lz = fam == 3 ? p.ConsumeIntegralInRange<unsigned>(3, 61) : lzFams[fam];
                 size_t vn = p.ConsumeIntegralInRange<size_t>(2, 6);
                 size_t un = vn + p.ConsumeIntegralInRange<size_t>(0, 1);
                 Z u, v;
                 makeLimbsWithLz(u, un, lz, p.ConsumeIntegral<uint64_t>(), p.ConsumeIntegral<uint64_t>());
                 makeLimbsWithLz(v, vn, p.ConsumeIntegralInRange<unsigned>(un == vn ? lz : 0, 63),
                                 p.ConsumeIntegral<uint64_t>(), p.ConsumeIntegral<uint64_t>());
                 if (p.ConsumeBool()) mpz_neg(u, u);
                 if (p.ConsumeBool()) mpz_neg(v, v);
                 uint64_t live = prop::held();
                 Operand a(u), b(v);
                 return checkDivModExact(a, b) && prop::held() == live;
               });
  run.box("box: tryTopQuotient corners across uLz, un==vn / vn+1, and qLo==qHi / qLo+1==qHi",
          topBoxCount, topQuotientWrongExact, topQuotientBox);
  run.property("div, mod: wide operands past 64-limb Scratch spill and negative mpn_sub aliasing",
               scratchHeapSpillCorruptsMod, wideScratchAndAlias);
  run.box("box: to_double IEEE-754 overflow boundary around 2^1024 - 2^971 and bits > 1024",
          doubleBoundaryCount, toDoubleFiniteAtThreshold, toDoubleBoundaryBox);
  run.box("box: to_double sparse bignums past INT_MAX + 64 bits (no int shift wrap)",
          sparseDoubleCount, toDoubleShiftWraps, toDoubleSparseHugeBox);
  run.box("box: high-limb thresholds (32L..512L) mul, sqr, add, sub, div, mod vs GMP",
          highLimbThresholds.count(), highLimbCarryDrop, highLimbThresholdBox);
  run.box("box: 10^k +/- 1 decimal text, length, and from_str round-trip vs GMP (k=1..10000)",
          decPowers.count(), decPowerOffByOne, decPowerBoundaryBox);

  return run.finish();
}

int main(int argc, char **argv) { return prop::onRuntime(argc, argv, "bigs", properties); }