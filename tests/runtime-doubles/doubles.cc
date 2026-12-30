// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// IEEE 754 binary64 formatting, parsing, and truncation properties against GMP rationals.
#include "bigmodel.h"
#include "checked.h"
#include "prop.h"
#include "runtime.h"
#include "text.h"

#include <gmp.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

namespace {

using bigmodel::Q;
using bigmodel::Z;

constexpr unsigned significandBits = 52;
constexpr uint64_t significandMask = (uint64_t{1} << significandBits) - 1;
constexpr uint64_t exponentMask = 0x7FF;
constexpr uint64_t signBit = uint64_t{1} << 63;

uint64_t bitsOf(double x) { return __builtin_bit_cast(uint64_t, x); }
double doubleOf(uint64_t bits) { return __builtin_bit_cast(double, bits); }
uint64_t exponentOf(uint64_t bits) { return (bits >> significandBits) & exponentMask; }
bool negativeBit(double x) { return (bitsOf(x) & signBit) != 0; }
bool finiteNonzero(double x) {
  uint64_t bits = bitsOf(x);
  return exponentOf(bits) != exponentMask && (bits & ~signBit) != 0;
}

struct Binary { uint64_t significand; long scale; };
Binary binaryOf(double magnitude) {
  uint64_t bits = bitsOf(magnitude), field = exponentOf(bits);
  uint64_t hidden = field > 0 ? uint64_t{1} << significandBits : 0;
  return {(bits & significandMask) | hidden, static_cast<long>(field > 0 ? field : 1) - 1075};
}

struct Named {
  char text[64];
  explicit Named(double x) {
    snprintf(text, sizeof text, "%a (bits %016llx)", x, static_cast<unsigned long long>(bitsOf(x)));
  }
};

void powerOfTen(mpq_t out, long k) {
  mpz_ui_pow_ui(mpq_numref(out), 10, static_cast<unsigned long>(k < 0 ? -k : k));
  mpz_set_ui(mpq_denref(out), 1);
  if (k < 0) mpq_inv(out, out);
}

long decade(const mpq_t v, long estimate) {
  Q p;
  long m = estimate;
  for (powerOfTen(p, m); mpq_cmp(v, p) < 0; powerOfTen(p, m)) --m;
  for (powerOfTen(p, m + 1); mpq_cmp(v, p) >= 0; powerOfTen(p, m + 1)) ++m;
  return m;
}

void multipleOf(mpq_t out, const mpq_t v, const mpq_t s, bool ceil) {
  Z n;
  mpq_div(out, v, s);
  (ceil ? mpz_cdiv_q : mpz_fdiv_q)(n, mpq_numref(out), mpq_denref(out));
  mpq_set_z(out, n);
  mpq_mul(out, out, s);
}

// Reals rounding to finite magnitude under IEEE 754 round-to-nearest-ties-to-even.
struct Interval {
  Q lo, hi;
  bool even;
  explicit Interval(double magnitude) {
    even = (bitsOf(magnitude) & 1) == 0;
    Q x, step;
    mpq_set_d(x, magnitude);
    mpq_set_d(lo, nextafter(magnitude, 0.0));
    mpq_add(lo, lo, x);
    mpq_div_2exp(lo, lo, 1);
    mpq_set_d(step, ldexp(1.0, static_cast<int>(binaryOf(magnitude).scale)));
    mpq_div_2exp(step, step, 1);
    mpq_add(hi, x, step);
  }
  bool contains(const mpq_t v) const {
    int low = mpq_cmp(v, lo), high = mpq_cmp(v, hi);
    return (low > 0 || (low == 0 && even)) && (high < 0 || (high == 0 && even));
  }
};

constexpr size_t longestText = 24;
struct Decimal {
  bool negative = false;
  char digits[longestText + 1] = {};
  size_t length = 0;
  long exponent = 0;
};

bool isDigit(char c) { return c >= '0' && c <= '9'; }

bool readDecimal(const char *t, size_t n, Decimal &d) {
  if (n > longestText) return false;
  size_t i = 0, count = 0;
  d.negative = n > 0 && t[0] == '-';
  if (d.negative) ++i;
  char all[longestText];
  while (i < n && isDigit(t[i])) all[count++] = t[i++];
  size_t point = count;
  if (point == 0) return false;
  if (i < n && t[i] == '.') {
    ++i;
    while (i < n && isDigit(t[i])) all[count++] = t[i++];
    if (count == point) return false;
  }
  bool scientific = i < n && t[i] == 'e';
  long written = 0;
  if (scientific) {
    ++i;
    bool negExp = i < n && t[i] == '-';
    if (negExp) ++i;
    size_t start = i;
    while (i < n && isDigit(t[i]) && i - start < 3) written = 10 * written + (t[i++] - '0');
    if (i == start) return false;
    if (negExp) written = -written;
  }
  if (i != n) return false;
  size_t first = 0;
  while (first < count && all[first] == '0') ++first;
  if (first == count) return false;
  size_t end = count;
  while (!scientific && all[end - 1] == '0') --end;
  d.length = end - first;
  memcpy(d.digits, all + first, d.length);
  d.digits[d.length] = '\0';
  d.exponent = written + static_cast<long>(point) - 1 - static_cast<long>(first);
  return true;
}

size_t layout(const Decimal &d, char *out, long top = 9) {
  size_t at = 0;
  if (d.negative) out[at++] = '-';
  long e = d.exponent;
  if (e >= -3 && e <= top) {
    if (e >= 0) {
      auto whole = static_cast<size_t>(e) + 1;
      for (size_t k = 0; k < whole; ++k) out[at++] = k < d.length ? d.digits[k] : '0';
      out[at++] = '.';
      for (size_t k = whole; k < d.length; ++k) out[at++] = d.digits[k];
      if (d.length <= whole) out[at++] = '0';
    } else {
      out[at++] = '0';
      out[at++] = '.';
      for (long k = 0; k < -e - 1; ++k) out[at++] = '0';
      for (size_t k = 0; k < d.length; ++k) out[at++] = d.digits[k];
    }
  } else {
    out[at++] = d.digits[0];
    if (d.length > 1) {
      out[at++] = '.';
      for (size_t k = 1; k < d.length; ++k) out[at++] = d.digits[k];
    }
    at += static_cast<size_t>(snprintf(out + at, 64 - at, "e%ld", e));
  }
  return at;
}

const char *wordFor(double x) {
  if (x != x) return "nan";
  if (x == 0.0) return negativeBit(x) ? "-0.0" : "0.0";
  return negativeBit(x) ? "-inf" : "inf";
}

constexpr prop::Mutant dropsDigit{"writes the shortest text's last digit dropped"};
constexpr prop::Mutant seventeenDigits{"writes 17 significant digits, as %.17g does"};
constexpr prop::Mutant otherNeighbour{"writes the other text of as many digits that reads back, where there is one"};
constexpr prop::Mutant scientificAt1e9{"turns to the scientific form at 1e9, not 1e10"};
constexpr prop::Mutant truncatesAt19{"reads a decimal text's digits past the 19th significant one as zeros"};
constexpr prop::Mutant literalModulo{"reads an integer literal modulo 2^64"};
constexpr prop::Mutant lowercaseWords{"reads inf, infinity and nan in lower case only, else 0.0"};
constexpr prop::Mutant leadingPoint{"reads a text that starts at its point, such as .5, as strtod does"};
constexpr prop::Mutant sixteenDigits{"writes 16 significant digits, as %.16g does"};
constexpr prop::Mutant saturates{"gives to_int of a double past the int64 range as -2^63, as x86's conversion does"};
constexpr prop::Mutant subnormalsAsZero{"writes a subnormal as a zero"};
constexpr prop::Mutant extraCell{"has a Double's text make a cell besides its string"};

void printfDigits(double x, int n, Decimal &d) {
  char text[64];
  snprintf(text, sizeof text, "%.*e", n - 1, fabs(x));
  d.negative = negativeBit(x);
  d.length = 0;
  const char *at = text;
  for (; *at != 'e'; ++at)
    if (isDigit(*at)) d.digits[d.length++] = *at;
  d.exponent = strtol(at + 1, nullptr, 10);
  while (d.length > 1 && d.digits[d.length - 1] == '0') --d.length;
  d.digits[d.length] = '\0';
}

void decimalValue(const char *digits, long scaleExp, mpq_t out) {
  Q scale;
  mpz_set_str(mpq_numref(out), digits, 10);
  mpz_set_ui(mpq_denref(out), 1);
  powerOfTen(scale, scaleExp);
  mpq_mul(out, out, scale);
}

bool otherOfAsMany(double magnitude, Decimal &d) {
  Interval interval(magnitude);
  for (int delta : {1, -1}) {
    Decimal c = d;
    char &last = c.digits[c.length - 1];
    if ((delta > 0 && last == '9') || (delta < 0 && last == (c.length == 1 ? '1' : '0'))) continue;
    last = static_cast<char>(last + delta);
    Q v;
    decimalValue(c.digits, c.exponent - static_cast<long>(c.length) + 1, v);
    if (interval.contains(v)) { d = c; return true; }
  }
  return false;
}

const idris_rt_str *showOf(double x) {
  if (exponentOf(bitsOf(x)) == 0 && finiteNonzero(x) && prop::planted(subnormalsAsZero))
    return prop_text_f64(negativeBit(x) ? -0.0 : 0.0);
  const idris_rt_str *shown = prop_text_f64(x);
  Decimal d;
  if (!finiteNonzero(x) || !readDecimal(idris_rt_str_bytes(shown), shown->bytes, d)) return shown;
  long top = 9;
  bool changed = true;
  if (d.length > 1 && prop::planted(dropsDigit)) d.digits[--d.length] = '\0';
  else if (prop::planted(seventeenDigits)) printfDigits(x, 17, d);
  else if (prop::planted(sixteenDigits)) printfDigits(x, 16, d);
  else if (d.exponent == 9 && prop::planted(scientificAt1e9)) top = 8;
  else changed = prop::planted(otherNeighbour) && otherOfAsMany(fabs(x), d);
  if (!changed) return shown;
  prop_drop_cell(shown);
  char text[64];
  return idris_rt_str_from_utf8(text, layout(d, text, top));
}

struct Reading {
  double x;
  const prop::Str &shown;
  const Decimal &decimal;
  Interval interval;
  Q magnitude, value;
  Reading(double x, const prop::Str &shown, const Decimal &decimal)
      : x(x), shown(shown), decimal(decimal), interval(fabs(x)) {
    mpq_set_d(magnitude, fabs(x));
    decimalValue(decimal.digits, decimal.exponent - static_cast<long>(decimal.length) + 1, value);
  }
  long lowDecade() const { return decade(interval.lo, decimal.exponent); }
  long highDecade() const { return decade(interval.hi, decimal.exponent); }
  void explainText() const {
    prop::explain("%s: str_put_f64 wrote \"%.*s\"", Named(x).text, static_cast<int>(shown.length()), shown.bytes());
  }
};

template <typename Check> bool ofDigits(double x, Check check) {
  if (!finiteNonzero(x)) return true;
  prop::Str shown(showOf(x));
  Decimal decimal;
  if (!readDecimal(shown.bytes(), shown.length(), decimal)) {
    prop::explain("%s: str_put_f64 wrote \"%.*s\", not decimal", Named(x).text,
                  static_cast<int>(shown.length() < 64 ? shown.length() : 64), shown.bytes());
    return false;
  }
  return check(Reading(x, shown, decimal));
}

void explainMultiple(const char *what, const mpq_t v, long t) {
  Q s, q;
  powerOfTen(s, t);
  mpq_div(q, v, s);
  char digits[400];
  if (mpz_sizeinbase(mpq_numref(q), 10) + 2 <= sizeof digits)
    prop::explain("%s %se%ld", what, mpz_get_str(digits, 10, mpq_numref(q)), t);
}

bool readsBack(double x) {
  return ofDigits(x, [](const Reading &r) {
    bool holds = r.decimal.negative == negativeBit(r.x) && r.interval.contains(r.value);
    if (!holds) { r.explainText(); prop::explain("value does not round to double"); }
    return holds;
  });
}

template <typename Visit> bool scanCandidates(const Reading &r, long n, const mpq_t startFrom, bool ceil, Visit visit) {
  for (long m : {r.lowDecade(), r.highDecade()}) {
    Q s, c, top;
    powerOfTen(s, m - n + 1);
    powerOfTen(top, m + 1);
    multipleOf(c, startFrom, s, ceil);
    for (int step = 0; step < 2 && mpq_cmp(c, top) < 0; ++step, mpq_add(c, c, s))
      if (!visit(c, m - n + 1)) return false;
  }
  return true;
}

bool noShorter(double x) {
  return ofDigits(x, [](const Reading &r) {
    auto k = static_cast<long>(r.decimal.length) - 1;
    if (k == 0) return true;
    return scanCandidates(r, k, r.interval.lo, true, [&](const mpq_t v, long place) {
      if (!r.interval.contains(v)) return true;
      r.explainText();
      explainMultiple("shorter text reads back:", v, place);
      return false;
    });
  });
}

bool nearestOfShortest(double x) {
  return ofDigits(x, [](const Reading &r) {
    bool even = (r.decimal.digits[r.decimal.length - 1] - '0') % 2 == 0;
    Q gap;
    mpq_sub(gap, r.value, r.magnitude);
    mpq_abs(gap, gap);
    return scanCandidates(r, static_cast<long>(r.decimal.length), r.magnitude, false, [&](const mpq_t v, long place) {
      if (!r.interval.contains(v) || mpq_equal(v, r.value)) return true;
      Q other;
      mpq_sub(other, v, r.magnitude);
      mpq_abs(other, other);
      int order = mpq_cmp(other, gap);
      if (order > 0 || (order == 0 && even)) return true;
      r.explainText();
      explainMultiple(order < 0 ? "nearer text:" : "as near, even last digit:", v, place);
      return false;
    });
  });
}

bool inLayout(double x) {
  prop::Str shown(showOf(x));
  if (!finiteNonzero(x)) {
    const char *word = wordFor(x);
    bool holds = shown.length() == strlen(word) && memcmp(shown.bytes(), word, shown.length()) == 0;
    if (!holds)
      prop::explain("%s: str_put_f64 wrote \"%.*s\", not \"%s\"", Named(x).text,
                    static_cast<int>(shown.length() < 64 ? shown.length() : 64), shown.bytes(), word);
    return holds;
  }
  Decimal d;
  char again[64];
  bool holds = readDecimal(shown.bytes(), shown.length(), d) && d.negative == negativeBit(x);
  size_t n = holds ? layout(d, again) : 0;
  holds = holds && n == shown.length() && memcmp(again, shown.bytes(), n) == 0;
  if (!holds)
    prop::explain("%s: str_put_f64 wrote \"%.*s\", layout writes \"%.*s\"", Named(x).text,
                  static_cast<int>(shown.length() < 64 ? shown.length() : 64), shown.bytes(), static_cast<int>(n),
                  again);
  return holds;
}

double readByRuntime(const char *text, size_t n) {
  prop::Str s(idris_rt_str_from_utf8(text, n));
  return idris_rt_str_to_double(s.get());
}

bool same(double a, double b) { return bitsOf(a) == bitsOf(b) || (a != a && b != b); }

bool roundTrips(double x) {
  prop::Str shown(showOf(x));
  double back = readByRuntime(shown.bytes(), shown.length());
  if (!same(back, x))
    prop::explain("%s: \"%.*s\" -> %s", Named(x).text, static_cast<int>(shown.length()), shown.bytes(),
                  Named(back).text);
  return same(back, x);
}

bool truncates(double x) {
  if (exponentOf(bitsOf(x)) == exponentMask) return true;
  Z t;
  mpz_set_d(t, x);
  mpz_fdiv_r_2exp(t, t, 64);
  auto want = static_cast<int64_t>(static_cast<uint64_t>(mpz_get_ui(t)));
  int64_t got = idris_rt_to_int(x);
  if (fabs(x) >= 0x1p63 && prop::planted(saturates)) got = INT64_MIN;
  if (got != want)
    prop::explain("%s: to_int gave %lld, not %lld", Named(x).text, static_cast<long long>(got),
                  static_cast<long long>(want));
  return got == want;
}

double nearAnchor(FuzzedDataProvider &p, const double *anchors, size_t count) {
  double x = anchors[p.ConsumeIntegralInRange<size_t>(0, count - 1)];
  unsigned steps = p.ConsumeIntegralInRange<unsigned>(0, 4);
  double toward = p.ConsumeBool() ? INFINITY : 0.0;
  for (unsigned k = 0; k < steps; ++k) x = nextafter(x, toward);
  return x;
}

using DrawDouble = double (*)(FuzzedDataProvider &);
constexpr DrawDouble doubleFamilies[] = {
    [](FuzzedDataProvider &p) {
      return p.ConsumeBool() ? p.ConsumeIntegralInRange<int>(0, 63) / 8.0
                             : static_cast<double>(p.ConsumeIntegralInRange<int>(0, 1000));
    },
    [](FuzzedDataProvider &p) { return doubleOf(p.ConsumeIntegral<uint64_t>() & ~signBit); },
    [](FuzzedDataProvider &p) {
      return doubleOf(p.ConsumeIntegralInRange<uint64_t>(973, 1072) << significandBits |
                      (p.ConsumeIntegral<uint64_t>() & significandMask));
    },
    [](FuzzedDataProvider &p) {
      return doubleOf((p.ConsumeIntegral<uint64_t>() & significandMask) >>
                      p.ConsumeIntegralInRange<unsigned>(0, significandBits - 1));
    },
    [](FuzzedDataProvider &p) {
      unsigned bits = p.ConsumeIntegralInRange<unsigned>(1, significandBits + 1);
      uint64_t m = p.ConsumeIntegral<uint64_t>() >> (64 - bits) | 1;
      return ldexp(static_cast<double>(m), -p.ConsumeIntegralInRange<int>(1, 1074));
    },
    [](FuzzedDataProvider &p) {
      uint64_t t = (uint64_t{1} << 50) + p.ConsumeIntegralInRange<uint64_t>(0, (uint64_t{1} << 50) - 1);
      return static_cast<double>(t) + 0.25;
    },
    [](FuzzedDataProvider &p) {
      uint64_t m = 10 * p.ConsumeIntegralInRange<uint64_t>(0, 99999999) + 5;
      int most = p.ConsumeIntegralInRange<int>(0, 22), k = 0;
      for (; k < most && m * 5 < uint64_t{1} << (significandBits + 1); ++k) m *= 5;
      return ldexp(static_cast<double>(m), k);
    },
    [](FuzzedDataProvider &p) {
      static constexpr double a[] = {1e-3, 1e10, 1e21, 1e-5, 1e-4, 1e-2, 1e-1, 1e0, 1e1, 1e2,
                                     1e3,  1e4,  1e5,  1e6,  1e7,  1e8,  1e9,  1e11, 1e12};
      return nearAnchor(p, a, sizeof a / sizeof a[0]);
    },
    [](FuzzedDataProvider &p) {
      const double a[] = {doubleOf(1), doubleOf(significandMask), doubleOf(significandMask + 1),
                          doubleOf((exponentMask - 1) << significandBits | significandMask)};
      return nearAnchor(p, a, sizeof a / sizeof a[0]);
    },
    [](FuzzedDataProvider &p) {
      static constexpr uint64_t a[] = {0, exponentMask << significandBits, 0x7FF8000000000000u,
                                       0x7FF0000000000001u, 0x7FF4000000000000u, 0x7FFFFFFFFFFFFFFFu};
      return doubleOf(p.PickValueInArray(a));
    },
    [](FuzzedDataProvider &p) {
      static constexpr double a[] = {0x1p52, 0x1p53, 0x1p62, 0x1p63, 0x1p64, 0x1p116, 0x1p117};
      return nearAnchor(p, a, sizeof a / sizeof a[0]);
    },
};
constexpr unsigned doubleFamilyCount = sizeof doubleFamilies / sizeof doubleFamilies[0];

double drawDouble(FuzzedDataProvider &p, uint64_t mask) {
  bool neg = p.ConsumeBool();
  return doubleOf(bitsOf(doubleFamilies[prop::pick(p, mask)](p)) | (neg ? signBit : 0));
}

template <typename Check> bool eachDouble(FuzzedDataProvider &p, Check check) {
  uint64_t mask = prop::swarm(p, doubleFamilyCount);
  for (size_t n = 0; n < prop::caseBytes; ++n) {
    if (!check(drawDouble(p, mask))) return false;
    if (p.remaining_bytes() == 0) break;
  }
  return true;
}

char drawSign(FuzzedDataProvider &p) {
  static constexpr char signs[] = {'\0', '+', '-'};
  return p.PickValueInArray(signs);
}

constexpr size_t decimalRoom = 1 + 2 + 1075 + 2;
struct DecimalText {
  char text[decimalRoom], digits[decimalRoom];
  size_t length = 0, digitCount = 0;
  long scale = 0;
  bool negative = false;
  void put(char c) { text[length++] = c; }
  void digit(char c) { put(c); digits[digitCount++] = c; }
  void sign(char s) { negative = s == '-'; if (s != '\0') put(s); }
  void end() { text[length] = '\0'; digits[digitCount] = '\0'; }
};

constexpr size_t mostDigits = 40;
void digitRun(FuzzedDataProvider &p, DecimalText &t, size_t most) {
  for (size_t k = p.ConsumeIntegralInRange<size_t>(1, most); k > 0; --k)
    t.digit(p.ConsumeIntegralInRange<char>('0', '9'));
}
void pointed(FuzzedDataProvider &p, DecimalText &t) {
  digitRun(p, t, mostDigits / 2);
  t.put('.');
  size_t before = t.digitCount;
  digitRun(p, t, mostDigits / 2);
  t.scale -= static_cast<long>(t.digitCount - before);
}
void exponent(FuzzedDataProvider &p, DecimalText &t) {
  t.put('e');
  char s = drawSign(p);
  if (s != '\0') t.put(s);
  long e = p.ConsumeIntegralInRange<long>(0, 400);
  t.length += static_cast<size_t>(snprintf(t.text + t.length, decimalRoom - t.length, "%ld", e));
  t.scale += s == '-' ? -e : e;
}
void midpoint(FuzzedDataProvider &p, DecimalText &t, bool appended, long delta) {
  uint64_t field = p.ConsumeIntegralInRange<uint64_t>(0, exponentMask - 1);
  Binary y = binaryOf(doubleOf(field << significandBits | (p.ConsumeIntegral<uint64_t>() & significandMask)));
  long j = 1 - y.scale, f = j > 1 ? j : 1;
  Z digits, five;
  mpz_set_ui(digits, 2 * y.significand + 1);
  mpz_mul_2exp(digits, digits, static_cast<mp_bitcnt_t>(f - j));
  mpz_ui_pow_ui(five, 5, static_cast<unsigned long>(f));
  mpz_mul(digits, digits, five);
  if (appended) { mpz_mul_ui(digits, digits, 10); ++f; }
  if (delta >= 0) mpz_add_ui(digits, digits, static_cast<unsigned long>(delta));
  else mpz_sub_ui(digits, digits, static_cast<unsigned long>(-delta));
  char buf[decimalRoom];
  mpz_get_str(buf, 10, digits);
  auto n = static_cast<long>(strlen(buf)), total = n > f ? n : f + 1;
  for (long k = 0; k < total; ++k) {
    if (k == total - f) t.put('.');
    t.digit(k < total - n ? '0' : buf[k - (total - n)]);
  }
  t.scale = -f;
}

using WriteText = void (*)(FuzzedDataProvider &, DecimalText &);
constexpr WriteText textFamilies[] = {
    [](FuzzedDataProvider &p, DecimalText &t) { pointed(p, t); },
    [](FuzzedDataProvider &p, DecimalText &t) { pointed(p, t); exponent(p, t); },
    [](FuzzedDataProvider &p, DecimalText &t) { digitRun(p, t, mostDigits); exponent(p, t); },
    [](FuzzedDataProvider &p, DecimalText &t) { midpoint(p, t, false, 0); },
    [](FuzzedDataProvider &p, DecimalText &t) { midpoint(p, t, true, 1); },
    [](FuzzedDataProvider &p, DecimalText &t) { midpoint(p, t, false, -1); },
};
constexpr unsigned textFamilyCount = sizeof textFamilies / sizeof textFamilies[0];

bool readsAsStrtod(const DecimalText &t) {
  double want = strtod(t.text, nullptr), got = readByRuntime(t.text, t.length);
  char cut[decimalRoom];
  memcpy(cut, t.text, t.length + 1);
  size_t sig = 0;
  bool expPart = false;
  for (size_t k = 0; k < t.length; ++k) {
    expPart |= cut[k] == 'e';
    if (expPart || !isDigit(cut[k]) || (sig == 0 && cut[k] == '0')) continue;
    if (++sig > 19) cut[k] = '0';
  }
  if (sig > 19 && prop::planted(truncatesAt19)) got = strtod(cut, nullptr);
  if (bitsOf(got) != bitsOf(want))
    prop::explain("\"%.200s\"%s: strtod %s, str_to_double %s", t.text, t.length > 200 ? "..." : "",
                  Named(want).text, Named(got).text);
  return bitsOf(got) == bitsOf(want);
}

constexpr long largestPower = 1100;
using DrawMag = void (*)(FuzzedDataProvider &, mpz_t);
constexpr DrawMag magnitudeFamilies[] = {
    [](FuzzedDataProvider &p, mpz_t v) { mpz_set_ui(v, p.ConsumeIntegral<uint64_t>()); },
    [](FuzzedDataProvider &p, mpz_t v) {
      mpz_set_ui(v, (uint64_t{1} << (significandBits + 1)) - 4 + p.ConsumeIntegralInRange<uint64_t>(0, 8));
    },
    [](FuzzedDataProvider &p, mpz_t v) {
      mpz_set_ui(v, 0);
      mpz_setbit(v, static_cast<mp_bitcnt_t>(p.ConsumeIntegralInRange<long>(0, largestPower - 1)));
      if (p.ConsumeBool()) mpz_sub_ui(v, v, 1); else mpz_add_ui(v, v, 1);
    },
};
constexpr unsigned magnitudeFamilyCount = sizeof magnitudeFamilies / sizeof magnitudeFamilies[0];

constexpr size_t literalRoom = 1 + 2 + 2 * static_cast<size_t>(largestPower) + 1;
struct IntegerLiteral { char text[literalRoom], decimal[literalRoom]; size_t length = 0; };

void drawLiteral(FuzzedDataProvider &p, uint64_t mask, IntegerLiteral &out) {
  static constexpr struct { const char *prefix; int base; } bases[] = {
      {"", 10}, {"0b", 2}, {"0o", 8}, {"0x", 16}, {"0X", 16}};
  Z v;
  magnitudeFamilies[prop::pick(p, mask)](p, v);
  const auto &base = p.PickValueInArray(bases);
  char sign = drawSign(p), digits[literalRoom];
  mpz_get_str(digits, base.base, v);
  size_t n = strlen(digits), width = p.ConsumeIntegralInRange<size_t>(0, n - 1);
  out.length = 0;
  if (sign != '\0') out.text[out.length++] = sign;
  for (const char *c = base.prefix; *c != '\0'; ++c) out.text[out.length++] = *c;
  for (size_t k = 0; k < n; ++k) {
    if (width > 0 && k > 0 && (n - k) % width == 0) out.text[out.length++] = '_';
    out.text[out.length++] = (digits[k] >= 'a' && p.ConsumeBool()) ? static_cast<char>(digits[k] - 'a' + 'A') : digits[k];
  }
  out.text[out.length] = '\0';
  if (sign == '-') mpz_neg(v, v);
  mpz_get_str(out.decimal, 10, v);
}

constexpr uint64_t edgeSignificands[] = {0, 1, 2, 3, (uint64_t{1} << 51) - 1, uint64_t{1} << 51,
                                         (uint64_t{1} << 51) + 1, (uint64_t{1} << 52) - 2, (uint64_t{1} << 52) - 1};
bool everyShowProperty(uint64_t field) {
  for (uint64_t sign : {uint64_t{0}, signBit})
    for (uint64_t sig : edgeSignificands) {
      double x = doubleOf(sign | field << significandBits | sig);
      if (!(readsBack(x) && noShorter(x) && nearestOfShortest(x) && inLayout(x) && roundTrips(x)))
        return false;
    }
  return true;
}

bool textMakesNoCell(double x) {
  uint64_t before = prop::held();
  const idris_rt_str *s = prop_text_f64(x);
  uint64_t made = prop::held() - before + (prop::planted(extraCell) ? 1 : 0);
  prop_drop_cell(s);
  bool released = prop::held() == before;
  if (!(made == 1 && released))
    prop::explain("%s: made %llu cells, %s", Named(x).text, static_cast<unsigned long long>(made),
                  released ? "released" : "leaked");
  return made == 1 && released;
}

bool readBorrows(const char *text, size_t n) {
  prop::Str s(idris_rt_str_from_utf8(text, n));
  uint32_t count = s.get()->header.count;
  uint64_t before = prop::held();
  idris_rt_str_to_double(s.get());
  bool holds = s.get()->header.count == count && prop::held() == before;
  if (!holds)
    prop::explain("str_to_double borrowed check failed for \"%.*s\"", static_cast<int>(n < 64 ? n : 64), text);
  return holds;
}

} // namespace

static int properties(int argc, char **argv) {
  prop::Run run(argc, argv);

  run.property("str_put_f64: reads back as the double", dropsDigit,
               [](FuzzedDataProvider &p) { return eachDouble(p, readsBack); });
  run.property("str_put_f64: no shorter text reads back", seventeenDigits,
               [](FuzzedDataProvider &p) { return eachDouble(p, noShorter); });
  run.property("str_put_f64: the nearest of the shortest, ties to the even digit", otherNeighbour,
               [](FuzzedDataProvider &p) { return eachDouble(p, nearestOfShortest); });
  run.property("str_put_f64: the runtime's layout", scientificAt1e9,
               [](FuzzedDataProvider &p) { return eachDouble(p, inLayout); });

  run.property("str_to_double: strtod's double for every decimal text", truncatesAt19,
               [](FuzzedDataProvider &p) {
                 uint64_t mask = prop::swarm(p, textFamilyCount);
                 do {
                   DecimalText t;
                   t.sign(drawSign(p));
                   textFamilies[prop::pick(p, mask)](p, t);
                   t.end();
                   if (!readsAsStrtod(t)) return false;
                 } while (p.remaining_bytes() > 0);
                 return true;
               });

  run.property("str_to_double: integer literals of every base read as the nearest double", literalModulo,
               [](FuzzedDataProvider &p) {
                 uint64_t mask = prop::swarm(p, magnitudeFamilyCount);
                 do {
                   IntegerLiteral l;
                   drawLiteral(p, mask, l);
                   double want = strtod(l.decimal, nullptr), got = readByRuntime(l.text, l.length);
                   if (prop::planted(literalModulo)) {
                     Z v;
                     mpz_set_str(v, l.decimal + 1, 10);
                     mpz_fdiv_r_2exp(v, v, 64);
                     double low = static_cast<double>(static_cast<uint64_t>(mpz_get_ui(v)));
                     got = l.text[0] == '-' ? -low : low;
                   }
                   if (bitsOf(got) != bitsOf(want)) {
                     prop::explain("\"%.200s\": %s vs %s", l.text, Named(got).text, Named(want).text);
                     return false;
                   }
                 } while (p.remaining_bytes() > 0);
                 return true;
               });

  run.property("str_to_double: inf, infinity and nan in any case, signed", lowercaseWords,
               [](FuzzedDataProvider &p) {
                 static constexpr struct { const char *text; bool nan; } words[] = {
                     {"inf", false}, {"infinity", false}, {"nan", true}};
                 do {
                   const auto &word = p.PickValueInArray(words);
                   char sign = drawSign(p), text[16];
                   size_t n = 0;
                   if (sign != '\0') text[n++] = sign;
                   bool upper = false;
                   for (const char *c = word.text; *c != '\0'; ++c) {
                     bool letter = p.ConsumeBool();
                     upper |= letter;
                     text[n++] = letter ? static_cast<char>(*c - 'a' + 'A') : *c;
                   }
                   double got = readByRuntime(text, n);
                   if (upper && prop::planted(lowercaseWords)) got = 0.0;
                   double inf = sign == '-' ? -INFINITY : INFINITY;
                   if (word.nan ? got == got : bitsOf(got) != bitsOf(inf)) {
                     prop::explain("\"%.*s\": %s", static_cast<int>(n), text, Named(got).text);
                     return false;
                   }
                 } while (p.remaining_bytes() > 0);
                 return true;
               });

  run.property("str_to_double: every named malformed text reads as 0.0", leadingPoint,
               [](FuzzedDataProvider &p) {
                 static constexpr const char *malformed[] = {
                     ".#", "#.", "#.e#", "#E#", "#.#e", "#_#.#", "#d#", "#/#", " #", "# ", "0x#p#", "+inf.0", "nan(#)", ""};
                 do {
                   char text[16];
                   size_t n = 0;
                   for (const char *c = p.PickValueInArray(malformed); *c != '\0'; ++c)
                     text[n++] = *c == '#' ? p.ConsumeIntegralInRange<char>('0', '9') : *c;
                   double got = readByRuntime(text, n);
                   if (n > 0 && text[0] == '.' && prop::planted(leadingPoint)) {
                     text[n] = '\0';
                     got = strtod(text, nullptr);
                   }
                   if (bitsOf(got) != 0) {
                     prop::explain("\"%.*s\": %s, not 0.0", static_cast<int>(n), text, Named(got).text);
                     return false;
                   }
                 } while (p.remaining_bytes() > 0);
                 return true;
               });

  run.property("round trip: str_to_double of str_put_f64", sixteenDigits,
               [](FuzzedDataProvider &p) { return eachDouble(p, roundTrips); });
  run.property("to_int: truncated toward zero, modulo 2^64", saturates,
               [](FuzzedDataProvider &p) { return eachDouble(p, truncates); });
  run.box("box: every exponent with the edge significands", exponentMask + 1, subnormalsAsZero, everyShowProperty);

  run.property("every operation borrows its argument and returns one owned result", extraCell,
               [](FuzzedDataProvider &p) {
                 uint64_t mask = prop::swarm(p, doubleFamilyCount), literals = prop::swarm(p, magnitudeFamilyCount);
                 do {
                   double x = drawDouble(p, mask);
                   prop::Str shown(showOf(x));
                   IntegerLiteral l;
                   drawLiteral(p, literals, l);
                   if (!(textMakesNoCell(x) && readBorrows(shown.bytes(), shown.length()) && readBorrows(l.text, l.length)))
                     return false;
                 } while (p.remaining_bytes() > 0);
                 return true;
               });

  return run.finish();
}

int main(int argc, char **argv) { return prop::onRuntime(argc, argv, "doubles", properties); }