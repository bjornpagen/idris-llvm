// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// What `cast` from String reads in a string, read once: an integer
// literal's magnitude is computed as its digits are read, so no reader
// reads them again.
#include "Numerals/Numerals.h"

#include <stddef.h>
#include <stdint.h>

namespace {

using rt::numerals::Base;
using rt::numerals::Fits;

// The value of c as a digit, 0 to 15, or 16 for a character that is no
// digit of any base: a digit of a base exactly when it is below it.
unsigned digitOf(char c) {
  if (c >= '0' && c <= '9')
    return static_cast<unsigned>(c - '0');
  char lower = static_cast<char>(c | 0x20);
  if (lower >= 'a' && lower <= 'f')
    return static_cast<unsigned>(lower - 'a' + 10);
  return 16;
}

// An integer's magnitude as its digits are read: modulo 2^64, and whether
// a digit took it past a word.
struct Magnitude {
  uint64_t value = 0;
  Fits fits = Fits::Word;

  void push(unsigned digit, Base base) {
    bool beyond = __builtin_mul_overflow(value, static_cast<uint64_t>(base), &value);
    beyond |= __builtin_add_overflow(value, uint64_t{digit}, &value);
    if (beyond)
      fits = Fits::Beyond;
  }
};

// The end of the digits of `base` from `at`, each pushed onto `magnitude`.
size_t digitsFrom(const char *p, size_t n, size_t at, Base base, Magnitude &magnitude) {
  for (unsigned digit; at < n && (digit = digitOf(p[at])) < static_cast<unsigned>(base); ++at)
    magnitude.push(digit, base);
  return at;
}

// The end of the digit groups of `base` from `at`, digits that single
// underscores may separate; `grouped` is set when one does.
size_t groupsFrom(const char *p, size_t n, size_t at, Base base, Magnitude &magnitude,
                  bool &grouped) {
  size_t end = digitsFrom(p, n, at, base, magnitude);
  while (end > at && end + 1 < n && p[end] == '_' &&
         digitOf(p[end + 1]) < static_cast<unsigned>(base)) {
    grouped = true;
    end = digitsFrom(p, n, end + 1, base, magnitude);
  }
  return end;
}

// Whether the n bytes at p are `word`, in any case.
bool isWord(const char *p, size_t n, const char *word) {
  size_t i = 0;
  for (; i < n && word[i] != '\0'; ++i)
    if ((p[i] | 0x20) != word[i])
      return false;
  return i == n && word[i] == '\0';
}

// The base a prefix's letter after its 0 names: b, o, and x or X; false
// for any other letter, which names none.
bool prefixed(char letter, Base &base) {
  switch (letter) {
  case 'b':
    base = Base::Binary;
    return true;
  case 'o':
    base = Base::Octal;
    return true;
  case 'x':
  case 'X':
    base = Base::Hexadecimal;
    return true;
  default:
    return false;
  }
}

// The numeral an integer literal is, of its base, where its digits start,
// and its magnitude.
void integer(rt::numerals::Numeral &numeral, Base base, size_t digits, const Magnitude &magnitude) {
  numeral.kind = rt::numerals::Numeral::Integer;
  numeral.base = base;
  numeral.digits = digits;
  numeral.magnitude = magnitude.value;
  numeral.fits = magnitude.fits;
}

} // namespace

namespace rt::numerals {

// `cast` from String (idris_rt_str_to_int, idris_rt_str_to_double,
// idris_rt_big_from_str). Idris documents no syntax for it and its backends
// disagree, so the cast reads what Idris's own syntax writes: a literal of
// the target type, with an optional sign (`+` or `-`) before it, as the whole
// string. Any other string is 0, as a cast is total.
// - Every number type reads an integer literal: decimal digits, or 0b, 0o,
//   0x or 0X and digits of that base, in groups that single underscores may
//   separate (1_000). Its value is exact; an integer type takes it modulo
//   2^N, and Double the nearest double, as fromInteger does.
// - Double also reads a decimal literal, digits, a point and digits, with an
//   optional exponent (e, a sign, digits), and digits with an exponent and
//   no point, which is how a double's text is written when it has one
//   significant digit (1e21): the nearest double, ties to even, so every
//   text of a double reads back as it, as IEEE 754 requires of the two
//   conversions; an exponent out of range gives an infinity or a zero. It
//   reads inf, infinity and nan, in any case, as IEEE 754 spells the
//   infinities and NaN.
// So 12.7 is 0 as an Int, being no literal of one, and .5, 5., 1E3 and
// surrounding spaces are no number at all.
Numeral readNumeral(const char *p, size_t n) {
  Numeral numeral;
  size_t at = 0;
  if (n > 0 && (p[0] == '+' || p[0] == '-')) {
    numeral.sign = p[0] == '-' ? Sign::Minus : Sign::Plus;
    at = 1;
  }
  if (isWord(p + at, n - at, "inf") || isWord(p + at, n - at, "infinity")) {
    numeral.kind = Numeral::Infinity;
    return numeral;
  }
  if (isWord(p + at, n - at, "nan")) {
    numeral.kind = Numeral::NaN;
    return numeral;
  }
  bool grouped = false;
  Magnitude magnitude;
  if (Base base = Base::Decimal; n - at > 2 && p[at] == '0' && prefixed(p[at + 1], base)) {
    if (groupsFrom(p, n, at + 2, base, magnitude, grouped) == n)
      integer(numeral, base, at + 2, magnitude);
    return numeral;
  }
  size_t end = groupsFrom(p, n, at, Base::Decimal, magnitude, grouped);
  if (end == at)
    return numeral;
  if (end == n) {
    integer(numeral, Base::Decimal, at, magnitude);
    return numeral;
  }
  // A decimal literal: its digits ungrouped, then a point and digits, an
  // exponent, or both; a Double reads its value from its text whole.
  if (grouped)
    return numeral;
  Magnitude skipped;
  bool point = p[end] == '.';
  if (point) {
    size_t fraction = digitsFrom(p, n, end + 1, Base::Decimal, skipped);
    if (fraction == end + 1)
      return numeral;
    end = fraction;
  }
  if (end < n && p[end] == 'e') {
    size_t exponent = end + 1;
    if (exponent < n && (p[exponent] == '+' || p[exponent] == '-'))
      ++exponent;
    end = digitsFrom(p, n, exponent, Base::Decimal, skipped);
    if (end == exponent)
      return numeral;
  } else if (!point) {
    return numeral;
  }
  if (end == n)
    numeral.kind = Numeral::Decimal;
  return numeral;
}

} // namespace rt::numerals
