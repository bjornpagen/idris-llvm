// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// rt::numerals: `cast` from String, read once for every number type: what
// it reads in a string is readNumeral's (Reading.cpp), which keeps what it
// learned as it read: an integer literal's value modulo 2^64, and whether
// that is all of it. rt::big reads an Integer's value and rt::doubles a
// Double's.
#pragma once

#include <stddef.h>
#include <stdint.h>

namespace rt::numerals {

// The sign a number is written with: Plus with none or `+`, Minus with `-`.
enum class Sign : unsigned char { Plus, Minus };

// The base an integer literal's digits are in, as its prefix says (none,
// 0b, 0o, 0x or 0X), each case its base.
enum class Base : unsigned char { Binary = 2, Octal = 8, Decimal = 10, Hexadecimal = 16 };

// Whether an integer literal's magnitude fits a 64-bit word, so that its
// value modulo 2^64 is all of it, or lies beyond one.
enum class Fits : unsigned char { Word, Beyond };

// What `cast` from String reads in a string: an integer literal, which
// every number type reads; a decimal literal, infinity or NaN, which Double
// reads too; or no number. An integer literal's base, where its digits
// start, its magnitude modulo 2^64 and whether that is all of it are read
// with it, in the one pass over its digits; they say nothing of any other
// kind.
struct Numeral {
  enum Kind { None, Integer, Decimal, Infinity, NaN };
  Kind kind = None;
  Sign sign = Sign::Plus;
  Base base = Base::Decimal;
  size_t digits = 0;
  uint64_t magnitude = 0;
  Fits fits = Fits::Word;

  // A magnitude with the numeral's sign: 0 - x under `-`, which wraps an
  // unsigned magnitude modulo 2^64 and makes no negative zero of a Double,
  // as an integer has none.
  template <class T>
  T withSign(T x) const {
    return sign == Sign::Minus ? T{} - x : x;
  }
};

// What the n bytes at p are, read whole (Reading.cpp).
Numeral readNumeral(const char *p, size_t n);

} // namespace rt::numerals
