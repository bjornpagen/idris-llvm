// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// rt::strings: strings, UTF-8 bytes with their scalar count, over simdutf
// (Strings/Simd.h), and the text of integers and scalars. A string is one cell, header,
// lengths and bytes together, so freeing it is freeing the cell. What every
// string operation and the output path call per character or per digit is
// inline here.
#pragma once

#include "Numeric/Inline.h"
#include "Numeric/Word.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>
#include <string.h>

namespace rt::strings {

// The one empty string, persistent: the result of every operation whose
// result is empty, newString's for no bytes, never written. Its info is
// every string's, untagged, since its lengths say all there is.
inline constexpr idris_rt_str emptyString{{IDRIS_RT_START_UNCOUNTED, IDRIS_RT_INFO_UNTAGGED}, 0, 0};

// Every byte ASCII. A scalar takes one byte exactly when it is ASCII, so the
// lengths say it, and say it of every string, a slice included.
[[gnu::always_inline]] inline bool isAscii(const idris_rt_str *s) { return s->bytes == s->scalars; }

// Where a string's bytes go, after its lengths in the same cell.
inline char *mutableBytes(idris_rt_str *s) { return reinterpret_cast<char *>(s + 1); }

// Two of the three destinations of a piece's text, which a formatter hands
// its text to: its bytes counted, or its bytes written into a string being
// built at an offset, giving the next; the third is standard output
// (rt::io::putOutput).
struct CountBytes {
  int64_t operator()(const char *, size_t n) const { return static_cast<int64_t>(n); }
};
struct WriteAt {
  idris_rt_str *s;
  int64_t at;
  int64_t operator()(const char *text, size_t n) const {
    if (n != 0)
      memcpy(mutableBytes(s) + at, text, n);
    return at + static_cast<int64_t>(n);
  }
};

// A string of `bytes` bytes that the caller fills, with its scalar count
// (Making.cpp): a new one, or for no bytes the empty one, which a fill of no
// bytes leaves unwritten.
idris_rt_str *newString(uint64_t bytes, uint64_t scalars);

// A string from bytes that are well-formed UTF-8.
const idris_rt_str *stringOf(const char *p, size_t n);

// The powers of ten a 64-bit word holds, 10^0 to 10^19.
inline constexpr uint64_t powersOfTen[] = {1u,
                                           10u,
                                           100u,
                                           1000u,
                                           10000u,
                                           100000u,
                                           1000000u,
                                           10000000u,
                                           100000000u,
                                           1000000000u,
                                           10000000000u,
                                           100000000000u,
                                           1000000000000u,
                                           10000000000000u,
                                           100000000000000u,
                                           1000000000000000u,
                                           10000000000000000u,
                                           100000000000000000u,
                                           1000000000000000000u,
                                           10000000000000000000u};

// The number of decimal digits of a value, with no division: its bits, to
// its highest set one, times log10 2 (1233 / 4096, close enough below
// 2^64), and one, are its digits or one too many, which one compare with a
// power of ten settles. 0 has the one digit 1 has, and setting the lowest
// bit crosses no power of ten, so every value is read as one with a bit
// set.
[[gnu::always_inline]] constexpr size_t decimalLength(uint64_t value) {
  uint64_t set = value | 1;
  auto bits = static_cast<unsigned>(64 - __builtin_clzll(set));
  unsigned guess = bits * 1233 >> 12;
  return guess + 1 - (set < powersOfTen[guess] ? 1 : 0);
}

// The edges, each power of ten and the value below it, are what the
// estimate could miss.
consteval bool decimalLengthHoldsAtEveryEdge() {
  for (size_t k = 1; k < sizeof powersOfTen / sizeof powersOfTen[0]; ++k)
    if (decimalLength(powersOfTen[k] - 1) != k || decimalLength(powersOfTen[k]) != k + 1)
      return false;
  return decimalLength(0) == 1 && decimalLength(UINT64_MAX) == 20;
}
static_assert(decimalLengthHoldsAtEveryEdge());

// The decimal digits of a value, written backwards from `end`; returns
// where they start.
[[gnu::always_inline]] inline char *formatUnsigned(uint64_t value, char *end) {
  do {
    *--end = static_cast<char>('0' + value % 10);
    value /= 10;
  } while (value != 0);
  return end;
}

// An integer's decimal text, by the one formatter of the runtime's
// integers: whether a minus sign leads it, where the one statement of a
// number's text puts one (idr::numeric::minusLeads, by which idr-shrink
// reads a text's first character too), its magnitude, and the bytes of the
// whole text, known before any digit is written, so the text is written
// once, straight where it goes.
struct Decimal {
  bool minus;
  uint64_t magnitude;
  size_t bytes;

  // The text, in the `bytes` bytes at `at`: the digits from its end back,
  // then the sign before them.
  [[gnu::always_inline]] void writeAt(char *at) const {
    char *start = formatUnsigned(magnitude, at + bytes);
    if (minus)
      start[-1] = '-';
  }
};

[[gnu::always_inline]] inline Decimal decimalOf(uint64_t value) {
  return {false, value, decimalLength(value)};
}

[[gnu::always_inline]] inline Decimal decimalOf(int64_t value) {
  bool minus = idr::numeric::minusLeads<idr::numeric::Signedness::Signed>(
                   idr::numeric::Words{}, idr::numeric::Words::of(static_cast<uint64_t>(value), 64)) ==
               idr::numeric::Decided::Holds;
  uint64_t magnitude = minus ? 0 - static_cast<uint64_t>(value) : static_cast<uint64_t>(value);
  return {minus, magnitude, decimalLength(magnitude) + (minus ? 1 : 0)};
}

// The most bytes an integer's decimal text takes: 2^64 - 1's twenty
// digits, which -2^63's sign and nineteen digits equal.
inline constexpr size_t decimalMax = decimalLength(UINT64_MAX);

// The number of bytes of c's UTF-8: 1 below 0x80, 2 below 0x800, 3 below
// 0x10000, else 4, of its bits read unsigned, so that every int32_t has
// one, the length encodeUtf8 writes it in. Written as a threshold sum so
// both arm64 (cmp/cinc) and x86_64 (cmp/sbb) lower it with zero branches.
[[gnu::always_inline]] inline size_t utf8Length(int32_t c) {
  auto u = static_cast<uint32_t>(c);
  return size_t{1} + static_cast<size_t>(u >= 0x80u) + static_cast<size_t>(u >= 0x800u) +
         static_cast<size_t>(u >= 0x10000u);
}

// The UTF-8 encoding of c into out, which has room for 4 bytes; returns its
// length. Direct per-width emission keeps the ASCII path one byte store and
// avoids variable shift/multiply loops on multi-byte scalars.
inline size_t encodeUtf8(int32_t c, char *out) {
  auto u = static_cast<uint32_t>(c);
  if (u < 0x80u) [[likely]] {
    out[0] = static_cast<char>(u);
    return 1;
  }
  if (u < 0x800u) {
    out[0] = static_cast<char>(0xC0u | (u >> 6));
    out[1] = static_cast<char>(0x80u | (u & 0x3Fu));
    return 2;
  }
  if (u < 0x10000u) {
    out[0] = static_cast<char>(0xE0u | (u >> 12));
    out[1] = static_cast<char>(0x80u | ((u >> 6) & 0x3Fu));
    out[2] = static_cast<char>(0x80u | (u & 0x3Fu));
    return 3;
  }
  out[0] = static_cast<char>(0xF0u | (u >> 18));
  out[1] = static_cast<char>(0x80u | ((u >> 12) & 0x3Fu));
  out[2] = static_cast<char>(0x80u | ((u >> 6) & 0x3Fu));
  out[3] = static_cast<char>(0x80u | (u & 0x3Fu));
  return 4;
}

} // namespace rt::strings
