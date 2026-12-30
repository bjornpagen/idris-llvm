// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Reference UTF-8 model from the Unicode Standard (Chapter 3, Table 3-7 and
// maximal-subpart U+FFFD substitution).
#pragma once

#include <stddef.h>
#include <stdint.h>

namespace utf8model {

inline constexpr uint32_t replacement = 0xFFFDu;

struct Range {
  unsigned char low;
  unsigned char high;

  constexpr bool holds(unsigned char b) const { return b >= low && b <= high; }
};

struct Row {
  uint32_t first;
  uint32_t last;
  size_t length;
  Range bytes[4];
};

// Unicode Standard, Chapter 3, Table 3-7: Well-Formed UTF-8 Byte Sequences.
inline constexpr Row table37[] = {
    {0x0000u, 0x007Fu, 1, {{0x00, 0x7F}, {}, {}, {}}},
    {0x0080u, 0x07FFu, 2, {{0xC2, 0xDF}, {0x80, 0xBF}, {}, {}}},
    {0x0800u, 0x0FFFu, 3, {{0xE0, 0xE0}, {0xA0, 0xBF}, {0x80, 0xBF}, {}}},
    {0x1000u, 0xCFFFu, 3, {{0xE1, 0xEC}, {0x80, 0xBF}, {0x80, 0xBF}, {}}},
    {0xD000u, 0xD7FFu, 3, {{0xED, 0xED}, {0x80, 0x9F}, {0x80, 0xBF}, {}}},
    {0xE000u, 0xFFFFu, 3, {{0xEE, 0xEF}, {0x80, 0xBF}, {0x80, 0xBF}, {}}},
    {0x10000u, 0x3FFFFu, 4, {{0xF0, 0xF0}, {0x90, 0xBF}, {0x80, 0xBF}, {0x80, 0xBF}}},
    {0x40000u, 0xFFFFFu, 4, {{0xF1, 0xF3}, {0x80, 0xBF}, {0x80, 0xBF}, {0x80, 0xBF}}},
    {0x100000u, 0x10FFFFu, 4, {{0xF4, 0xF4}, {0x80, 0x8F}, {0x80, 0xBF}, {0x80, 0xBF}}},
};

inline constexpr size_t rows = sizeof table37 / sizeof table37[0];

constexpr size_t rowStartedBy(unsigned char b) {
  for (size_t i = 0; i < rows; ++i)
    if (table37[i].bytes[0].holds(b))
      return i;
  return rows;
}

// Encode a Unicode scalar value to 1..4 UTF-8 bytes.
inline size_t encode(uint32_t scalar, unsigned char *out) {
  if (scalar <= 0x7Fu) {
    out[0] = static_cast<unsigned char>(scalar);
    return 1;
  }
  if (scalar <= 0x7FFu) {
    out[0] = static_cast<unsigned char>(0xC0u | (scalar >> 6));
    out[1] = static_cast<unsigned char>(0x80u | (scalar & 0x3Fu));
    return 2;
  }
  if (scalar <= 0xFFFFu) {
    out[0] = static_cast<unsigned char>(0xE0u | (scalar >> 12));
    out[1] = static_cast<unsigned char>(0x80u | ((scalar >> 6) & 0x3Fu));
    out[2] = static_cast<unsigned char>(0x80u | (scalar & 0x3Fu));
    return 3;
  }
  out[0] = static_cast<unsigned char>(0xF0u | (scalar >> 18));
  out[1] = static_cast<unsigned char>(0x80u | ((scalar >> 12) & 0x3Fu));
  out[2] = static_cast<unsigned char>(0x80u | ((scalar >> 6) & 0x3Fu));
  out[3] = static_cast<unsigned char>(0x80u | (scalar & 0x3Fu));
  return 4;
}

// Decode n bytes per Unicode Chapter 3 (one U+FFFD per maximal subpart).
inline size_t decode(const unsigned char *p, size_t n, uint32_t *out) {
  size_t count = 0;
  for (size_t i = 0; i < n;) {
    size_t row = rowStartedBy(p[i]);
    if (row == rows) {
      out[count++] = replacement;
      ++i;
      continue;
    }
    const Row &r = table37[row];
    size_t matched = 1;
    while (matched < r.length && i + matched < n && r.bytes[matched].holds(p[i + matched]))
      ++matched;
    if (matched < r.length) {
      out[count++] = replacement;
      i += matched;
      continue;
    }
    uint32_t scalar = 0;
    switch (r.length) {
    case 1:
      scalar = p[i];
      break;
    case 2:
      scalar = (static_cast<uint32_t>(p[i] & 0x1Fu) << 6) | static_cast<uint32_t>(p[i + 1] & 0x3Fu);
      break;
    case 3:
      scalar = (static_cast<uint32_t>(p[i] & 0x0Fu) << 12) |
               (static_cast<uint32_t>(p[i + 1] & 0x3Fu) << 6) |
               static_cast<uint32_t>(p[i + 2] & 0x3Fu);
      break;
    default:
      scalar = (static_cast<uint32_t>(p[i] & 0x07u) << 18) |
               (static_cast<uint32_t>(p[i + 1] & 0x3Fu) << 12) |
               (static_cast<uint32_t>(p[i + 2] & 0x3Fu) << 6) |
               static_cast<uint32_t>(p[i + 3] & 0x3Fu);
      break;
    }
    out[count++] = scalar;
    i += r.length;
  }
  return count;
}

template <typename Provider> inline uint32_t scalarOfLength(Provider &p, size_t length) {
  size_t first = 0;
  while (table37[first].length != length)
    ++first;
  size_t end = first;
  while (end < rows && table37[end].length == length)
    ++end;
  const Row &row = table37[p.template ConsumeIntegralInRange<size_t>(first, end - 1)];
  return p.template ConsumeIntegralInRange<uint32_t>(row.first, row.last);
}

} // namespace utf8model
