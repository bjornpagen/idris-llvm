// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The text of a double.
//
// Idris leaves the text of a Double to each backend, and IEEE 754 fixes
// what it must do: read back as the same double, and spell the infinities
// and NaN as `inf` and `nan`. The rest is ours. A finite double is written
// with the fewest significant digits that read back as it; of those, the
// nearest to it, and of two equally near, the one whose last digit is even,
// as IEEE 754's default rounding breaks a tie. Those are Ryu's digits
// (third_party/ryu, unmodified). The layout is the one Idris programs print
// on the stock Chez backend: positional from 1e-3 up to 1e10, with a digit
// after the point (0.001, 100.0), else in scientific notation, `d.ddde-x`
// (1e21, 1.5e-7, 5e-324). Every text reads back through `cast` from String
// (idris_rt_str_to_double). The infinities are inf and -inf, and -0.0 keeps
// its sign; a NaN is `nan` whatever its sign, which IEEE 754 gives no
// meaning and which x86-64 and arm64 set differently for the same
// operation.
#include "Doubles/Doubles.h"
#include "Io/Io.h"
#include "Strings/Strings.h"
#include "Numeric/Inline.h"
#include "Numeric/Word.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include <ryu/ryu.h>

namespace {

template <size_t N> size_t put(char *out, const char (&text)[N]) {
  for (size_t i = 0; i + 1 < N; ++i)
    out[i] = text[i];
  return N - 1;
}

} // namespace

namespace rt::doubles {

// Room for the longest text formatDouble writes, 24 bytes: a sign, 17
// digits, a point and an exponent such as `e-308`.
constexpr size_t doubleTextMax = 32;

// The text of a double; returns its length. Its minus sign comes first,
// where the one statement of a number's text puts one
// (idr::numeric::minusLeadsReal, by which idr-shrink reads a text's first
// character too), and the magnitude's text after it.
static size_t formatDouble(double x, char *out) {
  uint64_t bits = bitsOf(x);
  size_t at = 0;
  if (idr::numeric::minusLeadsReal(idr::numeric::Words{}, idr::numeric::Words::of(bits, 64)) ==
      idr::numeric::Decided::Holds)
    out[at++] = '-';
  uint64_t mantissa = bits & mantissaMask;
  uint64_t exponent = (bits >> mantissaBits) & exponentMask;
  if (exponent == exponentMask)
    return at + (mantissa != 0 ? put(out + at, "nan") : put(out + at, "inf"));
  if (exponent == 0 && mantissa == 0)
    return at + put(out + at, "0.0");

  // Ryu's scientific text: [-]d[.ddd]E[-]x, whose own sign, there exactly
  // where the text's is for a finite double that is not zero, is passed.
  char ryu[32];
  auto ryuLength = static_cast<size_t>(d2s_buffered_n(x, ryu));
  char first[17];
  size_t olen = 0;
  size_t i = at;
  for (; ryu[i] != 'E'; ++i)
    if (ryu[i] != '.')
      first[olen++] = ryu[i];
  bool negativeExponent = ryu[++i] == '-';
  if (negativeExponent)
    ++i;
  int32_t e = 0;
  for (; i < ryuLength; ++i)
    e = 10 * e + (ryu[i] - '0');
  if (negativeExponent)
    e = -e;

  if (e >= -3 && e <= 9) {
    if (e >= 0) {
      auto whole = static_cast<size_t>(e) + 1;
      for (size_t k = 0; k < whole; ++k)
        out[at++] = k < olen ? first[k] : '0';
      out[at++] = '.';
      if (olen > whole)
        for (size_t k = whole; k < olen; ++k)
          out[at++] = first[k];
      else
        out[at++] = '0';
    } else {
      out[at++] = '0';
      out[at++] = '.';
      for (int32_t k = 0; k < -e - 1; ++k)
        out[at++] = '0';
      for (size_t k = 0; k < olen; ++k)
        out[at++] = first[k];
    }
  } else {
    out[at++] = first[0];
    if (olen > 1) {
      out[at++] = '.';
      for (size_t k = 1; k < olen; ++k)
        out[at++] = first[k];
    }
    out[at++] = 'e';
    rt::strings::Decimal power = rt::strings::decimalOf(int64_t{e});
    power.writeAt(out + at);
    at += power.bytes;
  }
  return at;
}

} // namespace rt::doubles

// A Double's text as a text's piece of it is written: its bytes, its write
// into a string being built at an offset, giving the next, and its write to
// standard output, each formatted on the stack by the one formatter.
extern "C" int64_t idris_rt_text_bytes_f64(double value) {
  char text[rt::doubles::doubleTextMax];
  return static_cast<int64_t>(rt::doubles::formatDouble(value, text));
}

extern "C" int64_t idris_rt_str_put_f64(idris_rt_str *s, int64_t at, double value) {
  char text[rt::doubles::doubleTextMax];
  return rt::strings::WriteAt{s, at}(text, rt::doubles::formatDouble(value, text));
}

extern "C" void idris_rt_io_put_f64(double value) {
  char text[rt::doubles::doubleTextMax];
  rt::io::putOutput(text, rt::doubles::formatDouble(value, text));
}
