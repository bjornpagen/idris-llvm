// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// `cast` from String to Double, as rt::numerals reads it.
#include "Big/Big.h"
#include "Numerals/Numerals.h"
#include "idris_rt.h"

#include <stddef.h>

#include <system_error>

#include <fast_float/fast_float.h>

namespace {

double fromChars(const char *p, size_t n) {
  double value = 0.0;
  auto result = fast_float::from_chars(
      p, p + n, value,
      fast_float::chars_format::general | fast_float::chars_format::allow_leading_plus);
  return result || result.ec == std::errc::result_out_of_range ? value : 0.0;
}

// The nearest double to an integer literal's magnitude, ties to even: a
// word's, which the conversion of a word rounds so, or else its digits read
// as a big, whose conversion rounds so too.
double magnitudeOf(const char *p, size_t n, const rt::numerals::Numeral &numeral) {
  switch (numeral.fits) {
  case rt::numerals::Fits::Word:
    return static_cast<double>(numeral.magnitude);
  case rt::numerals::Fits::Beyond: {
    idris_rt_big big = rt::big::bigOfDigits(p + numeral.digits, n - numeral.digits, numeral.base);
    double magnitude = idris_rt_big_to_double(big);
    rt::big::release(big);
    return magnitude;
  }
  }
}

} // namespace

// The nearest double to the number the string writes, ties to even; any
// other string is 0.0 (rt::numerals::readNumeral).
extern "C" double idris_rt_str_to_double(const idris_rt_str *s) {
  const char *p = idris_rt_str_bytes(s);
  size_t n = s->bytes;
  rt::numerals::Numeral numeral = rt::numerals::readNumeral(p, n);
  switch (numeral.kind) {
  case rt::numerals::Numeral::Infinity:
    return numeral.withSign(__builtin_inf());
  case rt::numerals::Numeral::NaN:
    return __builtin_nan("");
  case rt::numerals::Numeral::Decimal:
    return fromChars(p, n);
  case rt::numerals::Numeral::Integer:
    return numeral.withSign(magnitudeOf(p, n, numeral));
  case rt::numerals::Numeral::None:
    break;
  }
  return 0.0;
}
