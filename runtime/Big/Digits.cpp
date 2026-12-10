// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Bigs as decimal text, as a text's piece of one is written, and read from
// digits of any base.
#include "Alloc/Alloc.h"
#include "Big/Big.h"
#include "Io/Io.h"
#include "Numerals/Numerals.h"
#include "Strings/Strings.h"
#include "idris_rt.h"

#include <concepts>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include <gmp.h>

namespace {

// The decimal text of a big no word holds, by GMP, into the room `roomFor`
// gives for the most it may take: the digits, one too many at most, a sign
// and its NUL. Its length; all of it ASCII.
template <std::invocable<size_t> RoomFor>
size_t gmpText(mpz_srcptr z, RoomFor roomFor) {
  char *text = roomFor(mpz_sizeinbase(z, 10) + 2);
  mpz_get_str(text, 10, z);
  return strlen(text);
}

} // namespace

namespace rt::big {

// The bits that hold one digit of a base: log2 of it, to its ceiling.
size_t digitBitsOf(rt::numerals::Base base) {
  switch (base) {
  case rt::numerals::Base::Binary:
    return 1;
  case rt::numerals::Base::Octal:
    return 3;
  case rt::numerals::Base::Decimal:
  case rt::numerals::Base::Hexadecimal:
    return 4;
  }
}

// GMP asks for the bits of the digits' value, in whole limbs, and two more,
// whose bits it bounds by log2(base) a digit; reach bounds them by its
// ceiling, the bits that hold one digit of the base.
idris_rt_big bigOfDigits(const char *p, size_t n, rt::numerals::Base base) {
  size_t digitBits = digitBitsOf(base);
  reach(n / GMP_NUMB_BITS * digitBits + digitBits + 2);
  auto *text = static_cast<char *>(rt::alloc::allocate(n + 1));
  size_t length = 0;
  for (size_t i = 0; i < n; ++i)
    if (p[i] != '_')
      text[length++] = p[i];
  text[length] = '\0';
  Result r;
  mpz_set_str(r.get(), text, static_cast<int>(base));
  rt::alloc::release(text);
  return r.finish();
}

} // namespace rt::big

namespace {

// A big beyond a small's decimal text, given to `take` as its bytes and their
// count: formatted where `room` says, a block as long as GMP's bound, given
// back once taken, so no memory the writer holds bounds a big's digits.
template <class Take>
auto withDigits(mpz_srcptr z, Take take) {
  char *block = nullptr;
  size_t n = gmpText(z, [&](size_t room) {
    block = static_cast<char *>(rt::alloc::allocate(room));
    return block;
  });
  auto taken = take(block, n);
  rt::alloc::release(block);
  return taken;
}

} // namespace

// A big's text as a text's piece of it is written: its bytes, its write
// into a string being built at an offset, giving the next, and its write to
// standard output. A small's is its integer's; any other's GMP formats once
// per writer, into a block of its bound, or, for the output, into the
// output's own buffer where its bound fits there.
extern "C" int64_t idris_rt_text_bytes_big(idris_rt_big a) {
  using namespace rt::big;
  if (idris_rt_word_is_small(a))
    return idris_rt_text_bytes_s(idris_rt_small_value(a));
  Operand x(a);
  return withDigits(x.get(), rt::strings::CountBytes{});
}

extern "C" int64_t idris_rt_str_put_big(idris_rt_str *s, int64_t at, idris_rt_big a) {
  using namespace rt::big;
  if (idris_rt_word_is_small(a))
    return idris_rt_str_put_s(s, at, idris_rt_small_value(a));
  Operand x(a);
  return withDigits(x.get(), rt::strings::WriteAt{s, at});
}

extern "C" void idris_rt_io_put_big(idris_rt_big a) {
  using namespace rt::big;
  if (idris_rt_word_is_small(a)) {
    idris_rt_io_put_s(idris_rt_small_value(a));
    return;
  }
  Operand x(a);
  mpz_srcptr z = x.get();
  if (mpz_sizeinbase(z, 10) + 2 <= rt::io::bufferSize) {
    rt::io::outputWritten(gmpText(z, rt::io::outputRoom));
    return;
  }
  withDigits(z, [](const char *text, size_t n) {
    rt::io::putOutput(text, n);
    return 0;
  });
}

// `cast` from String to Integer: the integer cast of idris_rt_str_to_int,
// exactly, without the wrapping. A magnitude the reading found to fit a
// word is the big of its word, with no second reading of its digits; only
// a longer one is read again, through GMP.
extern "C" idris_rt_big idris_rt_big_from_str(const idris_rt_str *s) {
  using namespace rt::big;
  const char *p = idris_rt_str_bytes(s);
  rt::numerals::Numeral numeral = rt::numerals::readNumeral(p, s->bytes);
  if (numeral.kind != rt::numerals::Numeral::Integer)
    return idris_rt_small_word(0);
  if (numeral.fits == rt::numerals::Fits::Word)
    return numeral.sign == rt::numerals::Sign::Plus ? idris_rt_big_from_int_u(numeral.magnitude)
                                                    : negativeOf(numeral.magnitude);
  idris_rt_big magnitude = bigOfDigits(p + numeral.digits, s->bytes - numeral.digits, numeral.base);
  if (numeral.sign == rt::numerals::Sign::Plus)
    return magnitude;
  idris_rt_big value = idris_rt_big_neg(magnitude);
  release(magnitude);
  return value;
}
