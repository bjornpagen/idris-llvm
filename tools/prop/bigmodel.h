// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// GMP model, canonical-layout verifier, persistent operand layout, and corner-case
// generators for runtime/Big property tests.
#pragma once

#include "checked.h"
#include "prop.h"

#include <gmp.h>
#include <limits.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include <vector>

namespace bigmodel {

// Maximum limbs drawn by standard property families (512 bits: fits comfortably
// below bigs.cpp's 1022-bit widen baseline and literal stack buffers).
inline constexpr size_t maxLimbs = 8;

// Number of value families drawn by bigmodel::draw.
inline constexpr unsigned families = 7;

// RAII wrapper for GMP mpz_t.
class Z {
public:
  Z() { mpz_init(z_); }
  explicit Z(long v) { mpz_init_set_si(z_, v); }
  ~Z() { mpz_clear(z_); }
  Z(const Z &) = delete;
  Z &operator=(const Z &) = delete;

  operator mpz_ptr() { return z_; }
  operator mpz_srcptr() const { return z_; }
  mpz_ptr operator->() { return z_; }
  mpz_srcptr operator->() const { return z_; }

private:
  mpz_t z_;
};

// Format GMP values (%Zd, %#Zx, ...) into prop::explain.
inline void explainValues(const char *fmt, ...) {
  if (prop::detail::activeMutant != nullptr)
    return;
  char buf[512];
  va_list args;
  va_start(args, fmt);
  gmp_vsnprintf(buf, sizeof buf, fmt, args);
  va_end(args);
  prop::explain("%s", buf);
}

// Exact two's-complement low 64 bits of v.
inline uint64_t low64(mpz_srcptr v) {
  uint64_t mag = static_cast<uint64_t>(mpz_getlimbn(v, 0));
  return mpz_sgn(v) < 0 ? 0 - mag : mag;
}

// Sets out = sign * 2^exponent + adjust.
inline void nearPower(mpz_ptr out, long sign, unsigned long exponent, long adjust) {
  mpz_set_ui(out, 0);
  mpz_setbit(out, exponent);
  if (sign < 0)
    mpz_neg(out, out);
  if (adjust >= 0)
    mpz_add_ui(out, out, static_cast<unsigned long>(adjust));
  else
    mpz_sub_ui(out, out, 0UL - static_cast<unsigned long>(adjust));
}

// Read a runtime big word back from its documented layout alone.
inline void value(idris_rt_big word, mpz_ptr out) {
  if (idris_rt_word_is_small(word)) {
    mpz_set_si(out, static_cast<long>(idris_rt_small_value(word)));
    return;
  }
  const auto *cell = reinterpret_cast<const idris_rt_bignum *>(static_cast<uintptr_t>(word));
  int64_t s = cell->size;
  bool neg = s < 0;
  size_t count = static_cast<size_t>(neg ? 0 - static_cast<uint64_t>(s) : static_cast<uint64_t>(s));
  const auto *limbs = reinterpret_cast<const uint64_t *>(cell + 1);
  mpz_import(out, count, -1, sizeof(uint64_t), 0, 0, limbs);
  if (neg)
    mpz_neg(out, out);
}

// Verify that `word` obeys the runtime's one-representation canonical layout.
inline bool canonical(idris_rt_big word) {
  if (idris_rt_word_is_small(word))
    return true;
  auto addr = static_cast<uintptr_t>(word);
  if (addr == 0 || addr % alignof(idris_rt_bignum) != 0) {
    prop::explain("large big word %#llx is null or misaligned", static_cast<unsigned long long>(addr));
    return false;
  }
  const auto *cell = reinterpret_cast<const idris_rt_bignum *>(addr);
  if (cell->header.info != IDRIS_RT_INFO_UNTAGGED) {
    prop::explain("large big header info is %u, expected %u", cell->header.info, IDRIS_RT_INFO_UNTAGGED);
    return false;
  }
  int64_t s = cell->size;
  if (s == 0) {
    prop::explain("large big has limb count 0 (should be small 0)");
    return false;
  }
  bool neg = s < 0;
  uint64_t count = neg ? 0 - static_cast<uint64_t>(s) : static_cast<uint64_t>(s);
  if (count > static_cast<uint64_t>(INT_MAX)) {
    prop::explain("large big limb count %llu exceeds INT_MAX", static_cast<unsigned long long>(count));
    return false;
  }
  const auto *limbs = reinterpret_cast<const uint64_t *>(cell + 1);
  if (limbs[count - 1] == 0) {
    prop::explain("large big of %llu limbs has zero top limb", static_cast<unsigned long long>(count));
    return false;
  }
  if (count == 1) {
    uint64_t smallMax = static_cast<uint64_t>(IDRIS_RT_SMALL_MAX) + static_cast<uint64_t>(neg);
    if (limbs[0] <= smallMax) {
      prop::explain("1-limb large big magnitude %#llx (%s) fits in small range",
                    static_cast<unsigned long long>(limbs[0]), neg ? "negative" : "positive");
      return false;
    }
  }
  return true;
}

// Draw a big from `family` (0..families-1), simplest first.
inline void draw(FuzzedDataProvider &p, unsigned family, mpz_ptr out) {
  static constexpr long smallDeltas[] = {-2, -1, 0, 1, 2};
  static constexpr uint64_t structuredLimbs[] = {0ULL,
                                                 1ULL,
                                                 2ULL,
                                                 uint64_t{1} << 62,
                                                 (uint64_t{1} << 62) - 1,
                                                 uint64_t{1} << 63,
                                                 (uint64_t{1} << 63) - 1,
                                                 0x5555555555555555ULL,
                                                 0xAAAAAAAAAAAAAAAAULL,
                                                 UINT64_MAX - 1,
                                                 UINT64_MAX};
  switch (family) {
  case 0:
    mpz_set_si(out, p.ConsumeIntegralInRange<long>(-16, 16));
    return;
  case 1: {
    static constexpr unsigned long exps[] = {0, 1, 61, 62};
    long sign = p.ConsumeBool() ? -1L : 1L;
    nearPower(out, sign, p.PickValueInArray(exps), p.PickValueInArray(smallDeltas));
    return;
  }
  case 2: {
    static constexpr unsigned long exps[] = {62, 63, 64, 127, 128};
    long sign = p.ConsumeBool() ? -1L : 1L;
    nearPower(out, sign, p.PickValueInArray(exps), p.PickValueInArray(smallDeltas));
    return;
  }
  case 3:
    mpz_set_si(out, p.ConsumeIntegralInRange<long>(IDRIS_RT_SMALL_MIN, IDRIS_RT_SMALL_MAX));
    return;
  case 4: {
    uint64_t mag = p.ConsumeIntegralInRange<uint64_t>(uint64_t{1} << 62, UINT64_MAX);
    mpz_set_ui(out, mag);
    if (p.ConsumeBool())
      mpz_neg(out, out);
    return;
  }
  case 5: {
    size_t n = p.ConsumeIntegralInRange<size_t>(2, maxLimbs);
    uint64_t limbs[maxLimbs];
    for (size_t i = 0; i < n; ++i)
      limbs[i] = p.ConsumeIntegral<uint64_t>();
    if (limbs[n - 1] == 0)
      limbs[n - 1] = p.ConsumeIntegralInRange<uint64_t>(1, UINT64_MAX);
    mpz_import(out, n, -1, sizeof(uint64_t), 0, 0, limbs);
    if (p.ConsumeBool())
      mpz_neg(out, out);
    return;
  }
  default: {
    if (p.ConsumeBool()) {
      unsigned long exp = p.ConsumeIntegralInRange<unsigned long>(62, maxLimbs * 64 - 1);
      long sign = p.ConsumeBool() ? -1L : 1L;
      nearPower(out, sign, exp, p.PickValueInArray(smallDeltas));
    } else {
      size_t n = p.ConsumeIntegralInRange<size_t>(2, maxLimbs);
      uint64_t limbs[maxLimbs];
      for (size_t i = 0; i < n; ++i)
        limbs[i] = p.PickValueInArray(structuredLimbs);
      if (limbs[n - 1] == 0)
        limbs[n - 1] = 1;
      mpz_import(out, n, -1, sizeof(uint64_t), 0, 0, limbs);
      if (p.ConsumeBool())
        mpz_neg(out, out);
    }
    return;
  }
  }
}

// Persistent constant operand laid out as idris_rt_bignum (count 0), with inline
// storage up to maxLimbs and out-of-heap vector storage for wider corner cases.
class Operand {
public:
  explicit Operand(mpz_srcptr v) { init(v); }
  explicit Operand(long v) {
    Z z(v);
    init(z);
  }
  Operand(const Operand &) = delete;
  Operand &operator=(const Operand &) = delete;

  idris_rt_big word() const { return word_; }
  mpz_srcptr value() const { return value_; }

private:
  void init(mpz_srcptr v) {
    mpz_set(value_, v);
    if (mpz_fits_slong_p(v)) {
      long sv = mpz_get_si(v);
      if (sv >= IDRIS_RT_SMALL_MIN && sv <= IDRIS_RT_SMALL_MAX) {
        word_ = static_cast<idris_rt_big>((static_cast<uint64_t>(sv) << 1) | 1u);
        return;
      }
    }
    size_t count = mpz_size(v);
    int64_t signedCount = mpz_sgn(v) < 0 ? -static_cast<int64_t>(count) : static_cast<int64_t>(count);
    idris_rt_bignum hdr{{IDRIS_RT_START_UNCOUNTED, IDRIS_RT_INFO_UNTAGGED}, signedCount};
    if (count <= maxLimbs) {
      inline_.cell = hdr;
      size_t exported = 0;
      mpz_export(inline_.limbs, &exported, -1, sizeof(uint64_t), 0, 0, v);
      word_ = static_cast<idris_rt_big>(reinterpret_cast<uintptr_t>(&inline_.cell));
    } else {
      static_assert(sizeof(idris_rt_bignum) == 2 * sizeof(uint64_t));
      dynamic_.resize(2 + count);
      memcpy(dynamic_.data(), &hdr, sizeof hdr);
      size_t exported = 0;
      mpz_export(dynamic_.data() + 2, &exported, -1, sizeof(uint64_t), 0, 0, v);
      word_ = static_cast<idris_rt_big>(reinterpret_cast<uintptr_t>(dynamic_.data()));
    }
  }

  Z value_;
  struct Inline {
    idris_rt_bignum cell;
    uint64_t limbs[maxLimbs];
  } inline_{};
  std::vector<uint64_t> dynamic_;
  idris_rt_big word_ = 1;
};

// Owning wrapper for an idris_rt_big returned by the runtime.
class Result {
public:
  explicit Result(idris_rt_big w) : word_(w) { bigmodel::value(w, value_); }
  ~Result() { prop_drop_big(word_); }
  Result(const Result &) = delete;
  Result &operator=(const Result &) = delete;

  idris_rt_big word() const { return word_; }
  mpz_srcptr value() const { return value_; }

private:
  idris_rt_big word_;
  Z value_;
};

} // namespace bigmodel
