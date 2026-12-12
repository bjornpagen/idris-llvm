// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Only this binding knows the C++ type of the selected simdutf kernel.
#include "Simd.h"
#include <stddef.h>
#include <stdint.h>

extern "C" size_t idris_simd_count(const char *p, size_t n) {
  return rt::strings::utf8.count_utf8(p, n);
}

extern "C" size_t idris_simd_validate_count(const char *p, size_t n) {
  auto run = rt::strings::utf8.validate_utf8_with_counts(p, n);
  return run.error == simdutf::SUCCESS ? run.utf32_length() : SIZE_MAX;
}
