// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen

// Clang's builtins query compiler-rt, including the operating system's
// register support. Keep the feature order shared with the code generator.
#include "cpu_features.h"
#include <stdint.h>

__attribute__((annotate("idris-rt-baseline")))
uint64_t idris_rt_cpu_features(void) {
#if defined(__aarch64__) && defined(__APPLE__)
  extern void __init_cpu_features_resolver(void);
  __init_cpu_features_resolver();
#elif defined(__aarch64__) && defined(__linux__)
  extern void __init_cpu_features(void);
  __init_cpu_features();
#elif defined(__x86_64__)
  __builtin_cpu_init();
#else
#error Unsupported processor
#endif
  uint64_t bits = 0;
#define TEST(bit, test, llvm) if (__builtin_cpu_supports(test)) bits |= UINT64_C(1) << (bit);
  IDRIS_RT_CPU_FEATURES(TEST)
#undef TEST
  return bits;
}

#define NAME(bit, test, llvm) [bit] = llvm,
const char *const idris_rt_cpu_names[64] = {IDRIS_RT_CPU_FEATURES(NAME)};
#undef NAME
