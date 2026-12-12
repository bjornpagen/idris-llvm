// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Program entry harness for standalone C tests linking idris_rt(_checked).
#ifndef IDRIS_LLVM_PROP_PROGRAM_H
#define IDRIS_LLVM_PROP_PROGRAM_H

#include "idris_rt.h"

#include <stdint.h>

#define IDRIS_RT_TEST_PROGRAM(NAME, STACK_BYTES)                                                   \
  const idris_rt_built idris_rt_program_built = {                                                  \
      (uint64_t)(STACK_BYTES), 16u * 1024u, 16u * 1024u, (NAME), sizeof(NAME) - 1u}

#if defined(IDRIS_RT_CHECKED) && IDRIS_RT_CHECKED
static void idris_rt_test_no_release(void) {}
static IDRIS_RT_NORETURN void idris_rt_test_start(void (*body)(void), int argc, char **argv) {
  const idris_rt_checked_program program = {body, 0, idris_rt_test_no_release};
  idris_rt_start_checked(&program, argc, argv);
}
#else
static IDRIS_RT_NORETURN void idris_rt_test_start(void (*body)(void), int argc, char **argv) {
  const idris_rt_program program = {body, 0};
  idris_rt_start(&program, argc, argv);
}
#endif

#endif /* IDRIS_LLVM_PROP_PROGRAM_H */
