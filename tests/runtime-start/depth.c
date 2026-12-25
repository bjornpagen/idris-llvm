// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The entry of a compiled program, which fills the stack with a pattern,
// runs the body and says how many bytes down the body wrote.
#include "idris_rt.h"
#include <stdio.h>
#include <stdlib.h>
enum { WORDS = 65536, PATTERN = 0x5A5A5A5A };
__attribute__((noinline)) static void report(int words) { fprintf(stderr, "%d\n", words * 8); }
// No call here passes an argument in memory, so the body starts at `top`.
static void measured(void *body) {
  volatile uint64_t *top = __builtin_alloca_with_align(16, 128);
  int deep = WORDS - 1;
  for (int i = 1; i < WORDS; i++) top[-i] = PATTERN;
  ((void (*)(void))body)();
  while (deep > 0 && top[-deep] == PATTERN) deep--;
  report(deep);
}
void idris_rt_start(const idris_rt_program *program, int argc, char **argv) {
  (void)argc, (void)argv;
  const idris_rt_stack_plan plan = {16 * WORDS, WORDS, WORDS};
  exit(idris_rt_run_on_stack(measured, (void *)program->body, &plan, "depth", 5) != IDRIS_RT_RAN);
}
