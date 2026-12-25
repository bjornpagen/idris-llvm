// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Fails if a compiled program's body writes more stack than the bound given.
// A first run starts up the runtime, whose own stack the bound leaves out.
#include "shipped.h"
#include <stdio.h>
#include <stdlib.h>
static int deep = 65536;
// No call here passes an argument in memory, so the body starts at `top`.
static void measured(void *body) {
  volatile uint64_t *top = __builtin_alloca_with_align(16, 128);
  ((void (*)(void))body)();
  for (int i = 1; i < deep; i++) top[-i] = i;
  ((void (*)(void))body)();
  while (--deep && top[-deep] == (uint64_t)deep) {}
}
void idris_rt_start(const idris_rt_program *program, int argc, char **argv) {
  idris_rt_run_on_stack(measured, (void *)program->body, &(idris_rt_stack_plan){16 * deep, deep, deep}, "depth", 5);
  int over = argc != 2 || deep * 8 > atoi(argv[1]);
  if (over) fprintf(stderr, "the program wrote %d bytes of stack, its bound is %s\n", deep * 8, argv[1]);
  exit(over);
}
