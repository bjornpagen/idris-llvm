// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* A program as @main is, on a system whose page is the build's scaled by
 * the first argument over the second: the runtime asks the C library for the
 * page, and the definition here answers for it. The body writes one line,
 * so whether it reaches stdout says whether the program ran at all. */
#define _GNU_SOURCE
#include "shipped.h"
#include "program.h"

#include <dlfcn.h>
#include <stdlib.h>
#include <unistd.h>

static long scale = 1, over = 1;

long sysconf(int name) {
  long (*system)(int);
  *(void **)&system = dlsym(RTLD_NEXT, "sysconf");
  long value = system(name);
  return name == _SC_PAGESIZE ? value * scale / over : value;
}

static void body(void) {
  idris_rt_io_put_char('r');
  idris_rt_io_put_char('a');
  idris_rt_io_put_char('n');
  idris_rt_io_put_char('\n');
}

/* A few frames of its own. */
IDRIS_RT_TEST_PROGRAM("start", 64 * 1024);

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  scale = atol(argv[1]);
  over = atol(argv[2]);
  idris_rt_test_start(body, argc, argv);
}
