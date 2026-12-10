// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* An Integer operation whose result may need more limbs than GMP holds in
 * one integer (INT_MAX, its count being an int) ends the program as out of
 * memory, the ending table's, before GMP is asked: GMP itself raises
 * SIGFPE when the room it asks for passes INT_MAX, which is no ending of
 * the table. The operand is a large big of exactly GMP's most limbs, laid
 * out as the runtime lays one out (idris_rt_bignum) in a reservation of
 * its whole size, of which only the header's page and the top limb's are
 * memory: static (count 0), so nothing counts it, and of value
 * -2^(64 (INT_MAX - 1)), which no small divisor divides. Each mode is one
 * operation on it whose room GMP asks one limb more than INT_MAX for;
 * `compare` reads it as the value it is, which needs only its sign, and
 * ends as returned.
 *
 *   big compare|add|sub|mul|div|mod|xor|shr */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "program.h"
#include "shipped.h"

static idris_rt_big operand;

/* The negative large big of INT_MAX limbs, its top limb 1. */
static idris_rt_big largest(void) {
  size_t limbs = INT_MAX;
  size_t bytes = sizeof(idris_rt_bignum) + limbs * sizeof(uint64_t);
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  char *base = mmap(NULL, bytes, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (base == MAP_FAILED)
    _exit(2);
  char *top = base + bytes - sizeof(uint64_t);
  char *topPage = (char *)((uintptr_t)top & ~(uintptr_t)(page - 1));
  if (mprotect(base, page, PROT_READ | PROT_WRITE) != 0 ||
      mprotect(topPage, (size_t)(base + bytes - topPage), PROT_READ | PROT_WRITE) != 0)
    _exit(2);
  idris_rt_bignum *cell = (idris_rt_bignum *)base;
  cell->header.count = IDRIS_RT_START_UNCOUNTED;
  cell->header.info = IDRIS_RT_INFO_UNTAGGED;
  cell->size = -(int64_t)limbs;
  *(uint64_t *)top = 1;
  return (idris_rt_big)(uintptr_t)cell;
}

static const char *mode = "";

static void body(void) {
  idris_rt_big three = idris_rt_small_word(3);
  if (strcmp(mode, "compare") == 0) {
    printf("compare: %d\n", idris_rt_big_cmp(operand, three));
    fflush(stdout);
  } else if (strcmp(mode, "add") == 0) {
    idris_rt_big_add(operand, three);
  } else if (strcmp(mode, "sub") == 0) {
    idris_rt_big_sub(operand, three);
  } else if (strcmp(mode, "mul") == 0) {
    idris_rt_big_mul(operand, three);
  } else if (strcmp(mode, "div") == 0) {
    idris_rt_big_div(operand, three);
  } else if (strcmp(mode, "mod") == 0) {
    idris_rt_big_mod(idris_rt_small_word(-3), operand);
  } else if (strcmp(mode, "xor") == 0) {
    idris_rt_big_xor(operand, three);
  } else if (strcmp(mode, "shr") == 0) {
    idris_rt_big_shr(operand, idris_rt_small_word(0));
  }
}

/* The body's frames and the C library's printf, well within it. */
IDRIS_RT_TEST_PROGRAM("big", 256 * 1024);

int main(int argc, char **argv) {
  if (argc > 1)
    mode = argv[1];
  operand = largest();
  idris_rt_test_start(body, argc, argv);
}
