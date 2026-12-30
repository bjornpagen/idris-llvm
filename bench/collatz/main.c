// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "../common.h"
int main(void) {
  long n = read_int(), best = 0, at = 1;
  for (long i = 1; i < n; i++) { long m = i, s = 0; while (m != 1) { m = m % 2 == 0 ? m / 2 : 3 * m + 1; s++; } if (s > best) { best = s; at = i; } }
  printf("%ld\n", at); return 0; }
