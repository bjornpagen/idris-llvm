// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* fasta on one core: the repeated ALU and two random sequences from cumulative tables. */
#include "common.h"

static double random_(void) {
  seed = (seed * IA + IC) % IM;
  return 1.0 * seed / IM;
}

static void random_fasta(Sym *t, int count, long n) {
  char line[61];
  while (n > 0) {
    int m = n < 60 ? (int)n : 60;
    for (int i = 0; i < m; i++) {
      double r = random_();
      int j = 0;
      while (j < count - 1 && r >= t[j].p) j++;
      line[i] = t[j].c;
    }
    line[m] = 0;
    puts(line);
    n -= m;
  }
}

int main(void) {
  long n = read_int();
  cumulative(iub, sizeof iub / sizeof *iub);
  cumulative(homo, sizeof homo / sizeof *homo);
  puts(">ONE Homo sapiens alu");
  repeat_fasta(n * 2);
  puts(">TWO IUB ambiguity codes");
  random_fasta(iub, sizeof iub / sizeof *iub, n * 3);
  puts(">THREE Homo sapiens frequency");
  random_fasta(homo, sizeof homo / sizeof *homo, n * 5);
  return 0;
}
