// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* fasta-redux on one core: residue lookup table for the same generator as fasta. */
#include "../fasta/common.h"

static void build_table(const Sym *t, int count, char *table) {
  for (int s = 0; s < IM; s++) {
    double r = 1.0 * s / IM;
    int j = 0;
    while (j < count - 1 && r >= t[j].p) j++;
    table[s] = t[j].c;
  }
}

static void random_fasta(const char *table, long n) {
  char line[61];
  while (n > 0) {
    int m = n < 60 ? (int)n : 60;
    for (int i = 0; i < m; i++) {
      seed = (seed * IA + IC) % IM;
      line[i] = table[seed];
    }
    line[m] = 0;
    puts(line);
    n -= m;
  }
}

int main(void) {
  long n = read_int();
  char iub_table[IM], homo_table[IM];
  cumulative(iub, sizeof iub / sizeof *iub);
  cumulative(homo, sizeof homo / sizeof *homo);
  build_table(iub, sizeof iub / sizeof *iub, iub_table);
  build_table(homo, sizeof homo / sizeof *homo, homo_table);
  puts(">ONE Homo sapiens alu");
  repeat_fasta(n * 2);
  puts(">TWO IUB ambiguity codes");
  random_fasta(iub_table, n * 3);
  puts(">THREE Homo sapiens frequency");
  random_fasta(homo_table, n * 5);
  return 0;
}
