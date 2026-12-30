// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#pragma once
#include "../common.h"
#include <string.h>

static const char alu[] =
    "GGCCGGGCGCGGTGGCTCACGCCTGTAATCCCAGCACTTTGG"
    "GAGGCCGAGGCGGGCGGATCACCTGAGGTCAGGAGTTCGAGA"
    "CCAGCCTGGCCAACATGGTGAAACCCCGTCTCTACTAAAAAT"
    "ACAAAAATTAGCCGGGCGTGGTGGCGCGCGCCTGTAATCCCA"
    "GCTACTCGGGAGGCTGAGGCAGGAGAATCGCTTGAACCCGGG"
    "AGGCGGAGGTTGCAGTGAGCCGAGATCGCGCCACTGCACTCC"
    "AGCCTGGGCGACAGAGCGAGACTCCGTCTCAAAAA";

typedef struct { char c; double p; } Sym;

static Sym iub[] = {{'a', 0.27}, {'c', 0.12}, {'g', 0.12}, {'t', 0.27}, {'B', 0.02}, {'D', 0.02},
                    {'H', 0.02}, {'K', 0.02}, {'M', 0.02}, {'N', 0.02}, {'R', 0.02}, {'S', 0.02},
                    {'V', 0.02}, {'W', 0.02}, {'Y', 0.02}};
static Sym homo[] = {{'a', 0.3029549426680}, {'c', 0.1979883004921},
                     {'g', 0.1975473066391}, {'t', 0.3015094502008}};

static void cumulative(Sym *t, int n) {
  double acc = 0;
  for (int i = 0; i < n; i++) { acc += t[i].p; t[i].p = acc; }
}

#define IM 139968
#define IA 3877
#define IC 29573
static int seed = 42;

static void repeat_fasta(long n) {
  int len = (int)strlen(alu), k = 0;
  char line[61];
  while (n > 0) {
    int m = n < 60 ? (int)n : 60;
    for (int i = 0; i < m; i++) line[i] = alu[(k + i) % len];
    line[m] = 0;
    puts(line);
    k = (k + m) % len;
    n -= m;
  }
}
