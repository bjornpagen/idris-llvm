// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "../common.h"
static long tak(long x, long y, long z) { return y < x ? tak(tak(x - 1, y, z), tak(y - 1, z, x), tak(z - 1, x, y)) : z; }
int main(void) { long n = read_int(), acc = 0; for (long k = 1000; k > 0; k--) acc += tak(n + k % 2, 2 * n / 3, n / 3); printf("%ld\n", acc); return 0; }
