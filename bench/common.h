// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#pragma once
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static inline long read_int(void) {
  long n = 0;
  int c;
  while ((c = getchar()) >= '0' && c <= '9') n = n * 10 + (c - '0');
  return n;
}

static inline uint8_t *read_all(size_t *n) {
  size_t cap = 1 << 20, len = 0, got;
  uint8_t *buf = malloc(cap);
  while ((got = fread(buf + len, 1, cap - len, stdin)) > 0) {
    len += got;
    if (len == cap) { cap *= 2; buf = realloc(buf, cap); }
  }
  *n = len;
  return buf;
}
