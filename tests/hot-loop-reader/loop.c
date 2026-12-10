// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* The reader's two loops, each named by its assembler label so that its
   symbol is the same on every object format: a straight loop, whose one
   branch is its back edge, and a loop that calls out on one path. */
__attribute__((noinline)) void seen(long x) __asm__("hotloop.seen");
__attribute__((noinline)) long straight(const long *a, long n) __asm__("hotloop.straight");
__attribute__((noinline)) long calling(const long *a, long n) __asm__("hotloop.calling");

volatile long sink;

void seen(long x) { sink = x; }

long straight(const long *a, long n) {
  long s = 0;
  for (long i = 0; i < n; ++i)
    s += a[i];
  return s;
}

long calling(const long *a, long n) {
  long s = 0;
  for (long i = 0; i < n; ++i) {
    if (a[i] < 0)
      seen(a[i]);
    s += a[i];
  }
  return s;
}

int main(void) {
  long a[4] = {1, -2, 3, -4};
  return (int)(straight(a, 4) + calling(a, 4) + 2);
}
