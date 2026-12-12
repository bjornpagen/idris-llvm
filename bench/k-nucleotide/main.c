// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* Count all windows of each length on one core. Short packed fragments
   index their counts directly. Longer keys use linear probing, with a
   zero count marking an empty slot even when the key itself is zero. */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned long long Key;
typedef struct { Key key; long count; } Slot;
typedef struct { Slot *slots; size_t mask; } Table;

static Table table_new(size_t cap) {
  Table t = {calloc(cap, sizeof(Slot)), cap - 1};
  if (!t.slots) exit(111);
  return t;
}

static Slot *table_at(Table t, Key key) {
  size_t i = (key ^ (key >> 15)) & t.mask;
  while (t.slots[i].count && t.slots[i].key != key) i = (i + 1) & t.mask;
  return &t.slots[i];
}

static Table grow(Table old) {
  Table t = table_new(2 * (old.mask + 1));
  for (size_t i = 0; i <= old.mask; i++) {
    Slot s = old.slots[i];
    if (s.count) *table_at(t, s.key) = s;
  }
  free(old.slots);
  return t;
}

static int code(unsigned char c) { return (c >> 1) & 3; } /* A 0, C 1, T 2, G 3 */
static const char letters[] = "ACTG";

static Key pack(const char *s, int k) {
  Key key = 0;
  for (int i = 0; i < k; i++) key = key * 4 + code(s[i]);
  return key;
}

static void dense(const unsigned char *seq, long len, int k, long *counts) {
  unsigned mask = (1u << (2 * k)) - 1, key = 0;
  memset(counts, 0, (mask + 1) * sizeof(*counts));
  if (len < k) return;
  for (int i = 0; i < k - 1; i++) key = key * 4 + seq[i];
  for (long i = k - 1; i < len; i++) {
    key = ((key << 2) | seq[i]) & mask;
    counts[key]++;
  }
}

static Table sparse(const unsigned char *seq, long len, int k) {
  Table t = table_new(8192);
  if (len < k) return t;
  size_t used = 0;
  Key mask = (1ull << (2 * k)) - 1, key = 0;
  for (int i = 0; i < k - 1; i++) key = key * 4 + seq[i];
  for (long i = k - 1; i < len; i++) {
    key = ((key << 2) | seq[i]) & mask;
    Slot *s = table_at(t, key);
    if (s->count++ == 0) {
      s->key = key;
      if (++used * 2 > t.mask) t = grow(t);
    }
  }
  return t;
}

typedef struct { char name[3]; long count; } Freq;
static int by_frequency(const void *a, const void *b) {
  const Freq *x = a, *y = b;
  if (x->count != y->count) return x->count < y->count ? 1 : -1;
  return strcmp(x->name, y->name);
}

static void frequencies(const unsigned char *seq, long len, int k) {
  long counts[16];
  dense(seq, len, k, counts);
  Freq f[16];
  int n = 0;
  for (int i = 0; i < (1 << (2 * k)); i++) {
    Key key = i;
    for (int j = k - 1; j >= 0; j--) { f[n].name[j] = letters[key & 3]; key >>= 2; }
    f[n].name[k] = 0;
    f[n].count = counts[i];
    n++;
  }
  qsort(f, n, sizeof *f, by_frequency);
  for (int i = 0; i < n; i++) printf("%s %.3f\n", f[i].name, 100.0 * f[i].count / (len - k + 1));
  puts("");
}

static void fragment(const unsigned char *seq, long len, const char *frag) {
  int k = (int)strlen(frag);
  Key key = pack(frag, k);
  long count;
  if (k <= 6) {
    long counts[1 << 12];
    dense(seq, len, k, counts);
    count = counts[key];
  } else {
    Table t = sparse(seq, len, k);
    count = table_at(t, key)->count;
    free(t.slots);
  }
  printf("%ld\t%s\n", count, frag);
}

int main(void) {
  char *line = NULL;
  size_t cap = 0;
  ssize_t got;
  while ((got = getline(&line, &cap, stdin)) > 0)
    if (strncmp(line, ">THREE", 6) == 0) break;
  size_t scap = 1 << 20, len = 0;
  unsigned char *seq = malloc(scap);
  if (!seq) return 111;
  while ((got = getline(&line, &cap, stdin)) > 0) {
    if (line[0] == '>') break;
    if (line[got - 1] == '\n') got--;
    if (len + got > scap) {
      scap = 2 * (len + got);
      seq = realloc(seq, scap);
      if (!seq) return 111;
    }
    for (ssize_t i = 0; i < got; i++) seq[len++] = code(line[i]);
  }
  free(line);
  frequencies(seq, len, 1);
  frequencies(seq, len, 2);
  const char *frags[] = {"GGT", "GGTA", "GGTATT", "GGTATTTTAATT", "GGTATTTTAATTTATAGT"};
  for (int i = 0; i < 5; i++) fragment(seq, len, frags[i]);
  free(seq);
  return 0;
}
