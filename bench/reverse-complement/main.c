// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* reverse-complement on one core, single-threaded. */
#include "../common.h"

static char comp[256];

static void put_sequence(char *seq, long len) {
  for (long i = 0, j = len - 1; i < j; i++, j--) { char t = seq[i]; seq[i] = seq[j]; seq[j] = t; }
  for (long i = 0; i < len; i += 60) {
    long m = len - i < 60 ? len - i : 60;
    fwrite(seq + i, 1, m, stdout);
    putchar('\n');
  }
}

int main(void) {
  for (int c = 0; c < 256; c++) comp[c] = (char)c;
  const char *from = "ACGTUMRWSYKVHDBNacgtumrwsykvhdbn", *to = "TGCAAKYWSRMBDHVNTGCAAKYWSRMBDHVN";
  for (int i = 0; from[i]; i++) comp[(unsigned char)from[i]] = to[i];
  size_t len = 0;
  uint8_t *buf = read_all(&len);
  char *seq = malloc(len + 1);
  long slen = 0;
  for (size_t i = 0; i < len;) {
    if (buf[i] == '>') {
      if (slen) { put_sequence(seq, slen); slen = 0; }
      size_t j = i;
      while (j < len && buf[j] != '\n') j++;
      fwrite(buf + i, 1, j - i, stdout);
      putchar('\n');
      i = j + 1;
    } else if (buf[i] == '\n') {
      i++;
    } else {
      seq[slen++] = comp[buf[i++]];
    }
  }
  if (slen) put_sequence(seq, slen);
  free(seq);
  free(buf);
  return 0;
}
