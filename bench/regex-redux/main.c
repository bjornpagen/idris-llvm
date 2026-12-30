// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* regex-redux on one core: parse each pattern into a 64-bit Thompson NFA,
   determinize into a flat 256-column int16_t DFA, and scan in O(N) time. */
#include "../common.h"
#include <string.h>
#include <sys/types.h>

typedef enum { N_EPS, N_BYTE, N_ACCEPT } NKind;
typedef struct { NKind kind; int a, b; uint8_t match[256]; } NState;
typedef struct { NState st[64]; int n; } NFA;
typedef struct { uint8_t match[256]; int star; } Atom;
typedef struct { int16_t *trans; uint8_t *accept; } DFA;

static uint64_t parse_nfa(const char *p, NFA *nfa) {
  nfa->n = 1;
  nfa->st[0].kind = N_ACCEPT;
  uint64_t start_mask = 0;
  for (;;) {
    Atom seq[64];
    int nseq = 0;
    while (*p && *p != '|') {
      if (*p == '*' && nseq > 0) {
        seq[nseq - 1].star = 1;
        p++;
      } else {
        Atom *a = &seq[nseq++];
        memset(a, 0, sizeof *a);
        if (*p == '\\' && p[1]) {
          p++;
          a->match[(uint8_t)*p++] = 1;
        } else if (*p == '.') {
          memset(a->match, 1, 256);
          a->match['\n'] = 0;
          p++;
        } else if (*p == '[') {
          int neg = (*++p == '^');
          if (neg) p++;
          while (*p && *p != ']') a->match[(uint8_t)*p++] = 1;
          if (*p == ']') p++;
          if (neg) for (int c = 0; c < 256; c++) a->match[c] ^= 1;
        } else {
          a->match[(uint8_t)*p++] = 1;
        }
      }
    }
    int cur = 0;
    for (int i = nseq - 1; i >= 0; i--) {
      if (seq[i].star) {
        int split = nfa->n++, body = nfa->n++;
        nfa->st[body] = (NState){N_BYTE, split, 0, {0}};
        memcpy(nfa->st[body].match, seq[i].match, 256);
        nfa->st[split] = (NState){N_EPS, body, cur, {0}};
        cur = split;
      } else {
        int id = nfa->n++;
        nfa->st[id] = (NState){N_BYTE, cur, 0, {0}};
        memcpy(nfa->st[id].match, seq[i].match, 256);
        cur = id;
      }
    }
    start_mask |= 1ULL << cur;
    if (*p != '|') break;
    p++;
  }
  return start_mask;
}

static uint64_t eps_close(const NFA *nfa, uint64_t mask) {
  for (;;) {
    uint64_t next = mask;
    for (int i = 0; i < nfa->n; i++) {
      if (nfa->st[i].kind == N_EPS && (mask & (1ULL << i))) {
        if (nfa->st[i].a >= 0) next |= 1ULL << nfa->st[i].a;
        if (nfa->st[i].b >= 0) next |= 1ULL << nfa->st[i].b;
      }
    }
    if (next == mask) return mask;
    mask = next;
  }
}

static DFA build_dfa(const char *pat) {
  NFA nfa;
  uint64_t start = parse_nfa(pat, &nfa);
  int cap = 32, nstates = 1;
  int16_t *trans = malloc((size_t)cap * 256 * sizeof(int16_t));
  uint8_t *accept = calloc((size_t)cap, 1);
  uint64_t *masks = malloc((size_t)cap * sizeof(uint64_t));
  masks[0] = eps_close(&nfa, start);
  accept[0] = (masks[0] & 1ULL) != 0;
  for (int sid = 0; sid < nstates; sid++) {
    uint64_t dmask = masks[sid];
    for (int b = 0; b < 256; b++) {
      uint64_t raw = 0;
      for (int i = 0; i < nfa.n; i++)
        if (nfa.st[i].kind == N_BYTE && (dmask & (1ULL << i)) && nfa.st[i].match[b])
          raw |= 1ULL << nfa.st[i].a;
      if (!raw) {
        trans[sid * 256 + b] = -1;
        continue;
      }
      uint64_t closed = eps_close(&nfa, raw);
      int found = -1;
      for (int j = 0; j < nstates; j++)
        if (masks[j] == closed) { found = j; break; }
      if (found < 0) {
        if (nstates == cap) {
          cap *= 2;
          trans = realloc(trans, (size_t)cap * 256 * sizeof(int16_t));
          accept = realloc(accept, (size_t)cap);
          masks = realloc(masks, (size_t)cap * sizeof(uint64_t));
        }
        found = nstates++;
        masks[found] = closed;
        accept[found] = (closed & 1ULL) != 0;
      }
      trans[sid * 256 + b] = (int16_t)found;
    }
  }
  free(masks);
  return (DFA){trans, accept};
}

static inline ssize_t match_at(const DFA *d, const uint8_t *buf, size_t len, size_t i) {
  int16_t s = d->trans[buf[i]];
  if (s < 0) return -1;
  ssize_t best = d->accept[s] ? (ssize_t)(i + 1) : -1;
  for (size_t pos = i + 1; pos < len; pos++) {
    s = d->trans[(s << 8) + buf[pos]];
    if (s < 0) break;
    if (d->accept[s]) best = (ssize_t)(pos + 1);
  }
  return best;
}

static long count_matches(const char *pat, const uint8_t *buf, size_t len) {
  DFA d = build_dfa(pat);
  long cnt = 0;
  for (size_t i = 0; i < len;) {
    ssize_t end = match_at(&d, buf, len, i);
    if (end >= 0) { cnt++; i = (size_t)end > i ? (size_t)end : i + 1; }
    else i++;
  }
  free(d.trans); free(d.accept);
  return cnt;
}

static uint8_t *replace_all(const char *pat, const char *rep, const uint8_t *buf, size_t *len_io) {
  DFA d = build_dfa(pat);
  size_t len = *len_io, rlen = strlen(rep), cap = len + (len >> 2) + 64, out_pos = 0, copy_from = 0;
  uint8_t *out = malloc(cap);
  for (size_t i = 0; i < len;) {
    ssize_t end = match_at(&d, buf, len, i);
    if (end >= 0) {
      size_t before = i - copy_from, need = out_pos + before + rlen;
      if (need > cap) { while (cap < need) cap *= 2; out = realloc(out, cap); }
      if (before) memcpy(out + out_pos, buf + copy_from, before);
      out_pos += before;
      if (rlen) memcpy(out + out_pos, rep, rlen);
      out_pos += rlen;
      copy_from = i = (size_t)end > i ? (size_t)end : i + 1;
    } else {
      i++;
    }
  }
  size_t rem = len - copy_from;
  if (out_pos + rem > cap) out = realloc(out, out_pos + rem + 1);
  if (rem) memcpy(out + out_pos, buf + copy_from, rem);
  *len_io = out_pos + rem;
  free(d.trans); free(d.accept);
  return out;
}

int main(void) {
  size_t ilen = 0;
  uint8_t *input = read_all(&ilen);
  static const char *variants[] = {
      "agggtaaa|tttaccct", "[cgt]gggtaaa|tttaccc[acg]", "a[act]ggtaaa|tttacc[agt]t",
      "ag[act]gtaaa|tttac[agt]ct", "agg[act]taaa|ttta[agt]cct", "aggg[acg]aaa|ttt[cgt]ccct",
      "agggt[cgt]aa|tt[acg]accct", "agggta[cgt]a|t[acg]taccct", "agggtaa[cgt]|[acg]ttaccct",
  };
  static const char *pats[] = {"tHa[Nt]", "aND|caN|Ha[DS]|WaS", "a[NSt]|BY", "<[^>]*>", "\\|[^|][^|]*\\|"};
  static const char *reps[] = {"<4>", "<3>", "<2>", "|", "-"};
  size_t slen = ilen;
  uint8_t *seq = replace_all(">.*\n|\n", "", input, &slen);
  for (int i = 0; i < 9; i++) printf("%s %ld\n", variants[i], count_matches(variants[i], seq, slen));
  uint8_t *cur = seq;
  size_t clen = slen;
  for (int i = 0; i < 5; i++) {
    uint8_t *next = replace_all(pats[i], reps[i], cur, &clen);
    if (cur != seq) free(cur);
    cur = next;
  }
  printf("\n%zu\n%zu\n%zu\n", ilen, slen, clen);
  free(input); free(seq);
  if (cur != seq) free(cur);
  return 0;
}
