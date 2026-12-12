// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* regex-redux on one core, the exact same algorithm as Main.idr here:
   parse each regex pattern into an AST, compile to a 64-bit bitmask
   Thompson NFA, determinize by subset construction into a flat 256-column
   int16_t DFA transition table, and scan the byte buffer in O(N) time. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum { RE_LIT, RE_ANY, RE_CLS, RE_STAR, RE_SEQ, RE_ALT } ReKind;

typedef struct Re Re;
struct Re {
  ReKind kind;
  uint8_t byte;
  int neg;
  uint8_t cls[256];
  Re *sub;
  Re **items;
  int nitems;
};

static Re *re_new(ReKind k) {
  Re *r = calloc(1, sizeof *r);
  r->kind = k;
  return r;
}

static void re_free(Re *r) {
  if (!r) return;
  if (r->sub) re_free(r->sub);
  for (int i = 0; i < r->nitems; i++) re_free(r->items[i]);
  free(r->items);
  free(r);
}

static Re *parse_atom(const char **p) {
  unsigned char c = (unsigned char)**p;
  if (c == '\\' && (*p)[1]) {
    (*p)++;
    Re *r = re_new(RE_LIT);
    r->byte = (uint8_t)**p;
    (*p)++;
    return r;
  }
  if (c == '.') {
    (*p)++;
    return re_new(RE_ANY);
  }
  if (c == '[') {
    (*p)++;
    Re *r = re_new(RE_CLS);
    if (**p == '^') { r->neg = 1; (*p)++; }
    while (**p && **p != ']') {
      r->cls[(unsigned char)**p] = 1;
      (*p)++;
    }
    if (**p == ']') (*p)++;
    return r;
  }
  Re *r = re_new(RE_LIT);
  r->byte = (uint8_t)c;
  (*p)++;
  return r;
}

static Re *parse_re(const char *s) {
  const char *p = s;
  Re *alt = re_new(RE_ALT);
  int alt_cap = 4;
  alt->items = malloc((size_t)alt_cap * sizeof(Re *));
  for (;;) {
    Re *seq = re_new(RE_SEQ);
    int seq_cap = 8;
    seq->items = malloc((size_t)seq_cap * sizeof(Re *));
    while (*p && *p != '|') {
      if (*p == '*' && seq->nitems > 0) {
        p++;
        Re *st = re_new(RE_STAR);
        st->sub = seq->items[seq->nitems - 1];
        seq->items[seq->nitems - 1] = st;
      } else {
        if (seq->nitems == seq_cap) {
          seq_cap *= 2;
          seq->items = realloc(seq->items, (size_t)seq_cap * sizeof(Re *));
        }
        seq->items[seq->nitems++] = parse_atom(&p);
      }
    }
    if (alt->nitems == alt_cap) {
      alt_cap *= 2;
      alt->items = realloc(alt->items, (size_t)alt_cap * sizeof(Re *));
    }
    alt->items[alt->nitems++] = seq;
    if (*p == '|') p++;
    else break;
  }
  return alt;
}

typedef enum { N_EPS, N_BYTE, N_ACCEPT } NKind;
typedef struct {
  NKind kind;
  int a, b;
  uint8_t match[256];
} NState;

typedef struct {
  NState st[64];
  int n;
} NFA;

static int compile_re(NFA *nfa, const Re *r, int cont) {
  switch (r->kind) {
    case RE_LIT: {
      int id = nfa->n++;
      nfa->st[id].kind = N_BYTE;
      nfa->st[id].a = cont;
      memset(nfa->st[id].match, 0, 256);
      nfa->st[id].match[r->byte] = 1;
      return id;
    }
    case RE_ANY: {
      int id = nfa->n++;
      nfa->st[id].kind = N_BYTE;
      nfa->st[id].a = cont;
      memset(nfa->st[id].match, 1, 256);
      nfa->st[id].match['\n'] = 0;
      return id;
    }
    case RE_CLS: {
      int id = nfa->n++;
      nfa->st[id].kind = N_BYTE;
      nfa->st[id].a = cont;
      for (int c = 0; c < 256; c++) nfa->st[id].match[c] = (uint8_t)(r->cls[c] != r->neg);
      return id;
    }
    case RE_SEQ: {
      int cur = cont;
      for (int i = r->nitems - 1; i >= 0; i--) cur = compile_re(nfa, r->items[i], cur);
      return cur;
    }
    case RE_ALT: {
      if (r->nitems == 0) {
        int id = nfa->n++;
        nfa->st[id].kind = N_EPS;
        nfa->st[id].a = -1;
        nfa->st[id].b = -1;
        return id;
      }
      int cur = compile_re(nfa, r->items[r->nitems - 1], cont);
      for (int i = r->nitems - 2; i >= 0; i--) {
        int s1 = compile_re(nfa, r->items[i], cont);
        int id = nfa->n++;
        nfa->st[id].kind = N_EPS;
        nfa->st[id].a = s1;
        nfa->st[id].b = cur;
        cur = id;
      }
      return cur;
    }
    case RE_STAR: {
      int split = nfa->n++;
      int body = compile_re(nfa, r->sub, split);
      nfa->st[split].kind = N_EPS;
      nfa->st[split].a = body;
      nfa->st[split].b = cont;
      return split;
    }
  }
  return cont;
}

static uint64_t eps_close(const NFA *nfa, uint64_t mask) {
  for (;;) {
    uint64_t next = mask;
    for (int i = 0; i < nfa->n; i++) {
      if (nfa->st[i].kind == N_EPS && (mask & (1ULL << i))) {
        if (nfa->st[i].a >= 0) next |= (1ULL << nfa->st[i].a);
        if (nfa->st[i].b >= 0) next |= (1ULL << nfa->st[i].b);
      }
    }
    if (next == mask) return mask;
    mask = next;
  }
}

typedef struct {
  int16_t *trans;
  uint8_t *accept;
  int nstates;
} DFA;

static DFA build_dfa(const char *pat) {
  Re *re = parse_re(pat);
  NFA nfa;
  nfa.n = 1;
  nfa.st[0].kind = N_ACCEPT;
  int start = compile_re(&nfa, re, 0);
  re_free(re);

  int cap = 32;
  int16_t *trans = malloc((size_t)cap * 256 * sizeof(int16_t));
  uint8_t *accept = calloc((size_t)cap, 1);
  uint64_t *masks = malloc((size_t)cap * sizeof(uint64_t));

  masks[0] = eps_close(&nfa, 1ULL << start);
  accept[0] = (masks[0] & 1ULL) ? 1 : 0;
  int nstates = 1;

  for (int sid = 0; sid < nstates; sid++) {
    uint64_t dmask = masks[sid];
    for (int b = 0; b < 256; b++) {
      uint64_t raw = 0;
      for (int i = 0; i < nfa.n; i++) {
        if (nfa.st[i].kind == N_BYTE && (dmask & (1ULL << i)) && nfa.st[i].match[b]) {
          raw |= (1ULL << nfa.st[i].a);
        }
      }
      if (raw == 0) {
        trans[sid * 256 + b] = -1;
      } else {
        uint64_t closed = eps_close(&nfa, raw);
        int found = -1;
        for (int j = 0; j < nstates; j++) {
          if (masks[j] == closed) { found = j; break; }
        }
        if (found < 0) {
          if (nstates == cap) {
            cap *= 2;
            trans = realloc(trans, (size_t)cap * 256 * sizeof(int16_t));
            accept = realloc(accept, (size_t)cap);
            masks = realloc(masks, (size_t)cap * sizeof(uint64_t));
          }
          found = nstates++;
          masks[found] = closed;
          accept[found] = (closed & 1ULL) ? 1 : 0;
        }
        trans[sid * 256 + b] = (int16_t)found;
      }
    }
  }
  free(masks);
  DFA dfa = {trans, accept, nstates};
  return dfa;
}

static void free_dfa(DFA *d) {
  free(d->trans);
  free(d->accept);
}

static inline ssize_t run_anchored(const int16_t *trans, const uint8_t *accept,
                                   const uint8_t *buf, size_t len, int state, size_t pos, ssize_t best) {
  while (pos < len) {
    int16_t nxt = trans[(state << 8) + buf[pos]];
    if (nxt < 0) return best;
    pos++;
    if (accept[nxt]) best = (ssize_t)pos;
    state = nxt;
  }
  return best;
}

static long count_matches(const char *pat, const uint8_t *buf, size_t len) {
  DFA d = build_dfa(pat);
  const int16_t *trans = d.trans;
  const uint8_t *accept = d.accept;
  long cnt = 0;
  size_t i = 0;
  while (i < len) {
    int16_t s1 = trans[buf[i]];
    if (s1 < 0) {
      i++;
    } else {
      ssize_t best0 = accept[s1] ? (ssize_t)(i + 1) : -1;
      ssize_t end = run_anchored(trans, accept, buf, len, s1, i + 1, best0);
      if (end >= 0) {
        cnt++;
        i = (size_t)end > i ? (size_t)end : i + 1;
      } else {
        i++;
      }
    }
  }
  free_dfa(&d);
  return cnt;
}

static uint8_t *replace_all(const char *pat, const char *rep, const uint8_t *buf, size_t *len_io) {
  DFA d = build_dfa(pat);
  const int16_t *trans = d.trans;
  const uint8_t *accept = d.accept;
  size_t len = *len_io;
  size_t rlen = strlen(rep);
  size_t cap = len + (len >> 2) + 64;
  uint8_t *out = malloc(cap);
  size_t out_pos = 0, copy_from = 0, i = 0;

  while (i < len) {
    int16_t s1 = trans[buf[i]];
    if (s1 < 0) {
      i++;
    } else {
      ssize_t best0 = accept[s1] ? (ssize_t)(i + 1) : -1;
      ssize_t end = run_anchored(trans, accept, buf, len, s1, i + 1, best0);
      if (end >= 0) {
        size_t before = i - copy_from;
        size_t need = out_pos + before + rlen;
        if (need > cap) {
          while (cap < need) cap *= 2;
          out = realloc(out, cap);
        }
        if (before > 0) memcpy(out + out_pos, buf + copy_from, before);
        out_pos += before;
        if (rlen > 0) memcpy(out + out_pos, rep, rlen);
        out_pos += rlen;
        size_t next_i = (size_t)end > i ? (size_t)end : i + 1;
        copy_from = next_i;
        i = next_i;
      } else {
        i++;
      }
    }
  }
  size_t rem = len - copy_from;
  if (out_pos + rem > cap) {
    cap = out_pos + rem + 1;
    out = realloc(out, cap);
  }
  if (rem > 0) memcpy(out + out_pos, buf + copy_from, rem);
  out_pos += rem;
  *len_io = out_pos;
  free_dfa(&d);
  return out;
}

static uint8_t *read_all(size_t *n) {
  size_t cap = 1 << 20, len = 0;
  uint8_t *buf = malloc(cap);
  size_t got;
  while ((got = fread(buf + len, 1, cap - len, stdin)) > 0) {
    len += got;
    if (len == cap) {
      cap *= 2;
      buf = realloc(buf, cap);
    }
  }
  *n = len;
  return buf;
}

int main(void) {
  size_t ilen = 0;
  uint8_t *input = read_all(&ilen);
  static const char strip[] = ">.*\n|\n";
  static const char *variants[] = {
      "agggtaaa|tttaccct",
      "[cgt]gggtaaa|tttaccc[acg]",
      "a[act]ggtaaa|tttacc[agt]t",
      "ag[act]gtaaa|tttac[agt]ct",
      "agg[act]taaa|ttta[agt]cct",
      "aggg[acg]aaa|ttt[cgt]ccct",
      "agggt[cgt]aa|tt[acg]accct",
      "agggta[cgt]a|t[acg]taccct",
      "agggtaa[cgt]|[acg]ttaccct",
  };
  static const char *pats[] = {"tHa[Nt]", "aND|caN|Ha[DS]|WaS", "a[NSt]|BY", "<[^>]*>",
                               "\\|[^|][^|]*\\|"};
  static const char *reps[] = {"<4>", "<3>", "<2>", "|", "-"};

  size_t slen = ilen;
  uint8_t *seq = replace_all(strip, "", input, &slen);
  for (int i = 0; i < 9; i++) printf("%s %ld\n", variants[i], count_matches(variants[i], seq, slen));
  uint8_t *cur = seq;
  size_t clen = slen;
  for (int i = 0; i < 5; i++) {
    uint8_t *next = replace_all(pats[i], reps[i], cur, &clen);
    if (cur != seq) free(cur);
    cur = next;
  }
  printf("\n%zu\n%zu\n%zu\n", ilen, slen, clen);
  free(input);
  free(seq);
  if (cur != seq) free(cur);
  return 0;
}
