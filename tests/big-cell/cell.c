// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* Bignum cell layout and ownership verification against idris_rt_bignum. */
#include <stdio.h>
#include <string.h>

#include "checked.h"
#include "program.h"
#include "text.h"

static int failures = 0;
static void check(int ok, const char *what, const char *text) {
  if (!ok) { printf("big cell: fails: %s: %s\n", text, what); ++failures; }
}

static idris_rt_big parse(const char *s) {
  const idris_rt_str *t = idris_rt_str_from_utf8(s, strlen(s));
  idris_rt_big big = idris_rt_big_from_str(t);
  prop_drop_cell(t);
  return big;
}
static const uint64_t *limbs(idris_rt_big big) {
  return (const uint64_t *)((const idris_rt_bignum *)(uintptr_t)big + 1);
}
static int64_t size(idris_rt_big big) { return ((const idris_rt_bignum *)(uintptr_t)big)->size; }

struct value { const char *text; int small; int64_t word, size; uint64_t limbs[4]; };
static const struct value values[] = {
    {"0", 1, 0, 0, {0}},
    {"4611686018427387903", 1, IDRIS_RT_SMALL_MAX, 0, {0}},
    {"-4611686018427387904", 1, IDRIS_RT_SMALL_MIN, 0, {0}},
    {"4611686018427387904", 0, 0, 1, {UINT64_C(1) << 62}},
    {"-4611686018427387905", 0, 0, -1, {(UINT64_C(1) << 62) + 1}},
    {"18446744073709551615", 0, 0, 1, {UINT64_MAX}},
    {"18446744073709551616", 0, 0, 2, {0, 1}},
    {"-18446744073709551616", 0, 0, -2, {0, 1}},
    {"1606938044258990275541962092341162602522202993782792835301381", 0, 0, 4, {5, 0, 0, 256}},
};

struct constant { idris_rt_bignum cell; uint64_t limbs[4]; };

static int shows(idris_rt_big big, const char *text) {
  const idris_rt_str *shown = prop_text_big(big);
  int same = shown->bytes == strlen(text) && memcmp(idris_rt_str_bytes(shown), text, shown->bytes) == 0;
  prop_drop_cell(shown);
  return same;
}

static void checkValue(const struct value *v) {
  idris_rt_big b = parse(v->text);
  if (v->small) {
    check(idris_rt_word_is_small(b) && idris_rt_small_value(b) == v->word, "small word", v->text);
    prop_drop_big(b);
    return;
  }
  check(!idris_rt_word_is_small(b), "even word", v->text);
  check(((const idris_rt_header *)(uintptr_t)b)->info == IDRIS_RT_INFO_UNTAGGED, "bignum header", v->text);
  int64_t n = v->size < 0 ? -v->size : v->size;
  int same = size(b) == v->size;
  check(same, "signed limb count", v->text);
  for (int64_t i = 0; same && i < n; ++i) same = limbs(b)[i] == v->limbs[i];
  check(same, "limbs match", v->text);

  struct constant c = {{{IDRIS_RT_START_UNCOUNTED, IDRIS_RT_INFO_UNTAGGED}, v->size}, {0}};
  memcpy(c.limbs, v->limbs, sizeof c.limbs);
  idris_rt_big laid = (idris_rt_big)(uintptr_t)&c;
  check(idris_rt_big_cmp(laid, b) == 0 && shows(laid, v->text), "runtime reads laid cell", v->text);
  c.limbs[0] ^= 1;
  check(idris_rt_big_cmp(laid, b) != 0 && !shows(laid, v->text), "lowest limb one off differs", v->text);
  prop_drop_big(b);
}

static void body(void) {
  uint64_t before = prop_held();
  for (size_t i = 0; i < sizeof values / sizeof values[0]; ++i) checkValue(&values[i]);
  idris_rt_big a = parse(values[8].text), b = parse("-18446744073709551616"), minusA = idris_rt_big_neg(a);
  idris_rt_big d = idris_rt_big_add(b, minusA), top = parse(values[1].text), one = parse("1");
  idris_rt_big past = idris_rt_big_add(top, one);
  check(size(d) == -4 && limbs(d)[0] == 5 && limbs(d)[1] == 1 && limbs(d)[2] == 0 && limbs(d)[3] == 256,
        "sum cell layout", "-2^64 - (2^200 + 5)");
  check(!idris_rt_word_is_small(past) && size(past) == 1 && limbs(past)[0] == UINT64_C(1) << 62,
        "sum past small range", "2^62 - 1 + 1");
  idris_rt_big drop[] = {a, b, minusA, d, top, one, past};
  for (size_t i = 0; i < sizeof drop / sizeof drop[0]; ++i) prop_drop_big(drop[i]);
  check(prop_held() == before, "all freed", "every big");
  if (failures == 0) printf("big cell: every check holds as idris_rt.h lays a bignum out\n");
  fflush(stdout);
  if (failures != 0) idris_rt_exit(1);
}

IDRIS_RT_TEST_PROGRAM("cell", 256 * 1024);
int main(int argc, char **argv) { idris_rt_test_start(body, argc, argv); }