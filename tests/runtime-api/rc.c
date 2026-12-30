// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* Reference counting, saturation, buffer copies, strings/bignums, reuse tokens, leak, and crash. */
#include <stdio.h>
#include <string.h>

#include "checked.h"
#include "program.h"
#include "text.h"

static int failures = 0;

static void check(int ok, const char *what) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", what);
    ++failures;
  }
}

static idris_rt_header *hdr(const void *o) { return (idris_rt_header *)o; }
static uint32_t count(const void *o) { return hdr(o)->count; }
static uint64_t live(void) { return prop_held(); }
static void **slot(void *cell, size_t offset) { return (void **)((char *)cell + offset); }
static const idris_rt_str *text(const char *s) { return idris_rt_str_from_utf8(s, strlen(s)); }

static void *con(uint32_t tag, uint32_t objs, void *const *fields, int64_t plain) {
  void *cell = prop_cell(8 + 8 * (size_t)objs + 8, tag);
  for (uint32_t i = 0; i < objs; ++i)
    *slot(cell, 8 + 8 * (size_t)i) = fields[i];
  memcpy((char *)cell + 8 + 8 * (size_t)objs, &plain, sizeof plain);
  return cell;
}

static void *cons(int64_t head, void *tail) { return con(1, 1, &tail, head); }

static void dropCons(void *cell) {
  if (cell != NULL && idris_rt_last_cell(hdr(cell)))
    idris_rt_free_token(hdr(cell));
}

static struct {
  idris_rt_header header;
  void *tail;
  int64_t head;
} persistentCons = {{0, 1u | 1u << 16}, NULL, 7};
static idris_rt_header persistentNil = {0, 0};

static void noOps(void) {
  void *statics[] = {&persistentCons, &persistentNil};
  uint64_t before = live();
  int never = 1;
  for (size_t i = 0; i < sizeof statics / sizeof statics[0]; ++i) {
    void *o = statics[i];
    idris_rt_inc_cell(o);
    never = never && !idris_rt_last_cell(o) && !idris_rt_last_cell(o) && !idris_rt_last_maybe_cell(o);
  }
  never = never && !idris_rt_last_maybe_cell(NULL);
  check(never, "no kind's last is true of NULL or static data");
  check(!idris_rt_is_unique(&persistentCons.header) && !idris_rt_is_unique(&persistentNil),
        "static data is not exclusive");
  check(persistentCons.header.count == 0 && persistentNil.count == 0,
        "static data keeps count 0 through every inc and dec");
  check(persistentCons.header.info == (1u | 1u << 16) && persistentCons.head == 7,
        "static data is not written");
  check(live() == before, "NULL and static data are no cells held");
}

static void balance(void) {
  uint64_t before = live();
  const uint32_t tag = UINT32_C(0xffff0000);
  void *c = prop_cell(16, tag);
  check(live() == before + 1 && idris_rt_is_unique(c), "a new cell is live and exclusive");
  for (int i = 0; i < 7; ++i)
    idris_rt_inc_cell(c);
  check(count(c) == 8 && !idris_rt_is_unique(c), "inc adds to count and drops exclusivity");
  int lastSeen = 0;
  for (int i = 0; i < 7; ++i)
    lastSeen = lastSeen || idris_rt_last_cell(c);
  check(!lastSeen && count(c) == 1 && idris_rt_is_unique(c),
        "last takes count back to 1, never last while shared");
  check(live() == before + 1 && idris_rt_last_cell(c) && count(c) == 1 && live() == before + 1,
        "last returns true at 1 without freeing");
  check(hdr(c)->info == tag, "counting preserves full constructor tag");
  idris_rt_free_token(c);
  check(live() == before, "free_token frees the dead cell");
}

static void saturation(void) {
  uint64_t before = live();
  void *c = prop_cell(16, 0);
  hdr(c)->count = UINT32_MAX - 2;
  idris_rt_inc_cell(c);
  check(count(c) == UINT32_MAX - 1, "inc below saturation counts");
  idris_rt_inc_cell(c);
  check(count(c) == UINT32_MAX, "inc reaches saturated count");
  idris_rt_inc_cell(c);
  int never = !idris_rt_last_cell(c) && !idris_rt_last_cell(c);
  check(never && count(c) == UINT32_MAX && !idris_rt_is_unique(c) && live() == before + 1,
        "saturated cell never changes, is never exclusive, never freed");
  hdr(c)->count = 1;
  prop_drop_cell(c);
  check(live() == before, "taken-back saturated cell is freed");
}

static double *doubleAt(idris_rt_array *a, size_t i) {
  return (double *)(void *)(idris_rt_array_bytes(a) + 8 * i);
}

static void bufferCopies(void) {
  uint64_t before = live();
  idris_rt_array *grid = prop_array(9 * 8), *col = prop_array(3 * 8), *blk = prop_array(6 * 8);
  for (size_t i = 0; i < 9; ++i)
    *doubleAt(grid, i) = (double)i;
  for (int64_t i = 0; i < 3; ++i)
    idris_rt_io_buffer_copy(grid, (3 * i + 1) * 8, 8, col, i * 8);
  check(*doubleAt(col, 0) == 1.0 && *doubleAt(col, 1) == 4.0 && *doubleAt(col, 2) == 7.0,
        "strided column read");
  for (size_t i = 0; i < 3; ++i)
    *doubleAt(col, i) = 10.0 + (double)i;
  for (int64_t i = 0; i < 3; ++i)
    idris_rt_io_buffer_copy(col, i * 8, 8, grid, (3 * i + 2) * 8);
  const double wanted[] = {0, 1, 10, 3, 4, 11, 6, 7, 12};
  check(memcmp(idris_rt_array_bytes(grid), wanted, sizeof wanted) == 0, "strided column write");

  char *p = idris_rt_array_bytes(blk);
  idris_rt_io_buffer_copy(grid, 0, 6 * 8, blk, 0);
  check(memcmp(p, wanted, 6 * 8) == 0, "block copy");
  idris_rt_io_buffer_copy(blk, 0, 6 * 8, blk, 0);
  check(memcmp(p, wanted, 6 * 8) == 0, "self copy");
  *doubleAt(blk, 0) = -1.0;
  idris_rt_io_buffer_copy(grid, 0, 0, blk, 0);
  check(*doubleAt(blk, 0) == -1.0, "zero-byte copy");
  idris_rt_io_buffer_copy(grid, 4 * 8, 8, col, 0);
  check(*doubleAt(col, 0) == 4.0 && *doubleAt(col, 1) == 11.0 && *doubleAt(col, 2) == 12.0,
        "scalar copy");
  memcpy(p, "0123456789", 10);
  idris_rt_io_buffer_copy(blk, 0, 8, blk, 1);
  check(memcmp(p, "0012345679", 10) == 0, "overlapping copy up");
  idris_rt_io_buffer_copy(blk, 1, 8, blk, 0);
  check(memcmp(p, "0123456779", 10) == 0, "overlapping copy down");
  check(grid->length == 72 && col->length == 24 && blk->length == 48 &&
        count(grid) == 1 && count(col) == 1 && count(blk) == 1 && live() == before + 3,
        "copies preserve lengths, counts, and live cells");
  prop_drop_cell(grid);
  prop_drop_cell(col);
  prop_drop_cell(blk);
  check(live() == before, "buffer cells freed");
}

static const idris_rt_str *joined(const idris_rt_str *a, const idris_rt_str *b) {
  idris_rt_str *s = idris_rt_str_alloc(idris_rt_str_bytes_length(a) + idris_rt_str_bytes_length(b),
                                       idris_rt_str_length(a) + idris_rt_str_length(b));
  idris_rt_str_put_str(s, idris_rt_str_put_str(s, 0, a), b);
  return s;
}

extern void idris_rt_free_str(idris_rt_header *cell);

static void stringsAndBignums(void) {
  uint64_t before = live();
  char bytes[129 - sizeof(idris_rt_str)];
  memset(bytes, 'x', sizeof bytes);
  for (size_t n = sizeof bytes - 1; n <= sizeof bytes; ++n) {
    const idris_rt_str *s = idris_rt_str_from_utf8(bytes, n);
    check(s->header.info == (n == sizeof bytes ? 0u : 128u), "string size hint ends at 128 bytes");
    if (idris_rt_last_cell(hdr(s)))
      idris_rt_free_str(hdr(s));
    check(live() == before, "sized and unsized string free");
  }
  const idris_rt_str *a = text("héllo"), *b = text(" wörld"), *ascii = text("ascii"), *empty = text("");
  check(count(a) == 1 && a->bytes == 6 && a->header.info == sizeof(*a) + a->bytes, "short string size hint");
  check(ascii->header.info == sizeof(*ascii) + ascii->bytes && ascii->scalars == ascii->bytes, "ascii string");
  check(count(empty) == 0 && empty->header.info == 0 && live() == before + 3, "empty string is persistent");
  const idris_rt_str *ab = joined(a, b);
  check(count(ab) == 1 && live() == before + 4, "joined string");
  const idris_rt_str *ae = joined(a, empty), *ea = joined(empty, a);
  check(count(ae) == 1 && count(ea) == 1 && count(a) == 1 && ae->bytes == a->bytes &&
        memcmp(idris_rt_str_bytes(ae), idris_rt_str_bytes(a), a->bytes) == 0, "join with empty");
  const idris_rt_str *r = idris_rt_str_reverse(empty), *whole = idris_rt_str_drop_bytes(a, 0);
  const idris_rt_str *none = idris_rt_str_drop_bytes(a, 100), *rest = idris_rt_str_drop_bytes(a, 2);
  check(r == empty && count(empty) == 0 && whole != a && count(whole) == 1 && whole->bytes == a->bytes &&
        none == empty && rest != a && count(rest) == 1 && rest->bytes == 5 && rest->scalars == 4 &&
        memcmp(idris_rt_str_bytes(rest), "\xC3\xA9llo", 5) == 0 && rest->header.info == sizeof(*rest) + rest->bytes,
        "reverse and drop_bytes");
  const idris_rt_str *strings[] = {ae, ea, ab, a, b, ascii, empty, r, whole, none, rest};
  for (size_t i = 0; i < sizeof strings / sizeof strings[0]; ++i)
    prop_drop_cell(strings[i]);
  check(live() == before, "strings freed");

  const idris_rt_str *digits = text("123456789012345678901234567890");
  idris_rt_big x = idris_rt_big_from_str(digits);
  prop_drop_cell(digits);
  check((x & 1) == 0 && count((void *)(uintptr_t)x) == 1 &&
        hdr((void *)(uintptr_t)x)->info == IDRIS_RT_INFO_UNTAGGED, "large big header");
  idris_rt_big y = idris_rt_big_mul(x, x), zero = idris_rt_big_sub(y, y);
  check(zero == 1, "small zero word");
  uint64_t untold = live();
  const idris_rt_str *shown = prop_text_big(y);
  check(count((void *)(uintptr_t)y) == 1 && live() == untold + 1, "big text borrows big");
  prop_drop_cell(shown);
  prop_drop_big(zero);
  prop_drop_big(y);
  check(live() == before + 1, "big freed");
  prop_drop_big(x);
  check(live() == before, "all freed");
}

static void tokens(void) {
  uint64_t before = live();
  void *unique = cons(1, NULL), *shared = cons(2, NULL);
  idris_rt_inc_cell(shared);
  void *fields[] = {unique, shared};
  void *cell = con(2, 2, fields, 0);
  check(idris_rt_is_unique(cell), "new cell is exclusive");
  dropCons(unique);
  dropCons(shared);
  check(live() == before + 2 && count(shared) == 1, "moved fields keep refs");
  hdr(cell)->info = 9;
  *slot(cell, 8) = shared;
  *slot(cell, 16) = NULL;
  check(idris_rt_last_cell(hdr(cell)), "reused cell last ref");
  dropCons(*slot(cell, 8));
  idris_rt_free_token(hdr(cell));
  check(live() == before, "reused cell freed");

  void *other[] = {cons(3, NULL), NULL};
  cell = con(2, 2, other, 0);
  dropCons(other[0]);
  idris_rt_free_token(cell);
  check(live() == before, "free_token frees exclusive cell");

  void *twice = cons(4, NULL);
  idris_rt_inc_cell(twice);
  check(!idris_rt_is_unique(twice) && !idris_rt_last_cell(twice), "shared cell");
  dropCons(twice);
  check(live() == before, "shared cell freed");
}

static const struct { uint32_t length; char bytes[16]; } place = {14, "Main.idr:3:7: "};
static const char *mode = "";

static void body(void) {
  if (strcmp(mode, "leak") == 0) { prop_cell(16, 0); return; }
  if (strcmp(mode, "crash") == 0) { prop_cell(16, 0); idris_rt_crash_at(0, (void *)&place); }
  noOps();
  balance();
  saturation();
  bufferCopies();
  stringsAndBignums();
  tokens();
  char line[64];
  int n = failures == 0 ? snprintf(line, sizeof line, "rc: every check holds as idris_rt.h defines them\n")
                        : snprintf(line, sizeof line, "rc: %d checks fail\n", failures);
  const idris_rt_str *s = idris_rt_str_from_utf8(line, (size_t)n);
  idris_rt_io_put_str(s);
  prop_drop_cell(s);
  if (failures != 0) idris_rt_exit(1);
}

IDRIS_RT_TEST_PROGRAM("rc", 256 * 1024);

int main(int argc, char **argv) {
  mode = argc > 1 ? argv[1] : "";
  idris_rt_test_start(body, argc, argv);
}