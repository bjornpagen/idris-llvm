// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* Reference counting against cells built by hand as idr-lower lays them out,
 * run as a program on the checked runtime, whose count of the cells it holds
 * each check reads: counts, each kind of counted word's entry on the words
 * its kind admits (one more, and one less saying whether it was the last),
 * saturation, a dead cell freed by free_token, arrays born with NULL slots,
 * the copy of a memref's view, and reuse. The runtime frees nothing by what
 * a cell holds: a dead cell is released by its type's release, which the
 * compiler generates and the suite's compiled programs check under this
 * runtime, so a cell here that holds references is given up by the release
 * its shape has, written beside it. A failed check prints a line
 * to standard error. The summary goes through the runtime's output buffer,
 * which the program's end writes; a body that returns with a cell still
 * held ends as the checked runtime's internal error.
 *
 *   rc          every check
 *   rc leak     one cell left held, and the body returns
 *   rc crash    one cell left held, then a crash at a site, which counts
 *               no cell */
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

static idris_rt_header *header(const void *o) { return (idris_rt_header *)o; }
static uint32_t count(const void *o) { return header(o)->count; }
static uint64_t live(void) { return prop_held(); }
static void **slot(void *cell, size_t offset) { return (void **)((char *)cell + offset); }
static void *word(int64_t small) { return (void *)(uintptr_t)((uint64_t)small << 1 | 1); }
static const idris_rt_str *text(const char *s) { return idris_rt_str_from_utf8(s, strlen(s)); }

/* A box of `objs` object slots and one plain word after them. */
static void *con(uint32_t tag, uint32_t objs, void *const *fields, int64_t plain) {
  void *cell = prop_cell(8 + 8 * (size_t)objs + 8, tag);
  for (uint32_t i = 0; i < objs; ++i)
    *slot(cell, 8 + 8 * (size_t)i) = fields[i];
  memcpy((char *)cell + 8 + 8 * (size_t)objs, &plain, sizeof plain);
  return cell;
}

/* A cons cell: the tail in its one object slot, then the head, a plain word. */
static void *cons(int64_t head, void *tail) { return con(1, 1, &tail, head); }

/* One reference less to a cons cell whose tail holds nothing counted, as its
 * type's release gives one up: at the last, its memory freed. Every cons a
 * check here gives up has a NULL tail. */
static void dropCons(void *cell) {
  if (cell != NULL && idris_rt_last_cell(header(cell)))
    idris_rt_free_token(header(cell));
}

/* Static data: persistent, and everything it points to is persistent too. */
static struct {
  idris_rt_header header;
  void *tail;
  int64_t head;
} persistentCons = {{0, 1u | 1u << 16}, NULL, 7};
static idris_rt_header persistentNil = {0, 0};

/* Each kind of counted word's entry on the words its kind admits besides a
 * counted cell, which it leaves alone: static data for every kind, NULL for
 * a cell or NULL and for any word, a small big for a big and for any word. */
static void noOps(void) {
  void *statics[] = {&persistentCons, &persistentNil};
  uint64_t before = live();
  int never = 1;
  for (size_t i = 0; i < sizeof statics / sizeof statics[0]; ++i) {
    void *o = statics[i];
    idris_rt_inc_cell(o);
    never = never && !idris_rt_last_cell(o) && !idris_rt_last_cell(o);
    idris_rt_inc_maybe_cell(o);
    never = never && !idris_rt_last_maybe_cell(o);
    idris_rt_inc_big((idris_rt_big)(uintptr_t)o);
    never = never && !idris_rt_last_big((idris_rt_big)(uintptr_t)o);
    idris_rt_inc_any(o);
    never = never && !idris_rt_last_any(o) && !idris_rt_last_any(o);
  }
  idris_rt_inc_maybe_cell(NULL);
  never = never && !idris_rt_last_maybe_cell(NULL);
  idris_rt_inc_any(NULL);
  never = never && !idris_rt_last_any(NULL);
  void *smalls[] = {word(21), word(-4)};
  for (size_t i = 0; i < sizeof smalls / sizeof smalls[0]; ++i) {
    idris_rt_inc_big((idris_rt_big)(uintptr_t)smalls[i]);
    never = never && !idris_rt_last_big((idris_rt_big)(uintptr_t)smalls[i]);
    idris_rt_inc_any(smalls[i]);
    never = never && !idris_rt_last_any(smalls[i]);
  }
  check(never, "no kind's last is true of NULL, a small big or static data");
  check(!idris_rt_is_unique(&persistentCons.header) && !idris_rt_is_unique(&persistentNil),
        "static data is not exclusive");
  check(persistentCons.header.count == 0 && persistentNil.count == 0,
        "static data keeps count 0 through every kind's inc and dec");
  check(persistentCons.header.info == (1u | 1u << 16) && persistentCons.head == 7,
        "static data is not written");
  check(live() == before, "NULL, small bigs and static data are no cells held");
}

static void balance(void) {
  uint64_t before = live();
  void *c = prop_cell(16, 7);
  check(live() == before + 1, "a new cell is live");
  check(idris_rt_is_unique(c), "a new cell is exclusive");
  for (int i = 0; i < 7; ++i)
    idris_rt_inc_cell(c);
  check(count(c) == 8, "inc adds to the count");
  check(!idris_rt_is_unique(c), "a shared cell is not exclusive");
  int lastSeen = 0;
  for (int i = 0; i < 7; ++i)
    lastSeen = lastSeen || idris_rt_last_cell(c);
  check(!lastSeen && count(c) == 1 && idris_rt_is_unique(c),
        "last takes the count back to 1, never the last while another reference holds it");
  check(live() == before + 1, "a cell stays live while it has a reference");
  check(idris_rt_last_cell(c) && count(c) == 1, "the last reference's last is true, its count left 1");
  check(live() == before + 1, "last frees nothing: a dead cell is its release's to free");
  idris_rt_free_token(c);
  check(live() == before, "free_token frees the dead cell");
}

static void saturation(void) {
  uint64_t before = live();
  void *c = prop_cell(16, 0);
  header(c)->count = UINT32_MAX - 2;
  idris_rt_inc_cell(c);
  check(count(c) == UINT32_MAX - 1, "inc below the saturation point counts");
  idris_rt_inc_cell(c);
  check(count(c) == UINT32_MAX, "inc reaches the saturated count");
  idris_rt_inc_cell(c);
  int never = !idris_rt_last_cell(c) && !idris_rt_last_cell(c);
  check(never && count(c) == UINT32_MAX, "a saturated count never changes, and is never the last");
  check(!idris_rt_is_unique(c), "a saturated cell is not exclusive");
  check(live() == before + 1, "a saturated cell is never freed");
  /* A saturated cell leaks by design; this test takes it back. */
  header(c)->count = 1;
  prop_drop_cell(c);
  check(live() == before, "the cell taken back is freed");
}

/* Descriptors as LLVM lays one out: idris_rt_memref's three words, then the
 * sizes, then the strides, in elements. */
typedef struct {
  idris_rt_memref m;
  int64_t sizes[1], strides[1];
} memref1;
typedef struct {
  idris_rt_memref m;
  int64_t sizes[2], strides[2];
} memref2;

static double *doubleAt(idris_rt_array *a, size_t i) {
  return (double *)(void *)(idris_rt_array_bytes(a) + 8 * i);
}

static memref2 rows(idris_rt_array *a, int64_t rowsOf, int64_t cols) {
  memref2 d = {{a, idris_rt_array_bytes(a), 0}, {rowsOf, cols}, {cols, 1}};
  return d;
}

/* idris_rt_memref_copy, memref.copy of elements that hold no reference
 * that no memcpy covers: each element of one view written over the same
 * place of another, in row-major order, whatever each view's strides, and
 * nothing counted, since a copy of elements that hold references is the
 * compiler's loads and exchanges. */
static void memrefCopies(void) {
  uint64_t before = live();
  idris_rt_array *grid = prop_array(9 * 8);
  idris_rt_array *column = prop_array(3 * 8);
  idris_rt_array *block = prop_array(6 * 8);
  for (size_t i = 0; i < 9; ++i)
    *doubleAt(grid, i) = (double)i;
  memref1 middle = {{grid, idris_rt_array_bytes(grid), 1}, {3}, {3}};
  memref1 contiguous = {{column, idris_rt_array_bytes(column), 0}, {3}, {1}};
  idris_rt_memref_copy(1, 8, &middle.m, &contiguous.m);
  check(*doubleAt(column, 0) == 1.0 && *doubleAt(column, 1) == 4.0 && *doubleAt(column, 2) == 7.0,
        "doubles copied from a column view (stride 3) land in row-major order");
  for (size_t i = 0; i < 3; ++i)
    *doubleAt(column, i) = 10.0 + (double)i;
  memref1 last = {{grid, idris_rt_array_bytes(grid), 2}, {3}, {3}};
  idris_rt_memref_copy(1, 8, &contiguous.m, &last.m);
  check(*doubleAt(grid, 2) == 10.0 && *doubleAt(grid, 5) == 11.0 && *doubleAt(grid, 8) == 12.0 &&
            *doubleAt(grid, 1) == 1.0 && *doubleAt(grid, 4) == 4.0,
        "doubles copied onto a column view (stride 3) land in its column alone");

  memref2 top = rows(grid, 2, 3), whole = rows(block, 2, 3);
  idris_rt_memref_copy(2, 8, &top.m, &whole.m);
  int same = 1;
  for (size_t i = 0; i < 6; ++i)
    same = same && *doubleAt(block, i) == *doubleAt(grid, i);
  check(same, "a 2x3 view of doubles copied onto another lands at the same places");
  idris_rt_memref_copy(2, 8, &whole.m, &whole.m);
  same = 1;
  for (size_t i = 0; i < 6; ++i)
    same = same && *doubleAt(block, i) == *doubleAt(grid, i);
  check(same, "a view copied onto itself is left as it was");

  *doubleAt(block, 0) = -1.0;
  memref2 empty = {{grid, idris_rt_array_bytes(grid), 0}, {0, 3}, {3, 1}};
  memref2 emptyTarget = {{block, idris_rt_array_bytes(block), 0}, {0, 3}, {3, 1}};
  idris_rt_memref_copy(2, 8, &empty.m, &emptyTarget.m);
  check(*doubleAt(block, 0) == -1.0, "a copy with a size of 0 touches nothing");

  idris_rt_memref scalarFrom = {grid, idris_rt_array_bytes(grid), 4};
  idris_rt_memref scalarTo = {column, idris_rt_array_bytes(column), 0};
  idris_rt_memref_copy(0, 8, &scalarFrom, &scalarTo);
  check(*doubleAt(column, 0) == 4.0, "a rank-0 copy writes one element");
  check(live() == before + 3, "a copy of words makes no cell and frees none");

  prop_drop_cell(grid);
  prop_drop_cell(column);
  prop_drop_cell(block);
  check(live() == before, "every cell of the copies is freed once its owner lets go");
}

/* The string a then b, as the runtime builds a concatenation since
 * 1a219b5d8 (idr.str.concat): a string of both sizes, the persistent empty
 * one for none, then each part's bytes written into it in order. */
static const idris_rt_str *joined(const idris_rt_str *a, const idris_rt_str *b) {
  idris_rt_str *s = idris_rt_str_alloc(idris_rt_str_bytes_length(a) + idris_rt_str_bytes_length(b),
                                       idris_rt_str_length(a) + idris_rt_str_length(b));
  idris_rt_str_put_str(s, idris_rt_str_put_str(s, 0, a), b);
  return s;
}

static void stringsAndBignums(void) {
  uint64_t before = live();
  const idris_rt_str *a = text("héllo"), *b = text(" wörld"), *ascii = text("ascii");
  const idris_rt_str *empty = text("");
  check(count(a) == 1 && header(a)->info == IDRIS_RT_INFO_UNTAGGED,
        "a new string is a cell of fields, tag 0, no object slot");
  check(header(ascii)->info == IDRIS_RT_INFO_UNTAGGED &&
            ascii->scalars == ascii->bytes,
        "an ASCII string is a string like any other, its scalars its bytes");
  check(count(empty) == 0 && live() == before + 3, "the empty string is persistent");
  const idris_rt_str *ab = joined(a, b);
  check(count(ab) == 1 && live() == before + 4, "a string built of two is a new string");
  const idris_rt_str *ae = joined(a, empty), *ea = joined(empty, a);
  check(count(ae) == 1 && count(ea) == 1 && count(a) == 1 && ae->bytes == a->bytes &&
            memcmp(idris_rt_str_bytes(ae), idris_rt_str_bytes(a), a->bytes) == 0,
        "a string built of one and the empty string is a new string of its bytes, the part still held once");
  const idris_rt_str *r = idris_rt_str_reverse(empty);
  check(r == empty && count(empty) == 0, "reversing the empty string returns it, still persistent");
  const idris_rt_str *whole = idris_rt_str_drop_bytes(a, 0);
  check(whole != a && count(whole) == 1 && count(a) == 1 && whole->bytes == a->bytes,
        "dropping no bytes returns a new string, never its argument");
  const idris_rt_str *none = idris_rt_str_drop_bytes(a, 100);
  check(none == empty && count(empty) == 0,
        "dropping every byte returns the persistent empty string");
  /* Offset 2 is inside the two bytes of the e with an acute accent, so the
   * rest starts with it. */
  const idris_rt_str *rest = idris_rt_str_drop_bytes(a, 2);
  check(rest != a && count(rest) == 1 && rest->bytes == 5 && rest->scalars == 4 &&
            memcmp(idris_rt_str_bytes(rest), "\xC3\xA9llo", 5) == 0 &&
            header(rest)->info == header(a)->info,
        "dropping some bytes returns a new string with the flag of its source");
  const idris_rt_str *strings[] = {ae, ea, ab, a, b, ascii, empty, r, whole, none, rest};
  for (size_t i = 0; i < sizeof strings / sizeof strings[0]; ++i)
    prop_drop_cell(strings[i]);
  check(live() == before, "strings are freed at their last reference");

  const idris_rt_str *digits = text("123456789012345678901234567890");
  idris_rt_big x = idris_rt_big_from_str(digits);
  prop_drop_cell(digits);
  check((x & 1) == 0 && count((void *)(uintptr_t)x) == 1 &&
            header((void *)(uintptr_t)x)->info == IDRIS_RT_INFO_UNTAGGED,
        "a big outside the small range is a cell of fields, tag 0, no object slot");
  idris_rt_big y = idris_rt_big_mul(x, x);
  idris_rt_big zero = idris_rt_big_sub(y, y);
  check(zero == 1, "a result in the small range is a small word, not a cell");
  uint64_t untold = live();
  const idris_rt_str *shown = prop_text_big(y);
  check(count((void *)(uintptr_t)y) == 1 && live() == untold + 1,
        "a big's text borrows the big and makes no cell but the string it is written into");
  prop_drop_cell(shown);
  prop_drop_big(zero);
  prop_drop_big(y);
  check(live() == before + 1, "bignums are freed at their last reference, a small one is no cell");
  prop_drop_big(x);
  check(live() == before, "nothing of the strings and bignums is left");
}

/* What count.take, cell.recycle and token.free do with a cell whose box
 * dies: when it is exclusive its fields move out with their references and
 * its memory is rewritten in place, or freed alone when nothing reuses it. */
static void tokens(void) {
  uint64_t before = live();
  void *unique = cons(1, NULL), *shared = cons(2, NULL);
  idris_rt_inc_cell(shared);
  void *fields[] = {unique, shared};
  void *cell = con(2, 2, fields, 0);
  check(idris_rt_is_unique(cell), "a new cell is exclusive");
  /* The fields move out, and the moved references are given up. */
  dropCons(unique);
  dropCons(shared);
  check(live() == before + 2 && count(shared) == 1, "the moved fields keep their references");
  /* Reuse: a cell of the same size with a new header and fields, given up
   * as its new constructor's release does: a box of one cons. */
  header(cell)->info = 9;
  *slot(cell, 8) = shared;
  *slot(cell, 16) = NULL;
  check(idris_rt_last_cell(header(cell)), "a reused cell's last reference is its last");
  dropCons(*slot(cell, 8));
  idris_rt_free_token(header(cell));
  check(live() == before, "a reused cell is freed as an ordinary cell");

  void *other[] = {cons(3, NULL), NULL};
  cell = con(2, 2, other, 0);
  dropCons(other[0]);
  idris_rt_free_token(cell);
  check(live() == before, "free_token frees an exclusive cell whose fields moved out");

  void *twice = cons(4, NULL);
  idris_rt_inc_cell(twice);
  check(!idris_rt_is_unique(twice), "a cell with two references is not exclusive");
  check(!idris_rt_last_cell(twice), "a cell with two references loses one, not its last");
  dropCons(twice);
  check(live() == before, "a shared cell is freed with its last reference");
}

static void report(void) {
  char line[64];
  int n = failures == 0 ? snprintf(line, sizeof line, "rc: every check holds as idris_rt.h defines them\n")
                        : snprintf(line, sizeof line, "rc: %d checks fail\n", failures);
  const idris_rt_str *s = idris_rt_str_from_utf8(line, (size_t)n);
  idris_rt_io_put_str(s);
  prop_drop_cell(s);
}

/* A site's texts, laid out as idris_rt_text: the static texts of the
 * program the lowering writes, one per place and per function. */
static const struct {
  uint32_t length;
  char bytes[16];
} place = {14, "Main.idr:3:7: "}, function = {9, "Main.main"};

static const char *mode = "";

static void body(void) {
  if (strcmp(mode, "leak") == 0) {
    prop_cell(16, 0);
    return;
  }
  if (strcmp(mode, "crash") == 0) {
    prop_cell(16, 0);
    /* The first cause of the specification's list, division by zero. */
    idris_rt_crash_at(0, (void *)&function, (void *)&place);
  }
  noOps();
  balance();
  saturation();
  memrefCopies();
  stringsAndBignums();
  tokens();
  report();
  if (failures != 0)
    idris_rt_exit(1);
}

/* A few frames of its own. */
IDRIS_RT_TEST_PROGRAM("rc", 256 * 1024);

int main(int argc, char **argv) {
  mode = argc > 1 ? argv[1] : "";
  idris_rt_test_start(body, argc, argv);
}
