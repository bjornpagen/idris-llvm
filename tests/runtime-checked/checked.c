// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* The checked runtime on cells built by hand as idr-lower lays them out,
 * run as a program: each mode makes one misuse of a count, which ends the
 * program as the runtime's internal error naming it, or none.
 *
 *   checked held     a box holding a string, counted as it must be, and
 *                    released: the program returns
 *   checked twice    a box released twice
 *   checked holder   a string released while a box still holds it, then
 *                    the box released
 *   checked leak     a box left held when the body returns
 *   checked claimed  a box held twice, released as a claim of the only
 *                    reference releases it: its field given up, its memory
 *                    freed with no count read
 *   checked claimed-token
 *                    the same box, its memory freed as a token's
 *   checked claimed-maybe
 *                    the same box, its memory freed as a nullable token's
 *   checked single   a box held once, released by its claim and freed as a
 *                    token: the claims kept
 *   checked static   a cell of static data, uncounted and read-only, put on
 *                    a dying list as the release of a claim that reached it
 *                    puts it
 *   checked static-token
 *                    the same static cell, freed directly as a token
 *
 * The runtime walks no cell: each box is given up as its type's release
 * does, by its count or, under a claim, owned, written here as the
 * compiler generates it. */
#include <stdint.h>
#include <string.h>

#include "checked.h"
#include "program.h"

/* A box of one object slot. */
static void *box(void *field) {
  void **cell = (void **)prop_cell(16, 0);
  cell[1] = field;
  return cell;
}

static void *text(const char *s) { return (void *)idris_rt_str_from_utf8(s, strlen(s)); }

/* What a box holds given up, its one slot a string or NULL, then its memory
 * freed: the release of a dead box. */
static void freeBox(void *b) {
  idris_rt_header *field = ((idris_rt_header **)b)[1];
  if (idris_rt_last_maybe_cell(field))
    idris_rt_free_token(field);
  idris_rt_free_token((idris_rt_header *)b);
}

/* One reference less to a box, released at its last. */
static void dropBox(void *b) {
  if (idris_rt_last_cell((idris_rt_header *)b))
    freeBox(b);
}

static void held(void) {
  void *b = box(text("held"));
  idris_rt_inc_cell(b);
  dropBox(b);
  dropBox(b);
}

static void twice(void) {
  void *b = box(NULL);
  dropBox(b);
  dropBox(b);
}

static void holder(void) {
  void *s = text("held");
  void *b = box(s);
  prop_drop_cell(s);
  dropBox(b);
}

static void claimed(void) {
  void *b = box(NULL);
  idris_rt_inc_cell(b);
  freeBox(b);
}

static void claimedToken(void) {
  void *b = box(NULL);
  idris_rt_inc_cell(b);
  idris_rt_free_token(b);
}

static void claimedMaybe(void) {
  void *b = box(NULL);
  idris_rt_inc_cell(b);
  idris_rt_free_maybe_token(b);
}

static void single(void) {
  freeBox(box(text("held")));
  idris_rt_free_token(box(NULL));
}

static void leak(void) { (void)box(NULL); }

/* A cell of static data as a constant is laid out: the mark of no count,
 * in read-only memory. */
static const idris_rt_header staticCell = {IDRIS_RT_START_UNCOUNTED, IDRIS_RT_INFO_UNTAGGED};

static void dyingStatic(void) {
  (void)idris_rt_dying_push((idris_rt_header *)&staticCell, NULL);
}

static void staticToken(void) {
  idris_rt_free_token((idris_rt_header *)&staticCell);
}

static const char *mode = "";

static void body(void) {
  if (strcmp(mode, "held") == 0)
    held();
  else if (strcmp(mode, "twice") == 0)
    twice();
  else if (strcmp(mode, "holder") == 0)
    holder();
  else if (strcmp(mode, "leak") == 0)
    leak();
  else if (strcmp(mode, "claimed") == 0)
    claimed();
  else if (strcmp(mode, "claimed-token") == 0)
    claimedToken();
  else if (strcmp(mode, "claimed-maybe") == 0)
    claimedMaybe();
  else if (strcmp(mode, "single") == 0)
    single();
  else if (strcmp(mode, "static") == 0)
    dyingStatic();
  else if (strcmp(mode, "static-token") == 0)
    staticToken();
}

/* A few frames of its own. */
IDRIS_RT_TEST_PROGRAM("checked", 64 * 1024);

int main(int argc, char **argv) {
  mode = argc > 1 ? argv[1] : "";
  idris_rt_test_start(body, argc, argv);
}
