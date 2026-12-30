// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
/* Checked runtime misuse modes: held, twice, holder, leak, claimed*, single, static*. */
#include <stdint.h>
#include <string.h>

#include "checked.h"
#include "program.h"

static void *box(void *field) {
  void **cell = (void **)prop_cell(16, 0);
  cell[1] = field;
  return cell;
}
static void *text(const char *s) { return (void *)idris_rt_str_from_utf8(s, strlen(s)); }

static void freeBox(void *b) {
  idris_rt_header *field = ((idris_rt_header **)b)[1];
  if (idris_rt_last_maybe_cell(field))
    idris_rt_free_token(field);
  idris_rt_free_token((idris_rt_header *)b);
}
static void dropBox(void *b) {
  if (idris_rt_last_cell((idris_rt_header *)b))
    freeBox(b);
}

static const idris_rt_header staticCell = {IDRIS_RT_START_UNCOUNTED, UINT32_C(0xffff0000)};
static const char *mode = "";

static void body(void) {
  if (strcmp(mode, "held") == 0) {
    void *b = box(text("held"));
    idris_rt_inc_cell(b);
    dropBox(b);
    dropBox(b);
  } else if (strcmp(mode, "twice") == 0) {
    void *b = box(NULL);
    dropBox(b);
    dropBox(b);
  } else if (strcmp(mode, "holder") == 0) {
    void *s = text("held"), *b = box(s);
    prop_drop_cell(s);
    dropBox(b);
  } else if (strcmp(mode, "leak") == 0) {
    (void)box(NULL);
  } else if (strcmp(mode, "claimed") == 0) {
    void *b = box(NULL);
    idris_rt_inc_cell(b);
    freeBox(b);
  } else if (strcmp(mode, "claimed-token") == 0) {
    void *b = box(NULL);
    idris_rt_inc_cell(b);
    idris_rt_free_token(b);
  } else if (strcmp(mode, "claimed-maybe") == 0) {
    void *b = box(NULL);
    idris_rt_inc_cell(b);
    idris_rt_free_maybe_token(b);
  } else if (strcmp(mode, "single") == 0) {
    freeBox(box(text("held")));
    idris_rt_free_token(box(NULL));
  } else if (strcmp(mode, "static") == 0) {
    idris_rt_free_sized((idris_rt_header *)&staticCell, sizeof staticCell);
  } else if (strcmp(mode, "static-token") == 0) {
    idris_rt_free_token((idris_rt_header *)&staticCell);
  }
}

IDRIS_RT_TEST_PROGRAM("checked", 64 * 1024);

int main(int argc, char **argv) {
  mode = argc > 1 ? argv[1] : "";
  idris_rt_test_start(body, argc, argv);
}