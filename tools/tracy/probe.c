// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "idris_rt.h"
#include <stdlib.h>
#include <string.h>

// Return the same size to the local cache on every turn. Only checked
// execution quarantines the backing block until process exit.
static size_t turns;

static void body(void) {
    for (size_t i = 0; i < turns; ++i) {
        idris_rt_header *cell = idris_rt_cell(40);
        *cell = (idris_rt_header){1, IDRIS_RT_INFO_UNTAGGED};
        idris_rt_free_sized(cell, 40);
    }
    const char *job = "C4:exit0:3:7:/bin/sh2:-c6:exit 7";
    const idris_rt_str *request = idris_rt_str_from_utf8(job, strlen(job));
    const idris_rt_str *reply = idris_rt_io_jobs(request);
    idris_rt_io_put_str(reply);
    idris_rt_free_token((idris_rt_header *)reply);
    idris_rt_free_token((idris_rt_header *)request);
}

const idris_rt_built idris_rt_program_built = {UINT64_C(4) << 20, 0, 0, "probe", 5};
const char idris_trace_map[] = "\0";
#if IDRIS_RT_CHECKED
static void finish(void) {}
#endif
int main(int argc, char **argv) {
    if (argc != 2) return 9;
    turns = strtoull(argv[1], NULL, 10);
    static idris_rt_joined_program program;
#if IDRIS_RT_CHECKED
    program.release_cells = finish;
#endif
    program.body = body;
    idris_rt_joined_start(&program, argc, argv);
}
