// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#pragma once

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

void idris_trace_start(void);
void idris_trace_stop(void);

// One pair per snmalloc block. The usable size includes class rounding.
// A block retained in a shard cache is still live here.
void idris_trace_alloc(void *block, size_t bytes);
void idris_trace_free(void *block, size_t bytes);

#ifdef __cplusplus
}
#endif
