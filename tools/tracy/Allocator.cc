// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
#include "../runtime-libs/Trace.h"
#include <stdlib.h>
#include <unistd.h>

// Compile the original bridge in this translation unit so only the trace
// archive wraps its two ownership transfers. The pinned archive stays intact.
#define idris_sn_try_alloc trace_sn_try_alloc
#define idris_sn_dealloc trace_sn_dealloc
#include "../runtime-libs/Snmalloc.cc"
#undef idris_sn_try_alloc
#undef idris_sn_dealloc

extern "C" void *idris_sn_try_alloc(Allocator *local, size_t bytes) {
  auto *block = trace_sn_try_alloc(local, bytes);
  if (block != nullptr)
    idris_trace_alloc(block, idris_sn_size(block));
  return block;
}

extern "C" void idris_sn_dealloc(Allocator *local, void *block) {
  if (block != nullptr)
    idris_trace_free(block, idris_sn_size(block));
  trace_sn_dealloc(local, block);
}

// main is itself instrumented. Normal completion joins the program's worker,
// flushes stdout and calls _exit, which skips all destructors.
__attribute__((constructor)) static void start_trace() { idris_trace_start(); }

extern "C" void _exit(int status) {
  idris_trace_stop();
  _Exit(status);
}
