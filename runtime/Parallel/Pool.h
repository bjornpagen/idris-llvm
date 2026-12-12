// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Freestanding POSIX work-stealing thread pool (`idris_rt_par_for`).
// Optional archive (`libidris_rt_parallel.a`), kept separate from `libidris_rt.a`
// so single-threaded user binaries link zero `pthread` symbols.
#ifndef IDRIS_RT_PARALLEL_POOL_H
#define IDRIS_RT_PARALLEL_POOL_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef void (*IdrisRtParForFn)(uint64_t idx, void *ctx);

// Default worker count: Apple Silicon P-cores on Darwin, online CPUs on POSIX (>= 1).
uint32_t idris_rt_par_default_threads(void);

// Run `fn(idx, ctx)` once for every `idx` in `[0, count)` across up to
// `max_threads` threads (`0` = default P-cores) via lock-free atomic claiming.
// Caller participates as worker 0; nested or contended calls execute inline.
void idris_rt_par_for(uint64_t count, uint32_t max_threads,
                      IdrisRtParForFn fn, void *ctx);

// Join persistent helper threads (idempotent; subsequent `par_for` respawns).
void idris_rt_par_shutdown(void);

#ifdef __cplusplus
}
#endif
#endif // IDRIS_RT_PARALLEL_POOL_H
