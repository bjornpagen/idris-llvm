// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Freestanding persistent shared-nothing shard runtime.
//
// Each worker has a private scratch arena and a bounded MPSC inbox.
// A startup hook may initialize its own thread state. Workers cannot
// concurrently mutate the program's counted heap or continuation stack.
//
// Live pools share a pthread key. It borrows a stack frame only during a callback.
#ifndef IDRIS_RT_SHARD_SHARD_H
#define IDRIS_RT_SHARD_SHARD_H

#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct IdrisRtShardRuntime IdrisRtShardRuntime;

typedef struct IdrisRtShardMsg {
  uint64_t tag;
  uint64_t word0;
  uint64_t word1;
  uint32_t src_shard;
  uint32_t flags;
} IdrisRtShardMsg;

typedef void (*IdrisRtShardMsgDropFn)(IdrisRtShardMsg *msg, void *drop_ctx);

typedef int (*IdrisRtShardCreateThreadFn)(pthread_t *thread,
                                          const pthread_attr_t *attr,
                                          void *(*start_routine)(void *),
                                          void *arg);

typedef struct IdrisRtShardHooks {
  void (*start_thread)(void);
  uint64_t (*stack_bytes)(void);
  size_t scratch_bytes; // per-shard reusable bump slab (0 -> default 64 KiB)
  IdrisRtShardCreateThreadFn create_thread; // optional thread spawner override (NULL -> pthread_create)
} IdrisRtShardHooks;

typedef struct IdrisRtShardStats {
  uint64_t worker_starts;
  uint64_t dispatches;
  uint64_t scratch_allocs;
  uint64_t scratch_peak_bytes; // max per-shard scratch high-water mark across shards
  uint64_t shutdowns;
  uint64_t messages_sent;
  uint64_t messages_rejected;
  uint64_t messages_destroyed_on_shutdown;
} IdrisRtShardStats;

typedef struct IdrisRtShard {
  uint32_t id;
  uint32_t count;
  IdrisRtShardRuntime *rt;
  void *local;
  char *scratch_base;
  size_t scratch_cap;
  size_t scratch_used;
} IdrisRtShard;

typedef void (*IdrisRtShardFn)(IdrisRtShard *self, void *ctx);
typedef void (*IdrisRtShardRangeFn)(IdrisRtShard *self, uint64_t begin, uint64_t end, void *ctx);

// Exact floating width including the caller. Zero is refused.
IdrisRtShardRuntime *idris_rt_shard_open(uint32_t num_shards, const IdrisRtShardHooks *hooks);
void idris_rt_shard_shutdown(IdrisRtShardRuntime *rt,
                             IdrisRtShardMsgDropFn drop_unconsumed,
                             void *drop_ctx);
void idris_rt_shard_shutdown_with_stats(IdrisRtShardRuntime *rt,
                                        IdrisRtShardMsgDropFn drop_unconsumed,
                                        void *drop_ctx,
                                        IdrisRtShardStats *final_stats);
void idris_rt_shard_stats(const IdrisRtShardRuntime *rt, IdrisRtShardStats *out);

// A range dispatch assigns one contiguous interval to each participant.
// The caller participates and all callbacks finish before dispatch returns.
void idris_rt_shard_dispatch(IdrisRtShardRuntime *rt, IdrisRtShardFn fn, void *ctx);
void idris_rt_shard_dispatch_range(IdrisRtShardRuntime *rt,
                                   uint64_t total_items,
                                   IdrisRtShardRangeFn fn,
                                   void *ctx);

// Prepare successfully before use. Keep the plan, args and inputs immutable
// and lend disjoint output rows until return. Results must be independent
// of span boundaries and order.
// No barrier, cross-row dependency or retained pointer is permitted.
// Finish every run before shutdown. Nonempty calls require the admitted
// partition. Busy pools refuse without invoking the kernel.
typedef void (*IdrisRtRowFn)(void **args, int64_t begin, int64_t end);
typedef struct IdrisRtRowPlan {
  uint64_t private_storage[8];
} IdrisRtRowPlan;

bool idris_rt_shard_prepare_rows(IdrisRtRowPlan *plan, int64_t rows, int64_t span,
                                 IdrisRtRowFn entry);
bool idris_rt_shard_run_rows(IdrisRtShardRuntime *rt, const IdrisRtRowPlan *plan,
                             void **args);

// Exclusive per-shard bump scratch arena (0 locks, O(1) reset).
void *idris_rt_shard_scratch_alloc(IdrisRtShard *self, size_t bytes, size_t align);
void  idris_rt_shard_scratch_reset(IdrisRtShard *self);

// Ownership-transferring bounded MPSC inbox:
// Returns true on transfer (and zeroes `*msg` so moved value is visibly consumed);
// Returns false on full queue, closed inbox, or cancelled runtime — leaving `*msg` UNTOUCHED so sender retains ownership!
bool idris_rt_shard_try_send(IdrisRtShardRuntime *rt, uint32_t dst_shard, IdrisRtShardMsg *msg);
bool idris_rt_shard_try_recv(IdrisRtShard *self, IdrisRtShardMsg *out);
bool idris_rt_shard_recv_wait(IdrisRtShard *self, IdrisRtShardMsg *out);

// Cancellation & epoch barrier:
void idris_rt_shard_cancel(IdrisRtShardRuntime *rt);
void idris_rt_shard_reset_cancel(IdrisRtShardRuntime *rt);
bool idris_rt_shard_is_cancelled(const IdrisRtShardRuntime *rt);
void idris_rt_shard_barrier(IdrisRtShard *self);

#ifdef __cplusplus
}
#endif
#endif // IDRIS_RT_SHARD_SHARD_H
