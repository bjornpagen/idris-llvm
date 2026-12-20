// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Private ABI for a generated, closed worker dispatcher. Every token is
// scoped to the live domain. Zero is never a valid epoch, task or receipt.
#ifndef IDRIS_RT_SHARD_PULL_H
#define IDRIS_RT_SHARD_PULL_H
#include "../../Shard/Shard.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct IdrisRtShardRequest {
  uint32_t workers;       // positive for domains, 0 selects automatic sizing for batches
  uint32_t minimum;       // minimum simultaneous participants
  uint32_t auto_limit;    // optional smaller host budget
  uint32_t placement;     // 0 physical, 1 explicitly floating
} IdrisRtShardRequest;

typedef struct IdrisRtShardAdmission {
  uint32_t requested, available, physical, admitted, bound;
  uint32_t refusal, placement;
  int32_t error;
  uint64_t quota_us, period_us; // 0,0 when no finite CPU quota was observed
} IdrisRtShardAdmission;

uint32_t idris_rt_shard_physical_count(void);
IdrisRtShardRuntime *idris_rt_shard_admit(const IdrisRtShardRequest *,
    const IdrisRtShardHooks *, IdrisRtShardAdmission *);

// The OS calls the start routine. Attach can fail before any thread hooks.
// After successful attach, finish local initialization and report ready.
// A false ready result requires thread-local teardown and immediate exit.
// The opening thread owns shard zero until it shuts down the domain.
IdrisRtShardRuntime *idris_rt_shard_domain(const IdrisRtShardRequest *,
    const IdrisRtShardHooks *, IdrisRtShardAdmission *, void *(*entry)(void *));
IdrisRtShard *idris_rt_shard_attach(void *arg);
bool idris_rt_shard_ready(IdrisRtShard *, bool ok);
IdrisRtShard *idris_rt_shard_primary(IdrisRtShardRuntime *);

enum { IDRIS_TASK_LOCAL = 1, IDRIS_TASK_CANCEL = 2, IDRIS_TASK_RESUME = 4 };
typedef struct IdrisRtDescriptor {
  uint64_t token, parent, input, output;
  uint32_t family, home, flags, group;
} IdrisRtDescriptor;

// Reserve cumulative task and receipt counts for the entire scope. Only
// bytes are reusable. Submit copies a descriptor and returns the unique
// assigned token. LOCAL fixes its execution shard. Only the executing
// shard can attach children to a parent.
uint64_t idris_rt_shard_reserve(IdrisRtShard *, uint32_t tasks,
                                uint32_t receipts, uint64_t bytes);
uint64_t idris_rt_shard_reserve_groups(IdrisRtShard *, uint32_t tasks,
    uint32_t receipts, uint64_t bytes, const uint32_t *shares, uint32_t groups);
uint64_t idris_rt_shard_submit(IdrisRtShard *, uint64_t epoch,
                              const IdrisRtDescriptor *);
// Alternative to reserve+submit for a sealed family of independent leaves.
// Each descriptor has output=i and input=base+i*stride (0 <= i < count).
// The owner retains all payloads until release. Leaves may only publish
// (0,0) and pull again, draining through quiescence even after the last
// publication. That join publishes the disjoint output writes together.
uint64_t idris_rt_shard_submit_all(IdrisRtShard *, uint64_t count,
    uint32_t family, uint64_t base, uint64_t stride);
// With wait=true a worker blocks until work or shutdown. The primary
// returns false on a quiescent scope, including while no scope is admitted.
bool idris_rt_shard_pull(IdrisRtShard *, IdrisRtDescriptor *, bool wait);
uint64_t idris_rt_shard_arm(IdrisRtShard *, uint64_t task);
bool idris_rt_shard_wake(IdrisRtShardRuntime *, uint64_t task, uint64_t arm);
bool idris_rt_shard_suspend(IdrisRtShard *, uint64_t task, uint64_t arm);
// Managed dispatchers attach local memory before pulling. A future started
// by a dynamic task belongs to its generation. Save the continuation before
// lending its wait. On false the caller still owns the operation. On true
// pull again and consume the operation's typed receipt on RESUME, even
// after cancellation. Publication requires all such receipts.
bool idris_rt_shard_await(IdrisRtShard *, uint64_t task, uint64_t future);
// Exceptional unwind on the running worker only. Drop every live
// operation owned by this activation, without touching another task's
// join rights. Ordinary outcomes use the provider's typed collector.
bool idris_rt_reactor_discard(uint64_t task);
// Resume when every child has published. A child join makes no claim
// about independent readers. Publication still requires every repayment.
bool idris_rt_shard_join_children(IdrisRtShard *, uint64_t task);
// Lend consumes a fresh receipt even for an empty loan. Repay only after
// the last reader releases its storage. Adoption alone cannot refund it.
uint64_t idris_rt_shard_lend(IdrisRtShard *, uint64_t task, uint64_t bytes);
bool idris_rt_shard_repay(IdrisRtShardRuntime *, uint64_t receipt);
bool idris_rt_shard_abort(IdrisRtShardRuntime *, uint64_t epoch);
bool idris_rt_shard_cancel_requested(IdrisRtShard *, uint64_t task);
bool idris_rt_shard_publish(IdrisRtShard *, uint64_t task, uint32_t status,
                             uint64_t result);
bool idris_rt_shard_result(IdrisRtShardRuntime *, uint64_t task,
                            uint32_t *status, uint64_t *result);
bool idris_rt_shard_release(IdrisRtShard *, uint64_t epoch);

#ifdef __cplusplus
}
#endif
#endif
