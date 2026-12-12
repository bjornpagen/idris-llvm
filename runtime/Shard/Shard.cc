// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Freestanding persistent shared-nothing shard runtime (zero C++ runtime, zero
// static constructors, zero global mutable state, zero `malloc`).
#include "Shard/Shard.h"

#include <atomic>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <limits.h>
#include <pthread.h>
#include <sched.h>
#include <sys/mman.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/sysctl.h>
#endif
#ifndef MAP_ANON
#define MAP_ANON MAP_ANONYMOUS
#endif

namespace {

static_assert(sizeof(IdrisRtShardMsg) == 32, "IdrisRtShardMsg must stay 32-byte POD");
static_assert(std::atomic<uint64_t>::is_always_lock_free, "lock-free 64-bit atomics required");
static_assert(std::atomic<uint32_t>::is_always_lock_free, "lock-free 32-bit atomics required");
static_assert(std::atomic<bool>::is_always_lock_free, "lock-free bool atomics required");

// Apple Silicon 128-byte cache-line alignment (also covers 64-byte x86-64 lines).
constexpr size_t kCacheLine = 128;
constexpr uint32_t kMaxShards = 64;
constexpr size_t kInboxCap = 256;
constexpr size_t kInboxMask = kInboxCap - 1;
constexpr size_t kDefaultScratchBytes = 64u * 1024u;
constexpr size_t kExternalInlineScratchBytes = 4096;
static_assert((kInboxCap & kInboxMask) == 0, "kInboxCap must be power of two");

uint32_t clampShards(uint64_t raw) noexcept {
  return raw <= 1 ? 1 : (raw > kMaxShards ? kMaxShards : static_cast<uint32_t>(raw));
}

size_t hostPageSize() noexcept {
  const long ps = sysconf(_SC_PAGESIZE);
  return ps > 0 ? static_cast<size_t>(ps) : 4096u;
}

bool roundUpChecked(size_t value, size_t align, size_t &out) noexcept {
  assert(align > 0 && (align & (align - 1u)) == 0);
  if (value > SIZE_MAX - (align - 1u)) return false;
  out = (value + (align - 1u)) & ~(align - 1u);
  return true;
}

// Half-open [begin, end) block partition matching `PartitionProof.idr`.
// Overflow-safe across the full uint64_t domain: id < count guarantees
// id * q + min(id, r) <= total and end <= total without wide multiplication.
struct RangeSlice {
  uint64_t begin;
  uint64_t end;
};

constexpr RangeSlice partitionRange(uint64_t total, uint32_t count, uint32_t id) noexcept {
  const uint64_t q = total / count;
  const uint64_t r = total % count;
  const uint64_t id64 = static_cast<uint64_t>(id);
  const uint64_t begin = id64 * q + (id64 < r ? id64 : r);
  const uint64_t end = begin + q + (id64 < r ? 1u : 0u);
  return RangeSlice{begin, end};
}

enum class Lifecycle : uint8_t {
  Starting,
  Aborting,
  Running,
  ShuttingDown,
};

enum class DispatchKind : uint8_t {
  Shard,
  Range,
};

struct DispatchWork {
  DispatchKind kind;
  IdrisRtShardFn shard_fn;
  IdrisRtShardRangeFn range_fn;
  uint64_t total_items;
  void *ctx;
};

struct RingCell {
  std::atomic<uint64_t> seq;
  IdrisRtShardMsg msg;
};

struct alignas(kCacheLine) ShardInbox {
  alignas(kCacheLine) std::atomic<uint64_t> tail;
  alignas(kCacheLine) uint64_t head;
  alignas(kCacheLine) std::atomic<bool> waiting;
  pthread_mutex_t wake_mu;
  pthread_cond_t wake_cv;
  alignas(kCacheLine) RingCell cells[kInboxCap];

  void init() noexcept {
    tail.store(0, std::memory_order_relaxed);
    head = 0;
    waiting.store(false, std::memory_order_relaxed);
    pthread_mutex_init(&wake_mu, nullptr);
    pthread_cond_init(&wake_cv, nullptr);
    for (size_t i = 0; i < kInboxCap; ++i)
      cells[i].seq.store(i, std::memory_order_relaxed);
  }

  void destroy() noexcept {
    pthread_cond_destroy(&wake_cv);
    pthread_mutex_destroy(&wake_mu);
  }

  bool push(const IdrisRtShardMsg &msg,
            const std::atomic<bool> &cancelled,
            const std::atomic<bool> &shutting_down) noexcept {
    uint64_t pos = tail.load(std::memory_order_relaxed);
    for (;;) {
      if (cancelled.load(std::memory_order_acquire) ||
          shutting_down.load(std::memory_order_acquire)) {
        return false;
      }
      RingCell &cell = cells[pos & kInboxMask];
      const uint64_t seq = cell.seq.load(std::memory_order_acquire);
      const int64_t diff = static_cast<int64_t>(seq - pos);
      if (diff == 0) {
        if (tail.compare_exchange_weak(pos, pos + 1, std::memory_order_relaxed)) {
          cell.msg = msg;
          // seq_cst pairs with consumer's waiting.store(true, seq_cst) and
          // seq_cst re-check so a wakeup is never lost without touching wake_mu
          // on the uncontended fast path.
          cell.seq.store(pos + 1, std::memory_order_seq_cst);
          if (waiting.load(std::memory_order_seq_cst)) {
            pthread_mutex_lock(&wake_mu);
            pthread_cond_signal(&wake_cv);
            pthread_mutex_unlock(&wake_mu);
          }
          return true;
        }
      } else if (diff < 0) {
        return false; // Bounded ring full: caller retains ownership.
      } else {
        pos = tail.load(std::memory_order_relaxed);
      }
    }
  }

  template <std::memory_order LoadOrd>
  bool tryPopOrd(IdrisRtShardMsg &out) noexcept {
    RingCell &cell = cells[head & kInboxMask];
    const uint64_t seq = cell.seq.load(LoadOrd);
    if (seq != head + 1) return false;
    out = cell.msg;
    cell.seq.store(head + kInboxCap, std::memory_order_release);
    ++head;
    return true;
  }

  bool tryPop(IdrisRtShardMsg &out) noexcept {
    return tryPopOrd<std::memory_order_acquire>(out);
  }

  bool popWait(IdrisRtShardMsg &out,
               const std::atomic<bool> &cancelled,
               const std::atomic<bool> &shutting_down) noexcept {
    if (cancelled.load(std::memory_order_acquire) ||
        shutting_down.load(std::memory_order_acquire)) {
      return false;
    }
    if (tryPop(out)) return true;

    pthread_mutex_lock(&wake_mu);
    for (;;) {
      waiting.store(true, std::memory_order_seq_cst);
      if (cancelled.load(std::memory_order_seq_cst) ||
          shutting_down.load(std::memory_order_seq_cst)) {
        waiting.store(false, std::memory_order_relaxed);
        pthread_mutex_unlock(&wake_mu);
        return false;
      }
      if (tryPopOrd<std::memory_order_seq_cst>(out)) {
        waiting.store(false, std::memory_order_relaxed);
        pthread_mutex_unlock(&wake_mu);
        return true;
      }
      pthread_cond_wait(&wake_cv, &wake_mu);
    }
  }

  void wake() noexcept {
    pthread_mutex_lock(&wake_mu);
    pthread_cond_broadcast(&wake_cv);
    pthread_mutex_unlock(&wake_mu);
  }
};

struct alignas(kCacheLine) ShardSlot {
  IdrisRtShard handle;
  pthread_t thread;
  // Single-writer per-shard telemetry (written only by this shard's owner thread).
  std::atomic<uint64_t> scratch_allocs;
  std::atomic<uint64_t> scratch_peak_bytes;
  std::atomic<uint64_t> msgs_sent;
  std::atomic<uint64_t> msgs_rejected;
  ShardInbox inbox;
};

static_assert(alignof(ShardSlot) == kCacheLine, "ShardSlot must be cache-line aligned");
static_assert(sizeof(ShardSlot) % kCacheLine == 0, "ShardSlot size must be cache-line multiple");

struct alignas(kCacheLine) ShardBarrier {
  pthread_mutex_t mu;
  pthread_cond_t cv;
  uint32_t arrived;
  uint64_t epoch;

  void init() noexcept {
    pthread_mutex_init(&mu, nullptr);
    pthread_cond_init(&cv, nullptr);
    arrived = 0;
    epoch = 0;
  }

  void destroy() noexcept {
    pthread_cond_destroy(&cv);
    pthread_mutex_destroy(&mu);
  }

  void wait(uint32_t total) noexcept {
    if (total <= 1) return;
    pthread_mutex_lock(&mu);
    const uint64_t my_epoch = epoch;
    if (++arrived == total) {
      arrived = 0;
      ++epoch;
      pthread_cond_broadcast(&cv);
    } else {
      while (epoch == my_epoch) pthread_cond_wait(&cv, &mu);
    }
    pthread_mutex_unlock(&mu);
  }
};

struct ActiveSenderGuard {
  std::atomic<uint32_t> &counter;
  explicit ActiveSenderGuard(std::atomic<uint32_t> &c) noexcept : counter(c) {
    counter.fetch_add(1u, std::memory_order_seq_cst);
  }
  ~ActiveSenderGuard() noexcept {
    counter.fetch_sub(1u, std::memory_order_release);
  }
  ActiveSenderGuard(const ActiveSenderGuard &) = delete;
  ActiveSenderGuard &operator=(const ActiveSenderGuard &) = delete;
};

// Zero-constructor thread-local pointers tracking the active shard context for
// deadlock-free nested dispatch and single-consumer inbox resolution.
thread_local IdrisRtShard *t_active_shard = nullptr;
thread_local ShardSlot *t_owner_slot = nullptr;

} // namespace

struct IdrisRtShardRuntime {
  uint32_t count;
  size_t mapped_bytes;
  IdrisRtShardHooks hooks;
  ShardSlot *slots;

  // Atomic send/cancel/shutdown coordination isolated on its own cache line.
  // `active_senders` closes the reserve-to-publish window against `shutdown`:
  // producers increment `active_senders` (seq_cst) before inspecting
  // `shutting_down`, and `shutdown` drains inboxes only after `shutting_down`
  // is published (seq_cst), all workers are joined, and `active_senders == 0`.
  alignas(kCacheLine) std::atomic<bool> cancelled;
  std::atomic<bool> shutting_down;
  std::atomic<uint32_t> active_senders;

  // Runtime-level telemetry (external callers & dispatch/lifecycle counters).
  alignas(kCacheLine) std::atomic<uint64_t> stat_worker_starts;
  std::atomic<uint64_t> stat_dispatches;
  std::atomic<uint64_t> stat_shutdowns;
  std::atomic<uint64_t> stat_msgs_destroyed_on_shutdown;
  std::atomic<uint64_t> stat_external_scratch_allocs;
  std::atomic<uint64_t> stat_external_scratch_peak;
  std::atomic<uint64_t> stat_external_msgs_sent;
  std::atomic<uint64_t> stat_external_msgs_rejected;

  // Separate condvars per wait condition:
  //   work_cv          - persistent workers awaiting startup, next dispatch, or shutdown
  //   dispatch_done_cv - open() awaiting worker ready / dispatcher awaiting workers_remaining == 0
  //   idle_cv          - shutdown() awaiting !dispatch_active
  alignas(kCacheLine) pthread_mutex_t mu;
  pthread_cond_t work_cv;
  pthread_cond_t dispatch_done_cv;
  pthread_cond_t idle_cv;
  Lifecycle lifecycle;
  bool dispatch_active;
  uint32_t active_inline_dispatches;
  uint32_t workers_ready;
  uint32_t workers_remaining;
  uint64_t dispatch_gen;
  DispatchWork current_work;

  ShardBarrier barrier;
};

namespace {

void snapshotStats(const IdrisRtShardRuntime *rt, IdrisRtShardStats *out) noexcept {
  if (out == nullptr) return;
  if (rt == nullptr) {
    *out = IdrisRtShardStats{};
    return;
  }
  uint64_t scratch_allocs = rt->stat_external_scratch_allocs.load(std::memory_order_acquire);
  uint64_t scratch_peak = rt->stat_external_scratch_peak.load(std::memory_order_acquire);
  uint64_t msgs_sent = rt->stat_external_msgs_sent.load(std::memory_order_acquire);
  uint64_t msgs_rejected = rt->stat_external_msgs_rejected.load(std::memory_order_acquire);
  for (uint32_t i = 0; i < rt->count; ++i) {
    const ShardSlot &slot = rt->slots[i];
    scratch_allocs += slot.scratch_allocs.load(std::memory_order_acquire);
    const uint64_t sp = slot.scratch_peak_bytes.load(std::memory_order_acquire);
    if (sp > scratch_peak) scratch_peak = sp;
    msgs_sent += slot.msgs_sent.load(std::memory_order_acquire);
    msgs_rejected += slot.msgs_rejected.load(std::memory_order_acquire);
  }
  out->worker_starts = rt->stat_worker_starts.load(std::memory_order_acquire);
  out->dispatches = rt->stat_dispatches.load(std::memory_order_acquire);
  out->scratch_allocs = scratch_allocs;
  out->scratch_peak_bytes = scratch_peak;
  out->shutdowns = rt->stat_shutdowns.load(std::memory_order_acquire);
  out->messages_sent = msgs_sent;
  out->messages_rejected = msgs_rejected;
  out->messages_destroyed_on_shutdown =
      rt->stat_msgs_destroyed_on_shutdown.load(std::memory_order_acquire);
}

void recordDispatchCount(IdrisRtShardRuntime *rt, bool single_thread_fast) noexcept {
  if (single_thread_fast) {
    rt->stat_dispatches.store(rt->stat_dispatches.load(std::memory_order_relaxed) + 1u,
                              std::memory_order_relaxed);
  } else {
    rt->stat_dispatches.fetch_add(1u, std::memory_order_relaxed);
  }
}

void recordMsgStat(IdrisRtShardRuntime *rt, bool sent) noexcept {
  ShardSlot *owner = t_owner_slot;
  if (owner != nullptr && owner->handle.rt == rt) {
    auto &slot_stat = sent ? owner->msgs_sent : owner->msgs_rejected;
    slot_stat.store(slot_stat.load(std::memory_order_relaxed) + 1u, std::memory_order_relaxed);
  } else {
    auto &ext_stat = sent ? rt->stat_external_msgs_sent : rt->stat_external_msgs_rejected;
    ext_stat.fetch_add(1u, std::memory_order_relaxed);
  }
}

void invokeWork(IdrisRtShard *shard, const DispatchWork &work) noexcept {
  if (work.kind == DispatchKind::Shard) {
    work.shard_fn(shard, work.ctx);
  } else {
    assert(work.kind == DispatchKind::Range);
    const RangeSlice slice = partitionRange(work.total_items, shard->count, shard->id);
    work.range_fn(shard, slice.begin, slice.end, work.ctx);
  }
}

void runShardWork(ShardSlot *slot, const DispatchWork &work) noexcept {
  IdrisRtShard *prev_shard = t_active_shard;
  ShardSlot *prev_slot = t_owner_slot;
  t_active_shard = &slot->handle;
  t_owner_slot = slot;
  invokeWork(&slot->handle, work);
  t_active_shard = prev_shard;
  t_owner_slot = prev_slot;
}

void runNestedInline(IdrisRtShardRuntime *rt,
                     IdrisRtShard *parent,
                     const DispatchWork &work) noexcept {
  IdrisRtShard child{};
  child.id = 0;
  child.count = 1;
  child.rt = rt;
  child.local = nullptr;
  if (parent->scratch_base != nullptr && parent->scratch_used <= parent->scratch_cap) {
    child.scratch_base = parent->scratch_base + parent->scratch_used;
    child.scratch_cap = parent->scratch_cap - parent->scratch_used;
  }
  child.scratch_used = 0;

  t_active_shard = &child;
  invokeWork(&child, work);
  t_active_shard = parent;
}

[[gnu::noinline]] void runContendedExternalInline(IdrisRtShardRuntime *rt,
                                                  const DispatchWork &work) noexcept {
  alignas(kCacheLine) char fallback_scratch[kExternalInlineScratchBytes];
  IdrisRtShard child{};
  child.id = 0;
  child.count = 1;
  child.rt = rt;
  child.local = nullptr;
  child.scratch_base = fallback_scratch;
  child.scratch_cap = sizeof(fallback_scratch);
  child.scratch_used = 0;

  IdrisRtShard *prev_shard = t_active_shard;
  t_active_shard = &child;
  invokeWork(&child, work);
  t_active_shard = prev_shard;
}

void executeDispatch(IdrisRtShardRuntime *rt, const DispatchWork &work) noexcept {
  IdrisRtShard *active = t_active_shard;
  // Nested dispatch on the same runtime runs inline with zero locks/wakeups.
  if (active != nullptr && active->rt == rt) {
    recordDispatchCount(rt, rt->count == 1);
    runNestedInline(rt, active, work);
    return;
  }
  // Single-thread fast path (`count == 1`): zero locks, zero condvars, zero RMW atomics.
  if (rt->count == 1) {
    recordDispatchCount(rt, true);
    runShardWork(&rt->slots[0], work);
    return;
  }

  pthread_mutex_lock(&rt->mu);
  if (rt->lifecycle != Lifecycle::Running) {
    pthread_mutex_unlock(&rt->mu);
    return;
  }
  if (rt->dispatch_active) {
    // Contended caller (concurrent external thread or cross-runtime re-entry):
    // track active inline count under `rt->mu` so `shutdown` cannot unmap `rt`
    // while this inline callback is still running, then execute inline without
    // blocking to guarantee zero deadlocks.
    ++rt->active_inline_dispatches;
    pthread_mutex_unlock(&rt->mu);
    recordDispatchCount(rt, false);
    if (active != nullptr) {
      runNestedInline(rt, active, work);
    } else {
      runContendedExternalInline(rt, work);
    }
    pthread_mutex_lock(&rt->mu);
    assert(rt->active_inline_dispatches > 0u);
    if (--rt->active_inline_dispatches == 0u && !rt->dispatch_active) {
      pthread_cond_broadcast(&rt->idle_cv);
    }
    pthread_mutex_unlock(&rt->mu);
    return;
  }

  rt->dispatch_active = true;
  rt->current_work = work;
  rt->workers_remaining = rt->count - 1;
  ++rt->dispatch_gen;
  recordDispatchCount(rt, false);
  pthread_cond_broadcast(&rt->work_cv);
  pthread_mutex_unlock(&rt->mu);

  runShardWork(&rt->slots[0], work);

  pthread_mutex_lock(&rt->mu);
  while (rt->workers_remaining > 0) {
    pthread_cond_wait(&rt->dispatch_done_cv, &rt->mu);
  }
  rt->dispatch_active = false;
  if (rt->active_inline_dispatches == 0u) {
    pthread_cond_broadcast(&rt->idle_cv);
  }
  pthread_mutex_unlock(&rt->mu);
}

void *shardWorkerMain(void *raw) noexcept {
  auto *slot = static_cast<ShardSlot *>(raw);
  IdrisRtShardRuntime *rt = slot->handle.rt;

  pthread_mutex_lock(&rt->mu);
  while (rt->lifecycle == Lifecycle::Starting) {
    pthread_cond_wait(&rt->work_cv, &rt->mu);
  }
  if (rt->lifecycle != Lifecycle::Running) {
    pthread_mutex_unlock(&rt->mu);
    return nullptr;
  }
  pthread_mutex_unlock(&rt->mu);

  if (rt->hooks.start_thread != nullptr) {
    rt->hooks.start_thread();
  }

  pthread_mutex_lock(&rt->mu);
  rt->stat_worker_starts.fetch_add(1u, std::memory_order_relaxed);
  if (++rt->workers_ready == rt->count - 1) {
    pthread_cond_signal(&rt->dispatch_done_cv);
  }

  uint64_t seen_gen = 0;
  for (;;) {
    while (rt->dispatch_gen == seen_gen && rt->lifecycle == Lifecycle::Running) {
      pthread_cond_wait(&rt->work_cv, &rt->mu);
    }
    if (rt->dispatch_gen == seen_gen) {
      break;
    }
    seen_gen = rt->dispatch_gen;
    const DispatchWork work = rt->current_work;
    pthread_mutex_unlock(&rt->mu);

    runShardWork(slot, work);

    pthread_mutex_lock(&rt->mu);
    if (--rt->workers_remaining == 0) {
      pthread_cond_signal(&rt->dispatch_done_cv);
    }
  }
  pthread_mutex_unlock(&rt->mu);
  return nullptr;
}

ShardInbox *resolveInbox(IdrisRtShard *self) noexcept {
  if (self == nullptr || self->rt == nullptr) return nullptr;
  IdrisRtShardRuntime *rt = self->rt;
  if (self->id < rt->count && self == &rt->slots[self->id].handle) {
    return &rt->slots[self->id].inbox;
  }
  if (t_owner_slot != nullptr && t_owner_slot->handle.rt == rt) {
    return &t_owner_slot->inbox;
  }
  return nullptr;
}

void destroyRuntimePrimitives(IdrisRtShardRuntime *rt) noexcept {
  for (uint32_t i = 0; i < rt->count; ++i) {
    rt->slots[i].inbox.destroy();
  }
  rt->barrier.destroy();
  pthread_cond_destroy(&rt->idle_cv);
  pthread_cond_destroy(&rt->dispatch_done_cv);
  pthread_cond_destroy(&rt->work_cv);
  pthread_mutex_destroy(&rt->mu);
}

} // namespace

extern "C" {

uint32_t idris_rt_shard_default_count(void) {
#ifdef __APPLE__
  int32_t pcores = 0;
  size_t len = sizeof(pcores);
  if (sysctlbyname("hw.perflevel0.physicalcpu", &pcores, &len, nullptr, 0) == 0 && pcores > 0)
    return clampShards(static_cast<uint64_t>(pcores));
#endif
  const long online = sysconf(_SC_NPROCESSORS_ONLN);
  return online > 0 ? clampShards(static_cast<uint64_t>(online)) : 1;
}

IdrisRtShardRuntime *idris_rt_shard_open(uint32_t num_shards, const IdrisRtShardHooks *hooks) {
  const uint32_t count =
      num_shards == 0 ? idris_rt_shard_default_count() : clampShards(num_shards);
  const IdrisRtShardHooks cfg =
      hooks != nullptr ? *hooks : IdrisRtShardHooks{nullptr, nullptr, 0, nullptr};
  const size_t scratch_cap = cfg.scratch_bytes > 0 ? cfg.scratch_bytes : kDefaultScratchBytes;

  size_t header_bytes = 0;
  size_t scratch_stride = 0;
  size_t slots_bytes = 0;
  size_t scratch_total = 0;
  size_t raw_total = 0;
  size_t total_bytes = 0;
  if (!roundUpChecked(sizeof(IdrisRtShardRuntime), kCacheLine, header_bytes) ||
      !roundUpChecked(scratch_cap, kCacheLine, scratch_stride) ||
      __builtin_mul_overflow(static_cast<size_t>(count), sizeof(ShardSlot), &slots_bytes) ||
      __builtin_mul_overflow(static_cast<size_t>(count), scratch_stride, &scratch_total) ||
      __builtin_add_overflow(header_bytes, slots_bytes, &raw_total) ||
      __builtin_add_overflow(raw_total, scratch_total, &raw_total) ||
      !roundUpChecked(raw_total, hostPageSize(), total_bytes)) {
    return nullptr;
  }

  void *mem = mmap(nullptr, total_bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (mem == MAP_FAILED) return nullptr;

  char *base = static_cast<char *>(mem);
  auto *rt = static_cast<IdrisRtShardRuntime *>(mem);
  auto *slots = static_cast<ShardSlot *>(static_cast<void *>(base + header_bytes));
  char *scratch_region = base + header_bytes + slots_bytes;

  rt->count = count;
  rt->mapped_bytes = total_bytes;
  rt->hooks = cfg;
  rt->hooks.scratch_bytes = scratch_cap;
  rt->slots = slots;
  rt->cancelled.store(false, std::memory_order_relaxed);
  rt->shutting_down.store(false, std::memory_order_relaxed);
  rt->active_senders.store(0u, std::memory_order_relaxed);

  rt->stat_worker_starts.store(0u, std::memory_order_relaxed);
  rt->stat_dispatches.store(0u, std::memory_order_relaxed);
  rt->stat_shutdowns.store(0u, std::memory_order_relaxed);
  rt->stat_msgs_destroyed_on_shutdown.store(0u, std::memory_order_relaxed);
  rt->stat_external_scratch_allocs.store(0u, std::memory_order_relaxed);
  rt->stat_external_scratch_peak.store(0u, std::memory_order_relaxed);
  rt->stat_external_msgs_sent.store(0u, std::memory_order_relaxed);
  rt->stat_external_msgs_rejected.store(0u, std::memory_order_relaxed);

  pthread_mutex_init(&rt->mu, nullptr);
  pthread_cond_init(&rt->work_cv, nullptr);
  pthread_cond_init(&rt->dispatch_done_cv, nullptr);
  pthread_cond_init(&rt->idle_cv, nullptr);
  rt->lifecycle = count == 1 ? Lifecycle::Running : Lifecycle::Starting;
  rt->dispatch_active = false;
  rt->active_inline_dispatches = 0;
  rt->workers_ready = 0;
  rt->workers_remaining = 0;
  rt->dispatch_gen = 0;
  rt->current_work = DispatchWork{DispatchKind::Shard, nullptr, nullptr, 0, nullptr};
  rt->barrier.init();

  for (uint32_t i = 0; i < count; ++i) {
    char *shard_scratch = scratch_region + static_cast<size_t>(i) * scratch_stride;
    slots[i].handle = IdrisRtShard{i, count, rt, nullptr, shard_scratch, scratch_cap, 0};
    slots[i].thread = pthread_t{};
    slots[i].scratch_allocs.store(0u, std::memory_order_relaxed);
    slots[i].scratch_peak_bytes.store(0u, std::memory_order_relaxed);
    slots[i].msgs_sent.store(0u, std::memory_order_relaxed);
    slots[i].msgs_rejected.store(0u, std::memory_order_relaxed);
    slots[i].inbox.init();
  }

  if (count == 1) {
    return rt;
  }

  pthread_attr_t attr;
  const bool have_attr = (pthread_attr_init(&attr) == 0);
  if (have_attr && rt->hooks.stack_bytes != nullptr) {
    uint64_t stack_sz = rt->hooks.stack_bytes();
    const uint64_t min_sz = static_cast<uint64_t>(PTHREAD_STACK_MIN);
    if (stack_sz > 0) {
      if (stack_sz < min_sz) stack_sz = min_sz;
      const uint64_t ps = static_cast<uint64_t>(hostPageSize());
      if (stack_sz <= UINT64_MAX - (ps - 1u)) {
        stack_sz = (stack_sz + ps - 1u) & ~(ps - 1u);
        if (stack_sz <= SIZE_MAX) {
          (void)pthread_attr_setstacksize(&attr, static_cast<size_t>(stack_sz));
        }
      }
    }
  }

  const IdrisRtShardCreateThreadFn spawn_fn =
      rt->hooks.create_thread != nullptr ? rt->hooks.create_thread : pthread_create;
  uint32_t spawned = 0;
  bool spawn_ok = true;
  for (uint32_t i = 1; i < count; ++i) {
    if (spawn_fn(&slots[i].thread, have_attr ? &attr : nullptr, shardWorkerMain, &slots[i]) != 0) {
      spawn_ok = false;
      break;
    }
    ++spawned;
  }
  if (have_attr) pthread_attr_destroy(&attr);

  if (!spawn_ok) {
    pthread_mutex_lock(&rt->mu);
    rt->lifecycle = Lifecycle::Aborting;
    pthread_cond_broadcast(&rt->work_cv);
    pthread_mutex_unlock(&rt->mu);
    for (uint32_t i = 1; i <= spawned; ++i) {
      pthread_join(slots[i].thread, nullptr);
    }
    destroyRuntimePrimitives(rt);
    munmap(mem, total_bytes);
    return nullptr;
  }

  pthread_mutex_lock(&rt->mu);
  rt->lifecycle = Lifecycle::Running;
  pthread_cond_broadcast(&rt->work_cv);
  while (rt->workers_ready < count - 1) {
    pthread_cond_wait(&rt->dispatch_done_cv, &rt->mu);
  }
  pthread_mutex_unlock(&rt->mu);
  return rt;
}

void idris_rt_shard_shutdown_with_stats(IdrisRtShardRuntime *rt,
                                        IdrisRtShardMsgDropFn drop_unconsumed,
                                        void *drop_ctx,
                                        IdrisRtShardStats *final_stats) {
  if (rt == nullptr) {
    if (final_stats != nullptr) *final_stats = IdrisRtShardStats{};
    return;
  }
  assert(t_owner_slot == nullptr || t_owner_slot->handle.rt != rt);

  const uint32_t count = rt->count;
  const size_t mapped_bytes = rt->mapped_bytes;

  if (count > 1) {
    // Publish `ShuttingDown` + `shutting_down` and wake all parked `recv_wait`
    // workers BEFORE waiting on `idle_cv` so an active dispatch blocked inside
    // `recv_wait` exits cleanly instead of AB/BA deadlocking with `shutdown`.
    pthread_mutex_lock(&rt->mu);
    rt->lifecycle = Lifecycle::ShuttingDown;
    rt->shutting_down.store(true, std::memory_order_seq_cst);
    pthread_mutex_unlock(&rt->mu);

    for (uint32_t i = 0; i < count; ++i) {
      rt->slots[i].inbox.wake();
    }

    pthread_mutex_lock(&rt->mu);
    while (rt->dispatch_active || rt->active_inline_dispatches > 0u) {
      pthread_cond_wait(&rt->idle_cv, &rt->mu);
    }
    pthread_cond_broadcast(&rt->work_cv);
    pthread_mutex_unlock(&rt->mu);

    for (uint32_t i = 1; i < count; ++i) {
      pthread_join(rt->slots[i].thread, nullptr);
    }
  } else {
    rt->lifecycle = Lifecycle::ShuttingDown;
    rt->shutting_down.store(true, std::memory_order_seq_cst);
  }

  // Wait for any in-flight external producer that passed the `shutting_down`
  // check before `shutting_down.store(true, seq_cst)` to finish publishing its
  // reserved ring slot so zero reserved-but-unpublished slots remain when we
  // drain all inboxes (`seq_cst` completes formal C++23 Dekker ordering).
  while (rt->active_senders.load(std::memory_order_seq_cst) != 0u) {
    sched_yield();
  }

  uint64_t destroyed = 0;
  for (uint32_t i = 0; i < count; ++i) {
    IdrisRtShardMsg leftover{};
    while (rt->slots[i].inbox.tryPop(leftover)) {
      ++destroyed;
      if (drop_unconsumed != nullptr) {
        drop_unconsumed(&leftover, drop_ctx);
      }
    }
    assert(rt->slots[i].inbox.head == rt->slots[i].inbox.tail.load(std::memory_order_relaxed));
  }

  rt->stat_msgs_destroyed_on_shutdown.store(destroyed, std::memory_order_release);
  rt->stat_shutdowns.store(1u, std::memory_order_release);
  if (final_stats != nullptr) {
    snapshotStats(rt, final_stats);
  }

  destroyRuntimePrimitives(rt);
  munmap(rt, mapped_bytes);
}

void idris_rt_shard_shutdown(IdrisRtShardRuntime *rt,
                             IdrisRtShardMsgDropFn drop_unconsumed,
                             void *drop_ctx) {
  idris_rt_shard_shutdown_with_stats(rt, drop_unconsumed, drop_ctx, nullptr);
}

void idris_rt_shard_stats(const IdrisRtShardRuntime *rt, IdrisRtShardStats *out) {
  snapshotStats(rt, out);
}

void idris_rt_shard_dispatch(IdrisRtShardRuntime *rt, IdrisRtShardFn fn, void *ctx) {
  if (rt == nullptr || fn == nullptr) return;
  executeDispatch(rt, DispatchWork{DispatchKind::Shard, fn, nullptr, 0, ctx});
}

void idris_rt_shard_dispatch_range(IdrisRtShardRuntime *rt,
                                   uint64_t total_items,
                                   IdrisRtShardRangeFn fn,
                                   void *ctx) {
  if (rt == nullptr || fn == nullptr) return;
  executeDispatch(rt, DispatchWork{DispatchKind::Range, nullptr, fn, total_items, ctx});
}

void *idris_rt_shard_scratch_alloc(IdrisRtShard *self, size_t bytes, size_t align) {
  if (self == nullptr || self->scratch_base == nullptr || self->scratch_used > self->scratch_cap) {
    return nullptr;
  }
  const size_t effective_align = align == 0 ? alignof(std::max_align_t) : align;
  if ((effective_align & (effective_align - 1u)) != 0) {
    return nullptr;
  }
  const uintptr_t cur = reinterpret_cast<uintptr_t>(self->scratch_base) + self->scratch_used;
  const uintptr_t mask = static_cast<uintptr_t>(effective_align) - 1u;
  const size_t pad = static_cast<size_t>((effective_align - (cur & mask)) & mask);
  const size_t rem = self->scratch_cap - self->scratch_used;
  if (pad > rem || bytes > rem - pad) {
    return nullptr;
  }
  char *out = self->scratch_base + self->scratch_used + pad;
  self->scratch_used += pad + bytes;

  if (self->rt != nullptr) {
    IdrisRtShardRuntime *rt = self->rt;
    ShardSlot *owner = nullptr;
    if (self->id < rt->count && self == &rt->slots[self->id].handle) {
      owner = &rt->slots[self->id];
    } else if (t_owner_slot != nullptr && t_owner_slot->handle.rt == rt) {
      owner = t_owner_slot;
    }
    if (owner != nullptr) {
      owner->scratch_allocs.store(
          owner->scratch_allocs.load(std::memory_order_relaxed) + 1u,
          std::memory_order_relaxed);
      size_t used_depth = self->scratch_used;
      if (self != &owner->handle && owner->handle.scratch_base != nullptr &&
          self->scratch_base >= owner->handle.scratch_base) {
        used_depth = static_cast<size_t>(
            (self->scratch_base - owner->handle.scratch_base)) + self->scratch_used;
      }
      const uint64_t prev_peak = owner->scratch_peak_bytes.load(std::memory_order_relaxed);
      if (static_cast<uint64_t>(used_depth) > prev_peak) {
        owner->scratch_peak_bytes.store(static_cast<uint64_t>(used_depth),
                                        std::memory_order_relaxed);
      }
    } else {
      rt->stat_external_scratch_allocs.fetch_add(1u, std::memory_order_relaxed);
      uint64_t prev = rt->stat_external_scratch_peak.load(std::memory_order_relaxed);
      const uint64_t cur_used = static_cast<uint64_t>(self->scratch_used);
      while (cur_used > prev &&
             !rt->stat_external_scratch_peak.compare_exchange_weak(
                 prev, cur_used, std::memory_order_relaxed)) {
      }
    }
  }
  return out;
}

void idris_rt_shard_scratch_reset(IdrisRtShard *self) {
  if (self == nullptr) return;
  self->scratch_used = 0;
}

bool idris_rt_shard_try_send(IdrisRtShardRuntime *rt, uint32_t dst_shard, IdrisRtShardMsg *msg) {
  if (rt == nullptr) return false;
  ActiveSenderGuard sender_guard(rt->active_senders);
  if (msg == nullptr || dst_shard >= rt->count ||
      rt->shutting_down.load(std::memory_order_seq_cst) ||
      rt->cancelled.load(std::memory_order_seq_cst)) {
    recordMsgStat(rt, false);
    return false;
  }
  if (!rt->slots[dst_shard].inbox.push(*msg, rt->cancelled, rt->shutting_down)) {
    recordMsgStat(rt, false);
    return false;
  }
  *msg = IdrisRtShardMsg{};
  recordMsgStat(rt, true);
  return true;
}

bool idris_rt_shard_try_recv(IdrisRtShard *self, IdrisRtShardMsg *out) {
  if (out == nullptr) return false;
  ShardInbox *inbox = resolveInbox(self);
  if (inbox == nullptr) return false;
  return inbox->tryPop(*out);
}

bool idris_rt_shard_recv_wait(IdrisRtShard *self, IdrisRtShardMsg *out) {
  if (out == nullptr) return false;
  ShardInbox *inbox = resolveInbox(self);
  if (inbox == nullptr) return false;
  return inbox->popWait(*out, self->rt->cancelled, self->rt->shutting_down);
}

void idris_rt_shard_cancel(IdrisRtShardRuntime *rt) {
  if (rt == nullptr) return;
  rt->cancelled.store(true, std::memory_order_seq_cst);
  for (uint32_t i = 0; i < rt->count; ++i) {
    rt->slots[i].inbox.wake();
  }
}

void idris_rt_shard_reset_cancel(IdrisRtShardRuntime *rt) {
  if (rt == nullptr) return;
  rt->cancelled.store(false, std::memory_order_seq_cst);
}

bool idris_rt_shard_is_cancelled(const IdrisRtShardRuntime *rt) {
  return rt != nullptr && rt->cancelled.load(std::memory_order_acquire);
}

void idris_rt_shard_barrier(IdrisRtShard *self) {
  if (self == nullptr || self->rt == nullptr || self->count <= 1) return;
  self->rt->barrier.wait(self->count);
}

} // extern "C"
