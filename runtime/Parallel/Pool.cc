// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Freestanding POSIX + <atomic> work-stealing thread pool (zero C++ runtime,
// zero static constructors, zero TLS, zero heap allocation).
#include "Parallel/Pool.h"

#include <atomic>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <pthread.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/sysctl.h>
#endif

namespace {

static_assert(std::atomic<uint64_t>::is_always_lock_free, "lock-free atomic required");

constexpr uint32_t kMaxThreads = 64;
constexpr uint32_t kMaxHelpers = kMaxThreads - 1;

// Explicit lifecycle state makes `Running && Stopping` unrepresentable.
enum class PoolState : uint8_t { Idle = 0, Running = 1, Stopping = 2 };

struct Job {
  IdrisRtParForFn fn;
  void *ctx;
  uint64_t count;
  alignas(64) std::atomic<uint64_t> next;
};

struct WorkerSlot {
  pthread_t thread;
  uint32_t id;
  uint64_t start_gen;
};

struct Pool {
  pthread_mutex_t mu;
  // Separate condition variables per wait predicate (`remaining_helpers == 0` vs
  // `state == PoolState::Idle`) so `par_for` and `shutdown` can never steal each
  // other's wakeups.
  pthread_cond_t work_cv, job_done_cv, idle_cv;
  uint64_t generation;
  Job *current_job;
  uint32_t spawned, active_extra, remaining_helpers;
  PoolState state;
  WorkerSlot slots[kMaxHelpers];
};

// Constant-initialized static storage (no __mod_init_func / .init_array entry).
Pool g_pool = {PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER,
               PTHREAD_COND_INITIALIZER,  PTHREAD_COND_INITIALIZER,
               0, nullptr, 0, 0, 0,
               PoolState::Idle,           {}};

uint32_t clampThreads(uint64_t raw) noexcept {
  return raw <= 1 ? 1 : (raw > kMaxThreads ? kMaxThreads : static_cast<uint32_t>(raw));
}

void drain(Job &job) noexcept {
  for (;;) {
    const uint64_t idx = job.next.fetch_add(1, std::memory_order_relaxed);
    if (idx >= job.count) return;
    job.fn(idx, job.ctx);
  }
}

void runSerial(uint64_t count, IdrisRtParForFn fn, void *ctx) noexcept {
  for (uint64_t i = 0; i < count; ++i) fn(i, ctx);
}

void *workerMain(void *arg) noexcept {
  const auto *slot = static_cast<const WorkerSlot *>(arg);
  const uint32_t id = slot->id;
  uint64_t seen_gen = slot->start_gen;
  pthread_mutex_lock(&g_pool.mu);
  for (;;) {
    while (g_pool.generation == seen_gen && g_pool.state != PoolState::Stopping)
      pthread_cond_wait(&g_pool.work_cv, &g_pool.mu);
    if (g_pool.state == PoolState::Stopping) {
      pthread_mutex_unlock(&g_pool.mu);
      return nullptr;
    }
    seen_gen = g_pool.generation;
    Job *job = (g_pool.state == PoolState::Running && id < g_pool.active_extra)
                   ? g_pool.current_job
                   : nullptr;
    pthread_mutex_unlock(&g_pool.mu);
    if (job != nullptr) {
      drain(*job);
      pthread_mutex_lock(&g_pool.mu);
      assert(g_pool.remaining_helpers > 0);
      if (--g_pool.remaining_helpers == 0) pthread_cond_signal(&g_pool.job_done_cv);
    } else {
      pthread_mutex_lock(&g_pool.mu);
    }
  }
}

} // namespace

extern "C" {

uint32_t idris_rt_par_default_threads(void) {
#ifdef __APPLE__
  int32_t pcores = 0;
  size_t len = sizeof(pcores);
  if (sysctlbyname("hw.perflevel0.physicalcpu", &pcores, &len, nullptr, 0) == 0 && pcores > 0)
    return clampThreads(static_cast<uint64_t>(pcores));
#endif
  const long online = sysconf(_SC_NPROCESSORS_ONLN);
  return online > 0 ? clampThreads(static_cast<uint64_t>(online)) : 1;
}

void idris_rt_par_for(uint64_t count, uint32_t max_threads,
                      IdrisRtParForFn fn, void *ctx) {
  if (count == 0 || fn == nullptr) return;
  assert(count <= UINT64_MAX - kMaxThreads);

  const uint32_t budget =
      max_threads == 0 ? idris_rt_par_default_threads() : clampThreads(max_threads);
  const uint32_t threads = count < budget ? static_cast<uint32_t>(count) : budget;
  if (threads <= 1) { runSerial(count, fn, ctx); return; }

  Job job{fn, ctx, count, {0}};
  const uint32_t needed = threads - 1;
  pthread_mutex_lock(&g_pool.mu);
  if (g_pool.state != PoolState::Idle) {
    // Nested or contended call: execute inline to prevent deadlock.
    pthread_mutex_unlock(&g_pool.mu);
    runSerial(count, fn, ctx);
    return;
  }
  while (g_pool.spawned < needed) {
    const uint32_t id = g_pool.spawned;
    g_pool.slots[id] = {pthread_t{}, id, g_pool.generation};
    if (pthread_create(&g_pool.slots[id].thread, nullptr, workerMain, &g_pool.slots[id]) != 0)
      break;
    ++g_pool.spawned;
  }
  const uint32_t extra = needed < g_pool.spawned ? needed : g_pool.spawned;
  if (extra == 0) { pthread_mutex_unlock(&g_pool.mu); runSerial(count, fn, ctx); return; }

  g_pool.current_job = &job;
  g_pool.active_extra = extra;
  g_pool.remaining_helpers = extra;
  g_pool.state = PoolState::Running;
  ++g_pool.generation;
  pthread_cond_broadcast(&g_pool.work_cv);
  pthread_mutex_unlock(&g_pool.mu);

  drain(job);

  pthread_mutex_lock(&g_pool.mu);
  while (g_pool.remaining_helpers > 0) pthread_cond_wait(&g_pool.job_done_cv, &g_pool.mu);
  g_pool.current_job = nullptr;
  g_pool.active_extra = 0;
  g_pool.state = PoolState::Idle;
  pthread_cond_broadcast(&g_pool.idle_cv);
  pthread_mutex_unlock(&g_pool.mu);
}

void idris_rt_par_shutdown(void) {
  pthread_t to_join[kMaxHelpers];
  pthread_mutex_lock(&g_pool.mu);
  while (g_pool.state != PoolState::Idle) pthread_cond_wait(&g_pool.idle_cv, &g_pool.mu);
  const uint32_t count = g_pool.spawned;
  if (count == 0) { pthread_mutex_unlock(&g_pool.mu); return; }
  for (uint32_t i = 0; i < count; ++i) to_join[i] = g_pool.slots[i].thread;
  g_pool.spawned = 0;
  g_pool.state = PoolState::Stopping;
  ++g_pool.generation;
  pthread_cond_broadcast(&g_pool.work_cv);
  pthread_mutex_unlock(&g_pool.mu);

  for (uint32_t i = 0; i < count; ++i) pthread_join(to_join[i], nullptr);

  pthread_mutex_lock(&g_pool.mu);
  g_pool.state = PoolState::Idle;
  pthread_cond_broadcast(&g_pool.idle_cv);
  pthread_mutex_unlock(&g_pool.mu);
}

} // extern "C"
