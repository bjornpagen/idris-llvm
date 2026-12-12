// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Exhaustive verification suite for the persistent shared-nothing shard runtime
// (`runtime/Shard/Shard.{h,cc}`), per-shard LIFO `runtime/Alloc/Frames.cc`,
// `runtime/Start/Threads.cc`, and concurrent GMP big integers on `snmalloc`.
//
// Two build modes:
//   1. Full runtime mode (default): links `libidris_rt_shard.a`,
//      `libidris_rt_threads.a`, and `libgmp.a` via `idris_rt_run_on_stack`.
//   2. Sanitizer mode (`-DIDRIS_SHARD_SANITIZER_MODE`): compiles `Shard.cc`
//      directly with ASan+UBSan or TSan alongside `libgmp.a`.
#include "Shard/Shard.h"

#include <cerrno>
#include <gmp.h>
#include <pthread.h>
#include <unistd.h>

#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#ifndef IDRIS_SHARD_SANITIZER_MODE
#include "idris_rt.h"
#endif

namespace {

constexpr uint32_t kStressShards = 8;

uint64_t mix64(uint64_t x) noexcept {
  x = (x ^ (x >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
  x = (x ^ (x >> 27)) * UINT64_C(0x94D049BB133111EB);
  return x ^ (x >> 31);
}

std::atomic<uint64_t> g_start_thread_calls{0};

void countingStartThread() noexcept {
  g_start_thread_calls.fetch_add(1, std::memory_order_relaxed);
#ifndef IDRIS_SHARD_SANITIZER_MODE
  idris_rt_start_thread();
#endif
}

IdrisRtShardHooks makeHooks(size_t scratch_bytes = 0,
                            IdrisRtShardCreateThreadFn create_fn = nullptr) noexcept {
  IdrisRtShardHooks h{};
  h.start_thread = countingStartThread;
#ifndef IDRIS_SHARD_SANITIZER_MODE
  h.stack_bytes = idris_rt_thread_stack_bytes;
#else
  h.stack_bytes = nullptr;
#endif
  h.scratch_bytes = scratch_bytes;
  h.create_thread = create_fn;
  return h;
}

bool msgIsZero(const IdrisRtShardMsg &m) noexcept {
  return m.tag == 0 && m.word0 == 0 && m.word1 == 0 && m.src_shard == 0 && m.flags == 0;
}

bool msgEq(const IdrisRtShardMsg &a, const IdrisRtShardMsg &b) noexcept {
  return a.tag == b.tag && a.word0 == b.word0 && a.word1 == b.word1 &&
         a.src_shard == b.src_shard && a.flags == b.flags;
}

#ifndef IDRIS_SHARD_SANITIZER_MODE

void releaseStr(const idris_rt_str *s) noexcept {
  auto *hdr = const_cast<idris_rt_header *>(&s->header);
  if (idris_rt_last_cell(hdr)) {
    idris_rt_free_token(hdr);
  }
}

idris_rt_big makeBig(uint64_t seed, size_t limbs, bool negative) noexcept {
  mpz_t z;
  mpz_init(z);
  std::vector<uint64_t> words(limbs);
  for (size_t i = 0; i < limbs; ++i) words[i] = mix64(seed + i * 17 + 1) | 1u;
  mpz_import(z, limbs, -1, sizeof(uint64_t), 0, 0, words.data());
  if (negative) mpz_neg(z, z);
  char *cstr = mpz_get_str(nullptr, 10, z);
  const idris_rt_str *s = idris_rt_str_from_utf8(cstr, std::strlen(cstr));
  idris_rt_big b = idris_rt_big_from_str(s);
  releaseStr(s);
  void (*freeFn)(void *, size_t);
  mp_get_memory_functions(nullptr, nullptr, &freeFn);
  freeFn(cstr, std::strlen(cstr) + 1);
  mpz_clear(z);
  return b;
}

void releaseBig(idris_rt_big b) noexcept {
  if (idris_rt_last_big(b)) {
    idris_rt_free_token(reinterpret_cast<idris_rt_header *>(b));
  }
}

#endif

// ---------------------------------------------------------------------------
// 1. Single-Thread Fast Path (`N == 1`, zero helpers spawned)
// ---------------------------------------------------------------------------

struct SingleCtx {
  pthread_t main_tid;
  uint64_t shard_calls;
  uint64_t range_calls;
  uint64_t last_begin;
  uint64_t last_end;
  uint64_t nested_calls;
  uint64_t errors;
};

void singleNestedRangeFn(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) noexcept {
  auto *ctx = static_cast<SingleCtx *>(raw);
  ++ctx->nested_calls;
  if (self->id != 0 || self->count != 1 || begin != 0 || end != 19) ++ctx->errors;
  idris_rt_shard_barrier(self);
  void *p = idris_rt_shard_scratch_alloc(self, 64, 16);
  if (p == nullptr || (reinterpret_cast<uintptr_t>(p) & 15u) != 0) ++ctx->errors;
  else std::memset(p, 0x5A, 64);
  idris_rt_shard_scratch_reset(self);
}

void singleShardFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<SingleCtx *>(raw);
  ++ctx->shard_calls;
  if (!pthread_equal(pthread_self(), ctx->main_tid)) ++ctx->errors;
  if (self->id != 0 || self->count != 1 || self->scratch_cap != 4096) ++ctx->errors;
  idris_rt_shard_barrier(self);

  idris_rt_shard_scratch_reset(self);
  auto *buf = static_cast<uint64_t *>(idris_rt_shard_scratch_alloc(self, 128, 64));
  if (buf == nullptr || (reinterpret_cast<uintptr_t>(buf) & 63u) != 0) {
    ++ctx->errors;
    return;
  }
  for (size_t i = 0; i < 16; ++i) buf[i] = UINT64_C(0xA5A5000000000000) + i;

  uint64_t outer_tag = 0xCAFE;
  self->local = &outer_tag;
  // Nested dispatch on N == 1 must preserve outer `local` and live scratch bytes!
  idris_rt_shard_dispatch_range(self->rt, 19, singleNestedRangeFn, ctx);
  if (self->local != &outer_tag || self->scratch_used != 128) ++ctx->errors;
  for (size_t i = 0; i < 16; ++i) {
    if (buf[i] != UINT64_C(0xA5A5000000000000) + i) ++ctx->errors;
  }

  // Over-capacity allocation must return nullptr without corrupting `scratch_used`.
  if (idris_rt_shard_scratch_alloc(self, 4096, 8) != nullptr) ++ctx->errors;
  if (self->scratch_used != 128) ++ctx->errors;
  // Non-power-of-two alignment must return nullptr cleanly.
  if (idris_rt_shard_scratch_alloc(self, 16, 3) != nullptr) ++ctx->errors;
  idris_rt_shard_scratch_reset(self);
  if (self->scratch_used != 0) ++ctx->errors;

  // Send/recv on N == 1.
  IdrisRtShardMsg m{77, 111, 222, 0, 3};
  if (!idris_rt_shard_try_send(self->rt, 0, &m) || !msgIsZero(m)) ++ctx->errors;
  IdrisRtShardMsg out{};
  if (!idris_rt_shard_try_recv(self, &out) || out.tag != 77 || out.word0 != 111 || out.word1 != 222)
    ++ctx->errors;
}

void singleRangeFn(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) noexcept {
  auto *ctx = static_cast<SingleCtx *>(raw);
  ++ctx->range_calls;
  if (!pthread_equal(pthread_self(), ctx->main_tid)) ++ctx->errors;
  if (self->id != 0 || self->count != 1) ++ctx->errors;
  ctx->last_begin = begin;
  ctx->last_end = end;
}

bool testSingleThreadFastPath() noexcept {
  g_start_thread_calls.store(0, std::memory_order_relaxed);
  IdrisRtShardHooks hooks = makeHooks(4096);
  IdrisRtShardRuntime *rt = idris_rt_shard_open(1, &hooks);
  if (rt == nullptr) return false;
  if (g_start_thread_calls.load() != 0) {
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
    return false;
  }

  SingleCtx ctx{pthread_self(), 0, 0, 0, 0, 0, 0};
  idris_rt_shard_dispatch(rt, singleShardFn, &ctx);
  const uint64_t totals[] = {0, 1, 7, 512};
  for (uint64_t t : totals) {
    idris_rt_shard_dispatch_range(rt, t, singleRangeFn, &ctx);
    if (ctx.last_begin != 0 || ctx.last_end != t) {
      idris_rt_shard_shutdown(rt, nullptr, nullptr);
      return false;
    }
  }

  IdrisRtShardStats final_stats{};
  idris_rt_shard_shutdown_with_stats(rt, nullptr, nullptr, &final_stats);
  // Null shutdown must be a safe no-op.
  idris_rt_shard_shutdown(nullptr, nullptr, nullptr);

  return ctx.errors == 0 && ctx.shard_calls == 1 && ctx.nested_calls == 1 &&
         ctx.range_calls == 4 && g_start_thread_calls.load() == 0 &&
         final_stats.worker_starts == 0 && final_stats.dispatches == 6 &&
         final_stats.scratch_allocs == 2 && final_stats.scratch_peak_bytes == 192 &&
         final_stats.shutdowns == 1 && final_stats.messages_sent == 1 &&
         final_stats.messages_rejected == 0 && final_stats.messages_destroyed_on_shutdown == 0;
}

// ---------------------------------------------------------------------------
// 2. Persistent Reuse (2 + 10,000 Dispatches) + Scratch + Per-Shard Frames.cc
// ---------------------------------------------------------------------------

struct PersistCtx {
  pthread_t tids[kStressShards];
  char *scratch_bases[kStressShards];
  uint64_t locals[kStressShards];
  uint64_t phase;
  std::atomic<uint64_t> errors;
};

void persistTwoDispatchFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<PersistCtx *>(raw);
  if (ctx->phase == 0) {
    ctx->tids[self->id] = pthread_self();
    ctx->scratch_bases[self->id] = self->scratch_base;
    ctx->locals[self->id] = UINT64_C(0x1000000) + self->id;
    self->local = &ctx->locals[self->id];
  } else {
    if (!pthread_equal(pthread_self(), ctx->tids[self->id]))
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    if (self->local != &ctx->locals[self->id])
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  idris_rt_shard_scratch_reset(self);
  void *p = idris_rt_shard_scratch_alloc(self, 128, 64);
  if (p == nullptr || (reinterpret_cast<uintptr_t>(p) & 63u) != 0) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  } else {
    std::memset(p, static_cast<int>(0x10 + self->id), 128);
  }
}

void persistTenKFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<PersistCtx *>(raw);
  if (!pthread_equal(pthread_self(), ctx->tids[self->id]) ||
      self->local != &ctx->locals[self->id]) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  idris_rt_shard_scratch_reset(self);
  const size_t sz = static_cast<size_t>(self->id + 1u) * 32u;
  auto *p = static_cast<uint8_t *>(idris_rt_shard_scratch_alloc(self, sz, 32));
  if (p == nullptr || (reinterpret_cast<uintptr_t>(p) & 31u) != 0) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
    return;
  }
  p[0] = static_cast<uint8_t>(self->id);
  p[sz - 1] = static_cast<uint8_t>(self->id ^ 0xFFu);
}

#ifndef IDRIS_SHARD_SANITIZER_MODE
struct FrameStressCtx {
  pthread_t expected_tids[kStressShards];
  std::atomic<uint64_t> errors;
  std::atomic<uint32_t> completed;
};

void frameIsolationShard(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<FrameStressCtx *>(raw);
  if (!pthread_equal(pthread_self(), ctx->expected_tids[self->id])) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  constexpr uint32_t kDepth = 1024;
  constexpr int64_t kFrameBytes = 80; // > 80 KiB total depth -> spans multiple chunks!
  const uint64_t shardSeed = mix64(UINT64_C(0xF00DCAFE) + self->id);

  for (uint32_t round = 0; round < 4; ++round) {
    for (uint32_t d = 0; d < kDepth; ++d) {
      char *frame = idris_rt_frame_push(kFrameBytes);
      const uint64_t tag = mix64(shardSeed ^ (static_cast<uint64_t>(round) << 32) ^ d);
      uint64_t words[10];
      for (uint32_t w = 0; w < 10; ++w) words[w] = tag ^ (UINT64_C(0x101010101010101) * w);
      std::memcpy(frame, words, sizeof(words));
    }
    idris_rt_shard_barrier(self);
    for (uint32_t rev = 0; rev < kDepth; ++rev) {
      const uint32_t d = kDepth - 1 - rev;
      char *top = idris_rt_frame_top();
      char *frame = top - kFrameBytes;
      const uint64_t tag = mix64(shardSeed ^ (static_cast<uint64_t>(round) << 32) ^ d);
      uint64_t words[10];
      std::memcpy(words, frame, sizeof(words));
      for (uint32_t w = 0; w < 10; ++w) {
        if (words[w] != (tag ^ (UINT64_C(0x101010101010101) * w))) {
          ctx->errors.fetch_add(1, std::memory_order_relaxed);
          break;
        }
      }
      idris_rt_frame_pop(kFrameBytes);
    }
    idris_rt_shard_barrier(self);
  }
  ctx->completed.fetch_add(1, std::memory_order_relaxed);
}
#endif

bool testPersistentReuseAndFrames() noexcept {
  g_start_thread_calls.store(0, std::memory_order_relaxed);
  IdrisRtShardHooks hooks = makeHooks(64u * 1024u);
  IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
  if (rt == nullptr) return false;

  IdrisRtShardStats st{};
  idris_rt_shard_stats(rt, &st);
  if (st.worker_starts != kStressShards - 1 || st.dispatches != 0 || st.shutdowns != 0 ||
      g_start_thread_calls.load() != kStressShards - 1) {
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
    return false;
  }

  // Phase A: 2 consecutive dispatches on the exact same persistent workers.
  PersistCtx pctx{};
  pctx.errors.store(0, std::memory_order_relaxed);
  pctx.phase = 0;
  idris_rt_shard_dispatch(rt, persistTwoDispatchFn, &pctx);
  pctx.phase = 1;
  idris_rt_shard_dispatch(rt, persistTwoDispatchFn, &pctx);

  // Verify disjoint, 128B-aligned per-shard scratch arenas.
  for (uint32_t i = 0; i < kStressShards; ++i) {
    const uintptr_t ai = reinterpret_cast<uintptr_t>(pctx.scratch_bases[i]);
    if (ai == 0 || (ai & 127u) != 0) {
      idris_rt_shard_shutdown(rt, nullptr, nullptr);
      return false;
    }
    for (uint32_t j = i + 1; j < kStressShards; ++j) {
      const uintptr_t aj = reinterpret_cast<uintptr_t>(pctx.scratch_bases[j]);
      const uintptr_t diff = ai < aj ? (aj - ai) : (ai - aj);
      if (diff < 64u * 1024u) {
        idris_rt_shard_shutdown(rt, nullptr, nullptr);
        return false;
      }
    }
  }

  idris_rt_shard_stats(rt, &st);
  if (pctx.errors.load() != 0 || st.worker_starts != kStressShards - 1 || st.dispatches != 2 ||
      st.scratch_allocs != 2 * kStressShards || st.scratch_peak_bytes != 128 ||
      st.shutdowns != 0) {
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
    return false;
  }

  // Phase B: 10,000 consecutive dispatches on the exact same persistent workers!
  constexpr uint64_t kManyDispatches = 10000;
  for (uint64_t d = 0; d < kManyDispatches; ++d) {
    idris_rt_shard_dispatch(rt, persistTenKFn, &pctx);
  }
  idris_rt_shard_stats(rt, &st);
  const uint64_t want_dispatches = 2 + kManyDispatches;
  const uint64_t want_allocs = (2 + kManyDispatches) * kStressShards;
  const uint64_t want_peak = kStressShards * 32u; // 256 bytes on shard 7
  if (pctx.errors.load() != 0 || st.worker_starts != kStressShards - 1 ||
      st.dispatches != want_dispatches || st.scratch_allocs != want_allocs ||
      st.scratch_peak_bytes != want_peak || st.shutdowns != 0) {
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
    return false;
  }

  IdrisRtShardStats final_stats{};
  idris_rt_shard_shutdown_with_stats(rt, nullptr, nullptr, &final_stats);
  if (final_stats.worker_starts != kStressShards - 1 ||
      final_stats.dispatches != want_dispatches || final_stats.scratch_allocs != want_allocs ||
      final_stats.scratch_peak_bytes != want_peak || final_stats.shutdowns != 1 ||
      g_start_thread_calls.load() != kStressShards - 1) {
    return false;
  }

#ifndef IDRIS_SHARD_SANITIZER_MODE
  // Phase C: Per-shard LIFO Frames.cc isolation across > 80 KiB multi-chunk depth
  // over 3 consecutive dispatches on ONE persistent runtime, cleanly drained on shutdown.
  IdrisRtShardRuntime *frt = idris_rt_shard_open(kStressShards, &hooks);
  if (frt == nullptr) return false;
  PersistCtx tid_ctx{};
  tid_ctx.errors.store(0, std::memory_order_relaxed);
  tid_ctx.phase = 0;
  idris_rt_shard_dispatch(frt, persistTwoDispatchFn, &tid_ctx);

  FrameStressCtx fctx{};
  std::memcpy(fctx.expected_tids, tid_ctx.tids, sizeof(fctx.expected_tids));
  fctx.errors.store(0, std::memory_order_relaxed);
  fctx.completed.store(0, std::memory_order_relaxed);
  for (uint32_t d = 0; d < 3; ++d) {
    idris_rt_shard_dispatch(frt, frameIsolationShard, &fctx);
  }
  idris_rt_shard_shutdown(frt, nullptr, nullptr);
  if (fctx.errors.load() != 0 || fctx.completed.load() != 3 * kStressShards) return false;
#endif
  return true;
}

// ---------------------------------------------------------------------------
// 3. Exact Range Partition Coverage, Disjointness & UINT64_MAX Overflow Safety
// ---------------------------------------------------------------------------

struct RangeSliceRec {
  uint64_t begin;
  uint64_t end;
  uint32_t invoked;
};

struct RangeCheckCtx {
  RangeSliceRec slices[kStressShards];
  std::atomic<uint32_t> *hits;
  uint64_t total;
  bool touch_hits;
  std::atomic<uint64_t> errors;
};

void rangeVerifyFn(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) noexcept {
  auto *ctx = static_cast<RangeCheckCtx *>(raw);
  ctx->slices[self->id].begin = begin;
  ctx->slices[self->id].end = end;
  ctx->slices[self->id].invoked += 1u;
  if (begin > end || end > ctx->total) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  // Empty shards MUST still be invoked so barriers never deadlock when total < count!
  idris_rt_shard_barrier(self);
  if (ctx->touch_hits) {
    for (uint64_t i = begin; i < end; ++i) {
      ctx->hits[i].fetch_add(1u, std::memory_order_relaxed);
    }
  }
}

bool checkRangeCase(IdrisRtShardRuntime *rt, uint32_t n, uint64_t total,
                    bool touch_hits) noexcept {
  std::vector<std::atomic<uint32_t>> hits(touch_hits ? static_cast<size_t>(total) : 0u);
  for (auto &h : hits) h.store(0, std::memory_order_relaxed);

  RangeCheckCtx ctx{};
  ctx.hits = hits.data();
  ctx.total = total;
  ctx.touch_hits = touch_hits;
  ctx.errors.store(0, std::memory_order_relaxed);

  idris_rt_shard_dispatch_range(rt, total, rangeVerifyFn, &ctx);
  if (ctx.errors.load() != 0) return false;
  if (ctx.slices[0].begin != 0 || ctx.slices[n - 1].end != total) return false;

  uint64_t min_len = UINT64_MAX;
  uint64_t max_len = 0;
  __extension__ using U128 = unsigned __int128;
  U128 sum_len = 0;
  for (uint32_t s = 0; s < n; ++s) {
    if (ctx.slices[s].invoked != 1u) return false;
    if (s + 1 < n && ctx.slices[s].end != ctx.slices[s + 1].begin) return false;
    const uint64_t len = ctx.slices[s].end - ctx.slices[s].begin;
    if (len < min_len) min_len = len;
    if (len > max_len) max_len = len;
    sum_len += len;
  }
  if (max_len - min_len > 1u) return false;
  if (sum_len != static_cast<U128>(total)) return false;

  if (touch_hits) {
    for (uint64_t i = 0; i < total; ++i) {
      if (hits[i].load(std::memory_order_relaxed) != 1u) return false;
    }
  }
  return true;
}

bool testExactRangePartitions() noexcept {
  const uint32_t shard_counts[] = {1, 2, 4, 8};
  const uint64_t mandated_totals[] = {0, 1, 3, 7, 8, 9, 13, 129, 512};
  const uint64_t huge_totals[] = {UINT64_MAX - 7, UINT64_MAX - 1, UINT64_MAX};
  IdrisRtShardHooks hooks = makeHooks();

  for (uint32_t n : shard_counts) {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(n, &hooks);
    if (rt == nullptr) return false;

    for (uint64_t t : mandated_totals) {
      if (!checkRangeCase(rt, n, t, true)) {
        idris_rt_shard_shutdown(rt, nullptr, nullptr);
        return false;
      }
    }
    // Search-based sweep across varied sizes (small-scope + odd tails).
    uint64_t rng = UINT64_C(0x5EED1234) ^ n;
    for (uint32_t k = 0; k < 16; ++k) {
      rng = mix64(rng);
      const uint64_t t = rng % 1025u;
      if (!checkRangeCase(rt, n, t, true)) {
        idris_rt_shard_shutdown(rt, nullptr, nullptr);
        return false;
      }
    }
    // Overflow-safety near UINT64_MAX (zero 64-bit multiplication overflow!).
    for (uint64_t t : huge_totals) {
      if (!checkRangeCase(rt, n, t, false)) {
        idris_rt_shard_shutdown(rt, nullptr, nullptr);
        return false;
      }
    }
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
  }
  return true;
}

// ---------------------------------------------------------------------------
// 4. Ownership-Transferring MPSC Mailbox, Backpressure, Cross-Shard Free & Drain
// ---------------------------------------------------------------------------

struct MailboxCtx {
  std::atomic<uint64_t> errors;
  std::atomic<uint64_t> total_received;
};

void mailboxBackpressureAndExchangeFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<MailboxCtx *>(raw);
  constexpr uint32_t kPerPair = 48; // 8 * 48 = 384 > 256 ring cap -> backpressure!

  // Phase A: bounded backpressure check + failed-send untouched payload check.
  if (self->id == 0) {
    uint32_t pushed = 0;
    for (uint32_t i = 0; i < 256; ++i) {
      IdrisRtShardMsg m{1, i, i * 3u, 0, 7};
      if (!idris_rt_shard_try_send(self->rt, 0, &m) || !msgIsZero(m)) {
        ctx->errors.fetch_add(1, std::memory_order_relaxed);
        break;
      }
      ++pushed;
    }
    if (pushed != 256) ctx->errors.fetch_add(1, std::memory_order_relaxed);

    // 257th send must fail AND leave `*msg` completely untouched!
    IdrisRtShardMsg overflow_msg{0xDEAD, 0xBEEF1234, 0xCAFE5678, 0, 0x99};
    const IdrisRtShardMsg snapshot = overflow_msg;
    if (idris_rt_shard_try_send(self->rt, 0, &overflow_msg) || !msgEq(overflow_msg, snapshot)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    }

    // Invalid destination shard must also reject and leave `*msg` untouched!
    if (idris_rt_shard_try_send(self->rt, self->count, &overflow_msg) ||
        !msgEq(overflow_msg, snapshot)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    }

    IdrisRtShardMsg drain{};
    uint32_t drained = 0;
    while (idris_rt_shard_try_recv(self, &drain)) {
      if (drain.tag != 1 || drain.word0 != drained || drain.word1 != drained * 3u ||
          drain.flags != 7) {
        ctx->errors.fetch_add(1, std::memory_order_relaxed);
      }
      ++drained;
    }
    if (drained != 256) ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  idris_rt_shard_barrier(self);

  // Phase B: all-to-all interleaved send + recv_wait with concurrent backpressure.
  const uint32_t totalExpected = self->count * kPerPair;
  uint32_t received = 0;
  std::vector<uint32_t> nextSeq(self->count, 0);
  uint64_t expectedSum = 0;
  uint64_t gotSum = 0;
  for (uint32_t s = 0; s < self->count; ++s) {
    for (uint32_t k = 0; k < kPerPair; ++k) {
      expectedSum += mix64((static_cast<uint64_t>(s) << 16) ^ k);
    }
  }

  for (uint32_t k = 0; k < kPerPair; ++k) {
    for (uint32_t dst = 0; dst < self->count; ++dst) {
      const uint64_t val = mix64((static_cast<uint64_t>(self->id) << 16) ^ k);
      IdrisRtShardMsg m{k, val, static_cast<uint64_t>(dst), self->id, 0xA5};
      const IdrisRtShardMsg expected_m = m;
      while (!idris_rt_shard_try_send(self->rt, dst, &m)) {
        // Failed send MUST keep `m` untouched so retry moves the exact original message!
        if (!msgEq(m, expected_m)) {
          ctx->errors.fetch_add(1, std::memory_order_relaxed);
        }
        IdrisRtShardMsg in{};
        if (idris_rt_shard_try_recv(self, &in)) {
          if (in.src_shard >= self->count || in.tag != nextSeq[in.src_shard] ||
              in.word1 != self->id || in.flags != 0xA5) {
            ctx->errors.fetch_add(1, std::memory_order_relaxed);
          } else {
            ++nextSeq[in.src_shard];
          }
          gotSum += in.word0;
          ++received;
        }
      }
      if (!msgIsZero(m)) {
        ctx->errors.fetch_add(1, std::memory_order_relaxed);
      }
    }
  }

  while (received < totalExpected) {
    IdrisRtShardMsg in{};
    if (!idris_rt_shard_recv_wait(self, &in)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
      break;
    }
    if (in.src_shard >= self->count || in.tag != nextSeq[in.src_shard] || in.word1 != self->id ||
        in.flags != 0xA5) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    } else {
      ++nextSeq[in.src_shard];
    }
    gotSum += in.word0;
    ++received;
  }

  if (gotSum != expectedSum) ctx->errors.fetch_add(1, std::memory_order_relaxed);
  ctx->total_received.fetch_add(received, std::memory_order_relaxed);
}

// Cross-shard owned payload lifecycle (`idris_rt_big` in full mode, heap cell in sanitizer mode).
struct OwnershipCtx {
  std::atomic<uint64_t> allocated;
  std::atomic<uint64_t> destroyed_on_recv;
  std::atomic<uint64_t> destroyed_on_reject;
  std::atomic<uint64_t> destroyed_on_shutdown;
  std::atomic<uint64_t> errors;
};

#ifndef IDRIS_SHARD_SANITIZER_MODE
idris_rt_big allocOwnedPayload(uint64_t seed, OwnershipCtx *ctx) noexcept {
  idris_rt_big b = makeBig(seed, 6, (seed & 1u) != 0);
  if (idris_rt_word_is_small(b) ||
      !idris_rt_is_unique(reinterpret_cast<const idris_rt_header *>(b))) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  ctx->allocated.fetch_add(1, std::memory_order_relaxed);
  return b;
}

uint64_t payloadToWord(idris_rt_big b) noexcept { return static_cast<uint64_t>(b); }

void verifyAndFreePayload(uint64_t word, uint64_t seed, OwnershipCtx *ctx) noexcept {
  const idris_rt_big b = static_cast<idris_rt_big>(word);
  auto *hdr = reinterpret_cast<idris_rt_header *>(b);
  if (idris_rt_word_is_small(b) || !idris_rt_is_unique(hdr)) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  // Verify numeric value against a fresh local reference before freeing cross-shard!
  idris_rt_big ref = makeBig(seed, 6, (seed & 1u) != 0);
  if (idris_rt_big_cmp(b, ref) != 0) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  releaseBig(ref);
  if (!idris_rt_last_big(b)) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  idris_rt_free_token(hdr);
}
#else
struct SanOwnedBox {
  uint64_t seed;
  uint64_t checksum;
};

SanOwnedBox *allocOwnedPayload(uint64_t seed, OwnershipCtx *ctx) noexcept {
  auto *box = new SanOwnedBox{seed, mix64(seed ^ UINT64_C(0x9E3779B97F4A7C15))};
  ctx->allocated.fetch_add(1, std::memory_order_relaxed);
  return box;
}

uint64_t payloadToWord(SanOwnedBox *p) noexcept { return reinterpret_cast<uintptr_t>(p); }

void verifyAndFreePayload(uint64_t word, uint64_t seed, OwnershipCtx *ctx) noexcept {
  auto *box = reinterpret_cast<SanOwnedBox *>(static_cast<uintptr_t>(word));
  if (box == nullptr || box->seed != seed ||
      box->checksum != mix64(seed ^ UINT64_C(0x9E3779B97F4A7C15))) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  delete box;
}
#endif

void dropUnconsumedPayload(IdrisRtShardMsg *msg, void *raw) noexcept {
  auto *ctx = static_cast<OwnershipCtx *>(raw);
  verifyAndFreePayload(msg->word0, msg->word1, ctx);
  ctx->destroyed_on_shutdown.fetch_add(1, std::memory_order_relaxed);
}

void crossShardOwnershipDispatchFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<OwnershipCtx *>(raw);
  constexpr uint32_t kTransferPerShard = 32;
  const uint32_t next = (self->id + 1u) % self->count;

  // Send 32 owned heap payloads to neighbor shard `(id + 1) % count`.
  for (uint32_t k = 0; k < kTransferPerShard; ++k) {
    const uint64_t seed = UINT64_C(0x10000) * (self->id + 1u) + k;
    auto payload = allocOwnedPayload(seed, ctx);
    IdrisRtShardMsg m{k, payloadToWord(payload), seed, self->id, 1};
    if (!idris_rt_shard_try_send(self->rt, next, &m) || !msgIsZero(m)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
      verifyAndFreePayload(m.word0, seed, ctx);
      ctx->destroyed_on_reject.fetch_add(1, std::memory_order_relaxed);
    }
  }
  idris_rt_shard_barrier(self);

  // Neighbor shard receives & destroys all 32 payloads cross-shard!
  for (uint32_t k = 0; k < kTransferPerShard; ++k) {
    IdrisRtShardMsg in{};
    if (!idris_rt_shard_recv_wait(self, &in)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
      break;
    }
    verifyAndFreePayload(in.word0, in.word1, ctx);
    ctx->destroyed_on_recv.fetch_add(1, std::memory_order_relaxed);
  }
  idris_rt_shard_barrier(self);

  // Also test rejected-send cleanup with a REAL owned heap payload when inbox is full!
  if (self->id == 0) {
    for (uint32_t i = 0; i < 256; ++i) {
      const uint64_t seed = UINT64_C(0x500000) + i;
      auto payload = allocOwnedPayload(seed, ctx);
      IdrisRtShardMsg m{i, payloadToWord(payload), seed, 0, 2};
      if (!idris_rt_shard_try_send(self->rt, 0, &m) || !msgIsZero(m)) {
        ctx->errors.fetch_add(1, std::memory_order_relaxed);
      }
    }
    const uint64_t extra_seed = UINT64_C(0x600000);
    auto extra_payload = allocOwnedPayload(extra_seed, ctx);
    IdrisRtShardMsg rejected{999, payloadToWord(extra_payload), extra_seed, 0, 3};
    const IdrisRtShardMsg expected_rejected = rejected;
    if (idris_rt_shard_try_send(self->rt, 0, &rejected) || !msgEq(rejected, expected_rejected)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    } else {
      // Sender retained ownership -> cleanly verify & destroy!
      verifyAndFreePayload(rejected.word0, rejected.word1, ctx);
      ctx->destroyed_on_reject.fetch_add(1, std::memory_order_relaxed);
    }
    // Drain the 256 back so the final unconsumed test below has exact count!
    for (uint32_t i = 0; i < 256; ++i) {
      IdrisRtShardMsg in{};
      if (!idris_rt_shard_try_recv(self, &in)) {
        ctx->errors.fetch_add(1, std::memory_order_relaxed);
        break;
      }
      verifyAndFreePayload(in.word0, in.word1, ctx);
      ctx->destroyed_on_recv.fetch_add(1, std::memory_order_relaxed);
    }
  }
  idris_rt_shard_barrier(self);

  // Leave 16 unconsumed owned payloads per shard in inboxes for `shutdown` drain!
  constexpr uint32_t kLeavePerShard = 16;
  for (uint32_t k = 0; k < kLeavePerShard; ++k) {
    const uint64_t seed = UINT64_C(0x800000) + self->id * 64u + k;
    auto payload = allocOwnedPayload(seed, ctx);
    IdrisRtShardMsg m{k, payloadToWord(payload), seed, self->id, 4};
    if (!idris_rt_shard_try_send(self->rt, next, &m) || !msgIsZero(m)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    }
  }
}

// Stress reserve-to-publish conservation against concurrent cancel()!
struct CancelStormCtx {
  OwnershipCtx own;
  std::atomic<uint32_t> producers_started;
};

void cancelStormFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<CancelStormCtx *>(raw);
  if (self->id < self->count - 1) {
    ctx->producers_started.fetch_add(1, std::memory_order_release);
    for (uint32_t k = 0; k < 200; ++k) {
      const uint64_t seed = UINT64_C(0x900000) + self->id * 1000u + k;
      auto payload = allocOwnedPayload(seed, &ctx->own);
      IdrisRtShardMsg m{k, payloadToWord(payload), seed, self->id, 5};
      const IdrisRtShardMsg snap = m;
      const uint32_t dst = (self->id + k) % self->count;
      if (idris_rt_shard_try_send(self->rt, dst, &m)) {
        if (!msgIsZero(m)) ctx->own.errors.fetch_add(1, std::memory_order_relaxed);
      } else {
        if (!msgEq(m, snap)) ctx->own.errors.fetch_add(1, std::memory_order_relaxed);
        verifyAndFreePayload(m.word0, m.word1, &ctx->own);
        ctx->own.destroyed_on_reject.fetch_add(1, std::memory_order_relaxed);
      }
    }
  } else {
    while (ctx->producers_started.load(std::memory_order_acquire) < self->count - 1) {
      sched_yield();
    }
    usleep(50);
    idris_rt_shard_cancel(self->rt);
  }
}

struct ShutdownWhileActiveCtx {
  OwnershipCtx own;
  std::atomic<bool> dispatch_entered;
  std::atomic<bool> shutdown_thread_started;
};

void activeDispatchBeforeShutdownFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<ShutdownWhileActiveCtx *>(raw);
  if (self->id == 0) {
    ctx->dispatch_entered.store(true, std::memory_order_release);
    while (!ctx->shutdown_thread_started.load(std::memory_order_acquire)) {
      sched_yield();
    }
    usleep(2000); // Give shutdown thread time to park on `idle_cv`.
  }
  IdrisRtShardStats live_st{};
  idris_rt_shard_stats(self->rt, &live_st);
  if (live_st.worker_starts != self->count - 1 || live_st.shutdowns != 0) {
    ctx->own.errors.fetch_add(1, std::memory_order_relaxed);
  }
  for (uint32_t k = 0; k < 8; ++k) {
    const uint64_t seed = UINT64_C(0xB00000) + self->id * 32u + k;
    auto payload = allocOwnedPayload(seed, &ctx->own);
    IdrisRtShardMsg m{k, payloadToWord(payload), seed, self->id, 6};
    const uint32_t dst = (self->id + 1u) % self->count;
    if (idris_rt_shard_try_send(self->rt, dst, &m)) {
      if (!msgIsZero(m)) ctx->own.errors.fetch_add(1, std::memory_order_relaxed);
    } else {
      // Concurrent shutdown already set `shutting_down`: failed send MUST return `*msg` untouched!
      if (m.tag != k || m.word0 != payloadToWord(payload) || m.word1 != seed ||
          m.src_shard != self->id || m.flags != 6) {
        ctx->own.errors.fetch_add(1, std::memory_order_relaxed);
      }
      verifyAndFreePayload(m.word0, seed, &ctx->own);
      ctx->own.destroyed_on_reject.fetch_add(1, std::memory_order_relaxed);
    }
  }
  idris_rt_shard_barrier(self);
}

struct ShutdownWaiterArg {
  IdrisRtShardRuntime *rt;
  ShutdownWhileActiveCtx *ctx;
  IdrisRtShardStats final_stats;
};

void *concurrentShutdownThread(void *raw) noexcept {
  auto *arg = static_cast<ShutdownWaiterArg *>(raw);
  while (!arg->ctx->dispatch_entered.load(std::memory_order_acquire)) {
    sched_yield();
  }
  arg->ctx->shutdown_thread_started.store(true, std::memory_order_release);
  idris_rt_shard_shutdown_with_stats(arg->rt, dropUnconsumedPayload, &arg->ctx->own,
                                     &arg->final_stats);
  return nullptr;
}

bool testMailboxOwnershipAndDrain() noexcept {
  IdrisRtShardHooks hooks = makeHooks();

  // Part 1: Backpressure + all-to-all exchange.
  {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
    if (rt == nullptr) return false;
    MailboxCtx mctx{{0}, {0}};
    idris_rt_shard_dispatch(rt, mailboxBackpressureAndExchangeFn, &mctx);
    IdrisRtShardStats st{};
    idris_rt_shard_shutdown_with_stats(rt, nullptr, nullptr, &st);
    const uint64_t expected_sent = 256 + kStressShards * kStressShards * 48;
    if (mctx.errors.load() != 0 ||
        mctx.total_received.load() != kStressShards * kStressShards * 48 ||
        st.messages_sent != expected_sent || st.messages_rejected < 2 ||
        st.messages_destroyed_on_shutdown != 0 || st.shutdowns != 1) {
      return false;
    }
  }

  // Part 2: Cross-shard owned cell transfer, cross-shard free, failed-send free, shutdown drain.
  {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
    if (rt == nullptr) return false;
    OwnershipCtx octx{{0}, {0}, {0}, {0}, {0}};
    idris_rt_shard_dispatch(rt, crossShardOwnershipDispatchFn, &octx);
    IdrisRtShardStats st{};
    idris_rt_shard_shutdown_with_stats(rt, dropUnconsumedPayload, &octx, &st);

    const uint64_t want_recv = kStressShards * 32 + 256;
    const uint64_t want_shutdown = kStressShards * 16;
    const uint64_t total_destroyed = octx.destroyed_on_recv.load() +
                                     octx.destroyed_on_reject.load() +
                                     octx.destroyed_on_shutdown.load();
    if (octx.errors.load() != 0 || octx.destroyed_on_recv.load() != want_recv ||
        octx.destroyed_on_reject.load() != 1 ||
        octx.destroyed_on_shutdown.load() != want_shutdown ||
        total_destroyed != octx.allocated.load() ||
        st.messages_destroyed_on_shutdown != want_shutdown || st.shutdowns != 1) {
      return false;
    }
  }

  // Part 3: Concurrent send storm racing against cancel() + shutdown drain (exact conservation!).
  {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
    if (rt == nullptr) return false;
    CancelStormCtx sctx{{{0}, {0}, {0}, {0}, {0}}, {0}};
    idris_rt_shard_dispatch(rt, cancelStormFn, &sctx);
    IdrisRtShardStats st{};
    idris_rt_shard_shutdown_with_stats(rt, dropUnconsumedPayload, &sctx.own, &st);
    const uint64_t conserved = sctx.own.destroyed_on_recv.load() +
                               sctx.own.destroyed_on_reject.load() +
                               sctx.own.destroyed_on_shutdown.load();
    if (sctx.own.errors.load() != 0 || conserved != sctx.own.allocated.load() ||
        st.messages_sent != sctx.own.destroyed_on_shutdown.load() ||
        st.messages_rejected != sctx.own.destroyed_on_reject.load() ||
        st.messages_destroyed_on_shutdown != sctx.own.destroyed_on_shutdown.load() ||
        st.shutdowns != 1) {
      return false;
    }
  }

  // Part 4: Concurrent shutdown arriving while a dispatch is active (`idle_cv` wait + drain).
  {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
    if (rt == nullptr) return false;
    ShutdownWhileActiveCtx wctx{{{0}, {0}, {0}, {0}, {0}}, {false}, {false}};
    ShutdownWaiterArg sarg{rt, &wctx, IdrisRtShardStats{}};
    pthread_t shut_tid{};
    if (pthread_create(&shut_tid, nullptr, concurrentShutdownThread, &sarg) != 0) {
      idris_rt_shard_shutdown(rt, nullptr, nullptr);
      return false;
    }
    idris_rt_shard_dispatch(rt, activeDispatchBeforeShutdownFn, &wctx);
    pthread_join(shut_tid, nullptr);
    const uint64_t want = kStressShards * 8u;
    const uint64_t shut_d = wctx.own.destroyed_on_shutdown.load();
    const uint64_t rej_d = wctx.own.destroyed_on_reject.load();
    if (wctx.own.errors.load() != 0 || wctx.own.allocated.load() != want ||
        shut_d + rej_d != want ||
        sarg.final_stats.messages_sent != shut_d ||
        sarg.final_stats.messages_rejected != rej_d ||
        sarg.final_stats.messages_destroyed_on_shutdown != shut_d ||
        sarg.final_stats.dispatches != 1 || sarg.final_stats.shutdowns != 1) {
      return false;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// 5. Cancellation Wakeup, Nested Dispatch & Partial Startup Failure Injection
// ---------------------------------------------------------------------------

struct CancelWakeCtx {
  std::atomic<uint32_t> entering_wait;
  std::atomic<uint32_t> woke_cancelled;
  std::atomic<uint32_t> got_after_reset;
  std::atomic<uint64_t> errors;
};

void cancelWakeFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<CancelWakeCtx *>(raw);
  if (self->id == 0) {
    while (ctx->entering_wait.load(std::memory_order_acquire) < self->count - 1) {
      sched_yield();
    }
    usleep(2000); // Let workers park on `inbox.wake_cv`.
    if (idris_rt_shard_is_cancelled(self->rt)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    }
    idris_rt_shard_cancel(self->rt);
    if (!idris_rt_shard_is_cancelled(self->rt)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    }
    IdrisRtShardMsg m{1, 2, 3, 0, 4};
    const IdrisRtShardMsg snap = m;
    if (idris_rt_shard_try_send(self->rt, 1, &m) || !msgEq(m, snap)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    }
  } else {
    ctx->entering_wait.fetch_add(1, std::memory_order_release);
    IdrisRtShardMsg out{};
    if (idris_rt_shard_recv_wait(self, &out)) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    } else {
      ctx->woke_cancelled.fetch_add(1, std::memory_order_relaxed);
    }
  }
}

void postResetRecvFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<CancelWakeCtx *>(raw);
  if (self->id == 0) {
    for (uint32_t dst = 1; dst < self->count; ++dst) {
      IdrisRtShardMsg m{42, dst * 100u, 7, 0, 0};
      if (!idris_rt_shard_try_send(self->rt, dst, &m) || !msgIsZero(m)) {
        ctx->errors.fetch_add(1, std::memory_order_relaxed);
      }
    }
  } else {
    IdrisRtShardMsg out{};
    if (!idris_rt_shard_recv_wait(self, &out) || out.tag != 42 || out.word0 != self->id * 100u) {
      ctx->errors.fetch_add(1, std::memory_order_relaxed);
    } else {
      ctx->got_after_reset.fetch_add(1, std::memory_order_relaxed);
    }
  }
}

struct NestedCtx {
  std::atomic<uint32_t> outer_ready;
  std::atomic<bool> external_done;
  std::atomic<uint64_t> inner_runs;
  std::atomic<uint64_t> errors;
};

void doubleNestedRangeFn(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) noexcept {
  auto *ctx = static_cast<NestedCtx *>(raw);
  if (self->id != 0 || self->count != 1 || begin != 0 || end != 29) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  idris_rt_shard_barrier(self);
  void *p = idris_rt_shard_scratch_alloc(self, 32, 16);
  if (p == nullptr) ctx->errors.fetch_add(1, std::memory_order_relaxed);
  else std::memset(p, 0xCC, 32);
  idris_rt_shard_scratch_reset(self);
  ctx->inner_runs.fetch_add(1, std::memory_order_relaxed);
}

void innerNestedShardFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<NestedCtx *>(raw);
  if (self->id != 0 || self->count != 1) ctx->errors.fetch_add(1, std::memory_order_relaxed);
  idris_rt_shard_barrier(self);
  void *p = idris_rt_shard_scratch_alloc(self, 64, 16);
  if (p == nullptr) ctx->errors.fetch_add(1, std::memory_order_relaxed);
  else std::memset(p, 0xBB, 64);
  idris_rt_shard_dispatch_range(self->rt, 29, doubleNestedRangeFn, ctx);
  idris_rt_shard_scratch_reset(self);
  ctx->inner_runs.fetch_add(1, std::memory_order_relaxed);
}

void outerNestedShardFn(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<NestedCtx *>(raw);
  idris_rt_shard_scratch_reset(self);
  auto *canary = static_cast<uint64_t *>(idris_rt_shard_scratch_alloc(self, 64, 64));
  const uint64_t magic = mix64(UINT64_C(0xABCD0000) + self->id);
  if (canary == nullptr) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
    return;
  }
  for (size_t i = 0; i < 8; ++i) canary[i] = magic ^ i;
  uint64_t local_sentinel = magic;
  self->local = &local_sentinel;

  idris_rt_shard_dispatch(self->rt, innerNestedShardFn, ctx);

  // Verify outer scratch & `local` were completely preserved across double-nested dispatch!
  if (self->local != &local_sentinel || self->scratch_used != 64) {
    ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }
  for (size_t i = 0; i < 8; ++i) {
    if (canary[i] != (magic ^ i)) ctx->errors.fetch_add(1, std::memory_order_relaxed);
  }

  // Hold outer dispatch open briefly so contended external caller runs inline cleanly.
  ctx->outer_ready.fetch_add(1, std::memory_order_release);
  if (self->id == 0) {
    while (!ctx->external_done.load(std::memory_order_acquire)) {
      sched_yield();
    }
  }
  idris_rt_shard_barrier(self);
}

struct ContendedExternalArg {
  IdrisRtShardRuntime *rt;
  NestedCtx *ctx;
  bool ok;
};

void contendedExternalRangeFn(IdrisRtShard *self, uint64_t begin, uint64_t end,
                              void *raw) noexcept {
  auto *ok = static_cast<bool *>(raw);
  void *p = idris_rt_shard_scratch_alloc(self, 128, 32);
  if (p != nullptr) std::memset(p, 0x77, 128);
  idris_rt_shard_barrier(self);
  *ok = (self->id == 0 && self->count == 1 && begin == 0 && end == 23 && p != nullptr &&
         (reinterpret_cast<uintptr_t>(p) & 31u) == 0);
}

void *contendedExternalThread(void *raw) noexcept {
  auto *arg = static_cast<ContendedExternalArg *>(raw);
  while (arg->ctx->outer_ready.load(std::memory_order_acquire) < kStressShards) {
    sched_yield();
  }
  idris_rt_shard_dispatch_range(arg->rt, 23, contendedExternalRangeFn, &arg->ok);
  arg->ctx->external_done.store(true, std::memory_order_release);
  return nullptr;
}

// Deterministic partial startup failure injector via `hooks.create_thread`.
std::atomic<uint32_t> g_fail_spawn_at{0};
std::atomic<uint32_t> g_spawn_attempts{0};

int failingCreateThread(pthread_t *thread,
                        const pthread_attr_t *attr,
                        void *(*start_routine)(void *),
                        void *arg) noexcept {
  const uint32_t attempt = g_spawn_attempts.fetch_add(1, std::memory_order_relaxed) + 1u;
  if (attempt == g_fail_spawn_at.load(std::memory_order_relaxed)) {
    return EAGAIN;
  }
  return pthread_create(thread, attr, start_routine, arg);
}

bool testCancelNestedAndPartialOpen() noexcept {
  IdrisRtShardHooks hooks = makeHooks();

  // Part A: Cancellation wakes blocked recv_wait + reset_cancel restores delivery.
  {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
    if (rt == nullptr) return false;
    CancelWakeCtx wctx{{0}, {0}, {0}, {0}};
    idris_rt_shard_dispatch(rt, cancelWakeFn, &wctx);
    if (wctx.errors.load() != 0 || wctx.woke_cancelled.load() != kStressShards - 1 ||
        !idris_rt_shard_is_cancelled(rt)) {
      idris_rt_shard_shutdown(rt, nullptr, nullptr);
      return false;
    }
    idris_rt_shard_reset_cancel(rt);
    if (idris_rt_shard_is_cancelled(rt)) {
      idris_rt_shard_shutdown(rt, nullptr, nullptr);
      return false;
    }
    idris_rt_shard_dispatch(rt, postResetRecvFn, &wctx);
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
    if (wctx.errors.load() != 0 || wctx.got_after_reset.load() != kStressShards - 1) return false;
  }

  // Part B: Double-nested dispatch + contended external caller (zero deadlock!).
  {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
    if (rt == nullptr) return false;
    NestedCtx nctx{{0}, {false}, {0}, {0}};
    ContendedExternalArg ext_arg{rt, &nctx, false};
    pthread_t ext_tid{};
    if (pthread_create(&ext_tid, nullptr, contendedExternalThread, &ext_arg) != 0) {
      idris_rt_shard_shutdown(rt, nullptr, nullptr);
      return false;
    }
    idris_rt_shard_dispatch(rt, outerNestedShardFn, &nctx);
    pthread_join(ext_tid, nullptr);
    IdrisRtShardStats st{};
    idris_rt_shard_shutdown_with_stats(rt, nullptr, nullptr, &st);
    // 1 outer + 8 inner + 8 double-nested + 1 contended external = 18 dispatches.
    if (nctx.errors.load() != 0 || nctx.inner_runs.load() != 2 * kStressShards || !ext_arg.ok ||
        st.dispatches != 2 * kStressShards + 2 || st.shutdowns != 1) {
      return false;
    }
  }

  // Part C: Deterministic partial startup failure at shards 1, 4, and 7 of 8 + slab overflow check.
  IdrisRtShardHooks overflow_hooks = makeHooks(SIZE_MAX);
  if (idris_rt_shard_open(4, &overflow_hooks) != nullptr) return false;

  const uint32_t fail_points[] = {1, 4, 7};
  for (uint32_t fp : fail_points) {
    g_start_thread_calls.store(0, std::memory_order_relaxed);
    g_spawn_attempts.store(0, std::memory_order_relaxed);
    g_fail_spawn_at.store(fp, std::memory_order_relaxed);
    IdrisRtShardHooks fail_hooks = makeHooks(16u * 1024u, failingCreateThread);
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &fail_hooks);
    if (rt != nullptr || g_spawn_attempts.load() != fp || g_start_thread_calls.load() != 0) {
      if (rt != nullptr) idris_rt_shard_shutdown(rt, nullptr, nullptr);
      return false;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// 6. Concurrent GMP Stress + 64-Epoch Barrier + Independent Concurrent Runtimes
// ---------------------------------------------------------------------------

#ifndef IDRIS_SHARD_SANITIZER_MODE

constexpr uint64_t kBigWorkItems = 512;

struct BigOperand {
  idris_rt_big a;
  idris_rt_big b;
  int64_t shift_amt;
  uint32_t kind;
};

struct BigResult {
  idris_rt_big sum;
  idris_rt_big prod;
  idris_rt_big quot;
  idris_rt_big rem;
  idris_rt_big shifted;
  idris_rt_big bitop;
  uint64_t dbl_bits;
  int32_t cmp_ab;
};

BigResult evalBigOp(const BigOperand &op) noexcept {
  BigResult r{};
  r.sum = idris_rt_big_add(op.a, op.b);
  r.prod = idris_rt_big_mul(op.a, op.b);
  r.quot = idris_rt_big_div(op.a, op.b);
  r.rem = idris_rt_big_mod(op.a, op.b);
  const idris_rt_big shift_big = idris_rt_small_word(op.shift_amt);
  r.shifted = (op.kind & 1u) ? idris_rt_big_shl(op.a, shift_big)
                             : idris_rt_big_shr(op.a, shift_big);
  r.bitop = (op.kind % 3 == 0) ? idris_rt_big_and(op.a, op.b)
                               : ((op.kind % 3 == 1) ? idris_rt_big_or(op.a, op.b)
                                                     : idris_rt_big_xor(op.a, op.b));
  const double d = idris_rt_big_to_double(r.sum);
  std::memcpy(&r.dbl_bits, &d, sizeof(d));
  r.cmp_ab = idris_rt_big_cmp(op.a, op.b);
  return r;
}

bool bigEq(idris_rt_big x, idris_rt_big y) noexcept { return idris_rt_big_cmp(x, y) == 0; }

void freeBigResult(const BigResult &r) noexcept {
  releaseBig(r.sum);
  releaseBig(r.prod);
  releaseBig(r.quot);
  releaseBig(r.rem);
  releaseBig(r.shifted);
  releaseBig(r.bitop);
}

struct ShardBigCtx {
  const BigOperand *ops;
  const BigResult *golden;
  std::atomic<uint32_t> *hits;
  std::atomic<uint64_t> mismatches;
};

void shardBigRangeFn(IdrisRtShard *, uint64_t begin, uint64_t end, void *raw) noexcept {
  auto *ctx = static_cast<ShardBigCtx *>(raw);
  for (uint64_t idx = begin; idx < end; ++idx) {
    ctx->hits[idx].fetch_add(1, std::memory_order_relaxed);
    BigResult got = evalBigOp(ctx->ops[idx]);
    const BigResult &exp = ctx->golden[idx];
    if (!bigEq(got.sum, exp.sum) || !bigEq(got.prod, exp.prod) || !bigEq(got.quot, exp.quot) ||
        !bigEq(got.rem, exp.rem) || !bigEq(got.shifted, exp.shifted) ||
        !bigEq(got.bitop, exp.bitop) || got.dbl_bits != exp.dbl_bits ||
        got.cmp_ab != exp.cmp_ab) {
      ctx->mismatches.fetch_add(1, std::memory_order_relaxed);
    }
    freeBigResult(got);
  }
}

bool testShardGmpStress() noexcept {
  std::vector<BigOperand> ops(kBigWorkItems);
  std::vector<BigResult> golden(kBigWorkItems);
  for (uint64_t i = 0; i < kBigWorkItems; ++i) {
    const uint32_t kind = static_cast<uint32_t>(i % 6);
    size_t limbsA = 4, limbsB = 2;
    const bool negA = (i % 2 == 1), negB = (i % 3 == 2);
    if (kind == 0) { limbsA = 140; limbsB = 70; }
    else if (kind == 1) { limbsA = 6; limbsB = 6; }
    else if (kind == 2) { limbsA = 7; limbsB = 6; }
    else if (kind == 3) { limbsA = 16; limbsB = 15; }
    else if (kind == 4) { limbsA = 18; limbsB = 9; }
    else { limbsA = 80; limbsB = 12; }
    ops[i].a = makeBig(i * 101 + 7, limbsA, negA);
    ops[i].b = makeBig(i * 211 + 13, limbsB, negB);
    ops[i].shift_amt = static_cast<int64_t>((i % 3 == 0) ? 131 : (65 + (i % 64)));
    ops[i].kind = kind;
    golden[i] = evalBigOp(ops[i]);
  }

  IdrisRtShardHooks hooks = makeHooks();
  IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
  if (rt == nullptr) return false;

  std::vector<std::atomic<uint32_t>> hits(kBigWorkItems);
  bool ok = true;
  for (uint32_t round = 0; round < 6; ++round) {
    for (uint64_t i = 0; i < kBigWorkItems; ++i) hits[i].store(0, std::memory_order_relaxed);
    ShardBigCtx ctx{ops.data(), golden.data(), hits.data(), {0}};
    idris_rt_shard_dispatch_range(rt, kBigWorkItems, shardBigRangeFn, &ctx);
    if (ctx.mismatches.load() != 0) { ok = false; break; }
    for (uint64_t i = 0; i < kBigWorkItems; ++i) {
      if (hits[i].load() != 1) { ok = false; break; }
    }
    if (!ok) break;
  }
  idris_rt_shard_shutdown(rt, nullptr, nullptr);

  for (uint64_t i = 0; i < kBigWorkItems; ++i) {
    freeBigResult(golden[i]);
    releaseBig(ops[i].a);
    releaseBig(ops[i].b);
  }
  return ok;
}

#else

struct MpzPair {
  mpz_t a, b, sum, prod, quot, rem, shifted, bitop;
  uint64_t dbl_bits;
};

struct SanGmpCtx {
  const MpzPair *items;
  std::atomic<uint32_t> *hits;
  std::atomic<uint64_t> mismatches;
};

void sanGmpRangeFn(IdrisRtShard *, uint64_t begin, uint64_t end, void *raw) noexcept {
  auto *ctx = static_cast<SanGmpCtx *>(raw);
  for (uint64_t idx = begin; idx < end; ++idx) {
    ctx->hits[idx].fetch_add(1, std::memory_order_relaxed);
    mpz_t s, p, q, r, sh, xo;
    mpz_inits(s, p, q, r, sh, xo, nullptr);
    mpz_add(s, ctx->items[idx].a, ctx->items[idx].b);
    mpz_mul(p, ctx->items[idx].a, ctx->items[idx].b);
    mpz_fdiv_qr(q, r, ctx->items[idx].a, ctx->items[idx].b);
    if ((idx & 1u) == 0)
      mpz_mul_2exp(sh, ctx->items[idx].a, static_cast<mp_bitcnt_t>(65 + (idx % 64)));
    else
      mpz_fdiv_q_2exp(sh, ctx->items[idx].a, static_cast<mp_bitcnt_t>(63 + (idx % 64)));
    mpz_xor(xo, ctx->items[idx].a, ctx->items[idx].b);
    const double d = mpz_get_d(s);
    uint64_t dbits = 0;
    std::memcpy(&dbits, &d, sizeof(d));
    if (mpz_cmp(s, ctx->items[idx].sum) != 0 || mpz_cmp(p, ctx->items[idx].prod) != 0 ||
        mpz_cmp(q, ctx->items[idx].quot) != 0 || mpz_cmp(r, ctx->items[idx].rem) != 0 ||
        mpz_cmp(sh, ctx->items[idx].shifted) != 0 || mpz_cmp(xo, ctx->items[idx].bitop) != 0 ||
        dbits != ctx->items[idx].dbl_bits) {
      ctx->mismatches.fetch_add(1, std::memory_order_relaxed);
    }
    mpz_clears(s, p, q, r, sh, xo, nullptr);
  }
}

bool testShardGmpStress() noexcept {
  constexpr uint64_t kCount = 256;
  std::vector<MpzPair> items(kCount);
  for (uint64_t i = 0; i < kCount; ++i) {
    mpz_inits(items[i].a, items[i].b, items[i].sum, items[i].prod,
              items[i].quot, items[i].rem, items[i].shifted, items[i].bitop, nullptr);
    const size_t limbsA = (i % 3 == 0) ? 140 : (4 + (i % 12));
    const size_t limbsB = (i % 3 == 0) ? 70 : (2 + (i % 6));
    std::vector<uint64_t> la(limbsA), lb(limbsB);
    for (size_t k = 0; k < limbsA; ++k) la[k] = mix64(i * 97 + k + 1) | 1u;
    for (size_t k = 0; k < limbsB; ++k) lb[k] = mix64(i * 53 + k + 1) | 1u;
    mpz_import(items[i].a, limbsA, -1, sizeof(uint64_t), 0, 0, la.data());
    mpz_import(items[i].b, limbsB, -1, sizeof(uint64_t), 0, 0, lb.data());
    if (i % 2 == 1) mpz_neg(items[i].a, items[i].a);
    if (i % 3 == 2) mpz_neg(items[i].b, items[i].b);
    mpz_add(items[i].sum, items[i].a, items[i].b);
    mpz_mul(items[i].prod, items[i].a, items[i].b);
    mpz_fdiv_qr(items[i].quot, items[i].rem, items[i].a, items[i].b);
    if ((i & 1u) == 0)
      mpz_mul_2exp(items[i].shifted, items[i].a, static_cast<mp_bitcnt_t>(65 + (i % 64)));
    else
      mpz_fdiv_q_2exp(items[i].shifted, items[i].a, static_cast<mp_bitcnt_t>(63 + (i % 64)));
    mpz_xor(items[i].bitop, items[i].a, items[i].b);
    const double d = mpz_get_d(items[i].sum);
    std::memcpy(&items[i].dbl_bits, &d, sizeof(d));
  }

  IdrisRtShardHooks hooks = makeHooks();
  IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
  if (rt == nullptr) return false;

  std::vector<std::atomic<uint32_t>> hits(kCount);
  bool ok = true;
  for (uint32_t round = 0; round < 6; ++round) {
    for (uint64_t i = 0; i < kCount; ++i) hits[i].store(0, std::memory_order_relaxed);
    SanGmpCtx ctx{items.data(), hits.data(), {0}};
    idris_rt_shard_dispatch_range(rt, kCount, sanGmpRangeFn, &ctx);
    if (ctx.mismatches.load() != 0) { ok = false; break; }
    for (uint64_t i = 0; i < kCount; ++i) {
      if (hits[i].load() != 1) { ok = false; break; }
    }
    if (!ok) break;
  }
  idris_rt_shard_shutdown(rt, nullptr, nullptr);
  for (uint64_t i = 0; i < kCount; ++i) {
    mpz_clears(items[i].a, items[i].b, items[i].sum, items[i].prod,
               items[i].quot, items[i].rem, items[i].shifted, items[i].bitop, nullptr);
  }
  return ok;
}

#endif

struct BarrierCtx {
  std::atomic<uint64_t> epoch_sum[kStressShards];
  std::atomic<uint64_t> errors;
};

void barrierEpochShard(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<BarrierCtx *>(raw);
  for (uint64_t e = 1; e <= 64; ++e) {
    ctx->epoch_sum[self->id].store(e * (self->id + 1u), std::memory_order_release);
    idris_rt_shard_barrier(self);
    uint64_t sum = 0;
    for (uint32_t s = 0; s < self->count; ++s)
      sum += ctx->epoch_sum[s].load(std::memory_order_acquire);
    const uint64_t want = e * (self->count * (self->count + 1u) / 2u);
    if (sum != want) ctx->errors.fetch_add(1, std::memory_order_relaxed);
    idris_rt_shard_barrier(self);
  }
}

struct RuntimeRunnerArg {
  bool ok;
};

void *concurrentRuntimeThread(void *raw) noexcept {
  auto *arg = static_cast<RuntimeRunnerArg *>(raw);
  IdrisRtShardRuntime *rt = idris_rt_shard_open(4, nullptr);
  if (rt == nullptr) {
    arg->ok = false;
    return nullptr;
  }
  BarrierCtx bctx{};
  bctx.errors.store(0, std::memory_order_relaxed);
  for (uint32_t r = 0; r < 4; ++r) {
    idris_rt_shard_dispatch(rt, barrierEpochShard, &bctx);
  }
  IdrisRtShardStats st{};
  idris_rt_shard_shutdown_with_stats(rt, nullptr, nullptr, &st);
  arg->ok = (bctx.errors.load() == 0 && st.worker_starts == 3 && st.dispatches == 4 &&
             st.shutdowns == 1);
  return nullptr;
}

bool testBarrierAndConcurrentRuntimes() noexcept {
  // Default-count open (`0` -> P-cores / online CPUs) smoke check + 64-epoch barrier on 8 shards.
  IdrisRtShardHooks hooks = makeHooks();
  IdrisRtShardRuntime *def_rt = idris_rt_shard_open(0, &hooks);
  if (def_rt == nullptr) return false;
  idris_rt_shard_shutdown(def_rt, nullptr, nullptr);

  IdrisRtShardRuntime *rt = idris_rt_shard_open(kStressShards, &hooks);
  if (rt == nullptr) return false;
  BarrierCtx bctx{};
  bctx.errors.store(0, std::memory_order_relaxed);
  idris_rt_shard_dispatch(rt, barrierEpochShard, &bctx);
  idris_rt_shard_shutdown(rt, nullptr, nullptr);
  if (bctx.errors.load() != 0) return false;

  // Two completely independent `IdrisRtShardRuntime` instances concurrently!
  pthread_t t0{}, t1{};
  RuntimeRunnerArg a0{false}, a1{false};
  if (pthread_create(&t0, nullptr, concurrentRuntimeThread, &a0) != 0) return false;
  if (pthread_create(&t1, nullptr, concurrentRuntimeThread, &a1) != 0) {
    pthread_join(t0, nullptr);
    return false;
  }
  pthread_join(t0, nullptr);
  pthread_join(t1, nullptr);
  return a0.ok && a1.ok;
}

int runAllSuites() noexcept {
  if (idris_rt_shard_default_count() == 0) {
    std::fprintf(stderr, "FAIL: idris_rt_shard_default_count returned 0\n");
    return 1;
  }

  if (!testSingleThreadFastPath()) {
    std::fprintf(stderr, "FAIL: shard-single-thread-fast-path\n");
    return 1;
  }
  std::printf("shard-single-thread-fast-path: ok\n");

  if (!testPersistentReuseAndFrames()) {
    std::fprintf(stderr, "FAIL: shard-persistent-reuse-10k-frames-scratch\n");
    return 1;
  }
  std::printf("shard-persistent-reuse-10k-frames-scratch: ok\n");

  if (!testExactRangePartitions()) {
    std::fprintf(stderr, "FAIL: shard-range-partition-exact\n");
    return 1;
  }
  std::printf("shard-range-partition-exact: ok\n");

  if (!testMailboxOwnershipAndDrain()) {
    std::fprintf(stderr, "FAIL: shard-mailbox-ownership-and-drain\n");
    return 1;
  }
  std::printf("shard-mailbox-ownership-and-drain: ok\n");

  if (!testCancelNestedAndPartialOpen()) {
    std::fprintf(stderr, "FAIL: shard-cancel-nested-and-partial-open\n");
    return 1;
  }
  std::printf("shard-cancel-nested-and-partial-open: ok\n");

  if (!testShardGmpStress() || !testBarrierAndConcurrentRuntimes()) {
    std::fprintf(stderr, "FAIL: shard-gmp-barrier-concurrent-runtimes\n");
    return 1;
  }
  std::printf("shard-gmp-barrier-concurrent-runtimes: ok\n");
  return 0;
}

} // namespace

int main() {
#ifndef IDRIS_SHARD_SANITIZER_MODE
  int status = 1;
  idris_rt_stack_plan plan{4u * 1024u * 1024u, 64u * 1024u, 64u * 1024u};
  auto entry = [](void *arg) { *static_cast<int *>(arg) = runAllSuites(); };
  if (idris_rt_run_on_stack(entry, &status, &plan, "shard", 5) != IDRIS_RT_RAN) {
    std::fprintf(stderr, "shard: failed to initialize runtime stack\n");
    return 111;
  }
  return status;
#else
  return runAllSuites();
#endif
}
