// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Attack 1 — Adversarial C++23 runtime range-partition breaker.
//
// Links directly against the compiled `libidris_rt_shard.a` and exercises
// `idris_rt_shard_dispatch_range` across:
//   - EVERY small size `total in [0 .. 128]` x `N in [1 .. 16]` (2,064 full
//     runtime combinations) plus key small/odd/empty sizes up to `N = 64`,
//   - Near-`UINT64_MAX` integer-limit overflow traps across
//     `N in {1, 2, 3, 4, 5, 7, 8, 16, 31, 32, 63, 64}`,
//   - Nested inline `idris_rt_shard_dispatch_range` at `UINT64_MAX`.
//
// Compares the ACTUAL `(begin, end)` delivered to every shard at runtime
// against an independent 128-bit (`__uint128_t`) mathematical oracle matching
// `tests/runtime-shard/PartitionProof.idr`.
#include "Shard/Shard.h"

#include <atomic>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

namespace {

constexpr uint32_t kMaxShards = 64;

struct RecordedSlice {
  uint64_t begin;
  uint64_t end;
  uint32_t reported_count;
  std::atomic<uint32_t> hits;
};

struct DispatchCtx {
  uint32_t expected_count;
  std::atomic<uint32_t> oob_ids;
  RecordedSlice slots[kMaxShards];
};

void recordRangeCallback(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) {
  auto *ctx = static_cast<DispatchCtx *>(raw);
  if (self == nullptr || self->id >= ctx->expected_count || self->id >= kMaxShards) {
    ctx->oob_ids.fetch_add(1, std::memory_order_relaxed);
    return;
  }
  RecordedSlice &slot = ctx->slots[self->id];
  slot.begin = begin;
  slot.end = end;
  slot.reported_count = self->count;
  slot.hits.fetch_add(1, std::memory_order_relaxed);
}

[[noreturn]] void failCase(const char *reason, uint64_t total, uint32_t count, uint32_t shard) {
  std::fprintf(stderr,
               "ATTACK 1 FAILURE: %s (total=%" PRIu64 ", N=%" PRIu32 ", shard=%" PRIu32 ")\n",
               reason, total, count, shard);
  std::exit(1);
}

void verifyOne(IdrisRtShardRuntime *rt, uint32_t count, uint64_t total, uint64_t &cases_checked) {
  DispatchCtx ctx{};
  ctx.expected_count = count;
  ctx.oob_ids.store(0, std::memory_order_relaxed);
  for (uint32_t i = 0; i < count; ++i) {
    ctx.slots[i].begin = UINT64_MAX;
    ctx.slots[i].end = 0;
    ctx.slots[i].reported_count = 0;
    ctx.slots[i].hits.store(0, std::memory_order_relaxed);
  }

  idris_rt_shard_dispatch_range(rt, total, recordRangeCallback, &ctx);

  if (ctx.oob_ids.load(std::memory_order_relaxed) != 0) {
    failCase("out-of-range shard id delivered", total, count, count);
  }

  const __uint128_t tot128 = static_cast<__uint128_t>(total);
  const __uint128_t cnt128 = static_cast<__uint128_t>(count);
  const __uint128_t q128 = tot128 / cnt128;
  const __uint128_t r128 = tot128 % cnt128;
  const __uint128_t floor_sz = q128;
  const __uint128_t ceil_sz = q128 + (r128 > 0 ? 1u : 0u);
  __uint128_t sum_len = 0;

  for (uint32_t i = 0; i < count; ++i) {
    const RecordedSlice &s = ctx.slots[i];
    const uint32_t hits = s.hits.load(std::memory_order_relaxed);
    if (hits != 1) {
      failCase("shard did not execute exactly once", total, count, i);
    }
    if (s.reported_count != count) {
      failCase("shard self->count mismatch", total, count, i);
    }
    if (s.begin > s.end) {
      failCase("wraparound or inverted range (begin > end)", total, count, i);
    }
    if (s.end > total) {
      failCase("range end exceeds total", total, count, i);
    }
    if (i == 0 && s.begin != 0) {
      failCase("begin[0] != 0", total, count, i);
    }
    if (i + 1 < count && s.end != ctx.slots[i + 1].begin) {
      failCase("gap or overlap between adjacent shards (end[i] != begin[i+1])", total, count, i);
    }
    if (i + 1 == count && s.end != total) {
      failCase("end[N-1] != total", total, count, i);
    }

    const __uint128_t len128 = static_cast<__uint128_t>(s.end) - static_cast<__uint128_t>(s.begin);
    if (len128 != floor_sz && len128 != ceil_sz) {
      failCase("shard length not in {floor(total/N), ceil(total/N)}", total, count, i);
    }
    sum_len += len128;

    // Exact match to `tests/runtime-shard/PartitionProof.idr` formula in 128-bit arithmetic.
    const __uint128_t id128 = static_cast<__uint128_t>(i);
    const __uint128_t exp_begin = id128 * q128 + (id128 < r128 ? id128 : r128);
    const __uint128_t exp_end = exp_begin + q128 + (id128 < r128 ? 1u : 0u);
    if (static_cast<__uint128_t>(s.begin) != exp_begin ||
        static_cast<__uint128_t>(s.end) != exp_end) {
      std::fprintf(stderr,
                   "ATTACK 1 ORACLE MISMATCH: total=%" PRIu64 " N=%" PRIu32 " id=%" PRIu32
                   " got=[%" PRIu64 ", %" PRIu64 ") exp=[%" PRIu64 ", %" PRIu64 ")\n",
                   total, count, i, s.begin, s.end,
                   static_cast<uint64_t>(exp_begin), static_cast<uint64_t>(exp_end));
      std::exit(1);
    }

    // Empty tail shard invariant from `PartitionProof.partitionEmptyPastTotal`.
    if (tot128 <= id128 && (s.begin != total || s.end != total)) {
      failCase("empty tail shard != [total, total)", total, count, i);
    }
  }

  if (sum_len != tot128) {
    failCase("sum of shard lengths != total", total, count, count);
  }
  ++cases_checked;
}

struct NestedCtx {
  std::atomic<uint32_t> outer_ok;
  std::atomic<uint32_t> inner_ok;
};

void nestedInnerCallback(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) {
  auto *nctx = static_cast<NestedCtx *>(raw);
  if (self != nullptr && self->id == 0 && self->count == 1 &&
      begin == 0 && end == UINT64_MAX) {
    nctx->inner_ok.fetch_add(1, std::memory_order_relaxed);
  }
}

void nestedOuterCallback(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) {
  auto *nctx = static_cast<NestedCtx *>(raw);
  if (self != nullptr && begin <= end) {
    nctx->outer_ok.fetch_add(1, std::memory_order_relaxed);
    idris_rt_shard_dispatch_range(self->rt, UINT64_MAX, nestedInnerCallback, nctx);
  }
}

} // namespace

int main() {
  uint64_t small_cases = 0;
  uint64_t limit_cases = 0;

  const uint64_t limit_totals[] = {
      UINT64_MAX,
      UINT64_MAX - 1ULL,
      UINT64_MAX - 2ULL,
      UINT64_MAX - 7ULL,
      UINT64_MAX - 63ULL,
      UINT64_MAX - 64ULL,
      (1ULL << 63) - 1ULL,
      (1ULL << 63),
      (1ULL << 63) + 1ULL,
      UINT64_MAX / 2ULL,
      UINT64_MAX / 3ULL,
      0xFFFFFFFF00000000ULL,
      0x0000000100000000ULL,
  };

  // 1. Exhaustive small matrix: total in [0..128] x N in [1..16] (2,064 runtime runs)
  //    PLUS all near-UINT64_MAX limit traps for every N in [1..16].
  for (uint32_t n = 1; n <= 16; ++n) {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(n, nullptr);
    if (rt == nullptr) {
      std::fprintf(stderr, "idris_rt_shard_open(%" PRIu32 ") failed\n", n);
      return 1;
    }
    for (uint64_t total = 0; total <= 128; ++total) {
      verifyOne(rt, n, total, small_cases);
    }
    for (uint64_t total : limit_totals) {
      verifyOne(rt, n, total, limit_cases);
    }
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
  }

  // 2. High-shard-count matrix: N in {31, 32, 63, 64} across odd/empty small tails
  //    AND all near-UINT64_MAX integer-limit overflow traps.
  const uint32_t high_ns[] = {31, 32, 63, 64};
  for (uint32_t n : high_ns) {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(n, nullptr);
    if (rt == nullptr) {
      std::fprintf(stderr, "idris_rt_shard_open(%" PRIu32 ") failed\n", n);
      return 1;
    }
    const uint64_t boundary_smalls[] = {
        0ULL, 1ULL, 2ULL, static_cast<uint64_t>(n - 1), static_cast<uint64_t>(n),
        static_cast<uint64_t>(n + 1), 127ULL, 128ULL,
    };
    for (uint64_t total : boundary_smalls) {
      verifyOne(rt, n, total, small_cases);
    }
    for (uint64_t total : limit_totals) {
      verifyOne(rt, n, total, limit_cases);
    }
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
  }

  // 3. Nested inline dispatch at UINT64_MAX from inside 8 active shards.
  {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(8, nullptr);
    if (rt == nullptr) {
      std::fprintf(stderr, "idris_rt_shard_open(8) for nested check failed\n");
      return 1;
    }
    NestedCtx nctx{};
    nctx.outer_ok.store(0, std::memory_order_relaxed);
    nctx.inner_ok.store(0, std::memory_order_relaxed);
    idris_rt_shard_dispatch_range(rt, UINT64_MAX, nestedOuterCallback, &nctx);
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
    if (nctx.outer_ok.load() != 8 || nctx.inner_ok.load() != 8) {
      std::fprintf(stderr, "ATTACK 1 FAILURE: nested UINT64_MAX dispatch mismatch (%u/%u)\n",
                   nctx.outer_ok.load(), nctx.inner_ok.load());
      return 1;
    }
  }

  std::printf("ATTACK 1 RANGE-BREAKER PASSED: %" PRIu64 " small/boundary cases + %" PRIu64
              " near-UINT64_MAX limit cases + nested UINT64_MAX (zero gaps, zero overlaps, zero wraparound)\n",
              small_cases, limit_cases);
  return 0;
}
