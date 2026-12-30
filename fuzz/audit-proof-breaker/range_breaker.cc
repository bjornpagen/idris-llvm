// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Attack 1 — Adversarial C++23 runtime range-partition breaker.
#include "Shard/Shard.h"

#include <atomic>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

namespace {

constexpr uint32_t kMaxShards = 64;

struct RecordedSlice {
  uint64_t begin = UINT64_MAX;
  uint64_t end = 0;
  uint32_t reported_count = 0;
  std::atomic<uint32_t> hits{0};
};

struct DispatchCtx {
  uint32_t expected_count = 0;
  std::atomic<uint32_t> oob_ids{0};
  RecordedSlice slots[kMaxShards];
};

void recordRangeCallback(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) {
  auto *ctx = static_cast<DispatchCtx *>(raw);
  if (!self || self->id >= ctx->expected_count || self->id >= kMaxShards) {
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
  std::fprintf(stderr, "ATTACK 1 FAILURE: %s (total=%" PRIu64 ", N=%" PRIu32 ", shard=%" PRIu32 ")\n",
               reason, total, count, shard);
  std::exit(1);
}

void verifyOne(IdrisRtShardRuntime *rt, uint32_t count, uint64_t total, uint64_t &cases_checked) {
  DispatchCtx ctx{};
  ctx.expected_count = count;
  idris_rt_shard_dispatch_range(rt, total, recordRangeCallback, &ctx);
  if (ctx.oob_ids.load(std::memory_order_relaxed) != 0) failCase("out-of-range shard id", total, count, count);

  const __uint128_t tot128 = total, cnt128 = count, q128 = tot128 / cnt128, r128 = tot128 % cnt128;
  const __uint128_t floor_sz = q128, ceil_sz = q128 + (r128 > 0 ? 1u : 0u);
  __uint128_t sum_len = 0;

  for (uint32_t i = 0; i < count; ++i) {
    const RecordedSlice &s = ctx.slots[i];
    if (s.hits.load(std::memory_order_relaxed) != 1) failCase("shard did not execute once", total, count, i);
    if (s.reported_count != count) failCase("shard self->count mismatch", total, count, i);
    if (s.begin > s.end || s.end > total) failCase("invalid slice bounds", total, count, i);
    if (i == 0 && s.begin != 0) failCase("begin[0] != 0", total, count, i);
    if (i + 1 < count && s.end != ctx.slots[i + 1].begin) failCase("gap or overlap", total, count, i);
    if (i + 1 == count && s.end != total) failCase("end[N-1] != total", total, count, i);

    const __uint128_t len128 = static_cast<__uint128_t>(s.end) - s.begin;
    if (len128 != floor_sz && len128 != ceil_sz) failCase("shard length imbalanced", total, count, i);
    sum_len += len128;

    const __uint128_t id128 = i;
    const __uint128_t exp_begin = id128 * q128 + (id128 < r128 ? id128 : r128);
    const __uint128_t exp_end = exp_begin + q128 + (id128 < r128 ? 1u : 0u);
    if (s.begin != exp_begin || s.end != exp_end) failCase("128-bit oracle mismatch", total, count, i);
    if (tot128 <= id128 && (s.begin != total || s.end != total)) failCase("empty tail != [total, total)", total, count, i);
  }
  if (sum_len != tot128) failCase("sum of shard lengths != total", total, count, count);
  ++cases_checked;
}

struct NestedCtx { std::atomic<uint32_t> outer_ok{0}, inner_ok{0}; };

void nestedInnerCallback(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) {
  if (self && self->id == 0 && self->count == 1 && begin == 0 && end == UINT64_MAX)
    static_cast<NestedCtx *>(raw)->inner_ok.fetch_add(1, std::memory_order_relaxed);
}

void nestedOuterCallback(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) {
  if (self && begin <= end) {
    static_cast<NestedCtx *>(raw)->outer_ok.fetch_add(1, std::memory_order_relaxed);
    idris_rt_shard_dispatch_range(self->rt, UINT64_MAX, nestedInnerCallback, raw);
  }
}

} // namespace

int main() {
  uint64_t small_cases = 0, limit_cases = 0;
  const uint64_t limit_totals[] = {
    UINT64_MAX, UINT64_MAX - 1ULL, UINT64_MAX - 2ULL, UINT64_MAX - 7ULL, UINT64_MAX - 63ULL, UINT64_MAX - 64ULL,
    (1ULL << 63) - 1ULL, (1ULL << 63), (1ULL << 63) + 1ULL, UINT64_MAX / 2ULL, UINT64_MAX / 3ULL,
    0xFFFFFFFF00000000ULL, 0x0000000100000000ULL,
  };

  for (uint32_t n = 1; n <= 16; ++n) {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(n, nullptr);
    if (!rt) return 1;
    for (uint64_t total = 0; total <= 128; ++total) verifyOne(rt, n, total, small_cases);
    for (uint64_t total : limit_totals) verifyOne(rt, n, total, limit_cases);
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
  }

  for (uint32_t n : {31u, 32u, 63u, 64u}) {
    IdrisRtShardRuntime *rt = idris_rt_shard_open(n, nullptr);
    if (!rt) return 1;
    for (uint64_t total : {0ULL, 1ULL, 2ULL, uint64_t(n - 1), uint64_t(n), uint64_t(n + 1), 127ULL, 128ULL})
      verifyOne(rt, n, total, small_cases);
    for (uint64_t total : limit_totals) verifyOne(rt, n, total, limit_cases);
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
  }

  IdrisRtShardRuntime *rt = idris_rt_shard_open(8, nullptr);
  if (!rt) return 1;
  NestedCtx nctx{};
  idris_rt_shard_dispatch_range(rt, UINT64_MAX, nestedOuterCallback, &nctx);
  idris_rt_shard_shutdown(rt, nullptr, nullptr);
  if (nctx.outer_ok.load() != 8 || nctx.inner_ok.load() != 8) return 1;

  std::printf("ATTACK 1 RANGE-BREAKER PASSED: %" PRIu64 " small/boundary cases + %" PRIu64 " near-UINT64_MAX limit cases + nested UINT64_MAX\n",
              small_cases, limit_cases);
  return 0;
}
