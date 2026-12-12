// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Multi-threaded stress suite for `runtime/Parallel/Pool.cc` (`idris_rt_par_for`,
// `idris_rt_par_shutdown`) combined with concurrent multi-threaded GMP big-integer
// operations (`runtime/Big/` + `--enable-alloca=malloc-reentrant` + `snmalloc`).
//
// Supports two build modes:
//   1. Full runtime mode (default): links `libidris_rt_parallel.a`,
//      `libidris_rt_threads.a`, and `libgmp.a` via `idris_rt_run_on_stack`,
//      exercising `idris_rt_big_{add,sub,mul,div,mod,shl,shr,and,or,xor,to_double,cmp}`
//      including `tryTopQuotient` and `>64`-limb heap `Scratch` simultaneously
//      across 8 P-cores on `snmalloc`.
//   2. Sanitizer mode (`-DIDRIS_PARALLEL_SANITIZER_MODE`): compiles `Pool.cc`
//      directly with ASan+UBSan or TSan alongside `libgmp.a`, instrumenting
//      every pthread mutex/condvar, atomic fetch_add, and concurrent GMP call
//      without `snmalloc` custom-mmap interference with sanitizer shadow memory.
#include "Parallel/Pool.h"

#include <gmp.h>
#include <pthread.h>
#include <unistd.h>

#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#ifndef IDRIS_PARALLEL_SANITIZER_MODE
#include "idris_rt.h"
#endif

namespace {

constexpr uint32_t kStressThreads = 8;

uint64_t mix64(uint64_t x) noexcept {
  x = (x ^ (x >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
  x = (x ^ (x >> 27)) * UINT64_C(0x94D049BB133111EB);
  return x ^ (x >> 31);
}

#ifndef IDRIS_PARALLEL_SANITIZER_MODE

constexpr uint64_t kBigWorkItems = 512;
constexpr uint32_t kBigRounds = 8;

void releaseBig(idris_rt_big w) noexcept {
  if (!idris_rt_word_is_small(w) && idris_rt_last_big(w)) {
    idris_rt_free_token(reinterpret_cast<idris_rt_header *>(static_cast<uintptr_t>(w)));
  }
}

// Build an exact deterministic `idris_rt_big` with `limbs` 64-bit limbs and sign `neg`.
idris_rt_big makeBigLimbs(uint64_t seed, uint32_t limbs, bool neg) noexcept {
  if (limbs == 0) {
    return idris_rt_small_word(0);
  }
  idris_rt_big acc = idris_rt_small_word(0);
  const idris_rt_big sh64 = idris_rt_small_word(64);
  for (uint32_t i = limbs; i > 0; --i) {
    uint64_t w = mix64(seed + i * UINT64_C(0x9E3779B97F4A7C15));
    if (i == limbs) {
      // Ensure top limb is nonzero (varying leading-zero counts to exercise tryTopQuotient!).
      const unsigned shift = static_cast<unsigned>(seed % 16);
      w |= (UINT64_C(1) << (63 - shift));
      if (shift > 0) w &= (UINT64_MAX >> shift);
      if (w == 0) w = UINT64_C(1) << 62;
    }
    idris_rt_big shifted = idris_rt_big_shl(acc, sh64);
    releaseBig(acc);
    idris_rt_big limbBig = idris_rt_big_from_int_u(w);
    acc = idris_rt_big_or(shifted, limbBig);
    releaseBig(shifted);
    releaseBig(limbBig);
  }
  if (neg) {
    idris_rt_big negated = idris_rt_big_neg(acc);
    releaseBig(acc);
    acc = negated;
  }
  return acc;
}

struct BigResult {
  idris_rt_big sum;
  idris_rt_big prod;
  idris_rt_big quot;
  idris_rt_big rem;
  idris_rt_big shifted;
  idris_rt_big bitop;
  uint64_t dbl_bits;
};

void freeBigResult(BigResult &r) noexcept {
  releaseBig(r.sum);
  releaseBig(r.prod);
  releaseBig(r.quot);
  releaseBig(r.rem);
  releaseBig(r.shifted);
  releaseBig(r.bitop);
}

struct BigOperandPair {
  idris_rt_big a;
  idris_rt_big b;
  int64_t shift_amt;
};

BigResult evalBigOp(const BigOperandPair &op) noexcept {
  BigResult r{};
  r.sum = idris_rt_big_add(op.a, op.b);
  r.prod = idris_rt_big_mul(op.a, op.b);
  r.quot = idris_rt_big_div(op.a, op.b);
  r.rem = idris_rt_big_mod(op.a, op.b);
  const idris_rt_big sh = idris_rt_small_word(op.shift_amt);
  r.shifted = (op.shift_amt >= 0) ? idris_rt_big_shl(op.a, sh) : idris_rt_big_shr(op.a, idris_rt_small_word(-op.shift_amt));
  r.bitop = idris_rt_big_xor(op.a, op.b);
  const double d = idris_rt_big_to_double(r.sum);
  std::memcpy(&r.dbl_bits, &d, sizeof(d));
  return r;
}

bool bigResultsEqual(const BigResult &x, const BigResult &y) noexcept {
  return idris_rt_big_cmp(x.sum, y.sum) == 0 &&
         idris_rt_big_cmp(x.prod, y.prod) == 0 &&
         idris_rt_big_cmp(x.quot, y.quot) == 0 &&
         idris_rt_big_cmp(x.rem, y.rem) == 0 &&
         idris_rt_big_cmp(x.shifted, y.shifted) == 0 &&
         idris_rt_big_cmp(x.bitop, y.bitop) == 0 &&
         x.dbl_bits == y.dbl_bits;
}

struct ParBigCtx {
  const BigOperandPair *ops;
  const BigResult *golden;
  std::atomic<uint32_t> *hits;
  std::atomic<uint64_t> mismatches;
};

void parBigWorker(uint64_t idx, void *raw) noexcept {
  auto *ctx = static_cast<ParBigCtx *>(raw);
  ctx->hits[idx].fetch_add(1, std::memory_order_relaxed);
  BigResult got = evalBigOp(ctx->ops[idx]);
  if (!bigResultsEqual(got, ctx->golden[idx])) {
    ctx->mismatches.fetch_add(1, std::memory_order_relaxed);
  }
  freeBigResult(got);
}

bool testParallelBigStress() noexcept {
  std::vector<BigOperandPair> ops(kBigWorkItems);
  std::vector<BigResult> golden(kBigWorkItems);

  for (uint64_t i = 0; i < kBigWorkItems; ++i) {
    const uint64_t s1 = mix64(i * 17 + 1);
    const uint64_t s2 = mix64(i * 31 + 2);
    const bool negA = (i % 3) == 1;
    const bool negB = (i % 5) == 2;
    uint32_t limbsA = 1;
    uint32_t limbsB = 1;
    switch (i % 6) {
      case 0: // Small / 1-limb boundary
        limbsA = 1; limbsB = 1;
        break;
      case 1: // un == vn multi-limb -> hits tryTopQuotient in Div::large!
        limbsA = 4 + static_cast<uint32_t>(i % 5);
        limbsB = limbsA;
        break;
      case 2: // un == vn + 1 -> hits tryTopQuotient with shifted top bits!
        limbsB = 3 + static_cast<uint32_t>(i % 6);
        limbsA = limbsB + 1;
        break;
      case 3: // >64-limb dividend & divisor -> hits heap Scratch in Div::large & Mod::large!
        limbsA = 136 + static_cast<uint32_t>(i % 8);
        limbsB = 68 + static_cast<uint32_t>(i % 5);
        break;
      case 4: // Near 16-limb binary64 overflow boundary (to_double!)
        limbsA = 15 + static_cast<uint32_t>(i % 4);
        limbsB = 2 + static_cast<uint32_t>(i % 4);
        break;
      default: // Asymmetric wide operands & negative bitwise (mpzBitwise!)
        limbsA = 80;
        limbsB = 10;
        break;
    }
    ops[i].a = makeBigLimbs(s1, limbsA, negA);
    ops[i].b = makeBigLimbs(s2, limbsB, negB);
    if (idris_rt_big_cmp(ops[i].b, idris_rt_small_word(0)) == 0) {
      ops[i].b = idris_rt_small_word(7);
    }
    static constexpr int64_t kShifts[] = {0, 1, 63, 64, 65, -1, -63, -64, -129, 130};
    ops[i].shift_amt = kShifts[i % (sizeof(kShifts) / sizeof(kShifts[0]))];
    golden[i] = evalBigOp(ops[i]);
  }

  std::vector<std::atomic<uint32_t>> hits(kBigWorkItems);
  bool ok = true;
  for (uint32_t round = 0; round < kBigRounds; ++round) {
    for (uint64_t i = 0; i < kBigWorkItems; ++i) hits[i].store(0, std::memory_order_relaxed);
    ParBigCtx ctx{ops.data(), golden.data(), hits.data(), {0}};
    const uint32_t threads = (round % 2 == 0) ? kStressThreads : 0; // 8 P-cores and default
    idris_rt_par_for(kBigWorkItems, threads, parBigWorker, &ctx);
    if (ctx.mismatches.load(std::memory_order_relaxed) != 0) {
      std::fprintf(stderr, "FAIL: parallel GMP big stress round %u had %llu mismatches\n",
                   round, static_cast<unsigned long long>(ctx.mismatches.load()));
      ok = false;
      break;
    }
    for (uint64_t i = 0; i < kBigWorkItems; ++i) {
      const uint32_t h = hits[i].load(std::memory_order_relaxed);
      if (h != 1) {
        std::fprintf(stderr, "FAIL: parallel GMP round %u item %llu hit %u times\n",
                     round, static_cast<unsigned long long>(i), h);
        ok = false;
        break;
      }
    }
    if (!ok) break;
  }

  for (uint64_t i = 0; i < kBigWorkItems; ++i) {
    freeBigResult(golden[i]);
    releaseBig(ops[i].a);
    releaseBig(ops[i].b);
  }
  return ok;
}

#else // IDRIS_PARALLEL_SANITIZER_MODE: direct Pool.cc + libgmp.a under ASan/UBSan or TSan

struct MpzPair {
  mpz_t a;
  mpz_t b;
  mpz_t sum;
  mpz_t prod;
  mpz_t quot;
  mpz_t rem;
  mpz_t shifted;
  mpz_t bitop;
  uint64_t dbl_bits;
};

struct SanGmpCtx {
  const MpzPair *items;
  std::atomic<uint32_t> *hits;
  std::atomic<uint64_t> mismatches;
};

void sanGmpWorker(uint64_t idx, void *raw) noexcept {
  auto *ctx = static_cast<SanGmpCtx *>(raw);
  ctx->hits[idx].fetch_add(1, std::memory_order_relaxed);
  mpz_t s, p, q, r, sh, xo;
  mpz_inits(s, p, q, r, sh, xo, nullptr);
  mpz_add(s, ctx->items[idx].a, ctx->items[idx].b);
  mpz_mul(p, ctx->items[idx].a, ctx->items[idx].b);
  mpz_fdiv_qr(q, r, ctx->items[idx].a, ctx->items[idx].b);
  if ((idx & 1u) == 0) {
    mpz_mul_2exp(sh, ctx->items[idx].a, static_cast<mp_bitcnt_t>(65 + (idx % 64)));
  } else {
    mpz_fdiv_q_2exp(sh, ctx->items[idx].a, static_cast<mp_bitcnt_t>(63 + (idx % 64)));
  }
  mpz_xor(xo, ctx->items[idx].a, ctx->items[idx].b);
  const double d = mpz_get_d(s);
  uint64_t dbits = 0;
  std::memcpy(&dbits, &d, sizeof(d));
  if (mpz_cmp(s, ctx->items[idx].sum) != 0 ||
      mpz_cmp(p, ctx->items[idx].prod) != 0 ||
      mpz_cmp(q, ctx->items[idx].quot) != 0 ||
      mpz_cmp(r, ctx->items[idx].rem) != 0 ||
      mpz_cmp(sh, ctx->items[idx].shifted) != 0 ||
      mpz_cmp(xo, ctx->items[idx].bitop) != 0 ||
      dbits != ctx->items[idx].dbl_bits) {
    ctx->mismatches.fetch_add(1, std::memory_order_relaxed);
  }
  mpz_clears(s, p, q, r, sh, xo, nullptr);
}

bool testParallelBigStress() noexcept {
  constexpr uint64_t kCount = 256;
  std::vector<MpzPair> items(kCount);
  for (uint64_t i = 0; i < kCount; ++i) {
    mpz_inits(items[i].a, items[i].b, items[i].sum, items[i].prod,
              items[i].quot, items[i].rem, items[i].shifted, items[i].bitop, nullptr);
    const size_t limbsA = (i % 3 == 0) ? 140 : (4 + (i % 12));
    const size_t limbsB = (i % 3 == 0) ? 70 : (2 + (i % 6));
    std::vector<uint64_t> la(limbsA), lb(limbsB);
    for (size_t k = 0; k < limbsA; ++k) la[k] = mix64(i * 97 + k + 1) | 1;
    for (size_t k = 0; k < limbsB; ++k) lb[k] = mix64(i * 53 + k + 1) | 1;
    mpz_import(items[i].a, limbsA, -1, sizeof(uint64_t), 0, 0, la.data());
    mpz_import(items[i].b, limbsB, -1, sizeof(uint64_t), 0, 0, lb.data());
    if (i % 2 == 1) mpz_neg(items[i].a, items[i].a);
    if (i % 3 == 2) mpz_neg(items[i].b, items[i].b);
    mpz_add(items[i].sum, items[i].a, items[i].b);
    mpz_mul(items[i].prod, items[i].a, items[i].b);
    mpz_fdiv_qr(items[i].quot, items[i].rem, items[i].a, items[i].b);
    if ((i & 1u) == 0) {
      mpz_mul_2exp(items[i].shifted, items[i].a, static_cast<mp_bitcnt_t>(65 + (i % 64)));
    } else {
      mpz_fdiv_q_2exp(items[i].shifted, items[i].a, static_cast<mp_bitcnt_t>(63 + (i % 64)));
    }
    mpz_xor(items[i].bitop, items[i].a, items[i].b);
    const double d = mpz_get_d(items[i].sum);
    std::memcpy(&items[i].dbl_bits, &d, sizeof(d));
  }
  std::vector<std::atomic<uint32_t>> hits(kCount);
  bool ok = true;
  for (uint32_t round = 0; round < 6; ++round) {
    for (uint64_t i = 0; i < kCount; ++i) hits[i].store(0, std::memory_order_relaxed);
    SanGmpCtx ctx{items.data(), hits.data(), {0}};
    idris_rt_par_for(kCount, (round % 2 == 0) ? kStressThreads : 0, sanGmpWorker, &ctx);
    if (ctx.mismatches.load() != 0) ok = false;
    for (uint64_t i = 0; i < kCount; ++i) {
      if (hits[i].load() != 1) ok = false;
    }
  }
  for (uint64_t i = 0; i < kCount; ++i) {
    mpz_clears(items[i].a, items[i].b, items[i].sum, items[i].prod,
               items[i].quot, items[i].rem, items[i].shifted, items[i].bitop, nullptr);
  }
  return ok;
}

#endif

// ---------------------------------------------------------------------------
// 2. Nested `par_for` Stress (3 Levels Deep -> Serial Fallback, Zero Deadlocks)
// ---------------------------------------------------------------------------

constexpr uint64_t kNestL1 = 32;
constexpr uint64_t kNestL2 = 16;
constexpr uint64_t kNestL3 = 8;

struct NestL3Ctx {
  std::atomic<uint32_t> *grid;
  uint64_t base;
};

void nestL3Worker(uint64_t k, void *raw) noexcept {
  auto *ctx = static_cast<NestL3Ctx *>(raw);
  ctx->grid[ctx->base + k].fetch_add(1, std::memory_order_relaxed);
}

struct NestL2Ctx {
  std::atomic<uint32_t> *grid;
  uint64_t outer_i;
};

void nestL2Worker(uint64_t j, void *raw) noexcept {
  auto *ctx = static_cast<NestL2Ctx *>(raw);
  NestL3Ctx l3{ctx->grid, (ctx->outer_i * kNestL2 + j) * kNestL3};
  idris_rt_par_for(kNestL3, 4, nestL3Worker, &l3);
}

void nestL1Worker(uint64_t i, void *raw) noexcept {
  auto *grid = static_cast<std::atomic<uint32_t> *>(raw);
  NestL2Ctx l2{grid, i};
  idris_rt_par_for(kNestL2, 8, nestL2Worker, &l2);
}

bool testNestedParFor() noexcept {
  constexpr uint64_t kTotal = kNestL1 * kNestL2 * kNestL3;
  std::vector<std::atomic<uint32_t>> grid(kTotal);
  for (uint64_t i = 0; i < kTotal; ++i) grid[i].store(0, std::memory_order_relaxed);
  idris_rt_par_for(kNestL1, kStressThreads, nestL1Worker, grid.data());
  for (uint64_t i = 0; i < kTotal; ++i) {
    if (grid[i].load(std::memory_order_relaxed) != 1) {
      std::fprintf(stderr, "FAIL: nested par_for cell %llu hit %u times\n",
                   static_cast<unsigned long long>(i), grid[i].load());
      return false;
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// 3. Concurrent Caller Threads Hammering `idris_rt_par_for`
// ---------------------------------------------------------------------------

struct CallerWorkCtx {
  std::atomic<uint32_t> *hits;
  std::atomic<uint64_t> checksum;
};

void callerWorkItem(uint64_t idx, void *raw) noexcept {
  auto *ctx = static_cast<CallerWorkCtx *>(raw);
  ctx->hits[idx].fetch_add(1, std::memory_order_relaxed);
  ctx->checksum.fetch_add(mix64(idx + 1), std::memory_order_relaxed);
}

struct CallerThreadArg {
  uint32_t tid;
  std::atomic<bool> ok;
};

void *concurrentCallerMain(void *raw) noexcept {
  auto *arg = static_cast<CallerThreadArg *>(raw);
  static constexpr uint64_t kCounts[] = {0, 1, 2, 7, 31, 64, 128};
  static constexpr uint32_t kThreads[] = {0, 1, 2, 4, 8, 16};
  std::vector<std::atomic<uint32_t>> hits(128);

  for (uint32_t r = 0; r < 80; ++r) {
    const uint64_t count = kCounts[(r + arg->tid) % (sizeof(kCounts) / sizeof(kCounts[0]))];
    const uint32_t maxT = kThreads[(r * 3 + arg->tid) % (sizeof(kThreads) / sizeof(kThreads[0]))];
    uint64_t expectedSum = 0;
    for (uint64_t i = 0; i < count; ++i) {
      hits[i].store(0, std::memory_order_relaxed);
      expectedSum += mix64(i + 1);
    }
    CallerWorkCtx wctx{hits.data(), {0}};
    idris_rt_par_for(count, maxT, callerWorkItem, &wctx);
    if (wctx.checksum.load(std::memory_order_relaxed) != expectedSum) {
      arg->ok.store(false, std::memory_order_relaxed);
      return nullptr;
    }
    for (uint64_t i = 0; i < count; ++i) {
      if (hits[i].load(std::memory_order_relaxed) != 1) {
        arg->ok.store(false, std::memory_order_relaxed);
        return nullptr;
      }
    }
  }
  return nullptr;
}

bool testConcurrentCallers() noexcept {
  constexpr uint32_t kCallers = 8;
  pthread_t tids[kCallers];
  CallerThreadArg args[kCallers];
  for (uint32_t i = 0; i < kCallers; ++i) {
    args[i].tid = i;
    args[i].ok.store(true, std::memory_order_relaxed);
    if (pthread_create(&tids[i], nullptr, concurrentCallerMain, &args[i]) != 0) {
      std::fprintf(stderr, "FAIL: pthread_create failed for caller %u\n", i);
      return false;
    }
  }
  bool allOk = true;
  for (uint32_t i = 0; i < kCallers; ++i) {
    pthread_join(tids[i], nullptr);
    if (!args[i].ok.load(std::memory_order_relaxed)) allOk = false;
  }
  return allOk;
}

// ---------------------------------------------------------------------------
// 4. Rapid `idris_rt_par_shutdown()` / Respawn Cycles (Idempotent Shutdown!)
// ---------------------------------------------------------------------------

bool testShutdownRespawnCycles() noexcept {
  constexpr uint64_t kCount = 256;
  constexpr uint32_t kCycles = 25;
  std::vector<std::atomic<uint32_t>> hits(kCount);

  // Idempotent shutdown before any spawn
  idris_rt_par_shutdown();
  idris_rt_par_shutdown();

  for (uint32_t c = 0; c < kCycles; ++c) {
    uint64_t expectedSum = 0;
    for (uint64_t i = 0; i < kCount; ++i) {
      hits[i].store(0, std::memory_order_relaxed);
      expectedSum += mix64(i + 1);
    }
    CallerWorkCtx wctx{hits.data(), {0}};
    const uint32_t threads = (c % 3 == 0) ? 2 : ((c % 3 == 1) ? 4 : kStressThreads);
    idris_rt_par_for(kCount, threads, callerWorkItem, &wctx);
    if (wctx.checksum.load(std::memory_order_relaxed) != expectedSum) {
      std::fprintf(stderr, "FAIL: shutdown/respawn cycle %u checksum mismatch\n", c);
      return false;
    }
    for (uint64_t i = 0; i < kCount; ++i) {
      if (hits[i].load(std::memory_order_relaxed) != 1) {
        std::fprintf(stderr, "FAIL: shutdown/respawn cycle %u item %llu hit %u\n",
                     c, static_cast<unsigned long long>(i), hits[i].load());
        return false;
      }
    }
    idris_rt_par_shutdown();
    idris_rt_par_shutdown(); // verify idempotence after join
  }
  return true;
}

// ---------------------------------------------------------------------------
// 5. Concurrent `par_for` + `shutdown` Race (Regression for Separate Condvars)
// ---------------------------------------------------------------------------

void delayedHelperItem(uint64_t idx, void *raw) noexcept {
  auto *sum = static_cast<std::atomic<uint64_t> *>(raw);
  if (idx == 1) usleep(25);
  sum->fetch_add(idx + 1, std::memory_order_relaxed);
}

struct ShutRacerCtx {
  std::atomic<bool> stop;
};

void *concurrentShutdownMain(void *raw) noexcept {
  auto *ctx = static_cast<ShutRacerCtx *>(raw);
  while (!ctx->stop.load(std::memory_order_relaxed)) {
    idris_rt_par_shutdown();
    usleep(5);
  }
  return nullptr;
}

bool testConcurrentParForAndShutdown() noexcept {
  constexpr uint32_t kIters = 300;
  ShutRacerCtx rctx{{false}};
  pthread_t shutTid{};
  if (pthread_create(&shutTid, nullptr, concurrentShutdownMain, &rctx) != 0) {
    std::fprintf(stderr, "FAIL: pthread_create failed for shutdown racer\n");
    return false;
  }
  bool ok = true;
  for (uint32_t i = 0; i < kIters; ++i) {
    std::atomic<uint64_t> sum{0};
    idris_rt_par_for(2, 2, delayedHelperItem, &sum);
    if (sum.load(std::memory_order_relaxed) != 3) {
      std::fprintf(stderr, "FAIL: concurrent par_for+shutdown iter %u sum=%llu\n",
                   i, static_cast<unsigned long long>(sum.load()));
      ok = false;
      break;
    }
  }
  rctx.stop.store(true, std::memory_order_relaxed);
  pthread_join(shutTid, nullptr);
  return ok;
}

int runAllSuites() noexcept {
  const uint32_t defThreads = idris_rt_par_default_threads();
  if (defThreads == 0) {
    std::fprintf(stderr, "FAIL: idris_rt_par_default_threads returned 0\n");
    return 1;
  }

  if (!testParallelBigStress()) return 1;
  std::printf("parallel-gmp-stress: ok\n");

  if (!testNestedParFor()) return 1;
  std::printf("nested-par-for: ok\n");

  if (!testConcurrentCallers()) return 1;
  std::printf("concurrent-callers: ok\n");

  if (!testShutdownRespawnCycles()) return 1;
  std::printf("shutdown-respawn-cycles: ok\n");

  if (!testConcurrentParForAndShutdown()) return 1;
  std::printf("concurrent-par-for-shutdown: ok\n");

  idris_rt_par_shutdown();
  return 0;
}

} // namespace

int main() {
#ifndef IDRIS_PARALLEL_SANITIZER_MODE
  int status = 1;
  idris_rt_stack_plan plan{4u * 1024u * 1024u, 64u * 1024u, 64u * 1024u};
  auto entry = [](void *arg) { *static_cast<int *>(arg) = runAllSuites(); };
  if (idris_rt_run_on_stack(entry, &status, &plan, "parallel", 8) != IDRIS_RT_RAN) {
    std::fprintf(stderr, "parallel: failed to initialize runtime stack\n");
    return 111;
  }
  return status;
#else
  return runAllSuites();
#endif
}
