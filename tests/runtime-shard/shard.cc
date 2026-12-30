// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Frame, ownership, mailbox, cancellation, partition, and GMP contracts for both archives.
#include "rust/shard/Pull.h"

#include <cerrno>
#include <gmp.h>
#include <pthread.h>
#include <unistd.h>

#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <utility>
#include <vector>

#include "idris_rt.h"

extern "C" int idris_rt_reactor_attach();
extern "C" IdrisRtShardAdmission idris_rt_tool_budget(uint32_t);
extern "C" IdrisRtShardRuntime *idris_rt_shard_host_open(uint32_t);
extern "C" uint64_t idris_rt_domain_stack();
extern "C" uint64_t begin_timer(IdrisRtShardRuntime *, uint64_t, uint64_t, uint64_t);
extern "C" bool timer_committed(uint64_t);

namespace {

constexpr uint32_t kShards = 8;

uint64_t mix64(uint64_t x) noexcept {
  x = (x ^ (x >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
  x = (x ^ (x >> 27)) * UINT64_C(0x94D049BB133111EB);
  return x ^ (x >> 31);
}

std::atomic<uint64_t> g_starts{0};

void bump(std::atomic<uint64_t> &a) noexcept { a.fetch_add(1, std::memory_order_relaxed); }
void chk(std::atomic<uint64_t> &errs, bool ok) noexcept { if (!ok) bump(errs); }

void countStart() noexcept {
  g_starts.fetch_add(1, std::memory_order_relaxed);
  if (idris_rt_reactor_attach() != 0) std::abort();
}

IdrisRtShardHooks makeHooks(size_t scratch = 0, IdrisRtShardCreateThreadFn create = nullptr) noexcept {
  return {countStart, idris_rt_domain_stack, scratch, create};
}

struct Rt {
  IdrisRtShardRuntime *p = nullptr;
  explicit Rt(IdrisRtShardRuntime *r) : p(r) {}
  ~Rt() { if (p) idris_rt_shard_shutdown(p, nullptr, nullptr); }
  Rt(const Rt &) = delete;
  Rt &operator=(const Rt &) = delete;
  operator IdrisRtShardRuntime *() const { return p; }
  IdrisRtShardStats shutdown(IdrisRtShardMsgDropFn drain = nullptr, void *arg = nullptr) {
    IdrisRtShardStats st{};
    idris_rt_shard_shutdown_with_stats(std::exchange(p, nullptr), drain, arg, &st);
    return st;
  }
};

template <class F> void runShards(IdrisRtShardRuntime *rt, F &&f) {
  idris_rt_shard_dispatch(rt, [](IdrisRtShard *s, void *p) { (*static_cast<F *>(p))(s); }, &f);
}

template <class F> void runRange(IdrisRtShardRuntime *rt, uint64_t n, F &&f) {
  idris_rt_shard_dispatch_range(
      rt, n, [](IdrisRtShard *s, uint64_t b, uint64_t e, void *p) { (*static_cast<F *>(p))(s, b, e); }, &f);
}

bool msgZero(const IdrisRtShardMsg &m) noexcept {
  return m.tag == 0 && m.word0 == 0 && m.word1 == 0 && m.src_shard == 0 && m.flags == 0;
}

bool msgEq(const IdrisRtShardMsg &a, const IdrisRtShardMsg &b) noexcept {
  return a.tag == b.tag && a.word0 == b.word0 && a.word1 == b.word1 &&
         a.src_shard == b.src_shard && a.flags == b.flags;
}

void dropStr(const idris_rt_str *s) noexcept {
  auto *h = const_cast<idris_rt_header *>(&s->header);
  if (idris_rt_last_cell(h)) idris_rt_free_token(h);
}

void dropBig(idris_rt_big b) noexcept {
  auto *h = reinterpret_cast<idris_rt_header *>(b);
  if (!idris_rt_word_is_small(b) && idris_rt_last_cell(h)) idris_rt_free_token(h);
}

idris_rt_big makeBig(uint64_t seed, size_t limbs, bool neg) noexcept {
  mpz_t z;
  mpz_init(z);
  std::vector<uint64_t> words(limbs);
  for (size_t i = 0; i < limbs; ++i) words[i] = mix64(seed + i * 17 + 1) | 1u;
  mpz_import(z, limbs, -1, sizeof(uint64_t), 0, 0, words.data());
  if (neg) mpz_neg(z, z);
  char *cstr = mpz_get_str(nullptr, 10, z);
  const idris_rt_str *s = idris_rt_str_from_utf8(cstr, std::strlen(cstr));
  idris_rt_big b = idris_rt_big_from_str(s);
  dropStr(s);
  void (*freeFn)(void *, size_t);
  mp_get_memory_functions(nullptr, nullptr, &freeFn);
  freeFn(cstr, std::strlen(cstr) + 1);
  mpz_clear(z);
  return b;
}

bool testSingleThreadFastPath() noexcept {
  g_starts.store(0, std::memory_order_relaxed);
  auto hooks = makeHooks(4096);
  Rt rt(idris_rt_shard_open(1, &hooks));
  if (!rt || g_starts.load() != 0) return false;

  pthread_t mainTid = pthread_self();
  uint64_t shardCalls = 0, rangeCalls = 0, nestedCalls = 0, errs = 0, lastB = 0, lastE = 0;
  runShards(rt, [&](IdrisRtShard *self) {
    ++shardCalls;
    if (!pthread_equal(pthread_self(), mainTid) || self->id != 0 || self->count != 1 ||
        self->scratch_cap != 4096) ++errs;
    idris_rt_shard_barrier(self);
    idris_rt_shard_scratch_reset(self);
    auto *buf = static_cast<uint64_t *>(idris_rt_shard_scratch_alloc(self, 128, 64));
    if (!buf || (reinterpret_cast<uintptr_t>(buf) & 63u) != 0) { ++errs; return; }
    for (size_t i = 0; i < 16; ++i) buf[i] = UINT64_C(0xA5A5000000000000) + i;

    uint64_t tag = 0xCAFE;
    self->local = &tag;
    runRange(self->rt, 19, [&](IdrisRtShard *ns, uint64_t b, uint64_t e) {
      ++nestedCalls;
      if (ns->id != 0 || ns->count != 1 || b != 0 || e != 19) ++errs;
      idris_rt_shard_barrier(ns);
      void *p = idris_rt_shard_scratch_alloc(ns, 64, 16);
      if (!p || (reinterpret_cast<uintptr_t>(p) & 15u) != 0) ++errs; else std::memset(p, 0x5A, 64);
      idris_rt_shard_scratch_reset(ns);
    });
    if (self->local != &tag || self->scratch_used != 128) ++errs;
    for (size_t i = 0; i < 16; ++i) if (buf[i] != UINT64_C(0xA5A5000000000000) + i) ++errs;
    if (idris_rt_shard_scratch_alloc(self, 4096, 8) != nullptr || self->scratch_used != 128 ||
        idris_rt_shard_scratch_alloc(self, 16, 3) != nullptr) ++errs;
    idris_rt_shard_scratch_reset(self);
    if (self->scratch_used != 0) ++errs;

    IdrisRtShardMsg m{77, 111, 222, 0, 3}, out{};
    if (!idris_rt_shard_try_send(self->rt, 0, &m) || !msgZero(m)) ++errs;
    if (!idris_rt_shard_try_recv(self, &out) || out.tag != 77 || out.word0 != 111 || out.word1 != 222) ++errs;
  });

  for (uint64_t t : {uint64_t{0}, uint64_t{1}, uint64_t{7}, uint64_t{512}}) {
    runRange(rt, t, [&](IdrisRtShard *self, uint64_t b, uint64_t e) {
      ++rangeCalls;
      if (!pthread_equal(pthread_self(), mainTid) || self->id != 0 || self->count != 1) ++errs;
      lastB = b;
      lastE = e;
    });
    if (lastB != 0 || lastE != t) return false;
  }

  auto st = rt.shutdown();
  idris_rt_shard_shutdown(nullptr, nullptr, nullptr);
  return errs == 0 && shardCalls == 1 && nestedCalls == 1 && rangeCalls == 4 &&
         g_starts.load() == 0 && st.worker_starts == 0 && st.dispatches == 6 &&
         st.scratch_allocs == 2 && st.scratch_peak_bytes == 192 && st.shutdowns == 1 &&
         st.messages_sent == 1 && st.messages_rejected == 0 && st.messages_destroyed_on_shutdown == 0;
}

bool testPersistentReuseAndFrames() noexcept {
  g_starts.store(0, std::memory_order_relaxed);
  auto hooks = makeHooks(64u * 1024u);
  Rt rt(idris_rt_shard_open(kShards, &hooks));
  if (!rt) return false;

  IdrisRtShardStats st{};
  idris_rt_shard_stats(rt, &st);
  if (st.worker_starts != kShards - 1 || st.dispatches != 0 || st.shutdowns != 0 ||
      g_starts.load() != kShards - 1) return false;

  pthread_t tids[kShards]{};
  char *bases[kShards]{};
  uint64_t locals[kShards]{};
  std::atomic<uint64_t> errs{0};

  for (uint64_t phase : {uint64_t{0}, uint64_t{1}}) {
    runShards(rt, [&](IdrisRtShard *s) {
      if (phase == 0) {
        tids[s->id] = pthread_self();
        bases[s->id] = s->scratch_base;
        locals[s->id] = UINT64_C(0x1000000) + s->id;
        s->local = &locals[s->id];
      } else {
        chk(errs, pthread_equal(pthread_self(), tids[s->id]) && s->local == &locals[s->id]);
      }
      idris_rt_shard_scratch_reset(s);
      void *p = idris_rt_shard_scratch_alloc(s, 128, 64);
      chk(errs, p && (reinterpret_cast<uintptr_t>(p) & 63u) == 0);
      if (p) std::memset(p, static_cast<int>(0x10 + s->id), 128);
    });
  }
  for (uint32_t i = 0; i < kShards; ++i) {
    auto ai = reinterpret_cast<uintptr_t>(bases[i]);
    if (ai == 0 || (ai & 127u) != 0) return false;
    for (uint32_t j = i + 1; j < kShards; ++j) {
      auto aj = reinterpret_cast<uintptr_t>(bases[j]);
      if ((ai < aj ? aj - ai : ai - aj) < 64u * 1024u) return false;
    }
  }
  idris_rt_shard_stats(rt, &st);
  if (errs.load() != 0 || st.dispatches != 2 || st.scratch_allocs != 2 * kShards ||
      st.scratch_peak_bytes != 128) return false;

  constexpr uint64_t kMany = 10000;
  for (uint64_t d = 0; d < kMany; ++d) {
    runShards(rt, [&](IdrisRtShard *s) {
      chk(errs, pthread_equal(pthread_self(), tids[s->id]) && s->local == &locals[s->id]);
      idris_rt_shard_scratch_reset(s);
      const size_t sz = static_cast<size_t>(s->id + 1u) * 32u;
      auto *p = static_cast<uint8_t *>(idris_rt_shard_scratch_alloc(s, sz, 32));
      if (!p || (reinterpret_cast<uintptr_t>(p) & 31u) != 0) { bump(errs); return; }
      p[0] = static_cast<uint8_t>(s->id);
      p[sz - 1] = static_cast<uint8_t>(s->id ^ 0xFFu);
    });
  }
  auto fst = rt.shutdown();
  constexpr uint64_t wantD = 2 + kMany, wantA = wantD * kShards;
  if (errs.load() != 0 || fst.worker_starts != kShards - 1 || fst.dispatches != wantD ||
      fst.scratch_allocs != wantA || fst.scratch_peak_bytes != kShards * 32u ||
      fst.shutdowns != 1 || g_starts.load() != kShards - 1) return false;

  Rt frt(idris_rt_shard_open(kShards, &hooks));
  if (!frt) return false;
  runShards(frt, [&](IdrisRtShard *s) { tids[s->id] = pthread_self(); });
  std::atomic<uint32_t> completed{0};
  for (uint32_t d = 0; d < 3; ++d) {
    runShards(frt, [&](IdrisRtShard *s) {
      chk(errs, pthread_equal(pthread_self(), tids[s->id]));
      constexpr uint32_t kDepth = 1024;
      constexpr int64_t kBytes = 80;
      const uint64_t seed = mix64(UINT64_C(0xF00DCAFE) + s->id);
      for (uint32_t round = 0; round < 4; ++round) {
        for (uint32_t k = 0; k < kDepth; ++k) {
          char *frame = idris_rt_frame_push(kBytes);
          uint64_t tag = mix64(seed ^ (static_cast<uint64_t>(round) << 32) ^ k), words[10];
          for (uint32_t w = 0; w < 10; ++w) words[w] = tag ^ (UINT64_C(0x101010101010101) * w);
          std::memcpy(frame, words, sizeof words);
        }
        idris_rt_shard_barrier(s);
        for (uint32_t rev = 0; rev < kDepth; ++rev) {
          uint32_t k = kDepth - 1 - rev;
          uint64_t tag = mix64(seed ^ (static_cast<uint64_t>(round) << 32) ^ k), words[10];
          std::memcpy(words, idris_rt_frame_top() - kBytes, sizeof words);
          for (uint32_t w = 0; w < 10; ++w)
            if (words[w] != (tag ^ (UINT64_C(0x101010101010101) * w))) { bump(errs); break; }
          idris_rt_frame_pop(kBytes);
        }
        idris_rt_shard_barrier(s);
      }
      completed.fetch_add(1, std::memory_order_relaxed);
    });
  }
  frt.shutdown();
  return errs.load() == 0 && completed.load() == 3 * kShards;
}

bool checkRange(IdrisRtShardRuntime *rt, uint32_t n, uint64_t total, bool touch) noexcept {
  struct Slice { uint64_t b, e; uint32_t n; } slices[kShards]{};
  std::vector<std::atomic<uint32_t>> hits(touch ? static_cast<size_t>(total) : 0u);
  for (auto &h : hits) h.store(0, std::memory_order_relaxed);
  std::atomic<uint64_t> errs{0};

  runRange(rt, total, [&](IdrisRtShard *s, uint64_t b, uint64_t e) {
    slices[s->id].b = b;
    slices[s->id].e = e;
    slices[s->id].n += 1u;
    if (b > e || e > total) errs.fetch_add(1, std::memory_order_relaxed);
    idris_rt_shard_barrier(s);
    if (touch)
      for (uint64_t i = b; i < e; ++i) hits[i].fetch_add(1u, std::memory_order_relaxed);
  });
  if (errs.load() != 0 || slices[0].b != 0 || slices[n - 1].e != total) return false;
  uint64_t minLen = UINT64_MAX, maxLen = 0;
  __extension__ using U128 = unsigned __int128;
  U128 sum = 0;
  for (uint32_t s = 0; s < n; ++s) {
    if (slices[s].n != 1u || (s + 1 < n && slices[s].e != slices[s + 1].b)) return false;
    uint64_t len = slices[s].e - slices[s].b;
    if (len < minLen) minLen = len;
    if (len > maxLen) maxLen = len;
    sum += len;
  }
  if (maxLen - minLen > 1u || sum != static_cast<U128>(total)) return false;
  if (touch)
    for (uint64_t i = 0; i < total; ++i)
      if (hits[i].load(std::memory_order_relaxed) != 1u) return false;
  return true;
}

bool testExactRangePartitions() noexcept {
  auto hooks = makeHooks();
  for (uint32_t n : {1u, 2u, 4u, 8u}) {
    Rt rt(idris_rt_shard_open(n, &hooks));
    if (!rt) return false;
    for (uint64_t t : {uint64_t{0}, uint64_t{1}, uint64_t{3}, uint64_t{7}, uint64_t{8},
                       uint64_t{9}, uint64_t{13}, uint64_t{129}, uint64_t{512}})
      if (!checkRange(rt, n, t, true)) return false;
    uint64_t rng = UINT64_C(0x5EED1234) ^ n;
    for (uint32_t k = 0; k < 16; ++k) {
      rng = mix64(rng);
      if (!checkRange(rt, n, rng % 1025u, true)) return false;
    }
    for (uint64_t t : {UINT64_MAX - 7, UINT64_MAX - 1, UINT64_MAX})
      if (!checkRange(rt, n, t, false)) return false;
  }
  return true;
}

struct OwnStats {
  std::atomic<uint64_t> alloc{0}, recv{0}, reject{0}, shut{0}, errs{0};
  uint64_t cap = 0;
};

idris_rt_big allocOwned(uint64_t seed, OwnStats &s) noexcept {
  idris_rt_big b = makeBig(seed, 6, (seed & 1u) != 0);
  chk(s.errs, !idris_rt_word_is_small(b) && idris_rt_is_unique(reinterpret_cast<const idris_rt_header *>(b)));
  bump(s.alloc);
  return b;
}

void verifyFree(uint64_t word, uint64_t seed, OwnStats &s) noexcept {
  auto b = static_cast<idris_rt_big>(word);
  auto *h = reinterpret_cast<idris_rt_header *>(b);
  chk(s.errs, !idris_rt_word_is_small(b) && idris_rt_is_unique(h));
  idris_rt_big ref = makeBig(seed, 6, (seed & 1u) != 0);
  chk(s.errs, idris_rt_big_cmp(b, ref) == 0);
  dropBig(ref);
  chk(s.errs, idris_rt_last_cell(h));
  idris_rt_free_token(h);
}

void drainPayload(IdrisRtShardMsg *m, void *raw) noexcept {
  auto *s = static_cast<OwnStats *>(raw);
  verifyFree(m->word0, m->word1, *s);
  bump(s->shut);
}

bool sendBig(IdrisRtShard *s, uint32_t dst, uint64_t tag, uint64_t seed, uint32_t flags, OwnStats &own) noexcept {
  IdrisRtShardMsg m{tag, static_cast<uint64_t>(allocOwned(seed, own)), seed, s->id, flags}, snap = m;
  if (idris_rt_shard_try_send(s->rt, dst, &m)) {
    chk(own.errs, msgZero(m));
    return true;
  }
  chk(own.errs, msgEq(m, snap));
  verifyFree(m.word0, m.word1, own);
  bump(own.reject);
  return false;
}

bool testMailboxOwnershipAndDrain() noexcept {
  auto hooks = makeHooks();

  // Part 1: Backpressure + all-to-all exchange.
  {
    Rt rt(idris_rt_shard_open(kShards, &hooks));
    if (!rt) return false;
    std::atomic<uint64_t> errs{0}, totalRecv{0};
    uint64_t cap = 0;
    runShards(rt, [&](IdrisRtShard *s) {
      constexpr uint32_t kPerPair = 48;
      if (s->id == 0) {
        uint64_t pushed = 0;
        for (uint64_t i = 0;; ++i) {
          IdrisRtShardMsg m{1, i, i * 3u, 0, 7}, snap = m;
          if (!idris_rt_shard_try_send(s->rt, 0, &m)) {
            if (!msgEq(m, snap)) errs.fetch_add(1, std::memory_order_relaxed);
            break;
          }
          if (!msgZero(m)) errs.fetch_add(1, std::memory_order_relaxed);
          ++pushed;
        }
        cap = pushed;
        if (!pushed) errs.fetch_add(1, std::memory_order_relaxed);
        IdrisRtShardMsg ov{0xDEAD, 0xBEEF1234, 0xCAFE5678, 0, 0x99}, snap = ov;
        if (idris_rt_shard_try_send(s->rt, 0, &ov) || !msgEq(ov, snap))
          errs.fetch_add(1, std::memory_order_relaxed);
        if (idris_rt_shard_try_send(s->rt, s->count, &ov) || !msgEq(ov, snap))
          errs.fetch_add(1, std::memory_order_relaxed);
        IdrisRtShardMsg d{};
        uint64_t drained = 0;
        while (idris_rt_shard_try_recv(s, &d)) {
          if (d.tag != 1 || d.word0 != drained || d.word1 != drained * 3u || d.flags != 7)
            errs.fetch_add(1, std::memory_order_relaxed);
          ++drained;
        }
        if (drained != pushed) errs.fetch_add(1, std::memory_order_relaxed);
      }
      idris_rt_shard_barrier(s);

      uint32_t wantN = s->count * kPerPair, gotN = 0;
      std::vector<uint32_t> seq(s->count, 0);
      uint64_t wantSum = 0, gotSum = 0;
      for (uint32_t src = 0; src < s->count; ++src)
        for (uint32_t k = 0; k < kPerPair; ++k) wantSum += mix64((static_cast<uint64_t>(src) << 16) ^ k);
      auto accept = [&](const IdrisRtShardMsg &in) {
        if (in.src_shard >= s->count || in.tag != seq[in.src_shard] || in.word1 != s->id || in.flags != 0xA5)
          errs.fetch_add(1, std::memory_order_relaxed);
        else
          ++seq[in.src_shard];
        gotSum += in.word0;
        ++gotN;
      };
      for (uint32_t k = 0; k < kPerPair; ++k) {
        for (uint32_t dst = 0; dst < s->count; ++dst) {
          IdrisRtShardMsg m{k, mix64((static_cast<uint64_t>(s->id) << 16) ^ k), dst, s->id, 0xA5}, snap = m;
          while (!idris_rt_shard_try_send(s->rt, dst, &m)) {
            if (!msgEq(m, snap)) errs.fetch_add(1, std::memory_order_relaxed);
            IdrisRtShardMsg in{};
            if (idris_rt_shard_try_recv(s, &in)) accept(in);
          }
          if (!msgZero(m)) errs.fetch_add(1, std::memory_order_relaxed);
        }
      }
      while (gotN < wantN) {
        IdrisRtShardMsg in{};
        if (!idris_rt_shard_recv_wait(s, &in)) { errs.fetch_add(1, std::memory_order_relaxed); break; }
        accept(in);
      }
      if (gotSum != wantSum) errs.fetch_add(1, std::memory_order_relaxed);
      totalRecv.fetch_add(gotN, std::memory_order_relaxed);
    });
    auto st = rt.shutdown();
    if (errs.load() != 0 || totalRecv.load() != kShards * kShards * 48 ||
        st.messages_sent != cap + kShards * kShards * 48 || st.messages_rejected < 2 ||
        st.messages_destroyed_on_shutdown != 0 || st.shutdowns != 1) return false;
  }

  // Part 2: Cross-shard owned cell transfer, reject, and shutdown drain.
  {
    Rt rt(idris_rt_shard_open(kShards, &hooks));
    if (!rt) return false;
    OwnStats own;
    runShards(rt, [&](IdrisRtShard *s) {
      constexpr uint32_t kXfer = 32, kLeave = 16;
      const uint32_t next = (s->id + 1u) % s->count;
      for (uint32_t k = 0; k < kXfer; ++k)
        chk(own.errs, sendBig(s, next, k, UINT64_C(0x10000) * (s->id + 1u) + k, 1, own));
      idris_rt_shard_barrier(s);
      for (uint32_t k = 0; k < kXfer; ++k) {
        IdrisRtShardMsg in{};
        if (!idris_rt_shard_recv_wait(s, &in)) { bump(own.errs); break; }
        verifyFree(in.word0, in.word1, own);
        bump(own.recv);
      }
      idris_rt_shard_barrier(s);
      if (s->id == 0) {
        for (uint64_t i = 0;; ++i) {
          if (!sendBig(s, 0, i, UINT64_C(0x500000) + i, 2, own)) {
            chk(own.errs, i > 0);
            own.cap = i;
            break;
          }
        }
        for (uint64_t i = 0; i < own.cap; ++i) {
          IdrisRtShardMsg in{};
          if (!idris_rt_shard_try_recv(s, &in)) { bump(own.errs); break; }
          verifyFree(in.word0, in.word1, own);
          bump(own.recv);
        }
      }
      idris_rt_shard_barrier(s);
      for (uint32_t k = 0; k < kLeave; ++k)
        chk(own.errs, sendBig(s, next, k, UINT64_C(0x800000) + s->id * 64u + k, 4, own));
    });
    auto st = rt.shutdown(drainPayload, &own);
    uint64_t wantR = kShards * 32 + own.cap, wantS = kShards * 16;
    if (own.errs.load() != 0 || own.recv.load() != wantR || own.reject.load() != 1 ||
        own.shut.load() != wantS || own.recv.load() + own.reject.load() + own.shut.load() != own.alloc.load() ||
        st.messages_destroyed_on_shutdown != wantS || st.shutdowns != 1) return false;
  }

  // Part 3: Concurrent send storm racing against cancel() + shutdown drain.
  {
    Rt rt(idris_rt_shard_open(kShards, &hooks));
    if (!rt) return false;
    OwnStats own;
    std::atomic<uint32_t> started{0};
    runShards(rt, [&](IdrisRtShard *s) {
      if (s->id < s->count - 1) {
        started.fetch_add(1, std::memory_order_release);
        for (uint32_t k = 0; k < 200; ++k)
          sendBig(s, (s->id + k) % s->count, k, UINT64_C(0x900000) + s->id * 1000u + k, 5, own);
      } else {
        while (started.load(std::memory_order_acquire) < s->count - 1) sched_yield();
        usleep(50);
        idris_rt_shard_cancel(s->rt);
      }
    });
    auto st = rt.shutdown(drainPayload, &own);
    uint64_t conserved = own.recv.load() + own.reject.load() + own.shut.load();
    if (own.errs.load() != 0 || conserved != own.alloc.load() ||
        st.messages_sent != own.shut.load() || st.messages_rejected != own.reject.load() ||
        st.messages_destroyed_on_shutdown != own.shut.load() || st.shutdowns != 1) return false;
  }

  // Part 4: Concurrent shutdown while a dispatch is active.
  {
    Rt rt(idris_rt_shard_open(kShards, &hooks));
    if (!rt) return false;
    OwnStats own;
    std::atomic<bool> entered{false}, shutStarted{false};
    struct ShutArg { IdrisRtShardRuntime *rt; OwnStats *own; std::atomic<bool> *entered, *shutStarted; IdrisRtShardStats st{}; };
    ShutArg sarg{rt, &own, &entered, &shutStarted};
    pthread_t tid{};
    if (pthread_create(&tid, nullptr, [](void *raw) -> void * {
      if (idris_rt_reactor_attach() != 0) std::abort();
      auto *a = static_cast<ShutArg *>(raw);
      while (!a->entered->load(std::memory_order_acquire)) sched_yield();
      a->shutStarted->store(true, std::memory_order_release);
      idris_rt_shard_shutdown_with_stats(a->rt, drainPayload, a->own, &a->st);
      return nullptr;
    }, &sarg) != 0) return false;

    runShards(rt, [&](IdrisRtShard *s) {
      if (s->id == 0) {
        entered.store(true, std::memory_order_release);
        while (!shutStarted.load(std::memory_order_acquire)) sched_yield();
        usleep(2000);
      }
      IdrisRtShardStats lst{};
      idris_rt_shard_stats(s->rt, &lst);
      chk(own.errs, lst.worker_starts == s->count - 1 && lst.shutdowns == 0);
      for (uint32_t k = 0; k < 8; ++k)
        sendBig(s, (s->id + 1u) % s->count, k, UINT64_C(0xB00000) + s->id * 32u + k, 6, own);
      idris_rt_shard_barrier(s);
    });
    pthread_join(tid, nullptr);
    rt.p = nullptr;
    uint64_t want = kShards * 8u, shutD = own.shut.load(), rejD = own.reject.load();
    return own.errs.load() == 0 && own.alloc.load() == want && shutD + rejD == want &&
           sarg.st.messages_sent == shutD && sarg.st.messages_rejected == rejD &&
           sarg.st.messages_destroyed_on_shutdown == shutD &&
           sarg.st.dispatches == 1 && sarg.st.shutdowns == 1;
  }
}

std::atomic<uint32_t> g_failAt{0}, g_attempts{0};
int failCreate(pthread_t *t, const pthread_attr_t *a, void *(*fn)(void *), void *arg) noexcept {
  if (g_attempts.fetch_add(1, std::memory_order_relaxed) + 1u == g_failAt.load(std::memory_order_relaxed))
    return EAGAIN;
  return pthread_create(t, a, fn, arg);
}

bool testCancelNestedAndPartialOpen() noexcept {
  auto hooks = makeHooks();

  // Part A: Cancellation wakes blocked recv_wait + reset_cancel restores delivery.
  {
    Rt rt(idris_rt_shard_open(kShards, &hooks));
    if (!rt) return false;
    std::atomic<uint32_t> waiting{0}, woke{0}, got{0};
    std::atomic<uint64_t> errs{0};
    runShards(rt, [&](IdrisRtShard *s) {
      if (s->id == 0) {
        while (waiting.load(std::memory_order_acquire) < s->count - 1) sched_yield();
        usleep(2000);
        chk(errs, !idris_rt_shard_is_cancelled(s->rt));
        idris_rt_shard_cancel(s->rt);
        chk(errs, idris_rt_shard_is_cancelled(s->rt));
        IdrisRtShardMsg m{1, 2, 3, 0, 4}, snap = m;
        chk(errs, !idris_rt_shard_try_send(s->rt, 1, &m) && msgEq(m, snap));
      } else {
        waiting.fetch_add(1, std::memory_order_release);
        IdrisRtShardMsg out{};
        if (idris_rt_shard_recv_wait(s, &out)) bump(errs);
        else woke.fetch_add(1, std::memory_order_relaxed);
      }
    });
    if (errs.load() != 0 || woke.load() != kShards - 1 || !idris_rt_shard_is_cancelled(rt)) return false;
    idris_rt_shard_reset_cancel(rt);
    if (idris_rt_shard_is_cancelled(rt)) return false;
    runShards(rt, [&](IdrisRtShard *s) {
      if (s->id == 0) {
        for (uint32_t dst = 1; dst < s->count; ++dst) {
          IdrisRtShardMsg m{42, dst * 100u, 7, 0, 0};
          chk(errs, idris_rt_shard_try_send(s->rt, dst, &m) && msgZero(m));
        }
      } else {
        IdrisRtShardMsg out{};
        if (!idris_rt_shard_recv_wait(s, &out) || out.tag != 42 || out.word0 != s->id * 100u) bump(errs);
        else got.fetch_add(1, std::memory_order_relaxed);
      }
    });
    if (errs.load() != 0 || got.load() != kShards - 1) return false;
  }

  // Part B: Double-nested dispatch + contended external caller.
  {
    Rt rt(idris_rt_shard_open(kShards, &hooks));
    if (!rt) return false;
    std::atomic<uint32_t> ready{0};
    std::atomic<bool> extDone{false};
    std::atomic<uint64_t> innerRuns{0}, errs{0};
    struct ExtArg { IdrisRtShardRuntime *rt; std::atomic<uint32_t> *ready; std::atomic<bool> *done; bool ok = false; };
    ExtArg ext{rt, &ready, &extDone};
    pthread_t tid{};
    if (pthread_create(&tid, nullptr, [](void *raw) -> void * {
      auto *a = static_cast<ExtArg *>(raw);
      while (a->ready->load(std::memory_order_acquire) < kShards) sched_yield();
      runRange(a->rt, 23, [&](IdrisRtShard *s, uint64_t b, uint64_t e) {
        void *p = idris_rt_shard_scratch_alloc(s, 128, 32);
        if (p) std::memset(p, 0x77, 128);
        idris_rt_shard_barrier(s);
        a->ok = s->id == 0 && s->count == 1 && b == 0 && e == 23 && p &&
                (reinterpret_cast<uintptr_t>(p) & 31u) == 0;
      });
      a->done->store(true, std::memory_order_release);
      return nullptr;
    }, &ext) != 0) return false;

    runShards(rt, [&](IdrisRtShard *s) {
      idris_rt_shard_scratch_reset(s);
      auto *canary = static_cast<uint64_t *>(idris_rt_shard_scratch_alloc(s, 64, 64));
      uint64_t magic = mix64(UINT64_C(0xABCD0000) + s->id), sentinel = magic;
      if (!canary) { bump(errs); return; }
      for (size_t i = 0; i < 8; ++i) canary[i] = magic ^ i;
      s->local = &sentinel;

      runShards(s->rt, [&](IdrisRtShard *in) {
        chk(errs, in->id == 0 && in->count == 1);
        idris_rt_shard_barrier(in);
        void *p = idris_rt_shard_scratch_alloc(in, 64, 16);
        chk(errs, p != nullptr);
        if (p) std::memset(p, 0xBB, 64);
        runRange(in->rt, 29, [&](IdrisRtShard *dn, uint64_t b, uint64_t e) {
          chk(errs, dn->id == 0 && dn->count == 1 && b == 0 && e == 29);
          idris_rt_shard_barrier(dn);
          void *q = idris_rt_shard_scratch_alloc(dn, 32, 16);
          chk(errs, q != nullptr);
          if (q) std::memset(q, 0xCC, 32);
          idris_rt_shard_scratch_reset(dn);
          bump(innerRuns);
        });
        idris_rt_shard_scratch_reset(in);
        bump(innerRuns);
      });

      chk(errs, s->local == &sentinel && s->scratch_used == 64);
      for (size_t i = 0; i < 8; ++i) chk(errs, canary[i] == (magic ^ i));
      ready.fetch_add(1, std::memory_order_release);
      if (s->id == 0) while (!extDone.load(std::memory_order_acquire)) sched_yield();
      idris_rt_shard_barrier(s);
    });
    pthread_join(tid, nullptr);
    auto st = rt.shutdown();
    if (errs.load() != 0 || innerRuns.load() != 2 * kShards || !ext.ok ||
        st.dispatches != 2 * kShards + 2 || st.shutdowns != 1) return false;
  }

  // Part C: Slab overflow + deterministic partial startup failure at 1, 4, 7.
  auto overHooks = makeHooks(SIZE_MAX);
  if (Rt(idris_rt_shard_open(4, &overHooks))) return false;
  for (uint32_t fp : {1u, 4u, 7u}) {
    g_starts.store(0, std::memory_order_relaxed);
    g_attempts.store(0, std::memory_order_relaxed);
    g_failAt.store(fp, std::memory_order_relaxed);
    auto failHooks = makeHooks(16u * 1024u, failCreate);
    Rt rt(idris_rt_shard_open(kShards, &failHooks));
    if (rt || g_attempts.load() != fp || g_starts.load() != 0) return false;
  }
  return true;
}

bool testShardGmpStress() noexcept {
  constexpr uint64_t kItems = 512;
  struct Op { idris_rt_big a, b; int64_t shift; uint32_t kind; };
  struct Res {
    idris_rt_big sum, prod, quot, rem, shifted, bitop;
    uint64_t dbl;
    int32_t cmp;
    void free() const noexcept {
      dropBig(sum); dropBig(prod); dropBig(quot); dropBig(rem); dropBig(shifted); dropBig(bitop);
    }
  };
  auto eval = [](const Op &o) {
    Res r{};
    r.sum = idris_rt_big_add(o.a, o.b);
    r.prod = idris_rt_big_mul(o.a, o.b);
    r.quot = idris_rt_big_div(o.a, o.b);
    r.rem = idris_rt_big_mod(o.a, o.b);
    idris_rt_big sh = idris_rt_small_word(o.shift);
    r.shifted = (o.kind & 1u) ? idris_rt_big_shl(o.a, sh) : idris_rt_big_shr(o.a, sh);
    r.bitop = (o.kind % 3 == 0) ? idris_rt_big_and(o.a, o.b)
                                : (o.kind % 3 == 1 ? idris_rt_big_or(o.a, o.b) : idris_rt_big_xor(o.a, o.b));
    double d = idris_rt_big_to_double(r.sum);
    std::memcpy(&r.dbl, &d, sizeof d);
    r.cmp = idris_rt_big_cmp(o.a, o.b);
    return r;
  };
  auto eq = [](idris_rt_big x, idris_rt_big y) { return idris_rt_big_cmp(x, y) == 0; };

  std::vector<Op> ops(kItems);
  std::vector<Res> golden(kItems);
  constexpr size_t kLA[] = {140, 6, 7, 16, 18, 80}, kLB[] = {70, 6, 6, 15, 9, 12};
  for (uint64_t i = 0; i < kItems; ++i) {
    uint32_t kind = static_cast<uint32_t>(i % 6);
    ops[i] = {makeBig(i * 101 + 7, kLA[kind], i % 2 == 1),
              makeBig(i * 211 + 13, kLB[kind], i % 3 == 2),
              static_cast<int64_t>((i % 3 == 0) ? 131 : (65 + (i % 64))), kind};
    golden[i] = eval(ops[i]);
  }

  auto hooks = makeHooks();
  Rt rt(idris_rt_shard_open(kShards, &hooks));
  if (!rt) return false;
  std::vector<std::atomic<uint32_t>> hits(kItems);
  bool ok = true;
  for (uint32_t round = 0; round < 6 && ok; ++round) {
    for (auto &h : hits) h.store(0, std::memory_order_relaxed);
    std::atomic<uint64_t> bad{0};
    runRange(rt, kItems, [&](IdrisRtShard *, uint64_t b, uint64_t e) {
      for (uint64_t idx = b; idx < e; ++idx) {
        hits[idx].fetch_add(1, std::memory_order_relaxed);
        Res g = eval(ops[idx]);
        const Res &w = golden[idx];
        if (!eq(g.sum, w.sum) || !eq(g.prod, w.prod) || !eq(g.quot, w.quot) || !eq(g.rem, w.rem) ||
            !eq(g.shifted, w.shifted) || !eq(g.bitop, w.bitop) || g.dbl != w.dbl || g.cmp != w.cmp)
          bad.fetch_add(1, std::memory_order_relaxed);
        g.free();
      }
    });
    ok = bad.load() == 0;
    for (uint64_t i = 0; i < kItems && ok; ++i) ok = hits[i].load() == 1;
  }
  rt.shutdown();
  for (uint64_t i = 0; i < kItems; ++i) {
    golden[i].free();
    dropBig(ops[i].a);
    dropBig(ops[i].b);
  }
  return ok;
}

bool testAdmission() noexcept {
  auto refused = [](const IdrisRtShardRequest *req, void *(*entry)(void *), uint32_t why) {
    IdrisRtShardAdmission batch{}, native{};
    return !idris_rt_shard_admit(req, nullptr, &batch) && batch.refusal == (entry ? why : 4) &&
           !idris_rt_shard_domain(req, nullptr, &native, entry) && native.refusal == why &&
           batch.admitted == 0 && native.admitted == 0;
  };
  auto entry = [](void *) -> void * { std::abort(); };
  const IdrisRtShardRequest none{}, reserved{1, 0, 1, 0};
  const auto cap = idris_rt_tool_budget(0);
  return refused(nullptr, entry, 4) && refused(&none, entry, 4) && refused(&reserved, entry, 12) &&
         refused(&none, nullptr, 11) && cap.available > 0 && cap.admitted == 0 &&
         idris_rt_tool_budget(1).admitted == 1 && !idris_rt_shard_host_open(0) &&
         !idris_rt_shard_host_open(UINT32_MAX);
}

bool testRowGrant() noexcept {
  struct Probe {
    IdrisRtRowPlan plan{};
    std::atomic<unsigned> hits[10]{};
    int64_t rows, span;
  };
  auto mark = [](void **args, int64_t b, int64_t e) {
    auto &p = *static_cast<Probe *>(args[0]);
    if (b < 0 || b >= e || e > p.rows || e - b > p.span) std::abort();
    for (auto i = b; i < e; ++i) ++p.hits[i];
  };
  auto hooks = makeHooks();
  auto starts = g_starts.load();
  if (idris_rt_shard_open(0, &hooks) || g_starts.load() != starts) return false;
  for (unsigned width : {1, 2, 4}) {
    Rt rt(idris_rt_shard_open(width, &hooks));
    if (!rt) return false;
    uint64_t expected = 0;
    for (int rows : {0, 1, 3, 10})
      for (int span : {1, 2, 7}) {
        Probe p;
        p.rows = rows;
        p.span = span;
        void *args[] = {&p};
        if (idris_rt_shard_prepare_rows(&p.plan, rows, 0, mark) ||
            !idris_rt_shard_prepare_rows(&p.plan, rows, span, mark)) return false;
        if (rows && idris_rt_shard_run_rows(rt, &p.plan, nullptr)) return false;
        if (rows)
          runShards(rt, [&](IdrisRtShard *s) {
            if (idris_rt_shard_run_rows(s->rt, &p.plan, args)) std::abort();
          });
        for (int i = 0; i < 9; ++i)
          if (!idris_rt_shard_run_rows(rt, &p.plan, args)) return false;
        if (rows) expected += 10;
        for (int i = 0; i < rows; ++i)
          if (p.hits[i] != 9) return false;
      }
    if (rt.shutdown().dispatches != expected) return false;
  }
  return true;
}

bool runEpochs(IdrisRtShardRuntime *rt) noexcept {
  std::atomic<uint64_t> epochSum[kShards]{}, errs{0};
  runShards(rt, [&](IdrisRtShard *s) {
    for (uint64_t e = 1; e <= 64; ++e) {
      epochSum[s->id].store(e * (s->id + 1u), std::memory_order_release);
      idris_rt_shard_barrier(s);
      uint64_t sum = 0;
      for (uint32_t k = 0; k < s->count; ++k) sum += epochSum[k].load(std::memory_order_acquire);
      if (sum != e * (s->count * (s->count + 1u) / 2u)) errs.fetch_add(1, std::memory_order_relaxed);
      idris_rt_shard_barrier(s);
    }
  });
  return errs.load() == 0;
}

bool testBarrierAndConcurrentRuntimes() noexcept {
  auto hooks = makeHooks();
  Rt rt(idris_rt_shard_open(kShards, &hooks));
  if (!rt || !runEpochs(rt)) return false;
  rt.shutdown();

  pthread_t t0{}, t1{};
  bool ok0 = false, ok1 = false;
  auto worker = +[](void *raw) -> void * {
    Rt r(idris_rt_shard_open(4, nullptr));
    if (!r) return nullptr;
    bool ok = true;
    for (uint32_t i = 0; i < 4; ++i) ok &= runEpochs(r);
    auto st = r.shutdown();
    *static_cast<bool *>(raw) = ok && st.worker_starts == 3 && st.dispatches == 4 && st.shutdowns == 1;
    return nullptr;
  };
  if (pthread_create(&t0, nullptr, worker, &ok0) != 0) return false;
  if (pthread_create(&t1, nullptr, worker, &ok1) != 0) { pthread_join(t0, nullptr); return false; }
  pthread_join(t0, nullptr);
  pthread_join(t1, nullptr);
  return ok0 && ok1;
}

void driveTimers(IdrisRtShard *self) {
  uint64_t key = 0;
  IdrisRtDescriptor job{};
  while (idris_rt_shard_pull(self, &job, true)) {
    if (job.home != self->id) std::abort();
    if (job.flags & IDRIS_TASK_RESUME) {
      if (!key || !timer_committed(key)) std::abort();
      key = 0;
      if (!idris_rt_shard_publish(self, job.token, 0, self->id)) std::abort();
    } else {
      const auto arm = idris_rt_shard_arm(self, job.token);
      if (!arm || key) std::abort();
      key = begin_timer(self->rt, job.token, arm, job.input);
      if (!key || !idris_rt_shard_suspend(self, job.token, arm)) std::abort();
    }
  }
  if (key) std::abort();
}

bool timerProgress() {
  auto hooks = makeHooks();
  for (uint32_t width : {1u, 2u, 4u}) {
    const IdrisRtShardRequest req{width, width, 0, 1};
    Rt rt(idris_rt_shard_domain(&req, &hooks, nullptr, [](void *arg) -> void * {
      auto *s = idris_rt_shard_attach(arg);
      if (s && idris_rt_shard_ready(s, true)) driveTimers(s);
      return nullptr;
    }));
    if (!rt) return false;
    auto *self = idris_rt_shard_primary(rt);
    for (uint64_t ns : {1u, 100000u, 1000000u}) {
      const auto epoch = idris_rt_shard_reserve(self, width, 0, 0);
      if (!epoch) std::abort();
      std::vector<uint64_t> tokens(width);
      for (uint32_t home = 0; home < width; ++home) {
        IdrisRtDescriptor job{0, 0, ns, 0, 0, home, IDRIS_TASK_LOCAL, 0};
        tokens[home] = idris_rt_shard_submit(self, epoch, &job);
        if (!tokens[home]) std::abort();
      }
      driveTimers(self);
      for (uint32_t home = 0; home < width; ++home) {
        uint32_t status;
        uint64_t result;
        if (!idris_rt_shard_result(rt, tokens[home], &status, &result) || status != 0 || result != home)
          std::abort();
      }
      if (!idris_rt_shard_release(self, epoch)) std::abort();
    }
  }
  return true;
}

int runAllSuites() noexcept {
  struct { const char *label; bool (*fn)(); } suites[] = {
      {"shard-single-thread-fast-path", testSingleThreadFastPath},
      {"shard-persistent-reuse-10k-frames-scratch", testPersistentReuseAndFrames},
      {"shard-range-partition-exact", testExactRangePartitions},
      {"shard-mailbox-ownership-and-drain", testMailboxOwnershipAndDrain},
      {"shard-cancel-nested-and-partial-open", testCancelNestedAndPartialOpen},
  };
  if (!idris_rt_shard_physical_count() || !testAdmission() || !testRowGrant()) {
    std::fprintf(stderr, "FAIL: shard-admission-or-row-grant\n");
    return 1;
  }
  for (const auto &s : suites) {
    if (!s.fn()) { std::fprintf(stderr, "FAIL: %s\n", s.label); return 1; }
    std::printf("%s: ok\n", s.label);
  }
  if (!testShardGmpStress() || !testBarrierAndConcurrentRuntimes()) {
    std::fprintf(stderr, "FAIL: shard-gmp-barrier-concurrent-runtimes\n");
    return 1;
  }
  std::printf("shard-gmp-barrier-concurrent-runtimes: ok\n");
  if (!timerProgress()) return 1;
  std::printf("shard-owned-timers: ok\n");
  return 0;
}

} // namespace

int main() {
  int status = 1;
  idris_rt_stack_plan plan{4u * 1024u * 1024u, 64u * 1024u, 64u * 1024u};
  auto entry = [](void *arg) { *static_cast<int *>(arg) = runAllSuites(); };
  if (idris_rt_run_on_stack(entry, &status, &plan, "shard", 5) != IDRIS_RT_RAN) {
    std::fprintf(stderr, "shard: failed to initialize runtime stack\n");
    return 111;
  }
  return status;
}