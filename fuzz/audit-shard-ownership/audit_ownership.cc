// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Independent adversarial ownership, concurrency, teardown & sanitizer proof
// audit for `runtime/Shard/Shard.cc`, `runtime/Alloc/Frames.cc`,
// `runtime/Start/Threads.cc`, and `runtime/Alloc/Cells.cc` (`snmalloc`).
//
// Build modes:
//   - Default (`AUDIT_MODE_FULL_PINNED`): linked with pinned Clang 24 against
//     `libidris_rt_shard.a` + `libidris_rt_threads.a` + `libgmp.a`, entered
//     via `idris_rt_run_on_stack`.
//   - `-DAUDIT_MODE_FULL_SAN`: compiled directly from real runtime `.cc` files
//     (INCLUDING `Alloc/Cells.cc`, `Alloc/Frames.cc`, `Start/Threads.cc`,
//     `Start/Runner.cc`, `Shard/Shard.cc`, `Rc/Counting.cc`, `Big/*.cc`) under
//     ASan+UBSan or TSan.
//   - `-DAUDIT_MODE_SHIM_SAN`: compiled directly from real `Shard/Shard.cc` +
//     real `Alloc/Frames.cc` + real `Start/Threads.cc` + real `Platform/*.cc` +
//     real `End/End.cc` under ASan+UBSan or TSan, with an instrumented
//     `malloc`/`free` backing for `rt::alloc::*` so ASan redzones/quarantine
//     directly cover every `Frames.cc` chunk and exact chunk-leak accounting
//     proves `endWorker -> releaseThreadFrames()`.
#include "Shard/Shard.h"

#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include <atomic>
#include <cstddef>
#include <new>
#include <utility>
#include <vector>

#ifdef __APPLE__
#include <mach/mach.h>
#include <mach/mach_vm.h>
#endif

#if !defined(AUDIT_MODE_SHIM_SAN)
#define AUDIT_HAS_FULL_RT 1
#include "idris_rt.h"
#include "Alloc/Alloc.h"
#include "Start/Start.h"
#else
#define AUDIT_HAS_FULL_RT 0
#include "Alloc/Alloc.h"
#include "End/End.h"
#include "Platform/Platform.h"
#include "Start/Start.h"
#include "idris_rt.h"
#endif

#if defined(AUDIT_MODE_SHIM_SAN)
// ---------------------------------------------------------------------------
// Instrumented `rt::alloc::*` shim backed by `std::malloc`/`std::free` so
// ASan redzones/quarantine & TSan directly instrument EVERY `Frames.cc` chunk
// and track exact live chunk counts across `Threads.cc::endWorker` teardown.
// ---------------------------------------------------------------------------
namespace {

struct ShimAllocStats {
  std::atomic<uint64_t> total_allocs{0};
  std::atomic<uint64_t> total_frees{0};
  std::atomic<int64_t> live_blocks{0};
  std::atomic<uint64_t> double_or_unknown_frees{0};
  std::atomic<uint64_t> adopt_calls{0};
};

ShimAllocStats g_shim_stats{};

} // namespace

namespace rt::alloc {

bool initialise(size_t) noexcept { return true; }
void adoptThread() noexcept {
  g_shim_stats.adopt_calls.fetch_add(1u, std::memory_order_relaxed);
}
char *reserveFirst(size_t size) noexcept { return rt::platform::reserve(size); }

void *allocate(size_t size) {
  void *p = std::malloc(size == 0 ? 1u : size);
  if (p == nullptr) rt::end::end(rt::end::OutOfMemory{});
  g_shim_stats.total_allocs.fetch_add(1u, std::memory_order_relaxed);
  g_shim_stats.live_blocks.fetch_add(1, std::memory_order_acq_rel);
  return p;
}

void *reallocate(void *block, size_t size) {
  void *p = std::realloc(block, size == 0 ? 1u : size);
  if (p == nullptr) rt::end::end(rt::end::OutOfMemory{});
  return p;
}

size_t classSize(size_t size) {
  const size_t align = 16u;
  return (size + align - 1u) & ~(align - 1u);
}

size_t chunkBytes(size_t older, size_t bytes, size_t overhead) {
  size_t size = 0;
  if (__builtin_add_overflow(bytes, overhead, &size))
    rt::end::end(rt::end::OutOfMemory{});
  if (size < older * 2u) size = older * 2u;
  const size_t ps = rt::platform::pageSize();
  if (size < ps) size = ps;
  return classSize(size);
}

size_t bytesToEnd(const void *) { return 0; }

void release(void *block) {
  if (block == nullptr) return;
  const int64_t prev = g_shim_stats.live_blocks.fetch_sub(1, std::memory_order_acq_rel);
  if (prev <= 0) {
    g_shim_stats.double_or_unknown_frees.fetch_add(1u, std::memory_order_relaxed);
  }
  g_shim_stats.total_frees.fetch_add(1u, std::memory_order_relaxed);
  std::free(block);
}

void *newCell(size_t size) {
  auto *cell = static_cast<idris_rt_header *>(allocate(size));
  *cell = idris_rt_header{IDRIS_RT_START_COUNTED, IDRIS_RT_INFO_UNTAGGED};
  return cell;
}

void *newBlock(size_t size) { return allocate(size); }
void freeCell(void *cell) { release(cell); }
void freeCellSized(void *cell, size_t) { release(cell); }

} // namespace rt::alloc

extern "C" idris_rt_header *idris_rt_cell(int64_t size) {
  return static_cast<idris_rt_header *>(rt::alloc::newBlock(static_cast<size_t>(size)));
}

extern "C" void idris_rt_free_cell_sized(void *cell, size_t size) {
  rt::alloc::freeCellSized(cell, size);
}
#endif // AUDIT_MODE_SHIM_SAN

namespace {

constexpr uint32_t kAuditShards = 8;

uint64_t mix64(uint64_t x) noexcept {
  x = (x ^ (x >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
  x = (x ^ (x >> 27)) * UINT64_C(0x94D049BB133111EB);
  return x ^ (x >> 31);
}

bool isMsgZeroed(const IdrisRtShardMsg &m) noexcept {
  return m.tag == 0 && m.word0 == 0 && m.word1 == 0 && m.src_shard == 0 && m.flags == 0;
}

bool msgsEqual(const IdrisRtShardMsg &a, const IdrisRtShardMsg &b) noexcept {
  return a.tag == b.tag && a.word0 == b.word0 && a.word1 == b.word1 &&
         a.src_shard == b.src_shard && a.flags == b.flags;
}

// ---------------------------------------------------------------------------
// OS Resource Inspection (threads & mmap regions on Darwin)
// ---------------------------------------------------------------------------
struct OsResourceSnapshot {
  uint32_t thread_count;
  uint32_t vm_region_count;
  uint32_t shard_band_regions; // RW mappings in [256 KiB, 2 MiB], matching IdrisRtShardRuntime mmap
  bool supported;
};

OsResourceSnapshot snapshotOsResources() noexcept {
  OsResourceSnapshot snap{0, 0, 0, false};
#ifdef __APPLE__
  thread_act_array_t threads = nullptr;
  mach_msg_type_number_t tcount = 0;
  if (task_threads(mach_task_self(), &threads, &tcount) == KERN_SUCCESS) {
    snap.thread_count = static_cast<uint32_t>(tcount);
    vm_deallocate(mach_task_self(), reinterpret_cast<vm_address_t>(threads),
                  tcount * sizeof(thread_t));
    snap.supported = true;
  }
  mach_vm_address_t addr = 0;
  mach_vm_size_t size = 0;
  uint32_t regions = 0;
  uint32_t shard_band = 0;
  for (;;) {
    vm_region_basic_info_data_64_t info{};
    mach_msg_type_number_t info_cnt = VM_REGION_BASIC_INFO_COUNT_64;
    mach_port_t obj = MACH_PORT_NULL;
    kern_return_t kr = mach_vm_region(
        mach_task_self(), &addr, &size, VM_REGION_BASIC_INFO_64,
        reinterpret_cast<vm_region_info_t>(&info), &info_cnt, &obj);
    if (kr != KERN_SUCCESS) break;
    if ((info.protection & (VM_PROT_READ | VM_PROT_WRITE)) == (VM_PROT_READ | VM_PROT_WRITE)) {
      ++regions;
      if (size >= 256u * 1024u && size <= 2u * 1024u * 1024u) {
        ++shard_band;
      }
    }
    if (size == 0 || addr > UINT64_MAX - size) break;
    addr += size;
  }
  snap.vm_region_count = regions;
  snap.shard_band_regions = shard_band;
#endif
  return snap;
}

OsResourceSnapshot settledOsSnapshot(uint32_t expected_max_threads) noexcept {
  OsResourceSnapshot s = snapshotOsResources();
  for (int retry = 0; s.supported && s.thread_count > expected_max_threads && retry < 40; ++retry) {
    usleep(2500);
    s = snapshotOsResources();
  }
  return s;
}

// ---------------------------------------------------------------------------
// Instrumented Linear Ownership Token & Per-Round Exact Conservation Registry
// ---------------------------------------------------------------------------
enum class DestroyOrigin : uint8_t {
  Receiver,
  RejectedSender,
  ShutdownDrop,
};

struct OwnedToken {
  uint64_t id;
  uint64_t magic;
  uint32_t origin_shard;
  uint32_t flags_stamp;
  std::atomic<int> live_count;
};

struct TokenRegistry {
  std::atomic<uint64_t> next_id{0};
  std::atomic<uint64_t> received_destroyed{0};
  std::atomic<uint64_t> rejected_destroyed{0};
  std::atomic<uint64_t> shutdown_destroyed{0};
  std::atomic<uint64_t> errors{0};
  std::vector<std::atomic<uint32_t>> destroy_counts;

  explicit TokenRegistry(size_t max_tokens) : destroy_counts(max_tokens) {
    for (auto &c : destroy_counts) c.store(0u, std::memory_order_relaxed);
  }

  OwnedToken *createToken(uint32_t origin_shard, uint32_t flags_stamp) noexcept {
    const uint64_t id = next_id.fetch_add(1u, std::memory_order_relaxed);
    if (id >= destroy_counts.size()) {
      errors.fetch_add(1u, std::memory_order_relaxed);
      return nullptr;
    }
    auto *tok = new OwnedToken{
        id,
        mix64(id ^ (static_cast<uint64_t>(origin_shard) << 40) ^ UINT64_C(0xA5A55A5AF0F00F0F)),
        origin_shard,
        flags_stamp,
        {1},
    };
    return tok;
  }

  IdrisRtShardMsg packToken(OwnedToken *tok) noexcept {
    return IdrisRtShardMsg{
        tok->id,
        reinterpret_cast<uint64_t>(tok),
        tok->magic,
        tok->origin_shard,
        tok->flags_stamp,
    };
  }

  void destroyToken(const IdrisRtShardMsg &msg, DestroyOrigin origin) noexcept {
    auto *tok = reinterpret_cast<OwnedToken *>(msg.word0);
    if (tok == nullptr) {
      errors.fetch_add(1u, std::memory_order_relaxed);
      return;
    }
    if (tok->id != msg.tag || tok->magic != msg.word1 ||
        tok->origin_shard != msg.src_shard || tok->flags_stamp != msg.flags) {
      errors.fetch_add(1u, std::memory_order_relaxed);
    }
    const int prev_live = tok->live_count.fetch_sub(1, std::memory_order_acq_rel);
    if (prev_live != 1) {
      // Double-free or invalid lifecycle transition!
      errors.fetch_add(1u, std::memory_order_relaxed);
    }
    if (tok->id < destroy_counts.size()) {
      const uint32_t prev_cnt =
          destroy_counts[tok->id].fetch_add(1u, std::memory_order_acq_rel);
      if (prev_cnt != 0u) {
        errors.fetch_add(1u, std::memory_order_relaxed);
      }
    } else {
      errors.fetch_add(1u, std::memory_order_relaxed);
    }
    switch (origin) {
      case DestroyOrigin::Receiver:
        received_destroyed.fetch_add(1u, std::memory_order_relaxed);
        break;
      case DestroyOrigin::RejectedSender:
        rejected_destroyed.fetch_add(1u, std::memory_order_relaxed);
        break;
      case DestroyOrigin::ShutdownDrop:
        shutdown_destroyed.fetch_add(1u, std::memory_order_relaxed);
        break;
    }
    // Overwrite before delete so any stale read sees poison immediately (and ASan quarantines).
    tok->magic = UINT64_C(0xDEADDEADDEADDEAD);
    delete tok;
  }

  bool verifyConservation(const char *label) const noexcept {
    const uint64_t created = next_id.load(std::memory_order_acquire);
    const uint64_t recv = received_destroyed.load(std::memory_order_acquire);
    const uint64_t rej = rejected_destroyed.load(std::memory_order_acquire);
    const uint64_t shut = shutdown_destroyed.load(std::memory_order_acquire);
    const uint64_t errs = errors.load(std::memory_order_acquire);
    if (errs != 0) {
      std::fprintf(stderr, "FAIL [%s]: token registry recorded %llu errors\n",
                   label, static_cast<unsigned long long>(errs));
      return false;
    }
    if (recv + rej + shut != created) {
      std::fprintf(stderr,
                   "FAIL [%s]: conservation mismatch created=%llu != recv=%llu + rej=%llu + shut=%llu\n",
                   label,
                   static_cast<unsigned long long>(created),
                   static_cast<unsigned long long>(recv),
                   static_cast<unsigned long long>(rej),
                   static_cast<unsigned long long>(shut));
      return false;
    }
    uint64_t leaks = 0;
    uint64_t doubles = 0;
    for (uint64_t id = 0; id < created; ++id) {
      const uint32_t c = destroy_counts[id].load(std::memory_order_acquire);
      if (c == 0u) ++leaks;
      else if (c > 1u) ++doubles;
    }
    if (leaks != 0 || doubles != 0) {
      std::fprintf(stderr, "FAIL [%s]: created=%llu leaks=%llu double_frees=%llu\n",
                   label,
                   static_cast<unsigned long long>(created),
                   static_cast<unsigned long long>(leaks),
                   static_cast<unsigned long long>(doubles));
      return false;
    }
    return true;
  }
};

void dropOwnedToken(IdrisRtShardMsg *msg, void *raw_ctx) noexcept {
  auto *reg = static_cast<TokenRegistry *>(raw_ctx);
  reg->destroyToken(*msg, DestroyOrigin::ShutdownDrop);
}

// Track actual `start_thread` invocations alongside real `idris_rt_start_thread`.
std::atomic<uint64_t> g_start_thread_calls{0};

void auditStartThread() noexcept {
  g_start_thread_calls.fetch_add(1u, std::memory_order_relaxed);
  idris_rt_start_thread();
}

IdrisRtShardHooks makeAuditHooks(size_t scratch_bytes = 64u * 1024u,
                                 IdrisRtShardCreateThreadFn create_fn = nullptr) noexcept {
  return IdrisRtShardHooks{
      auditStartThread,
      idris_rt_thread_stack_bytes,
      scratch_bytes,
      create_fn,
  };
}

// ===========================================================================
// SUITE 1: Exact Linear Ownership Lifecycle (`try_send` / `recv` / `shutdown`)
//          + Real `idris_rt_big` & `idris_rt_cell` Cross-Shard Ownership!
// ===========================================================================
struct Suite1Ctx {
  TokenRegistry *reg;
  std::atomic<uint64_t> errors{0};
};

void suite1LifecycleWork(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<Suite1Ctx *>(raw);
  TokenRegistry &reg = *ctx->reg;

  // Phase A (shard 0): exact full-queue backpressure & `*msg` preservation vs zeroing.
  if (self->id == 0) {
    uint32_t accepted = 0;
    uint32_t rejected = 0;
    for (uint32_t i = 0; i < 320; ++i) {
      OwnedToken *tok = reg.createToken(self->id, 0x10u);
      IdrisRtShardMsg m = reg.packToken(tok);
      const IdrisRtShardMsg snapshot = m;
      if (idris_rt_shard_try_send(self->rt, 0, &m)) {
        if (!isMsgZeroed(m)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
        ++accepted;
      } else {
        if (!msgsEqual(m, snapshot)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
        reg.destroyToken(m, DestroyOrigin::RejectedSender);
        ++rejected;
      }
    }
    if (accepted != 256u || rejected != 64u) {
      ctx->errors.fetch_add(1u, std::memory_order_relaxed);
    }

    // Out-of-bounds dst_shard rejection must leave `*msg` untouched.
    {
      OwnedToken *tok = reg.createToken(self->id, 0x11u);
      IdrisRtShardMsg m = reg.packToken(tok);
      const IdrisRtShardMsg snapshot = m;
      if (idris_rt_shard_try_send(self->rt, self->count + 5u, &m)) {
        ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      } else {
        if (!msgsEqual(m, snapshot)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
        reg.destroyToken(m, DestroyOrigin::RejectedSender);
      }
    }

    // Drain all 256 accepted messages in FIFO order and verify intact payload.
    uint32_t drained = 0;
    IdrisRtShardMsg in{};
    while (idris_rt_shard_try_recv(self, &in)) {
      reg.destroyToken(in, DestroyOrigin::Receiver);
      ++drained;
    }
    if (drained != 256u) ctx->errors.fetch_add(1u, std::memory_order_relaxed);

    // Phase B: Cancelled runtime rejection leaves `*msg` 100% untouched.
    idris_rt_shard_cancel(self->rt);
    if (!idris_rt_shard_is_cancelled(self->rt)) {
      ctx->errors.fetch_add(1u, std::memory_order_relaxed);
    }
    for (uint32_t i = 0; i < 64; ++i) {
      OwnedToken *tok = reg.createToken(self->id, 0x20u);
      IdrisRtShardMsg m = reg.packToken(tok);
      const IdrisRtShardMsg snapshot = m;
      if (idris_rt_shard_try_send(self->rt, 0, &m)) {
        ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      } else {
        if (!msgsEqual(m, snapshot)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
        reg.destroyToken(m, DestroyOrigin::RejectedSender);
      }
    }
    idris_rt_shard_reset_cancel(self->rt);
    if (idris_rt_shard_is_cancelled(self->rt)) {
      ctx->errors.fetch_add(1u, std::memory_order_relaxed);
    }
  }
  idris_rt_shard_barrier(self);

  // Phase C: Cross-shard transfer followed by unread messages left for shutdown!
  // Each shard sends 32 tokens to `(self->id + 1) % count`, receives 16 of them,
  // and deliberately leaves 16 unread in every shard's inbox for `shutdown`.
  const uint32_t dst = (self->id + 1u) % self->count;
  for (uint32_t k = 0; k < 32u; ++k) {
    OwnedToken *tok = reg.createToken(self->id, 0x30u + k);
    IdrisRtShardMsg m = reg.packToken(tok);
    const IdrisRtShardMsg snapshot = m;
    if (idris_rt_shard_try_send(self->rt, dst, &m)) {
      if (!isMsgZeroed(m)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
    } else {
      if (!msgsEqual(m, snapshot)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      reg.destroyToken(m, DestroyOrigin::RejectedSender);
    }
  }
  idris_rt_shard_barrier(self);
  for (uint32_t k = 0; k < 16u; ++k) {
    IdrisRtShardMsg in{};
    if (!idris_rt_shard_recv_wait(self, &in)) {
      ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      break;
    }
    reg.destroyToken(in, DestroyOrigin::Receiver);
  }
  idris_rt_shard_barrier(self);
}

// High-volume unread-at-shutdown saturation (20 rounds * 8 shards * 256 = 40,960 tokens!)
void suite1UnreadFloodWork(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<Suite1Ctx *>(raw);
  TokenRegistry &reg = *ctx->reg;
  // Every shard fills its own inbox (256 slots) + attempts 16 overflow sends.
  uint32_t sent = 0;
  uint32_t rej = 0;
  for (uint32_t i = 0; i < 272u; ++i) {
    OwnedToken *tok = reg.createToken(self->id, 0x40u);
    IdrisRtShardMsg m = reg.packToken(tok);
    const IdrisRtShardMsg snap = m;
    if (idris_rt_shard_try_send(self->rt, self->id, &m)) {
      if (!isMsgZeroed(m)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      ++sent;
    } else {
      if (!msgsEqual(m, snap)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      reg.destroyToken(m, DestroyOrigin::RejectedSender);
      ++rej;
    }
  }
  if (sent != 256u || rej != 16u) {
    ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  }
}

#if AUDIT_HAS_FULL_RT
// Real `snmalloc` counted `idris_rt_big` + `idris_rt_cell` cross-shard transfer!
struct BigCellPayload {
  idris_rt_header hdr;
  uint64_t seq;
  uint64_t magic;
  uint64_t origin;
  uint64_t pad;
};
static_assert(sizeof(BigCellPayload) == 40, "BigCellPayload size");

struct RealRtTransferCtx {
  std::atomic<uint64_t> sent_pairs{0};
  std::atomic<uint64_t> recv_pairs{0};
  std::atomic<uint64_t> shut_pairs{0};
  std::atomic<uint64_t> errors{0};
};

void destroyRealBigAndCell(const IdrisRtShardMsg &m, RealRtTransferCtx *ctx, bool is_shut) noexcept {
  const idris_rt_big big = static_cast<idris_rt_big>(m.word0);
  auto *cell = reinterpret_cast<BigCellPayload *>(m.word1);
  if (idris_rt_word_is_small(big) || cell == nullptr) {
    ctx->errors.fetch_add(1u, std::memory_order_relaxed);
    return;
  }
  // Verify exact arithmetic value: `(2^63 + seq)^2` computed independently on receiver!
  const uint64_t seq = m.tag;
  const idris_rt_big base = idris_rt_big_from_int_u((UINT64_C(1) << 63) + seq);
  const idris_rt_big expected = idris_rt_big_mul(base, base);
  if (idris_rt_big_cmp(big, expected) != 0) {
    ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  }
  if (cell->seq != seq || cell->magic != mix64(seq ^ UINT64_C(0xC0FFEE1234)) ||
      cell->origin != m.src_shard) {
    ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  }
  if (idris_rt_last_big(expected)) idris_rt_free_token(reinterpret_cast<idris_rt_header *>(expected));
  if (idris_rt_last_big(base)) idris_rt_free_token(reinterpret_cast<idris_rt_header *>(base));
  // Destroy transferred `idris_rt_big` and `idris_rt_cell` on the RECEIVING/SHUTDOWN thread!
  if (!idris_rt_last_big(big)) {
    ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  } else {
    idris_rt_free_token(reinterpret_cast<idris_rt_header *>(big));
  }
  if (!idris_rt_last_cell(&cell->hdr)) {
    ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  } else {
    idris_rt_free_sized(&cell->hdr, static_cast<int64_t>(sizeof(BigCellPayload)));
  }
  if (is_shut) ctx->shut_pairs.fetch_add(1u, std::memory_order_relaxed);
  else ctx->recv_pairs.fetch_add(1u, std::memory_order_relaxed);
}

void dropRealBigAndCell(IdrisRtShardMsg *msg, void *raw_ctx) noexcept {
  destroyRealBigAndCell(*msg, static_cast<RealRtTransferCtx *>(raw_ctx), true);
}

void realRtTransferWork(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<RealRtTransferCtx *>(raw);
  const uint32_t dst = (self->id + 3u) % self->count;
  constexpr uint32_t kPerShard = 48u;
  constexpr uint32_t kConsume = 32u; // Leave 16 per shard (=128 total) unread for shutdown!
  for (uint32_t k = 0; k < kPerShard; ++k) {
    const uint64_t seq = static_cast<uint64_t>(self->id) * 1000u + k;
    const idris_rt_big base = idris_rt_big_from_int_u((UINT64_C(1) << 63) + seq);
    const idris_rt_big sq = idris_rt_big_mul(base, base); // Guaranteed heap-allocated bignum!
    if (idris_rt_last_big(base)) idris_rt_free_token(reinterpret_cast<idris_rt_header *>(base));

    auto *cell = reinterpret_cast<BigCellPayload *>(
        idris_rt_cell(static_cast<int64_t>(sizeof(BigCellPayload))));
    cell->hdr = idris_rt_header{IDRIS_RT_START_COUNTED, IDRIS_RT_INFO_UNTAGGED};
    cell->seq = seq;
    cell->magic = mix64(seq ^ UINT64_C(0xC0FFEE1234));
    cell->origin = self->id;
    cell->pad = 0;

    IdrisRtShardMsg m{
        seq,
        static_cast<uint64_t>(sq),
        reinterpret_cast<uint64_t>(cell),
        self->id,
        0x77u,
    };
    if (!idris_rt_shard_try_send(self->rt, dst, &m) || !isMsgZeroed(m)) {
      ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      destroyRealBigAndCell(m, ctx, false);
    } else {
      ctx->sent_pairs.fetch_add(1u, std::memory_order_relaxed);
    }
  }
  idris_rt_shard_barrier(self);
  for (uint32_t k = 0; k < kConsume; ++k) {
    IdrisRtShardMsg in{};
    if (!idris_rt_shard_recv_wait(self, &in)) {
      ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      break;
    }
    destroyRealBigAndCell(in, ctx, false);
  }
  idris_rt_shard_barrier(self);
}
#endif // AUDIT_HAS_FULL_RT

bool testSuite1LinearOwnership() noexcept {
  // 1a. Lifecycle (full queue, OOB, cancel/reset, cross-shard recv + unread shutdown)
  {
    TokenRegistry reg(4096);
    Suite1Ctx ctx{&reg, {0}};
    const IdrisRtShardHooks hooks = makeAuditHooks();
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kAuditShards, &hooks);
    if (rt == nullptr) return false;
    idris_rt_shard_dispatch(rt, suite1LifecycleWork, &ctx);
    IdrisRtShardStats stats{};
    idris_rt_shard_shutdown_with_stats(rt, dropOwnedToken, &reg, &stats);
    if (ctx.errors.load() != 0) {
      std::fprintf(stderr, "FAIL [suite1-lifecycle]: worker errors=%llu\n",
                   static_cast<unsigned long long>(ctx.errors.load()));
      return false;
    }
    if (!reg.verifyConservation("suite1-lifecycle")) return false;
    const uint64_t want_shut = kAuditShards * 16u;
    if (stats.messages_destroyed_on_shutdown != want_shut ||
        stats.messages_sent != reg.received_destroyed.load() + reg.shutdown_destroyed.load() ||
        stats.messages_rejected != reg.rejected_destroyed.load() ||
        stats.shutdowns != 1u || stats.worker_starts != kAuditShards - 1u) {
      std::fprintf(stderr, "FAIL [suite1-lifecycle]: stats mismatch shut=%llu want=%llu\n",
                   static_cast<unsigned long long>(stats.messages_destroyed_on_shutdown),
                   static_cast<unsigned long long>(want_shut));
      return false;
    }
  }

  // 1b. High-volume unread-at-shutdown saturation (20 rounds * 8 * 256 = 40,960 unread tokens!)
  {
    constexpr uint32_t kRounds = 20u;
    uint64_t total_unread = 0;
    uint64_t total_rejected = 0;
    for (uint32_t r = 0; r < kRounds; ++r) {
      TokenRegistry reg(kAuditShards * 300u);
      Suite1Ctx ctx{&reg, {0}};
      const IdrisRtShardHooks hooks = makeAuditHooks();
      IdrisRtShardRuntime *rt = idris_rt_shard_open(kAuditShards, &hooks);
      if (rt == nullptr) return false;
      idris_rt_shard_dispatch(rt, suite1UnreadFloodWork, &ctx);
      IdrisRtShardStats stats{};
      idris_rt_shard_shutdown_with_stats(rt, dropOwnedToken, &reg, &stats);
      if (ctx.errors.load() != 0 || !reg.verifyConservation("suite1-unread-flood") ||
          stats.messages_destroyed_on_shutdown != kAuditShards * 256u ||
          stats.messages_rejected != kAuditShards * 16u) {
        std::fprintf(stderr, "FAIL [suite1-unread-flood] round=%u\n", r);
        return false;
      }
      total_unread += stats.messages_destroyed_on_shutdown;
      total_rejected += stats.messages_rejected;
    }
    std::printf("suite1-unread-flood: ok (rounds=%u unread_destroyed=%llu rejected_destroyed=%llu)\n",
                kRounds,
                static_cast<unsigned long long>(total_unread),
                static_cast<unsigned long long>(total_rejected));
  }

#if AUDIT_HAS_FULL_RT
  // 1c. Real counted `idris_rt_big` + `idris_rt_cell` on `snmalloc` across shards & shutdown!
  {
    RealRtTransferCtx rctx{};
    const IdrisRtShardHooks hooks = makeAuditHooks();
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kAuditShards, &hooks);
    if (rt == nullptr) return false;
    idris_rt_shard_dispatch(rt, realRtTransferWork, &rctx);
    IdrisRtShardStats stats{};
    idris_rt_shard_shutdown_with_stats(rt, dropRealBigAndCell, &rctx, &stats);
    const uint64_t want_sent = kAuditShards * 48u;
    const uint64_t want_recv = kAuditShards * 32u;
    const uint64_t want_shut = kAuditShards * 16u;
    if (rctx.errors.load() != 0 || rctx.sent_pairs.load() != want_sent ||
        rctx.recv_pairs.load() != want_recv || rctx.shut_pairs.load() != want_shut ||
        stats.messages_destroyed_on_shutdown != want_shut) {
      std::fprintf(stderr,
                   "FAIL [suite1-real-snmalloc-big-cell]: errs=%llu sent=%llu recv=%llu shut=%llu\n",
                   static_cast<unsigned long long>(rctx.errors.load()),
                   static_cast<unsigned long long>(rctx.sent_pairs.load()),
                   static_cast<unsigned long long>(rctx.recv_pairs.load()),
                   static_cast<unsigned long long>(rctx.shut_pairs.load()));
      return false;
    }
    std::printf("suite1-real-snmalloc-big-cell: ok (sent=%llu recv=%llu shutdown_dropped=%llu)\n",
                static_cast<unsigned long long>(want_sent),
                static_cast<unsigned long long>(want_recv),
                static_cast<unsigned long long>(want_shut));
  }
#endif
  return true;
}

// ===========================================================================
// SUITE 2: Adversarial Race — 6 Producer Shards + 2 Consumer Shards Hammering
//          `try_send` / `try_recv` / `recv_wait` While Concurrent Controller
//          Toggles `cancel`/`reset_cancel` AND Triggers `shutdown` Mid-Burst!
// ===========================================================================
struct RaceBurstCtx {
  IdrisRtShardRuntime *rt;
  TokenRegistry *reg;
  std::atomic<bool> burst_started{false};
  std::atomic<bool> stop_burst{false};
  std::atomic<uint64_t> errors{0};
  uint32_t msgs_per_producer;
};

void raceBurstWork(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<RaceBurstCtx *>(raw);
  TokenRegistry &reg = *ctx->reg;
  ctx->burst_started.store(true, std::memory_order_release);

  if (self->id >= 2u) {
    // 6 aggressive producer shards hammering inboxes 0 and 1!
    for (uint32_t k = 0; k < ctx->msgs_per_producer; ++k) {
      if (ctx->stop_burst.load(std::memory_order_acquire)) break;
      const uint32_t dst = (k + self->id) & 1u;
      OwnedToken *tok = reg.createToken(self->id, k);
      IdrisRtShardMsg m = reg.packToken(tok);
      const IdrisRtShardMsg snapshot = m;
      if (idris_rt_shard_try_send(self->rt, dst, &m)) {
        if (!isMsgZeroed(m)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      } else {
        if (!msgsEqual(m, snapshot)) ctx->errors.fetch_add(1u, std::memory_order_relaxed);
        reg.destroyToken(m, DestroyOrigin::RejectedSender);
      }
      if ((k & 31u) == 0u) sched_yield();
    }
  } else {
    // 2 consumer shards alternating `try_recv` and `recv_wait` until cancelled/stopped!
    uint32_t spins = 0;
    while (!ctx->stop_burst.load(std::memory_order_acquire)) {
      IdrisRtShardMsg in{};
      if ((spins & 7u) == 0u) {
        if (idris_rt_shard_recv_wait(self, &in)) {
          reg.destroyToken(in, DestroyOrigin::Receiver);
        } else if (ctx->stop_burst.load(std::memory_order_acquire)) {
          break;
        }
      } else {
        if (idris_rt_shard_try_recv(self, &in)) {
          reg.destroyToken(in, DestroyOrigin::Receiver);
        } else {
          sched_yield();
        }
      }
      ++spins;
    }
    // Deliberately do NOT fully drain on exit — leave unread messages for `shutdown`!
  }
}

struct ShutdownThreadArg {
  RaceBurstCtx *burst;
  IdrisRtShardRuntime *rt;
  TokenRegistry *reg;
  IdrisRtShardStats stats;
};

void *shutdownThreadMain(void *raw) noexcept {
  auto *arg = static_cast<ShutdownThreadArg *>(raw);
  // Wait until `idris_rt_shard_dispatch` is actively running (`dispatch_active == true`)
  // so `shutdown` ALWAYS races mid-burst and never unmaps `rt` before `dispatch` starts!
  while (!arg->burst->burst_started.load(std::memory_order_acquire)) sched_yield();
  idris_rt_shard_shutdown_with_stats(arg->rt, dropOwnedToken, arg->reg, &arg->stats);
  return nullptr;
}

void *cancelStormThreadMain(void *raw) noexcept {
  auto *ctx = static_cast<RaceBurstCtx *>(raw);
  while (!ctx->burst_started.load(std::memory_order_acquire)) sched_yield();
  for (uint32_t pulse = 0; pulse < 6u; ++pulse) {
    idris_rt_shard_cancel(ctx->rt);
    sched_yield();
    idris_rt_shard_reset_cancel(ctx->rt);
    sched_yield();
  }
  // Fire final `cancel` BEFORE publishing `stop_burst = true` so this thread never
  // touches `ctx->rt` after workers are allowed to exit `dispatch` (allowing `shutdown` to unmap).
  idris_rt_shard_cancel(ctx->rt);
  ctx->stop_burst.store(true, std::memory_order_release);
  return nullptr;
}

bool testSuite2AdversarialCancelShutdownRace() noexcept {
#if defined(__SANITIZE_THREAD__)
  constexpr uint32_t kRounds = 120u;
  constexpr uint32_t kMsgsPerProd = 128u;
#elif defined(__has_feature)
#if __has_feature(thread_sanitizer)
  constexpr uint32_t kRounds = 120u;
  constexpr uint32_t kMsgsPerProd = 128u;
#else
  constexpr uint32_t kRounds = 200u;
  constexpr uint32_t kMsgsPerProd = 192u;
#endif
#else
  constexpr uint32_t kRounds = 200u;
  constexpr uint32_t kMsgsPerProd = 192u;
#endif

  uint64_t grand_created = 0;
  uint64_t grand_recv = 0;
  uint64_t grand_rej = 0;
  uint64_t grand_shut = 0;

  for (uint32_t r = 0; r < kRounds; ++r) {
    TokenRegistry reg(static_cast<size_t>(kAuditShards) * kMsgsPerProd + 64u);
    const IdrisRtShardHooks hooks = makeAuditHooks();
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kAuditShards, &hooks);
    if (rt == nullptr) {
      std::fprintf(stderr, "FAIL [suite2-race]: open failed at round %u\n", r);
      return false;
    }

    RaceBurstCtx ctx{rt, &reg, {false}, {false}, {0}, kMsgsPerProd};
    ShutdownThreadArg shut_arg{&ctx, rt, &reg, IdrisRtShardStats{}};

    pthread_t cancel_thr{};
    pthread_t shut_thr{};
    if (pthread_create(&cancel_thr, nullptr, cancelStormThreadMain, &ctx) != 0) return false;

    // Launch `shutdown` concurrently mid-burst on a separate thread!
    if (pthread_create(&shut_thr, nullptr, shutdownThreadMain, &shut_arg) != 0) {
      pthread_join(cancel_thr, nullptr);
      return false;
    }

    // Dispatch runs on main thread while cancel storm & shutdown race concurrently!
    idris_rt_shard_dispatch(rt, raceBurstWork, &ctx);

    pthread_join(cancel_thr, nullptr);
    pthread_join(shut_thr, nullptr);

    if (ctx.errors.load() != 0) {
      std::fprintf(stderr, "FAIL [suite2-race]: round=%u errors=%llu\n",
                   r, static_cast<unsigned long long>(ctx.errors.load()));
      return false;
    }
    if (!reg.verifyConservation("suite2-race")) {
      std::fprintf(stderr, "FAIL [suite2-race]: conservation failed at round=%u\n", r);
      return false;
    }
    const uint64_t recv = reg.received_destroyed.load();
    const uint64_t rej = reg.rejected_destroyed.load();
    const uint64_t shut = reg.shutdown_destroyed.load();
    if (shut_arg.stats.messages_sent != recv + shut ||
        shut_arg.stats.messages_rejected != rej ||
        shut_arg.stats.messages_destroyed_on_shutdown != shut ||
        shut_arg.stats.shutdowns != 1u ||
        shut_arg.stats.worker_starts != kAuditShards - 1u) {
      std::fprintf(stderr,
                   "FAIL [suite2-race]: round=%u stats mismatch sent=%llu(%llu) rej=%llu(%llu) shut=%llu(%llu)\n",
                   r,
                   static_cast<unsigned long long>(shut_arg.stats.messages_sent),
                   static_cast<unsigned long long>(recv + shut),
                   static_cast<unsigned long long>(shut_arg.stats.messages_rejected),
                   static_cast<unsigned long long>(rej),
                   static_cast<unsigned long long>(shut_arg.stats.messages_destroyed_on_shutdown),
                   static_cast<unsigned long long>(shut));
      return false;
    }
    grand_created += reg.next_id.load();
    grand_recv += recv;
    grand_rej += rej;
    grand_shut += shut;
  }

  std::printf(
      "suite2-cancel-shutdown-race: ok (rounds=%u created=%llu recv=%llu rej=%llu shut_dropped=%llu)\n",
      kRounds,
      static_cast<unsigned long long>(grand_created),
      static_cast<unsigned long long>(grand_recv),
      static_cast<unsigned long long>(grand_rej),
      static_cast<unsigned long long>(grand_shut));
  return true;
}

// ===========================================================================
// SUITE 3A: Nested Dispatch (Depth 1, 2, 3) + Sibling Mailboxes + Barriers +
//           Frames + Scratch Isolation + 0 Extra Threads Spawned
// ===========================================================================
struct NestedStressCtx {
  TokenRegistry *reg;
  std::atomic<uint64_t> depth1_runs{0};
  std::atomic<uint64_t> depth2_runs{0};
  std::atomic<uint64_t> depth3_runs{0};
  std::atomic<uint64_t> errors{0};
};

struct Depth3Arg {
  NestedStressCtx *ctx;
  uint32_t host_shard;
  uint64_t expected_items;
  uint64_t covered_sum;
};

void nestedDepth3Range(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) noexcept {
  auto *arg = static_cast<Depth3Arg *>(raw);
  if (self->count != 1u || self->id != 0u || begin != 0u || end != arg->expected_items) {
    arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  }
  // Nested barrier must be an instant no-op (zero deadlock!).
  idris_rt_shard_barrier(self);
  // Scratch allocation inside depth 3 must not clobber parent depths.
  auto *buf = static_cast<uint64_t *>(idris_rt_shard_scratch_alloc(self, 128u, 16u));
  if (buf == nullptr) {
    arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  } else {
    for (uint32_t i = 0; i < 16u; ++i) buf[i] = UINT64_C(0x33330000) | (arg->host_shard << 8) | i;
    idris_rt_shard_scratch_reset(self);
  }
  // Multi-frame push/pop inside depth 3 (`Frames.cc`).
  char *f = idris_rt_frame_push(256);
  std::memset(f, 0x3C, 256);
  for (uint64_t i = begin; i < end; ++i) arg->covered_sum += i;
  idris_rt_frame_pop(256);
  arg->ctx->depth3_runs.fetch_add(1u, std::memory_order_relaxed);
}

struct Depth2Arg {
  NestedStressCtx *ctx;
  uint32_t host_shard;
};

void nestedDepth2Shard(IdrisRtShard *self, void *raw) noexcept {
  auto *arg = static_cast<Depth2Arg *>(raw);
  if (self->count != 1u || self->id != 0u) {
    arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  }
  auto *p2 = static_cast<uint64_t *>(idris_rt_shard_scratch_alloc(self, 256u, 32u));
  if (p2 == nullptr) {
    arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
    return;
  }
  for (uint32_t i = 0; i < 32u; ++i) p2[i] = UINT64_C(0x22220000) ^ (arg->host_shard * 97u + i);

  // Recurse to depth 3 (`dispatch_range`)!
  const uint64_t items = 64u + arg->host_shard;
  Depth3Arg d3{arg->ctx, arg->host_shard, items, 0};
  idris_rt_shard_dispatch_range(self->rt, items, nestedDepth3Range, &d3);
  if (d3.covered_sum != (items * (items - 1u)) / 2u) {
    arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  }

  // Verify depth 3 did NOT clobber depth 2's scratch buffer!
  for (uint32_t i = 0; i < 32u; ++i) {
    if (p2[i] != (UINT64_C(0x22220000) ^ (arg->host_shard * 97u + i))) {
      arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      break;
    }
  }
  idris_rt_shard_barrier(self);
  arg->ctx->depth2_runs.fetch_add(1u, std::memory_order_relaxed);
}

struct Depth1Arg {
  NestedStressCtx *ctx;
  uint32_t host_shard;
};

void nestedDepth1Range(IdrisRtShard *self, uint64_t begin, uint64_t end, void *raw) noexcept {
  auto *arg = static_cast<Depth1Arg *>(raw);
  if (self->count != 1u || self->id != 0u || begin != 0u || end != 32u) {
    arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
  }
  auto *p1 = static_cast<uint64_t *>(idris_rt_shard_scratch_alloc(self, 512u, 64u));
  if (p1 == nullptr) {
    arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
    return;
  }
  for (uint32_t i = 0; i < 64u; ++i) p1[i] = UINT64_C(0x11110000) ^ (arg->host_shard * 31u + i);

  // Send a message to a sibling shard from inside nested depth 1!
  const uint32_t sibling = (arg->host_shard + 1u) % kAuditShards;
  OwnedToken *tok = arg->ctx->reg->createToken(arg->host_shard, 0xD1u);
  IdrisRtShardMsg m = arg->ctx->reg->packToken(tok);
  if (!idris_rt_shard_try_send(self->rt, sibling, &m) || !isMsgZeroed(m)) {
    arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
    arg->ctx->reg->destroyToken(m, DestroyOrigin::RejectedSender);
  }

  // Recurse to depth 2 (`dispatch`)!
  Depth2Arg d2{arg->ctx, arg->host_shard};
  idris_rt_shard_dispatch(self->rt, nestedDepth2Shard, &d2);

  // Verify depth 1's scratch buffer is completely intact!
  for (uint32_t i = 0; i < 64u; ++i) {
    if (p1[i] != (UINT64_C(0x11110000) ^ (arg->host_shard * 31u + i))) {
      arg->ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      break;
    }
  }
  // Verify `try_recv` from nested context reads the hosting shard's own inbox safely!
  IdrisRtShardMsg maybe{};
  if (idris_rt_shard_try_recv(self, &maybe)) {
    arg->ctx->reg->destroyToken(maybe, DestroyOrigin::Receiver);
  }
  arg->ctx->depth1_runs.fetch_add(1u, std::memory_order_relaxed);
}

void nestedTopLevelWork(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<NestedStressCtx *>(raw);
  for (uint32_t wave = 0; wave < 4u; ++wave) {
    idris_rt_shard_scratch_reset(self);
    auto *p0 = static_cast<uint64_t *>(idris_rt_shard_scratch_alloc(self, 1024u, 64u));
    if (p0 == nullptr) {
      ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      return;
    }
    for (uint32_t i = 0; i < 128u; ++i) p0[i] = mix64((self->id << 16) ^ (wave << 8) ^ i);

    Depth1Arg d1{ctx, self->id};
    idris_rt_shard_dispatch_range(self->rt, 32u, nestedDepth1Range, &d1);

    // Top-level barrier across all 8 shards!
    idris_rt_shard_barrier(self);

    // Drain any sibling messages arrived in our inbox during this wave.
    IdrisRtShardMsg in{};
    while (idris_rt_shard_try_recv(self, &in)) {
      ctx->reg->destroyToken(in, DestroyOrigin::Receiver);
    }

    // Verify top-level scratch buffer was never corrupted by depths 1..3!
    for (uint32_t i = 0; i < 128u; ++i) {
      if (p0[i] != mix64((self->id << 16) ^ (wave << 8) ^ i)) {
        ctx->errors.fetch_add(1u, std::memory_order_relaxed);
        break;
      }
    }
    idris_rt_shard_barrier(self);
  }
}

bool testSuite3aNestedDispatch() noexcept {
  TokenRegistry reg(1024);
  NestedStressCtx ctx{&reg, {0}, {0}, {0}, {0}};
  const uint64_t starts_before = g_start_thread_calls.load(std::memory_order_acquire);
  const IdrisRtShardHooks hooks = makeAuditHooks(64u * 1024u);
  IdrisRtShardRuntime *rt = idris_rt_shard_open(kAuditShards, &hooks);
  if (rt == nullptr) return false;
  idris_rt_shard_dispatch(rt, nestedTopLevelWork, &ctx);
  IdrisRtShardStats stats{};
  idris_rt_shard_shutdown_with_stats(rt, dropOwnedToken, &reg, &stats);
  const uint64_t starts_delta = g_start_thread_calls.load(std::memory_order_acquire) - starts_before;

  const uint64_t want_nested = static_cast<uint64_t>(kAuditShards) * 4u;
  if (ctx.errors.load() != 0 ||
      ctx.depth1_runs.load() != want_nested ||
      ctx.depth2_runs.load() != want_nested ||
      ctx.depth3_runs.load() != want_nested ||
      stats.worker_starts != kAuditShards - 1u ||
      starts_delta != kAuditShards - 1u ||
      !reg.verifyConservation("suite3a-nested-dispatch")) {
    std::fprintf(stderr,
                 "FAIL [suite3a-nested-dispatch]: errs=%llu d1=%llu d2=%llu d3=%llu starts=%llu/%llu\n",
                 static_cast<unsigned long long>(ctx.errors.load()),
                 static_cast<unsigned long long>(ctx.depth1_runs.load()),
                 static_cast<unsigned long long>(ctx.depth2_runs.load()),
                 static_cast<unsigned long long>(ctx.depth3_runs.load()),
                 static_cast<unsigned long long>(stats.worker_starts),
                 static_cast<unsigned long long>(starts_delta));
    return false;
  }
  std::printf("suite3a-nested-dispatch: ok (depth1/2/3=%llu each, worker_starts=%llu, scratch_peak=%llu)\n",
              static_cast<unsigned long long>(want_nested),
              static_cast<unsigned long long>(stats.worker_starts),
              static_cast<unsigned long long>(stats.scratch_peak_bytes));
  return true;
}

// ===========================================================================
// SUITE 3B: Partial Startup Failure via `IdrisRtShardHooks::create_thread`
//           Deterministic failure at shard `k in {1, 2, 4, 7}` of 8 x 20 rounds
// ===========================================================================
struct FaultSpawnState {
  std::atomic<uint32_t> call_index{0};
  uint32_t fail_on_shard{0}; // 1-based worker index (1..7)
  std::atomic<uint32_t> succeeded{0};
  std::atomic<uint32_t> failed{0};
};

FaultSpawnState g_fault_spawn{};

int faultInjectCreateThread(pthread_t *thread,
                            const pthread_attr_t *attr,
                            void *(*start_routine)(void *),
                            void *arg) noexcept {
  const uint32_t idx = g_fault_spawn.call_index.fetch_add(1u, std::memory_order_acq_rel) + 1u;
  if (idx == g_fault_spawn.fail_on_shard) {
    g_fault_spawn.failed.fetch_add(1u, std::memory_order_relaxed);
    return EAGAIN;
  }
  const int rc = pthread_create(thread, attr, start_routine, arg);
  if (rc == 0) g_fault_spawn.succeeded.fetch_add(1u, std::memory_order_relaxed);
  return rc;
}

bool testSuite3bPartialStartupFailure() noexcept {
  // Warm up one open/shutdown so lazy sanitizer/OS mappings settle before baseline snapshot.
  {
    const IdrisRtShardHooks warm_hooks = makeAuditHooks();
    IdrisRtShardRuntime *warm = idris_rt_shard_open(kAuditShards, &warm_hooks);
    if (warm == nullptr) return false;
    idris_rt_shard_shutdown(warm, nullptr, nullptr);
  }

  // Overflow check on `scratch_bytes = SIZE_MAX`.
  {
    const IdrisRtShardHooks bad_hooks = makeAuditHooks(SIZE_MAX);
    if (idris_rt_shard_open(kAuditShards, &bad_hooks) != nullptr) {
      std::fprintf(stderr, "FAIL [suite3b-partial-startup]: scratch_bytes=SIZE_MAX did not return nullptr\n");
      return false;
    }
  }

  // After warm-up shutdown, wait for Mach thread table to settle before recording baseline.
  const OsResourceSnapshot before = settledOsSnapshot(3u);
  const uint64_t starts_before = g_start_thread_calls.load(std::memory_order_acquire);
#if defined(AUDIT_MODE_SHIM_SAN)
  const int64_t live_chunks_before = g_shim_stats.live_blocks.load(std::memory_order_acquire);
#endif

  const uint32_t fail_points[] = {1u, 2u, 4u, 7u};
  constexpr uint32_t kItersPerPoint = 20u;
  uint32_t total_aborts = 0;

  for (uint32_t fp : fail_points) {
    for (uint32_t it = 0; it < kItersPerPoint; ++it) {
      g_fault_spawn.call_index.store(0u, std::memory_order_release);
      g_fault_spawn.fail_on_shard = fp;
      g_fault_spawn.succeeded.store(0u, std::memory_order_release);
      g_fault_spawn.failed.store(0u, std::memory_order_release);

      const IdrisRtShardHooks hooks = makeAuditHooks(64u * 1024u, faultInjectCreateThread);
      IdrisRtShardRuntime *rt = idris_rt_shard_open(kAuditShards, &hooks);
      if (rt != nullptr) {
        std::fprintf(stderr, "FAIL [suite3b-partial-startup]: open succeeded despite fail_on_shard=%u\n", fp);
        idris_rt_shard_shutdown(rt, nullptr, nullptr);
        return false;
      }
      if (g_fault_spawn.succeeded.load() != fp - 1u || g_fault_spawn.failed.load() != 1u) {
        std::fprintf(stderr,
                     "FAIL [suite3b-partial-startup]: fp=%u succeeded=%u failed=%u\n",
                     fp, g_fault_spawn.succeeded.load(), g_fault_spawn.failed.load());
        return false;
      }
      ++total_aborts;
    }
  }

  const uint64_t starts_delta = g_start_thread_calls.load(std::memory_order_acquire) - starts_before;
  const OsResourceSnapshot after = settledOsSnapshot(before.thread_count);
  if (starts_delta != 0u) {
    std::fprintf(stderr, "FAIL [suite3b-partial-startup]: start_thread ran %llu times on aborted opens!\n",
                 static_cast<unsigned long long>(starts_delta));
    return false;
  }
  if (before.supported && after.supported) {
    if (after.thread_count > before.thread_count) {
      std::fprintf(stderr, "FAIL [suite3b-partial-startup]: leaked OS threads before=%u after=%u\n",
                   before.thread_count, after.thread_count);
      return false;
    }
    // 80 failed opens each mmap a ~624 KiB RW region (in [256 KiB, 2 MiB]): a real
    // mmap leak grows shard_band_regions by >= 80, whereas TSan's thread-state pool
    // lazily retains a small bounded (~6-10) slab count across 280 thread spawns.
    if (after.shard_band_regions > before.shard_band_regions + 20u) {
      std::fprintf(stderr,
                   "FAIL [suite3b-partial-startup]: leaked shard-band mmap regions before=%u after=%u (all_rw %u->%u)\n",
                   before.shard_band_regions, after.shard_band_regions,
                   before.vm_region_count, after.vm_region_count);
      return false;
    }
  }
#if defined(AUDIT_MODE_SHIM_SAN)
  const int64_t live_chunks_after = g_shim_stats.live_blocks.load(std::memory_order_acquire);
  if (live_chunks_after != live_chunks_before) {
    std::fprintf(stderr, "FAIL [suite3b-partial-startup]: leaked frame chunks before=%lld after=%lld\n",
                 static_cast<long long>(live_chunks_before),
                 static_cast<long long>(live_chunks_after));
    return false;
  }
#endif

  std::printf(
      "suite3b-partial-startup-failure: ok (aborts=%u start_thread_calls=0 threads=%u->%u shard_band_mmap=%u->%u all_rw=%u->%u)\n",
      total_aborts, before.thread_count, after.thread_count,
      before.shard_band_regions, after.shard_band_regions,
      before.vm_region_count, after.vm_region_count);
  return true;
}

// ===========================================================================
// SUITE 4: Real `runtime/Alloc/Frames.cc` Multi-Chunk Push/Pop/Spare +
//          Real `runtime/Start/Threads.cc` (`idris_rt_start_thread` ->
//          `endWorker` -> `releaseThreadFrames()` -> `dropSignalStack()` ->
//          `release(worker->region, worker->bytes)`) Stress!
// ===========================================================================
struct FrameTeardownCtx {
  std::atomic<uint64_t> errors{0};
  std::atomic<uint64_t> workers_checked{0};
  uint32_t round;
};

void frameTeardownWork(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<FrameTeardownCtx *>(raw);
  // Variable frame sizes spanning >= 4 doubling chunks (> 256 KiB total depth),
  // exercising `pushPast`, `popPast`, `giveBack` spare replacement & spare reuse!
  constexpr uint32_t kDepth = 512u;
  constexpr int64_t kSizes[4] = {256, 512, 768, 1024};
  const uint64_t seed = mix64(UINT64_C(0x55AA1234) ^ (static_cast<uint64_t>(ctx->round) << 16) ^ self->id);

  for (uint32_t wave = 0; wave < 3u; ++wave) {
    for (uint32_t d = 0; d < kDepth; ++d) {
      const int64_t sz = kSizes[d & 3u];
      char *frame = idris_rt_frame_push(sz);
      const uint64_t tag = mix64(seed ^ (static_cast<uint64_t>(wave) << 24) ^ d);
      // Stamp first and last 8-byte words + middle byte to detect any chunk overrun/aliasing.
      std::memcpy(frame, &tag, sizeof(tag));
      std::memcpy(frame + sz - 8, &tag, sizeof(tag));
      frame[sz / 2] = static_cast<char>((self->id ^ d ^ wave) & 0xFFu);
    }
    idris_rt_shard_barrier(self);
    for (uint32_t rev = 0; rev < kDepth; ++rev) {
      const uint32_t d = kDepth - 1u - rev;
      const int64_t sz = kSizes[d & 3u];
      char *top = idris_rt_frame_top();
      char *frame = top - sz;
      const uint64_t want = mix64(seed ^ (static_cast<uint64_t>(wave) << 24) ^ d);
      uint64_t head_w = 0, tail_w = 0;
      std::memcpy(&head_w, frame, sizeof(head_w));
      std::memcpy(&tail_w, frame + sz - 8, sizeof(tail_w));
      const char mid = frame[sz / 2];
      if (head_w != want || tail_w != want ||
          mid != static_cast<char>((self->id ^ d ^ wave) & 0xFFu)) {
        ctx->errors.fetch_add(1u, std::memory_order_relaxed);
      }
      idris_rt_frame_pop(sz);
    }
    idris_rt_shard_barrier(self);
  }
  // At worker exit: `g_stack.newest` (oldest chunk) AND `g_stack.spare` (largest popped chunk)
  // are BOTH non-null! When `shutdown` joins workers 1..7, `Threads.cc::endWorker` MUST call
  // `rt::alloc::releaseThreadFrames()` to free both without leak or UAF!
  ctx->workers_checked.fetch_add(1u, std::memory_order_relaxed);
}

bool testSuite4FramesAndThreadTeardown() noexcept {
  constexpr uint32_t kRounds = 12u;
#if defined(AUDIT_MODE_SHIM_SAN)
  // Clear shard 0 (caller thread) frames before baseline so we measure exact delta!
  rt::alloc::releaseThreadFrames();
  const int64_t live_before = g_shim_stats.live_blocks.load(std::memory_order_acquire);
  const uint64_t allocs_before = g_shim_stats.total_allocs.load(std::memory_order_acquire);
  const uint64_t frees_before = g_shim_stats.total_frees.load(std::memory_order_acquire);
#endif
  const uint64_t starts_before = g_start_thread_calls.load(std::memory_order_acquire);
  const OsResourceSnapshot os_before = settledOsSnapshot(3u);

  for (uint32_t r = 0; r < kRounds; ++r) {
    FrameTeardownCtx ctx{{0}, {0}, r};
    const IdrisRtShardHooks hooks = makeAuditHooks();
    IdrisRtShardRuntime *rt = idris_rt_shard_open(kAuditShards, &hooks);
    if (rt == nullptr) return false;
    idris_rt_shard_dispatch(rt, frameTeardownWork, &ctx);
    idris_rt_shard_shutdown(rt, nullptr, nullptr);
    if (ctx.errors.load() != 0 || ctx.workers_checked.load() != kAuditShards) {
      std::fprintf(stderr, "FAIL [suite4-frames-teardown]: round=%u errs=%llu checked=%llu\n",
                   r,
                   static_cast<unsigned long long>(ctx.errors.load()),
                   static_cast<unsigned long long>(ctx.workers_checked.load()));
      return false;
    }
  }

  const uint64_t starts_delta = g_start_thread_calls.load(std::memory_order_acquire) - starts_before;
  const OsResourceSnapshot os_after = settledOsSnapshot(os_before.thread_count);
  if (starts_delta != kRounds * (kAuditShards - 1u)) {
    std::fprintf(stderr, "FAIL [suite4-frames-teardown]: start_thread delta=%llu want=%llu\n",
                 static_cast<unsigned long long>(starts_delta),
                 static_cast<unsigned long long>(kRounds * (kAuditShards - 1u)));
    return false;
  }

#if defined(AUDIT_MODE_SHIM_SAN)
  // After 12 rounds (84 worker threads started & joined!), check live frame chunks BEFORE
  // and AFTER releasing shard 0's (caller thread's) own `g_stack`!
  const int64_t live_after_workers_joined =
      g_shim_stats.live_blocks.load(std::memory_order_acquire) - live_before;
  // Shard 0 runs on the caller thread, which stays alive across all 12 rounds and keeps at
  // most 2 chunks (`newest` + `spare`). All 84 worker threads MUST have released 100% of their
  // chunks inside `Threads.cc::endWorker -> rt::alloc::releaseThreadFrames()`!
  rt::alloc::releaseThreadFrames();
  const int64_t live_after_caller_release =
      g_shim_stats.live_blocks.load(std::memory_order_acquire) - live_before;
  const uint64_t allocs_delta = g_shim_stats.total_allocs.load(std::memory_order_acquire) - allocs_before;
  const uint64_t frees_delta = g_shim_stats.total_frees.load(std::memory_order_acquire) - frees_before;
  if (live_after_workers_joined > 2 || live_after_caller_release != 0 ||
      g_shim_stats.double_or_unknown_frees.load() != 0 || allocs_delta == 0) {
    std::fprintf(stderr,
                 "FAIL [suite4-frames-teardown]: REAL LEAK BUG (Darwin dyld TLV freed before pthread_key endWorker!) "
                 "workers_torn_down=%llu leaked_worker_chunks=%lld (caller_plus_workers=%lld) "
                 "allocs=%llu frees=%llu bad_frees=%llu\n",
                 static_cast<unsigned long long>(starts_delta),
                 static_cast<long long>(live_after_caller_release),
                 static_cast<long long>(live_after_workers_joined),
                 static_cast<unsigned long long>(allocs_delta),
                 static_cast<unsigned long long>(frees_delta),
                 static_cast<unsigned long long>(g_shim_stats.double_or_unknown_frees.load()));
    return false;
  }
  std::printf(
      "suite4-frames-thread-teardown: ok (rounds=%u workers_torn_down=%llu frame_chunks_alloc=%llu freed=%llu caller_retained_before_release=%lld live_after=%lld threads=%u->%u)\n",
      kRounds,
      static_cast<unsigned long long>(starts_delta),
      static_cast<unsigned long long>(allocs_delta),
      static_cast<unsigned long long>(frees_delta),
      static_cast<long long>(live_after_workers_joined),
      static_cast<long long>(live_after_caller_release),
      os_before.thread_count, os_after.thread_count);
#else
  // Also release caller thread's frames cleanly before exiting `run_on_stack`.
  rt::alloc::releaseThreadFrames();
  std::printf(
      "suite4-frames-thread-teardown: ok (rounds=%u workers_torn_down=%llu threads=%u->%u vm_rw_regions=%u->%u)\n",
      kRounds,
      static_cast<unsigned long long>(starts_delta),
      os_before.thread_count, os_after.thread_count,
      os_before.vm_region_count, os_after.vm_region_count);
#endif
  return true;
}

// ===========================================================================
// DEDICATED BUG REPRODUCERS (run explicitly via CLI flags!)
// ===========================================================================

// REPRO #1 (REAL BUG #3 — `Shard.cc:699-711`):
// `idris_rt_shard_shutdown` waits `while (rt->dispatch_active)` BEFORE setting
// `rt->shutting_down = true` and calling `inbox.wake()`, so a worker blocked in
// `idris_rt_shard_recv_wait` during an active dispatch NEVER wakes -> AB/BA DEADLOCK!
struct ReproDeadlockCtx {
  std::atomic<bool> worker_entered{false};
};

void reproDeadlockWork(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<ReproDeadlockCtx *>(raw);
  if (self->id == 1u) {
    ctx->worker_entered.store(true, std::memory_order_release);
    IdrisRtShardMsg msg{};
    (void)idris_rt_shard_recv_wait(self, &msg);
  }
}

void *reproDeadlockDispatchThread(void *raw) noexcept {
  auto *pair = static_cast<std::pair<IdrisRtShardRuntime *, ReproDeadlockCtx *> *>(raw);
  idris_rt_shard_dispatch(pair->first, reproDeadlockWork, pair->second);
  return nullptr;
}

int runReproShutdownRecvDeadlock() noexcept {
  const IdrisRtShardHooks hooks = makeAuditHooks();
  IdrisRtShardRuntime *rt = idris_rt_shard_open(2u, &hooks);
  if (rt == nullptr) return 2;
  ReproDeadlockCtx ctx{};
  std::pair<IdrisRtShardRuntime *, ReproDeadlockCtx *> pair{rt, &ctx};
  pthread_t disp{};
  if (pthread_create(&disp, nullptr, reproDeadlockDispatchThread, &pair) != 0) return 3;
  while (!ctx.worker_entered.load(std::memory_order_acquire)) sched_yield();
  // Give shard 1 a moment to park inside `pthread_cond_wait(&wake_cv, &wake_mu)`.
  usleep(20000);
  std::fprintf(stderr, "[repro-shutdown-recv-deadlock] calling idris_rt_shard_shutdown while shard 1 is in recv_wait...\n");
  std::fflush(stderr);
  idris_rt_shard_shutdown(rt, nullptr, nullptr);
  pthread_join(disp, nullptr);
  std::printf("[repro-shutdown-recv-deadlock] UNEXPECTED: completed without deadlock!\n");
  return 0;
}

// REPRO #2 (REAL BUG #2 — `Shard.cc:440-450`):
// Contended external `idris_rt_shard_dispatch` hits `if (rt->dispatch_active)`
// -> unlocks `rt->mu` -> enters `runContendedExternalInline(rt, work)` with ZERO
// tracking counter! When the active dispatch finishes and `idris_rt_shard_shutdown`
// runs, `shutdown` sees `dispatch_active == false` and IMMEDIATELY `munmap`s `rt`
// while the contended inline callback is still running with `child.rt == rt` ->
// deterministic USE-AFTER-FREE / SIGSEGV on `idris_rt_shard_scratch_alloc` / `is_cancelled`!
struct ReproInlineUafCtx {
  IdrisRtShardRuntime *rt;
  std::atomic<bool> primary_active{false};
  std::atomic<bool> inline_entered{false};
  std::atomic<bool> shutdown_done{false};
  std::atomic<bool> saw_premature_shutdown{false};
};

void reproPrimaryHold(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<ReproInlineUafCtx *>(raw);
  if (self->id == 0u) {
    ctx->primary_active.store(true, std::memory_order_release);
    while (!ctx->inline_entered.load(std::memory_order_acquire)) sched_yield();
  }
}

void reproContendedInlineBody(IdrisRtShard *self, void *raw) noexcept {
  auto *ctx = static_cast<ReproInlineUafCtx *>(raw);
  ctx->inline_entered.store(true, std::memory_order_release);
  // Hold the contended inline callback for 25 ms so the owner thread finishes
  // its primary dispatch and enters `idris_rt_shard_shutdown(rt)`. Shutdown
  // MUST wait for `active_inline_dispatches == 0` instead of unmapping `rt`!
  usleep(25000);
  if (ctx->shutdown_done.load(std::memory_order_acquire)) {
    ctx->saw_premature_shutdown.store(true, std::memory_order_release);
  }
  void *p = idris_rt_shard_scratch_alloc(self, 64u, 8u);
  const bool c = idris_rt_shard_is_cancelled(self->rt);
  if (p == nullptr) ctx->saw_premature_shutdown.store(true, std::memory_order_release);
  std::printf("[repro-contended-inline-uaf] safe under ASan: p=%p cancelled=%d premature_shutdown=%d\n",
              p, c ? 1 : 0, ctx->saw_premature_shutdown.load(std::memory_order_acquire) ? 1 : 0);
}

void *reproContendedThread(void *raw) noexcept {
  auto *ctx = static_cast<ReproInlineUafCtx *>(raw);
  while (!ctx->primary_active.load(std::memory_order_acquire)) sched_yield();
  idris_rt_shard_dispatch(ctx->rt, reproContendedInlineBody, ctx);
  return nullptr;
}

int runReproContendedInlineUaf() noexcept {
  const IdrisRtShardHooks hooks = makeAuditHooks();
  IdrisRtShardRuntime *rt = idris_rt_shard_open(4u, &hooks);
  if (rt == nullptr) return 2;
  ReproInlineUafCtx ctx{rt, {false}, {false}, {false}, {false}};
  pthread_t ext{};
  if (pthread_create(&ext, nullptr, reproContendedThread, &ctx) != 0) return 3;
  idris_rt_shard_dispatch(rt, reproPrimaryHold, &ctx);
  idris_rt_shard_shutdown(rt, nullptr, nullptr);
  ctx.shutdown_done.store(true, std::memory_order_release);
  pthread_join(ext, nullptr);
  return ctx.saw_premature_shutdown.load(std::memory_order_acquire) ? 1 : 0;
}

// REPRO #3 (REAL BUG #1 — `Start/Threads.cc:40` + `Alloc/Frames.cc:51` on Darwin):
// Single worker thread calls `idris_rt_start_thread()`, pushes frames spanning
// 2 chunks (leaving `newest` + `spare` live), and exits. Darwin dyld frees
// `thread_local FrameStack g_stack` BEFORE `pthread_key` destructor `endWorker`
// runs, so `releaseThreadFrames()` sees a fresh zeroed `g_stack` and leaks BOTH
// chunks (100% of worker frame chunks)!
#if defined(AUDIT_MODE_SHIM_SAN)
void *reproFramesTlvWorker(void *) noexcept {
  idris_rt_start_thread();
  // Push > 1 page (32 KiB) so 2 chunks are allocated, then pop so `newest` AND `spare` are kept.
  for (int i = 0; i < 64; ++i) {
    char *f = idris_rt_frame_push(512);
    std::memset(f, i, 512);
  }
  for (int i = 0; i < 64; ++i) idris_rt_frame_pop(512);
  return nullptr;
}

int runReproFramesTlvLeak() noexcept {
  const int64_t before = g_shim_stats.live_blocks.load(std::memory_order_acquire);
  pthread_t t{};
  if (pthread_create(&t, nullptr, reproFramesTlvWorker, nullptr) != 0) return 2;
  pthread_join(t, nullptr);
  const int64_t leaked = g_shim_stats.live_blocks.load(std::memory_order_acquire) - before;
  std::printf("[repro-frames-tlv-leak] 1 worker exited after endWorker: leaked_frame_chunks=%lld (expected 0)\n",
              static_cast<long long>(leaked));
  return leaked == 0 ? 0 : 1;
}
#endif

int runAllAudits(const char *mode_flag) noexcept {
  if (mode_flag != nullptr) {
    if (std::strcmp(mode_flag, "--repro-shutdown-recv-deadlock") == 0) {
      return runReproShutdownRecvDeadlock();
    }
    if (std::strcmp(mode_flag, "--repro-contended-inline-uaf") == 0) {
      return runReproContendedInlineUaf();
    }
#if defined(AUDIT_MODE_SHIM_SAN)
    if (std::strcmp(mode_flag, "--repro-frames-tlv-leak") == 0) {
      return runReproFramesTlvLeak();
    }
#endif
    std::fprintf(stderr, "unknown option: %s\n", mode_flag);
    return 2;
  }

  if (!testSuite1LinearOwnership()) return 1;
  std::printf("suite1-linear-ownership: ok\n");

  if (!testSuite2AdversarialCancelShutdownRace()) return 1;

  if (!testSuite3aNestedDispatch()) return 1;

  if (!testSuite3bPartialStartupFailure()) return 1;

  if (!testSuite4FramesAndThreadTeardown()) return 1;

  std::printf("AUDIT_ALL_SUITES: PASS\n");
  return 0;
}

struct RunnerArgs {
  const char *flag;
  int status;
};

} // namespace

int main(int argc, char **argv) {
  const char *flag = argc > 1 ? argv[1] : nullptr;
#if defined(AUDIT_MODE_SHIM_SAN)
  // Initialize real `Start/Threads.cc` (`PerThread<Many>`) so `idris_rt_start_thread`
  // and `endWorker -> releaseThreadFrames()` execute on real signal stacks & guards!
  const size_t ps = rt::platform::pageSize();
  if (!rt::start::PerThread<rt::alloc::Threads::Many>::prepare()) {
    std::fprintf(stderr, "audit: PerThread<Many>::prepare failed\n");
    return 111;
  }
  rt::start::PerThread<rt::alloc::Threads::Many>::keep({ps, 2u * 1024u * 1024u, 64u * 1024u});
  rt::alloc::adoptThread();
  const int st = runAllAudits(flag);
  rt::alloc::releaseThreadFrames();
  return st;
#elif defined(AUDIT_MODE_FULL_SAN_DIRECT)
  // Full real `Cells.cc` (`snmalloc`) + `Frames.cc` + `Threads.cc` + `Big/*` without
  // `pthread_attr_setstack` (if sanitizer runtime rejects custom mmap main stack).
  if (!rt::alloc::initialise(SIZE_MAX)) return 111;
  rt::start::pointGmp();
  const size_t ps = rt::platform::pageSize();
  if (!rt::start::PerThread<rt::alloc::Threads::Many>::prepare()) return 111;
  rt::start::PerThread<rt::alloc::Threads::Many>::keep({ps, 4u * 1024u * 1024u, 64u * 1024u});
  rt::alloc::adoptThread();
  const int st = runAllAudits(flag);
  rt::alloc::releaseThreadFrames();
  return st;
#else
  // Full runtime via real `idris_rt_run_on_stack` (`Start/Runner.cc` + `snmalloc` + `GMP` + `Threads.cc` + `Frames.cc`)!
  RunnerArgs args{flag, 1};
  idris_rt_stack_plan plan{4u * 1024u * 1024u, 64u * 1024u, 64u * 1024u};
  auto entry = [](void *raw) {
    auto *a = static_cast<RunnerArgs *>(raw);
    a->status = runAllAudits(a->flag);
  };
  if (idris_rt_run_on_stack(entry, &args, &plan, "audit-shard", 11) != IDRIS_RT_RAN) {
    std::fprintf(stderr, "audit: idris_rt_run_on_stack failed\n");
    return 111;
  }
  return args.status;
#endif
}
