// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Shards lease allocators from one pool. The pool and its remote queues
// outlive individual shards and share the same bounded flat page map.
#include <stddef.h>
#include <stdint.h>

// Debug lock ownership must work even before the shard takes its lease.
extern "C" size_t idris_rt_thread_identity();
#define SNMALLOC_DEBUG_THREAD_ID idris_rt_thread_identity
#include <snmalloc/backend/fixedglobalconfig.h>
#include <snmalloc/snmalloc_core.h>

extern "C" void *idris_rt_heap_take(size_t size);
extern "C" [[noreturn]] void idris_rt_heap_error(const char *message);

namespace {

struct Pal : snmalloc::DefaultPal {
  static constexpr uint64_t pal_features =
      snmalloc::DefaultPal::pal_features & ~uint64_t{snmalloc::Time};

  [[noreturn]] static void error(const char *const text) noexcept { idris_rt_heap_error(text); }
};

struct SpanRange {
  enum : bool { Aligned = true, ConcurrencySafe = false };
  using ChunkBounds = snmalloc::capptr::bounds::Arena;

  snmalloc::capptr::Arena<void> alloc_range(size_t size) {
    return snmalloc::capptr::Arena<void>::unsafe_from(idris_rt_heap_take(size));
  }
};

// Charge a commitment before it reaches the backend. StatsRange records
// completed allocations, so concurrent requests cannot use it as a budget.
struct LimitRange {
  template <typename ParentRange>
  class Type : public snmalloc::ContainsParent<ParentRange> {
    using snmalloc::ContainsParent<ParentRange>::parent;

  public:
    static constexpr bool Aligned = ParentRange::Aligned;
    static constexpr bool ConcurrencySafe = ParentRange::ConcurrencySafe;
    using ChunkBounds = typename ParentRange::ChunkBounds;
    SNMALLOC_REQUIRE_CONSTINIT inline static snmalloc::stl::Atomic<size_t> initial_limit{};
    SNMALLOC_REQUIRE_CONSTINIT inline static snmalloc::stl::Atomic<size_t> available{};
    SNMALLOC_REQUIRE_CONSTINIT inline static snmalloc::stl::Atomic<size_t> peak_committed{};

    snmalloc::CapPtr<void, ChunkBounds> alloc_range(size_t size) {
      size_t left = available.load();
      do {
        if (size > left)
          return nullptr;
      } while (!available.compare_exchange_weak(left, left - size));
      auto block = parent.alloc_range(size);
      if (block == nullptr) {
        available.fetch_add(size);
      } else {
        size_t init = initial_limit.load(snmalloc::stl::memory_order_relaxed);
        size_t used = init >= (left - size) ? init - (left - size) : 0;
        size_t prev = peak_committed.load(snmalloc::stl::memory_order_relaxed);
        while (used > prev && !peak_committed.compare_exchange_weak(
                                  prev, used, snmalloc::stl::memory_order_relaxed)) {
        }
      }
      return block;
    }

    void dealloc_range(snmalloc::CapPtr<void, ChunkBounds> base, size_t size) {
      parent.dealloc_range(base, size);
      available.fetch_add(size);
    }
  };
};

class HeapConfig final : public snmalloc::CommonConfig {
public:
  static constexpr snmalloc::Flags Options{};
  using GlobalPoolState = snmalloc::PoolState<snmalloc::Allocator<HeapConfig>>;
  SNMALLOC_REQUIRE_CONSTINIT inline static GlobalPoolState allocators;
  static GlobalPoolState &pool() { return allocators; }
  using Pal = ::Pal;
  using ClientMeta = snmalloc::NoClientMetaDataProvider;
  using PagemapEntry = snmalloc::DefaultPagemapEntry<ClientMeta>;
  using SecondaryAllocator = snmalloc::DefaultSecondaryAllocator;
  using ConcretePagemap = snmalloc::FlatPagemap<snmalloc::MIN_CHUNK_BITS, PagemapEntry, Pal, true>;
  using Pagemap = snmalloc::BasicPagemap<Pal, ConcretePagemap, PagemapEntry, true>;

  struct Authmap {
    SNMALLOC_REQUIRE_CONSTINIT inline static snmalloc::capptr::Arena<void> arena{nullptr};

    template <bool potentially_out_of_range = false>
    static SNMALLOC_FAST_PATH snmalloc::capptr::Arena<void>
    amplify(snmalloc::capptr::Alloc<void> c) {
      return snmalloc::Aal::capptr_rebound(arena, c);
    }
  };

  using Base = snmalloc::Pipe<SpanRange, snmalloc::PagemapRegisterRange<Pagemap>>;

  struct LocalState : snmalloc::BaseLocalStateConstants {
    using GlobalR = snmalloc::Pipe<
        Base,
        snmalloc::LargeBuddyRange<GlobalCacheSizeBits, snmalloc::bits::BITS - 1, Pagemap,
                                  snmalloc::MinBaseSizeBits<Pal>()>,
        snmalloc::LogRange<2>, snmalloc::GlobalRange>;
    using Stats = snmalloc::Pipe<GlobalR, snmalloc::CommitRange<Pal>, snmalloc::StatsRange,
                                 LimitRange>;
    // The shard lends unused pages back while it waits for external work.
    // Own the buddy directly so a drain removes only genuinely free ranges.
    struct LargeObjectRange : Stats {
      static_assert(Stats::Aligned);
      enum : bool { ConcurrencySafe = false };
      static constexpr size_t batch = size_t{1} << LocalCacheSizeBits;
      using Arena = snmalloc::capptr::Arena<void>;
      snmalloc::Buddy<snmalloc::BuddyChunkRep<Pagemap>, snmalloc::MIN_CHUNK_BITS, LocalCacheSizeBits> spare;
      size_t requested = 0;

      static Arena arena(uintptr_t address) { return Arena::unsafe_from(reinterpret_cast<void *>(address)); }

      Arena alloc_range(size_t n) {
        SNMALLOC_ASSERT(n >= snmalloc::MIN_CHUNK_SIZE && snmalloc::bits::is_pow2(n));
        if (n >= batch) return Stats::alloc_range(n);
        if (auto addr = spare.remove_block(n)) return arena(addr);
        // Match the allocator's geometric warmup, leaving the aligned suffix
        // as one buddy at each level between the request and the refill.
        auto bytes = snmalloc::bits::next_pow2(snmalloc::bits::max(n, requested));
        auto block = Stats::alloc_range(bytes);
        if (block != nullptr) {
          requested = snmalloc::bits::min(batch, requested + bytes);
          for (size_t part = n; part < bytes; part <<= 1)
            dealloc_range(snmalloc::pointer_offset(block, part), part);
        }
        return block;
      }

      void dealloc_range(Arena block, size_t n) {
        SNMALLOC_ASSERT(n >= snmalloc::MIN_CHUNK_SIZE && snmalloc::bits::is_pow2(n));
        if (n >= batch) return Stats::dealloc_range(block, n);
        if (auto full = spare.add_block(block.unsafe_uintptr(), n))
          Stats::dealloc_range(arena(full), batch);
      }

      void release_spare() {
        for (size_t n = batch >> 1; n >= snmalloc::MIN_CHUNK_SIZE; n >>= 1)
          while (auto addr = spare.remove_block(n)) Stats::dealloc_range(arena(addr), n);
        requested = 0;
      }
    };
    using ObjectRange = snmalloc::Pipe<LargeObjectRange, snmalloc::SmallBuddyRange>;
    using GlobalMetaRange = snmalloc::Pipe<ObjectRange, snmalloc::GlobalRange>;
    ObjectRange objectRange;

    LargeObjectRange *get_object_range() {
      return objectRange.template ancestor<LargeObjectRange>();
    }
    ObjectRange &get_meta_range() { return objectRange; }
  };

  using Backend = snmalloc::BackendAllocator<Pal, PagemapEntry, Pagemap, Authmap, LocalState>;
};

using Allocator = snmalloc::Allocator<HeapConfig>;
using Pool = snmalloc::AllocPool<HeapConfig>;

// Returning null transfers exhaustion to Rust, which can drain retained cells.
struct TryAlloc {
  static void *success(void *p, size_t, bool = false) { return p; }
  static void *failure(size_t) noexcept { return nullptr; }
};

} // namespace

static_assert(snmalloc::OS_PAGE_SIZE == IDRIS_RT_PAGE_SIZE);
static_assert(snmalloc::MIN_CHUNK_SIZE % IDRIS_RT_PAGE_SIZE == 0);
static_assert(snmalloc::sizeclass_to_size(snmalloc::size_to_sizeclass_const(24)) == 24);
static_assert(snmalloc::mitigations(snmalloc::pal_enforce_access));
static_assert(snmalloc::sizeclass_to_size(snmalloc::smallsizeclass_t{0}) >= sizeof(void *));
static_assert([] {
  for (size_t n = 1; n <= 128; ++n)
    if (snmalloc::size_to_sizeclass_const(n) != snmalloc::size_to_sizeclass_const((n + 7) & ~size_t{7}))
      return false;
  return true;
}(), "each cell cache bin must fit a single physical size class");

extern "C" size_t idris_sn_granule() { return snmalloc::MIN_CHUNK_SIZE; }
extern "C" size_t idris_sn_entry_size() { return sizeof(HeapConfig::PagemapEntry); }

extern "C" void idris_sn_init(char *base, size_t bytes, size_t limit) {
  using Config = HeapConfig;
  auto [heap, length] = Config::Pagemap::concretePagemap.init(base, bytes);
  Config::Authmap::arena = snmalloc::capptr::Arena<void>::unsafe_from(heap);
  Config::LocalState::Stats::initial_limit.store(limit);
  Config::LocalState::Stats::available.store(limit);
  Config::LocalState::Stats::peak_committed.store(0);
}

// Cold-side chunk commit telemetry (below Local.bins, never mutates fast path).
extern "C" void idris_sn_commit_stats(size_t *committed, size_t *peak) {
  using S = HeapConfig::LocalState::Stats;
  size_t init = S::initial_limit.load(snmalloc::stl::memory_order_relaxed);
  size_t left = S::available.load(snmalloc::stl::memory_order_relaxed);
  if (committed != nullptr)
    *committed = init >= left ? init - left : 0;
  if (peak != nullptr)
    *peak = S::peak_committed.load(snmalloc::stl::memory_order_relaxed);
}

extern "C" Allocator *idris_sn_acquire() { return Pool::acquire(); }
extern "C" void idris_sn_trim(Allocator *local) {
  local->flush();
  local->get_backend_local_state().get_object_range()->release_spare();
}
extern "C" void idris_sn_return(Allocator *local) {
  local->flush();
  Pool::release(local);
}

// Only detached allocators can be extracted. Forwarding may enqueue work
// on an earlier receiver, so finish the last round before restoring them.
extern "C" void idris_sn_drain() {
  auto *first = Pool::extract();
  if (first == nullptr)
    return;
  auto *last = first;
  bool sent;
  do {
    sent = false;
    for (auto *a = first; a != nullptr; a = Pool::extract(a)) {
      sent |= a->flush();
      last = a;
    }
  } while (sent);
  Pool::restore(first, last);
}

extern "C" void *idris_sn_try_alloc(Allocator *local, size_t size) {
  return local->alloc<TryAlloc>(size);
}
extern "C" void idris_sn_dealloc(Allocator *local, void *block) {
  if (block == nullptr) [[unlikely]] return;
  local->dealloc(block);
}
static const auto &entry(const void *block) {
  return HeapConfig::Backend::get_metaentry(snmalloc::address_cast(block));
}
extern "C" bool idris_sn_same_origin(const void *anchor, const void *block) {
  return entry(anchor).get_remote() == entry(block).get_remote();
}
extern "C" size_t idris_sn_size(void *block) {
  return snmalloc::sizeclass_full_to_size(entry(block).get_sizeclass());
}
extern "C" size_t idris_sn_round(size_t size) { return snmalloc::round_size(size); }
