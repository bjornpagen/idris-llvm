// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// snmalloc's header-only configuration for one allocator and a bounded
// flat page map. The runtime supplies its address range and memory budget.
#include <stddef.h>
#include <stdint.h>

#include <snmalloc/backend/fixedglobalconfig.h>
#include <snmalloc/snmalloc_core.h>

extern "C" void *idris_rt_heap_take(size_t size);
extern "C" [[noreturn]] void idris_rt_heap_error(const char *message);

namespace rt::alloc {

struct Pal : snmalloc::DefaultPal {
  static constexpr uint64_t pal_features =
      snmalloc::DefaultPal::pal_features & ~uint64_t{snmalloc::Time};

  [[noreturn]] static void error(const char *const text) noexcept { idris_rt_heap_error(text); }
};

struct SpanRange {
  static constexpr bool Aligned = true;
  static constexpr bool ConcurrencySafe = false;
  using ChunkBounds = snmalloc::capptr::bounds::Arena;

  snmalloc::capptr::Arena<void> alloc_range(size_t size) {
    return snmalloc::capptr::Arena<void>::unsafe_from(idris_rt_heap_take(size));
  }
};

// snmalloc's StatsRange measures committed bytes, including internal
// allocations and excluding address space held in reserve.
struct LimitRange {
  template <typename ParentRange>
  class Type : public snmalloc::ContainsParent<ParentRange> {
    using snmalloc::ContainsParent<ParentRange>::parent;

  public:
    static constexpr bool Aligned = ParentRange::Aligned;
    static constexpr bool ConcurrencySafe = ParentRange::ConcurrencySafe;
    using ChunkBounds = typename ParentRange::ChunkBounds;
    SNMALLOC_REQUIRE_CONSTINIT inline static size_t limit = SIZE_MAX;

    snmalloc::CapPtr<void, ChunkBounds> alloc_range(size_t size) {
      size_t committed = parent.get_current_usage();
      if (committed > limit || limit - committed < size)
        return snmalloc::CapPtr<void, ChunkBounds>(nullptr);
      return parent.alloc_range(size);
    }

    void dealloc_range(snmalloc::CapPtr<void, ChunkBounds> base, size_t size) {
      parent.dealloc_range(base, size);
    }
  };
};

class HeapConfig final : public snmalloc::CommonConfig {
public:
  static constexpr snmalloc::Flags Options{.AllocIsPoolAllocated = false, .SingleAllocator = true};
  using Pal = rt::alloc::Pal;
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
    static constexpr size_t pageSizeBits = snmalloc::bits::next_pow2_bits_const(Pal::page_size);
    using LargeObjectRange = snmalloc::Pipe<
        Stats, snmalloc::StaticConditionalRange<snmalloc::LargeBuddyRange<
                   LocalCacheSizeBits, LocalCacheSizeBits, Pagemap, pageSizeBits>>>;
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
union Slot {
  constexpr Slot() : empty{} {}
  char empty;
  Allocator made;
};
SNMALLOC_REQUIRE_CONSTINIT static Slot slot;

// Returning null transfers exhaustion to Rust, which can drain retained cells.
struct TryAlloc {
  static void *success(void *p, size_t, bool = false) { return p; }
  static void *failure(size_t) noexcept { return nullptr; }
};

} // namespace rt::alloc

namespace snmalloc {
using Config = rt::alloc::HeapConfig;
}

#define SNMALLOC_EXTERNAL_THREAD_ALLOC
class ThreadAllocExternal {
public:
  static SNMALLOC_FAST_PATH rt::alloc::Allocator &get() { return rt::alloc::slot.made; }
};

#define SNMALLOC_PROVIDE_OWN_CONFIG
#include <snmalloc/snmalloc.h>

static_assert(snmalloc::DefaultPal::address_bits <= 48, "dying links store 48 address bits");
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
extern "C" size_t idris_sn_entry_size() { return sizeof(snmalloc::Config::PagemapEntry); }

extern "C" void idris_sn_init(char *base, size_t bytes, size_t limit) {
  using Config = snmalloc::Config;
  auto [heap, length] = Config::Pagemap::concretePagemap.init(base, bytes);
  Config::Authmap::arena = snmalloc::capptr::Arena<void>::unsafe_from(heap);
  Config::LocalState::Stats::limit = limit;
  new (&rt::alloc::slot.made, snmalloc::placement_token) rt::alloc::Allocator();
}

extern "C" void *idris_sn_try_alloc(size_t size) { return snmalloc::alloc<rt::alloc::TryAlloc>(size); }
extern "C" void idris_sn_dealloc(void *block) { snmalloc::dealloc(block); }
extern "C" size_t idris_sn_size(void *block) { return snmalloc::alloc_size(block); }
extern "C" size_t idris_sn_round(size_t size) { return snmalloc::round_size(size); }
