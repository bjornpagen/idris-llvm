// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The runtime's memory over snmalloc: the heap's span, raw blocks, and
// cells. snmalloc is included here alone, the one unit that sees its
// headers, so its fast paths inline into newCell, newBlock and freeCell in
// every build, and those into the runtime's own makers. idris_rt_cell, the
// block of a cell compiled code
// makes, is a call while a program is optimized, so every pass sees a call
// that gives a fresh block, and the driver inlines it after them
// (idr::target::optimize): idr-lower calls it with a constant size, so the
// size class folds there and an allocation is a free-list pop in the
// caller, from the one allocator at its address in the image.
//
// snmalloc is the copy the bootstrap exports with its patches, configured
// as its own build describes it (runtime/CMakeLists.txt): size classes
// that step by 8 bytes, so a cell of an 8-byte header and two fields takes
// exactly 24; the target entry's page; its own small STL; and exactly one
// mitigation, the one that keeps a reservation inaccessible until it is
// committed, a commit that a strict host refuses being then a refusal,
// never memory handed out unusable. Its configuration is HeapConfig below,
// composed from snmalloc's parts as its own configurations are, whose
// source of chunks is the span and whose allocators are as many as the
// archive's threads (Threads, Alloc.h).
#include "Alloc/Alloc.h"
#include "End/End.h"
#include "Platform/Platform.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include <snmalloc/backend/fixedglobalconfig.h>
#include <snmalloc/snmalloc_core.h>

namespace rt::alloc {

// The heap's chunks lie in one span, from an address aligned to 4 GiB,
// reserved in address order as snmalloc asks for them, so every cell of a
// heap smaller than 4 GiB has the same upper 32 bits as every other. That is
// what a data memory-dependent prefetcher asks of a word before it follows
// it (Apple's, which scans each cache line a load fills and fetches what a
// word in it points to, only when the word and its address share their
// 4 GiB region). Only the alignment is the prefetcher's: nothing of the
// region is reserved before it is used, which costs nothing on a target
// with no such prefetcher.
inline constexpr size_t regionBits = 32;

// snmalloc's POSIX or Apple platform, whose fatal errors (a range it was
// handed out of bounds) end the process as the runtime's internal error, the
// output written first, rather than its unflushed abort in another format.
// It has every feature of the system's but the clock, which serves timers
// alone: nothing in snmalloc registers one, so the ticker that would read
// the clock every so many refills and frees is no code.
struct Pal : snmalloc::DefaultPal {
  static constexpr uint64_t pal_features =
      snmalloc::DefaultPal::pal_features & ~uint64_t{snmalloc::Time};

  [[noreturn]] static void error(const char *const text) noexcept {
    rt::end::end(rt::end::AllocatorFailed{text});
  }
};

// The span: chunks reserved at fixed addresses, in order, from the cursor
// up, each aligned to its size as snmalloc asks; a mapping already there
// (the C library's, the program's image) is stepped past. The system
// refusing address space, or the span's end, is a null, which snmalloc
// meets as out of memory. Under the global range's lock, as every source of
// snmalloc's backend is.
class SpanRange {
public:
  static constexpr bool Aligned = true;
  static constexpr bool ConcurrencySafe = false;
  using ChunkBounds = snmalloc::capptr::bounds::Arena;

  constexpr SpanRange() = default;

  // The span, from the first byte past the page map to its end.
  static void set(uintptr_t from, uintptr_t to) noexcept {
    cursor = from;
    end = to;
  }

  // `size` bytes at the cursor, aligned to `alignment`: a chunk, or the
  // runner's stacks before any chunk. The walk ends at the span's end, or
  // where rounding up wraps: a mapping already there moves the cursor past
  // the chunk it is in the way of, so every step is higher.
  static char *take(size_t size, size_t alignment) noexcept {
    for (uintptr_t at = rt::platform::roundUp(cursor, alignment);
         at >= cursor && at <= end && end - at >= size;
         at = rt::platform::roundUp(cursor, alignment)) {
      switch (rt::platform::reserveAt(reinterpret_cast<char *>(at), size)) {
      case rt::platform::Placed::Reserved:
        cursor = at + size;
        return reinterpret_cast<char *>(at);
      case rt::platform::Placed::Occupied:
        cursor = at + size;
        continue;
      case rt::platform::Placed::Refused:
        return nullptr;
      }
    }
    return nullptr;
  }

  snmalloc::capptr::Arena<void> alloc_range(size_t size) {
    return snmalloc::capptr::Arena<void>::unsafe_from(take(size, size));
  }

private:
  SNMALLOC_REQUIRE_CONSTINIT inline static uintptr_t cursor = 0;
  SNMALLOC_REQUIRE_CONSTINIT inline static uintptr_t end = 0;
};

// The host's limit on committed memory, after snmalloc's count of it: a
// commit that would take the count past the limit is a null, out of
// memory, met before the kernel's killer would end the process unnamed.
// No limit is the largest size, so the test is one comparison and no flag
// says whether there is a limit.
struct LimitRange {
  template <typename ParentRange>
  class Type : public snmalloc::ContainsParent<ParentRange> {
    using snmalloc::ContainsParent<ParentRange>::parent;

  public:
    static constexpr bool Aligned = ParentRange::Aligned;
    static constexpr bool ConcurrencySafe = ParentRange::ConcurrencySafe;
    using ChunkBounds = typename ParentRange::ChunkBounds;

    constexpr Type() = default;

    snmalloc::CapPtr<void, ChunkBounds> alloc_range(size_t size) {
      size_t committed = parent.get_current_usage();
      if (committed > limit || limit - committed < size)
        return snmalloc::CapPtr<void, ChunkBounds>(nullptr);
      return parent.alloc_range(size);
    }

    void dealloc_range(snmalloc::CapPtr<void, ChunkBounds> base, size_t size) {
      parent.dealloc_range(base, size);
    }

    static void set(size_t bytes) noexcept { limit = bytes; }

  private:
    SNMALLOC_REQUIRE_CONSTINIT inline static size_t limit = SIZE_MAX;
  };
};

class HeapConfig;

// Who makes the heap's allocators, the part of snmalloc's configuration the
// archive's threads decide. Under One the runtime makes the one allocator
// itself, in the image, as the heap is set up (OneAllocator, below), so no
// pool holds allocators, and since it is the one, every free is its own and
// no message can reach it. Under Many snmalloc's pool makes each thread's as
// the thread adopts the heap, and gives it to a later thread once its own
// ends.
template <Threads> struct Allocators;

template <> struct Allocators<Threads::One> {
  static constexpr snmalloc::Flags Options{.AllocIsPoolAllocated = false,
                                           .SingleAllocator = true};
  static void make() noexcept;
};

template <> struct Allocators<Threads::Many> {
  static constexpr snmalloc::Flags Options{};
  using GlobalPoolState = snmalloc::PoolState<snmalloc::Allocator<HeapConfig>>;
  static GlobalPoolState &pool() { return allocators; }
  // Each thread's allocator is made as the thread adopts the heap.
  static void make() noexcept {}

private:
  SNMALLOC_REQUIRE_CONSTINIT inline static GlobalPoolState allocators;
};

// snmalloc's configuration over the span: its fixed-range shape (a bounded
// page map over the one span, initialised explicitly), its standard ranges
// with the limit after the count of committed memory, no client metadata or
// domestication, since every pointer the runtime frees is a cell of its own
// heap, and the archive's allocators.
class HeapConfig final : public snmalloc::CommonConfig, public Allocators<threads> {
public:
  using Pal = rt::alloc::Pal;
  using ClientMeta = snmalloc::NoClientMetaDataProvider;
  using PagemapEntry = snmalloc::DefaultPagemapEntry<ClientMeta>;
  using SecondaryAllocator = snmalloc::DefaultSecondaryAllocator;

private:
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

public:
  // snmalloc's StandardLocalState, with LimitRange after StatsRange.
  struct LocalState : snmalloc::BaseLocalStateConstants {
    using GlobalR = snmalloc::Pipe<
        Base,
        snmalloc::LargeBuddyRange<GlobalCacheSizeBits, snmalloc::bits::BITS - 1, Pagemap,
                                  snmalloc::MinBaseSizeBits<Pal>()>,
        snmalloc::LogRange<2>, snmalloc::GlobalRange>;
    using Stats = snmalloc::Pipe<GlobalR, snmalloc::CommitRange<Pal>, snmalloc::StatsRange,
                                 LimitRange>;

  private:
    static constexpr size_t pageSizeBits = snmalloc::bits::next_pow2_bits_const(Pal::page_size);

  public:
    using LargeObjectRange = snmalloc::Pipe<
        Stats, snmalloc::StaticConditionalRange<snmalloc::LargeBuddyRange<
                   LocalCacheSizeBits, LocalCacheSizeBits, Pagemap, pageSizeBits>>>;

  private:
    using ObjectRange = snmalloc::Pipe<LargeObjectRange, snmalloc::SmallBuddyRange>;
    ObjectRange objectRange;

  public:
    using GlobalMetaRange = snmalloc::Pipe<ObjectRange, snmalloc::GlobalRange>;

    LargeObjectRange *get_object_range() {
      return objectRange.template ancestor<LargeObjectRange>();
    }
    ObjectRange &get_meta_range() { return objectRange; }
  };

  using Backend = snmalloc::BackendAllocator<Pal, PagemapEntry, Pagemap, Authmap, LocalState>;

  // The heap's chunks start on a region boundary, the page map right below
  // it: snmalloc puts its map at the start of the range it is given, which
  // the map covers, itself included, so the range starts where the map
  // ends below the boundary. The map takes `map` bytes, the least multiple
  // of the granule that holds the map of itself and the heap (16 bytes per
  // 16 KiB chunk), reserved inaccessible and committed a page at a time as
  // chunks are registered. The heap starts at the first region boundary at
  // least the map past the span's base, and is the span past that start,
  // no longer than the process's address-space limit, which counts every
  // mapping: the part of the region the start passes over is never
  // reserved, so a strict host's limit loses none of its heap to it. A
  // mapping in the map's way steps the span up a region, as a chunk steps
  // past one, so a host whose mappings stand above the first hole (Darwin's
  // libraries, above its upward mappings) is stepped past until the map
  // lands.
  static bool init(rt::platform::Span whole, size_t addressLimit, size_t commitLimit) noexcept {
    constexpr size_t region = size_t{1} << regionBits;
    // The span from each region boundary in it, its base first, until the
    // map lands; a span passed whole holds no place for it.
    for (size_t past = 0; past < whole.length; past += region) {
      rt::platform::Span span{whole.base + past, whole.length - past};
      size_t length = (addressLimit < span.length ? addressLimit : span.length) & ~(granule - 1);
      size_t map = mapOf(length);
      for (size_t covering = mapOf(map + length); covering > map; covering = mapOf(map + length))
        map = covering;
      size_t start = rt::platform::roundUp(map, region);
      if (span.length <= start)
        return false;
      if (length > span.length - start)
        length = (span.length - start) & ~(granule - 1);
      char *heap = span.base + start;
      switch (rt::platform::reserveAt(heap - map, map)) {
      case rt::platform::Placed::Reserved: {
        auto [heapBase, heapLength] = Pagemap::concretePagemap.init(heap - map, map + length);
        Authmap::arena = snmalloc::capptr::Arena<void>::unsafe_from(heapBase);
        auto from = reinterpret_cast<uintptr_t>(heap);
        SpanRange::set(from, from + length);
        // Stats is LimitRange's own type, the last of its pipe.
        LocalState::Stats::set(commitLimit);
        return true;
      }
      case rt::platform::Placed::Refused:
        return false;
      case rt::platform::Placed::Occupied:
        break;
      }
    }
    return false;
  }

private:
  static constexpr size_t granule = size_t{1} << snmalloc::MIN_CHUNK_BITS;

  // The bytes of the map that covers `bytes`, as snmalloc sizes it, in whole
  // granules, which a page divides.
  static constexpr size_t mapOf(size_t bytes) {
    return rt::platform::roundUp((bytes >> snmalloc::MIN_CHUNK_BITS) * sizeof(PagemapEntry),
                                 granule);
  }
  static_assert(granule % rt::platform::pageSize() == 0,
                "a map of whole granules is a reservation of whole pages");
};

// The one allocator, under One: zeroed data of the image, so it is no byte
// of the file and its pages are committed as making it first touches them,
// and made by initialise once the span it takes its chunks from is set.
// Its address is a constant of the link, which every allocation and free
// in a program reads as its allocator.
class OneAllocator {
public:
  using Allocator = snmalloc::Allocator<HeapConfig>;

  static void make() noexcept { new (&slot.made, snmalloc::placement_token) Allocator(); }
  static SNMALLOC_FAST_PATH Allocator &get() noexcept { return slot.made; }

private:
  union Slot {
    struct Unmade {};
    constexpr Slot() : unmade{} {}
    Unmade unmade;
    Allocator made;
  };
  static Slot slot;
};

// Defined past the class, where Slot's constructor is defined: inside the
// class it is not yet, so the slot could not be constant-initialized there.
SNMALLOC_REQUIRE_CONSTINIT OneAllocator::Slot OneAllocator::slot;

inline void Allocators<Threads::One>::make() noexcept { OneAllocator::make(); }

// The continuation every allocation takes: a block, never a null. What no
// allocation can meet ends the process as out of memory, its output
// written first and nothing allocated on the way down; the language
// promises nothing of which allocation that is.
struct TryEnds {
  static void *success(void *p, size_t, bool = false) { return p; }
  static void *failure(size_t) noexcept { return nullptr; }
};

void *flushAllAndRetry(size_t size) noexcept;

struct Ends {
  static void *success(void *p, size_t, bool = false) { return p; }
  static void *failure(size_t size) noexcept {
    if constexpr (threads == Threads::One && !checked)
      return flushAllAndRetry(size);
    rt::end::end(rt::end::OutOfMemory{});
  }
};

} // namespace rt::alloc

namespace snmalloc {
using Config = rt::alloc::HeapConfig;
} // namespace snmalloc

// How snmalloc finds a thread's allocator, which it takes from the
// preprocessor, so the archive's threads are read here as a token too:
// IDRIS_RT_THREADS names a case of Threads (Alloc.h, where a name that is
// none fails to compile), and these name which.
// - One: the one allocator, which snmalloc reaches through its hook for an
//   allocator it does not make (ThreadAllocExternal): nothing is per
//   thread, and no allocation tests for an allocator or makes one.
// - Many: each thread's, in a thread-local slot, made from the pool as the
//   thread adopts the heap. Its teardown is _malloc_thread_cleanup, none of
//   snmalloc's others, which need a static destructor (pthread keys
//   register one with [[gnu::destructor]]) or the C++ runtime; neither
//   glibc nor libSystem calls it, so a tool's thread that ends keeps its
//   cache, a cost bounded by the threads a compilation starts.
#define IDRIS_RT_THREADS_One 1
#define IDRIS_RT_THREADS_Many 0
#define IDRIS_RT_ONE_THREAD(threads) IDRIS_RT_ONE_THREAD_OF(threads)
#define IDRIS_RT_ONE_THREAD_OF(threads) IDRIS_RT_THREADS_##threads
#if IDRIS_RT_ONE_THREAD(IDRIS_RT_THREADS)
#define SNMALLOC_EXTERNAL_THREAD_ALLOC
class ThreadAllocExternal {
public:
  static SNMALLOC_FAST_PATH rt::alloc::OneAllocator::Allocator &get() {
    return rt::alloc::OneAllocator::get();
  }
};
#else
#define SNMALLOC_USE_THREAD_CLEANUP
#endif

#define SNMALLOC_PROVIDE_OWN_CONFIG
#include <snmalloc/snmalloc.h>

static_assert(snmalloc::DefaultPal::address_bits <= rt::alloc::heapAddressBits,
              "every heap address fits the bits the dying list keeps");
// snmalloc decommits and zeroes by its own page, which must be the target
// entry's (every host of the runtime checks that one against the system's
// first): POSIX platforms take it from SNMALLOC_PAGESIZE, which the build
// sets to it, and Apple's platform has its own constant.
static_assert(snmalloc::OS_PAGE_SIZE == IDRIS_RT_PAGE_SIZE,
              "snmalloc's page is the target entry's page");
static_assert(snmalloc::sizeclass_to_size(snmalloc::size_to_sizeclass_const(24)) == 24,
              "a header and two fields are one size class, with no slack");
static_assert(snmalloc::mitigations(snmalloc::pal_enforce_access),
              "a reservation stays inaccessible until snmalloc commits it");
static_assert(snmalloc::sizeclass_to_size(snmalloc::smallsizeclass_t{0}) >= sizeof(void *),
              "every cached small cell can hold an intrusive freelist link");

namespace rt::alloc {

// Bounded per-sizeclass LIFO cache for single-threaded shipped builds:
// snmalloc::dealloc pushes onto each slab's FIFO tail via the pagemap, so
// short-lived RC churn misses pagemap, slab metadata, and old tail lines.
// Indexing by `(size - 1) >> 3` (8-byte steps, 1..128 bytes) keeps every
// inlined alloc/free to ~7 scalar instructions and ~384 KiB worst-case
// retention, draining back to snmalloc on cap overflow or OOM retry.
inline constexpr size_t smallBinCount = 16;
inline constexpr uint32_t smallBinCap = 4096;
inline constexpr uint32_t smallBinFlush = 2048;
inline constexpr size_t smallBinMaxBytes = smallBinCount * 8;

static_assert(snmalloc::size_to_sizeclass_const(8) == snmalloc::size_to_sizeclass_const(1), "8-byte bin 0 uniform");
static_assert(snmalloc::size_to_sizeclass_const(16) == snmalloc::size_to_sizeclass_const(9), "8-byte bin 1 uniform");
static_assert(snmalloc::size_to_sizeclass_const(24) == snmalloc::size_to_sizeclass_const(17), "8-byte bin 2 uniform");
static_assert(snmalloc::size_to_sizeclass_const(32) == snmalloc::size_to_sizeclass_const(25), "8-byte bin 3 uniform");
static_assert(snmalloc::size_to_sizeclass_const(128) == snmalloc::size_to_sizeclass_const(121), "8-byte bin 15 uniform");

struct SmallBin {
  void *head = nullptr;
  uint32_t count = 0;
};

// External linkage so post-O3 inlined idris_rt_cell / idris_rt_free_cell_sized
// in compiled objects resolve to the single BSS table in Cells.cpp.o.
SNMALLOC_REQUIRE_CONSTINIT SmallBin smallBins[smallBinCount]{};

[[gnu::noinline]] void *allocBlockSlow(size_t size) noexcept { return snmalloc::alloc<Ends>(size); }
[[gnu::noinline]] void freeCellSlow(void *cell) noexcept { snmalloc::dealloc(cell); }

[[gnu::noinline]] void flushSmallBin(size_t sc, void *extra) noexcept {
  SmallBin &b = smallBins[sc];
  void *cur = b.head;
  for (uint32_t i = 0; i < smallBinFlush && cur != nullptr; ++i) {
    void *next = *static_cast<void **>(cur);
    snmalloc::dealloc(cur);
    cur = next;
    --b.count;
  }
  *static_cast<void **>(extra) = cur;
  b.head = extra;
  ++b.count;
}

[[gnu::noinline]] void *flushAllAndRetry(size_t size) noexcept {
  if constexpr (threads == Threads::One && !checked) {
    bool any = false;
    for (SmallBin &b : smallBins) {
      while (void *cur = b.head) {
        b.head = *static_cast<void **>(cur);
        snmalloc::dealloc(cur);
        any = true;
      }
      b.count = 0;
    }
    if (any)
      if (void *p = snmalloc::alloc<TryEnds>(size))
        return p;
  }
  rt::end::end(rt::end::OutOfMemory{});
}

bool initialise(size_t limit) noexcept {
  if (!HeapConfig::init(rt::platform::heapSpan(size_t{1} << regionBits),
                        rt::platform::addressSpaceLimit(), limit))
    return false;
  Allocators<threads>::make();
  return true;
}

// snmalloc's own test of a thread's allocator, which makes it where there
// is none: under Many the thread's, from the pool, whose memory the host
// refusing is the process out of memory, as an allocation's is; under One
// the test is snmalloc's no-op, the one allocator being made.
void adoptThread() noexcept {
  snmalloc::ThreadAlloc::CheckInit::check_init([] {}, [](snmalloc::Alloc *) {},
                                               [] { rt::end::end(rt::end::OutOfMemory{}); });
}

char *reserveFirst(size_t size) noexcept {
  return SpanRange::take(size, rt::platform::pageSize());
}

[[gnu::always_inline]] void *allocate(size_t size) { return snmalloc::alloc<Ends>(size); }

size_t classSize(size_t size) { return snmalloc::round_size(size); }

size_t chunkBytes(size_t older, size_t bytes, size_t overhead) {
  size_t size;
  if (__builtin_add_overflow(bytes, overhead, &size))
    rt::end::end(rt::end::OutOfMemory{});
  if (size < older * 2)
    size = older * 2;
  if (size < rt::platform::pageSize())
    size = rt::platform::pageSize();
  return classSize(size);
}

size_t bytesToEnd(const void *inside) { return snmalloc::remaining_bytes(inside); }

// A block whose size class holds the new size stays where it is, which is
// most of what GMP's growing integers ask; any other moves.
void *reallocate(void *block, size_t size) {
  size_t held = snmalloc::alloc_size(block);
  if (snmalloc::round_size(size) == held)
    return block;
  void *moved = allocate(size);
  memcpy(moved, block, held < size ? held : size);
  release(block);
  return moved;
}

void release(void *block) { snmalloc::dealloc(block); }

// A block of `size` bytes for a counted cell, as the allocator gave it,
// which the checked runtime counts as the cell its maker heads.
[[gnu::always_inline]] void *newBlock(size_t size) {
  if constexpr (threads == Threads::One && !checked) {
    if (size > 0 && size <= smallBinMaxBytes) {
      SmallBin &b = smallBins[(size - 1) >> 3];
      if (void *p = b.head) [[likely]] {
        b.head = *static_cast<void **>(p);
        --b.count;
        return p;
      }
    }
    return allocBlockSlow(size);
  }
  void *block = allocate(size);
  if constexpr (checked) {
    ++cellsHeld;
    ++cellsMade;
  }
  return block;
}

[[gnu::always_inline]] void *newCell(size_t size) {
  auto *cell = static_cast<idris_rt_header *>(newBlock(size));
  *cell = idris_rt_header{IDRIS_RT_START_COUNTED, IDRIS_RT_INFO_UNTAGGED};
  return cell;
}

[[gnu::always_inline]] void freeCell(void *cell) {
  if constexpr (checked) {
    --cellsHeld;
    // Kept, and marked: no later cell takes its memory, so a reference
    // left to it still reads the mark.
    static_cast<idris_rt_header *>(cell)->info = freedInfo;
    return;
  }
  snmalloc::dealloc(cell);
}

[[gnu::always_inline]] void freeCellSized(void *cell, size_t size) {
  if constexpr (checked) {
    if (snmalloc::alloc_size(cell) != snmalloc::round_size(size)) [[unlikely]]
      rt::end::end(rt::end::AllocatorFailed{"freeCellSized size class mismatch"});
    freeCell(cell);
    return;
  }
  if constexpr (threads == Threads::One) {
    if (size > 0 && size <= smallBinMaxBytes) {
      const size_t sc = (size - 1) >> 3;
      SmallBin &b = smallBins[sc];
      if (b.count < smallBinCap) [[likely]] {
        *static_cast<void **>(cell) = b.head;
        b.head = cell;
        ++b.count;
        return;
      }
      flushSmallBin(sc, cell);
      return;
    }
  }
  freeCellSlow(cell);
}

} // namespace rt::alloc

// A new block of `size` bytes for a counted cell idr-lower builds, a box,
// a thunk or an array, whose header and fields the caller writes before anything
// reads the cell (or, with the matching header, anything else the runtime
// frees). Running out of memory is the process's ending. Never inlined
// while a program is optimized, so that its call keeps the prototype's
// fresh block through every pass; the driver inlines it after them.
extern "C" [[gnu::noinline]] idris_rt_header *idris_rt_cell(int64_t size) {
  return static_cast<idris_rt_header *>(rt::alloc::newBlock(static_cast<size_t>(size)));
}

extern "C" [[gnu::always_inline]] void idris_rt_free_cell_sized(void *cell, size_t size) {
  rt::alloc::freeCellSized(cell, size);
}
