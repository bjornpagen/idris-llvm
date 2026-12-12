// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// rt::alloc: the runtime's memory, over snmalloc (Cells.cc): the heap's
// span, set up once by the runner; raw blocks; cells; arrays; and GMP's
// allocation through it. No allocation returns a failure: running out of
// memory is the process's out-of-memory ending, wherever it is met.
#pragma once

#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

namespace rt::alloc {

// Whether this is the checked runtime, the archive libidris_rt_checked.a
// (IDRIS_RT_CHECKED, runtime/CMakeLists.txt), which a test links a program
// with to see what the shipped runtime cannot: a cell released once too
// often, a reference to a cell after it died, and cells still live when
// main returns. There a heap cell that dies keeps its memory, which the
// allocator never gets back, and its header becomes `freed`, so that every
// later count operation on it meets the mark (rt::rc); and the cells the
// program holds are counted. The same sources build both runtimes; only
// this constant differs, and the shipped one holds no count.
inline constexpr bool checked = IDRIS_RT_CHECKED != 0;

// How many threads use the heap, a constant of each archive as `checked` is
// (IDRIS_RT_THREADS names the case, runtime/CMakeLists.txt). One in the
// runtimes programs link: every program the frontend accepts runs on one
// thread, since the registry refuses every thread primitive and the
// runner's first thread waits for the program's while it runs, so at most
// one thread uses the heap at a time, the thread create and the join
// ordering them. There the heap is one allocator at an address the link
// fixes, and nothing of the runtime is per thread. Many in the tools'
// archive, libidris_rt_threads.a, whose shard workers share the heap: each
// thread has its allocator, made as it adopts the heap. The same sources build
// both; only this constant differs.
enum class Threads { One, Many };
inline constexpr Threads threads = Threads::IDRIS_RT_THREADS;

// The info of a heap cell that died in the checked runtime: its upper half
// set, which no live cell's info has, a live cell's being its tag alone.
inline constexpr uint32_t freedInfo = ~(IDRIS_RT_TAG_LIMIT - 1u);

// No heap address the allocator hands out has more bits than this: the
// heap's span lies in user space, which no target maps past it. The dying
// list of rt::rc keeps an address in that many bits.
inline constexpr unsigned heapAddressBits = 48;

// Sets the heap up, once, before anything allocates: the span its chunks
// are reserved from, from an address aligned to the region Apple's
// prefetcher reads; the page map over that span, reserved and committed a
// page at a time as chunks come; snmalloc's state, and under One its one
// allocator; and the host's limit on committed memory (`limit`, SIZE_MAX
// for none), which an allocation past it meets as out of memory. False when
// the system refuses the page map's address space, which is the process
// running out of memory.
bool initialise(size_t limit) noexcept;

// The calling thread takes up the heap, before it allocates or frees
// anything: under Many its allocator is made now, at the thread's start,
// rather than at its first allocation, mid-work, and a host that refuses its
// memory ends the process as out of memory; under One nothing is made, the
// one allocator being initialise's.
void adoptThread() noexcept;

// Headerless LIFO frame-stack state (5 pointers, zero constructors). Under
// `Threads::Many` each shard worker embeds its own `FrameStack` inside its
// `Worker` record (outliving macOS `dyld` TLV teardown) so `endWorker` frees
// every chunk reliably without relying on TLS destruction order.
struct FrameStack {
  char *first;
  char *top;
  char *limit;
  void *newest;
  void *spare;
};

// Bind the calling thread's frame stack to caller-owned storage (`Threads::Many`).
void bindThreadFrames(FrameStack *fs) noexcept;

// Release every heap chunk held by `fs` and zero its pointers.
void releaseFrameStack(FrameStack &fs) noexcept;

// Release any heap chunks kept on the calling thread's current LIFO frame stack.
void releaseThreadFrames() noexcept;

// `size` bytes of address space, whole pages, from the span's start, before
// any chunk: the runner's stacks, which so lie in the heap's first region.
// Null when the system refuses them.
char *reserveFirst(size_t size) noexcept;

// Raw memory, which is not a cell: `size` bytes, or the out-of-memory
// ending. reallocate moves a block to `size` bytes, its contents kept up to
// the smaller size, and keeps it where it is when its size class holds it.
void *allocate(size_t size);
void *reallocate(void *block, size_t size);

// The bytes an allocation of `size` takes, its size class's: a block of
// exactly that many ends where its class does, so bytesToEnd finds its end
// from any byte of it.
size_t classSize(size_t size);

// The bytes of a new chunk of a chain that grows by doubling (a lifetime's,
// the frame stack's): `older` the bytes of the chunk it goes after, 0 for
// the first, and room for `bytes` past the chunk's own `overhead`; at least
// twice the older chunk, so a chain of any size takes a number of chunks
// logarithmic in it, and at least a page, the host's unit of memory; then
// rounded to its size class, whose bytes are all the chunk's. Bytes no size
// holds are the out-of-memory ending.
size_t chunkBytes(size_t older, size_t bytes, size_t overhead);

// The bytes from `inside`, a byte of a block, to the block's end: what a
// chunk's trailer is found by, whatever its bytes hold.
size_t bytesToEnd(const void *inside);
void release(void *block);

// A cell of the runtime's own of `size` bytes, a string or a bignum, headed
// as a new counted cell in no constructor (IDRIS_RT_START_COUNTED,
// IDRIS_RT_INFO_UNTAGGED), the rest as the allocator gave it: its maker
// writes every field before anything reads it.
void *newCell(size_t size);

// A block of `size` bytes for a counted cell, its header unwritten:
// idris_rt_cell's, whose caller writes the header.
void *newBlock(size_t size);

// Frees the memory of a counted heap cell.
void freeCell(void *cell);
void freeCellSized(void *cell, size_t size);

// The heap cells the checked runtime allocated and has not freed, which a
// program case reads when main returns: the shipped runtime never reads or
// writes it, so no shipped program holds it (check-archive.sh).
// The program is single-threaded.
inline uint64_t cellsHeld = 0;

} // namespace rt::alloc
