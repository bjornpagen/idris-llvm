// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The thread's frame stack: where a recursion on a cycle of calls keeps its
// depth, a frame pushed once and popped once, so a push is a bump and a pop
// a subtraction, inline in the program, with a chunk taken or given back on
// the slow paths. A frame is its fields and its tag, laid out by the
// compiler, and holds no link to the frame below: within a chunk the frame
// below ends where a frame begins, so the top is the one copy of where the
// stack stands, and a frame's size, which the compiler knows at its push and
// its pop, moves it there and back. Chunks come from the heap, each at least
// twice the one below it, so a recursion of any depth takes a number of
// chunks logarithmic in it, and a strict host's limit counts them. The
// program is single-threaded: the stack is the runtime's.
#include "Alloc/Alloc.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

namespace {

// A chunk begins with the chunk below it, where that chunk's top stood when
// this one was taken, which a pop that empties this chunk makes the top
// again, and where its own bytes end; its frames follow.
struct Chunk {
  Chunk *older;
  char *olderTop;
  char *end;
};

// Under `Threads::One` (single-threaded user programs) the stack lives in plain
// static globals with zero TLS; under `Threads::Many` (sharded runtime) each
// worker binds `g_bound_stack` to the `FrameStack` embedded in its `Worker`
// record (`Start/Threads.cc`) so chunks are freed in `endWorker` even after
// macOS `dyld` tears down `thread_local` storage.
#define IDRIS_RT_FRAMES_THREADS_One 1
#define IDRIS_RT_FRAMES_THREADS_Many 0
#define IDRIS_RT_FRAMES_ONE_OF(t) IDRIS_RT_FRAMES_THREADS_##t
#define IDRIS_RT_FRAMES_ONE(t) IDRIS_RT_FRAMES_ONE_OF(t)
#if IDRIS_RT_FRAMES_ONE(IDRIS_RT_THREADS)
rt::alloc::FrameStack g_stack{};
inline rt::alloc::FrameStack &curStack() noexcept { return g_stack; }
#else
thread_local rt::alloc::FrameStack g_default_stack{};
thread_local rt::alloc::FrameStack *g_bound_stack = nullptr;
inline rt::alloc::FrameStack &curStack() noexcept {
  return g_bound_stack != nullptr ? *g_bound_stack : g_default_stack;
}
#endif

char *framesOf(Chunk *chunk) { return reinterpret_cast<char *>(chunk + 1); }

size_t bytesOf(const Chunk *chunk) {
  return static_cast<size_t>(chunk->end - reinterpret_cast<const char *>(chunk));
}

// A chunk given back: the larger of it and the spare is kept.
void giveBack(rt::alloc::FrameStack &fs, Chunk *chunk) {
  auto *spare = static_cast<Chunk *>(fs.spare);
  if (spare != nullptr && bytesOf(spare) >= bytesOf(chunk)) {
    rt::alloc::release(chunk);
    return;
  }
  if (spare != nullptr)
    rt::alloc::release(spare);
  fs.spare = chunk;
}

// A push the newest chunk has no room for: the spare when it holds the
// frame, else a new chunk, sized as every chunk of a chain is
// (rt::alloc::chunkBytes), after the newest.
[[gnu::noinline]] char *pushPast(int64_t bytes) {
  rt::alloc::FrameStack &fs = curStack();
  size_t frame = static_cast<size_t>(bytes);
  auto *chunk = static_cast<Chunk *>(fs.spare);
  auto *newest = static_cast<Chunk *>(fs.newest);
  if (chunk != nullptr && bytesOf(chunk) - sizeof(Chunk) >= frame) {
    fs.spare = nullptr;
  } else {
    size_t size = rt::alloc::chunkBytes(
        newest == nullptr ? 0 : bytesOf(newest), frame, sizeof(Chunk));
    chunk = static_cast<Chunk *>(rt::alloc::allocate(size));
    chunk->end = reinterpret_cast<char *>(chunk) + size;
  }
  chunk->older = newest;
  chunk->olderTop = fs.top;
  fs.newest = chunk;
  fs.first = framesOf(chunk);
  fs.limit = chunk->end;
  fs.top = fs.first + frame;
  return fs.first;
}

// A pop that emptied the newest chunk: the chunk below it, where there is
// one, is the newest again, its top where it stood, and the emptied chunk
// is kept as the spare or given back. The oldest chunk stays the newest
// when it empties, so a push after it takes no chunk.
[[gnu::noinline]] void popPast() {
  rt::alloc::FrameStack &fs = curStack();
  auto *chunk = static_cast<Chunk *>(fs.newest);
  if (chunk->older == nullptr)
    return;
  fs.newest = chunk->older;
  auto *next = static_cast<Chunk *>(fs.newest);
  fs.first = framesOf(next);
  fs.limit = next->end;
  fs.top = chunk->olderTop;
  giveBack(fs, chunk);
}

} // namespace

namespace rt::alloc {

void bindThreadFrames(FrameStack *fs) noexcept {
#if !IDRIS_RT_FRAMES_ONE(IDRIS_RT_THREADS)
  g_bound_stack = fs;
#else
  (void)fs;
#endif
}

void releaseFrameStack(FrameStack &fs) noexcept {
  if (fs.spare != nullptr) {
    release(fs.spare);
    fs.spare = nullptr;
  }
  auto *chunk = static_cast<Chunk *>(fs.newest);
  while (chunk != nullptr) {
    Chunk *older = chunk->older;
    release(chunk);
    chunk = older;
  }
  fs.first = nullptr;
  fs.top = nullptr;
  fs.limit = nullptr;
  fs.newest = nullptr;
}

void releaseThreadFrames() noexcept { releaseFrameStack(curStack()); }

} // namespace rt::alloc

// The next frame's `bytes` on the stack, contiguous: a bump of the top
// when the newest chunk holds them. The frame's first byte.
extern "C" [[gnu::always_inline]] char *idris_rt_frame_push(int64_t bytes) {
  rt::alloc::FrameStack &fs = curStack();
  if (bytes <= fs.limit - fs.top) [[likely]] {
    char *frame = fs.top;
    fs.top += bytes;
    return frame;
  }
  return pushPast(bytes);
}

// Where the top frame ends: its fields lie below, at the offsets of its
// kind's size, and its tag just below.
extern "C" [[gnu::always_inline]] char *idris_rt_frame_top(void) { return curStack().top; }

// The top frame's `bytes` given back: the top put back by them, one
// compare telling whether that emptied the newest chunk.
extern "C" [[gnu::always_inline]] void idris_rt_frame_pop(int64_t bytes) {
  rt::alloc::FrameStack &fs = curStack();
  fs.top -= bytes;
  if (fs.top == fs.first) [[unlikely]]
    popPast();
}
