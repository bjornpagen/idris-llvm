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

// The newest chunk's first frame byte, the stack's top, the chunk's end,
// the newest chunk, and the one spare chunk kept on pop. Under `Threads::One`
// (single-threaded user programs) this lives in plain static globals with zero
// TLS; under `Threads::Many` (sharded runtime) each shard worker has its own
// zero-constructor `thread_local` stack, drained on thread exit.
struct FrameStack {
  char *first;
  char *top;
  char *limit;
  Chunk *newest;
  Chunk *spare;
};

#define IDRIS_RT_FRAMES_THREADS_One 1
#define IDRIS_RT_FRAMES_THREADS_Many 0
#define IDRIS_RT_FRAMES_ONE_OF(t) IDRIS_RT_FRAMES_THREADS_##t
#define IDRIS_RT_FRAMES_ONE(t) IDRIS_RT_FRAMES_ONE_OF(t)
#if IDRIS_RT_FRAMES_ONE(IDRIS_RT_THREADS)
FrameStack g_stack{};
#else
thread_local FrameStack g_stack{};
#endif

char *framesOf(Chunk *chunk) { return reinterpret_cast<char *>(chunk + 1); }

size_t bytesOf(const Chunk *chunk) {
  return static_cast<size_t>(chunk->end - reinterpret_cast<const char *>(chunk));
}

// A chunk given back: the larger of it and the spare is kept.
void giveBack(Chunk *chunk) {
  if (g_stack.spare != nullptr && bytesOf(g_stack.spare) >= bytesOf(chunk)) {
    rt::alloc::release(chunk);
    return;
  }
  if (g_stack.spare != nullptr)
    rt::alloc::release(g_stack.spare);
  g_stack.spare = chunk;
}

// A push the newest chunk has no room for: the spare when it holds the
// frame, else a new chunk, sized as every chunk of a chain is
// (rt::alloc::chunkBytes), after the newest.
[[gnu::noinline]] char *pushPast(int64_t bytes) {
  size_t frame = static_cast<size_t>(bytes);
  Chunk *chunk = g_stack.spare;
  if (chunk != nullptr && bytesOf(chunk) - sizeof(Chunk) >= frame) {
    g_stack.spare = nullptr;
  } else {
    size_t size = rt::alloc::chunkBytes(
        g_stack.newest == nullptr ? 0 : bytesOf(g_stack.newest), frame, sizeof(Chunk));
    chunk = static_cast<Chunk *>(rt::alloc::allocate(size));
    chunk->end = reinterpret_cast<char *>(chunk) + size;
  }
  chunk->older = g_stack.newest;
  chunk->olderTop = g_stack.top;
  g_stack.newest = chunk;
  g_stack.first = framesOf(chunk);
  g_stack.limit = chunk->end;
  g_stack.top = g_stack.first + frame;
  return g_stack.first;
}

// A pop that emptied the newest chunk: the chunk below it, where there is
// one, is the newest again, its top where it stood, and the emptied chunk
// is kept as the spare or given back. The oldest chunk stays the newest
// when it empties, so a push after it takes no chunk.
[[gnu::noinline]] void popPast() {
  Chunk *chunk = g_stack.newest;
  if (chunk->older == nullptr)
    return;
  g_stack.newest = chunk->older;
  g_stack.first = framesOf(g_stack.newest);
  g_stack.limit = g_stack.newest->end;
  g_stack.top = chunk->olderTop;
  giveBack(chunk);
}

} // namespace

namespace rt::alloc {

void releaseThreadFrames() noexcept {
  if (g_stack.spare != nullptr) {
    release(g_stack.spare);
    g_stack.spare = nullptr;
  }
  Chunk *chunk = g_stack.newest;
  while (chunk != nullptr) {
    Chunk *older = chunk->older;
    release(chunk);
    chunk = older;
  }
  g_stack.first = nullptr;
  g_stack.top = nullptr;
  g_stack.limit = nullptr;
  g_stack.newest = nullptr;
}

} // namespace rt::alloc

// The next frame's `bytes` on the stack, contiguous: a bump of the top
// when the newest chunk holds them. The frame's first byte.
extern "C" [[gnu::always_inline]] char *idris_rt_frame_push(int64_t bytes) {
  if (bytes <= g_stack.limit - g_stack.top) [[likely]] {
    char *frame = g_stack.top;
    g_stack.top += bytes;
    return frame;
  }
  return pushPast(bytes);
}

// Where the top frame ends: its fields lie below, at the offsets of its
// kind's size, and its tag just below.
extern "C" [[gnu::always_inline]] char *idris_rt_frame_top(void) { return g_stack.top; }

// The top frame's `bytes` given back: the top put back by them, one
// compare telling whether that emptied the newest chunk.
extern "C" [[gnu::always_inline]] void idris_rt_frame_pop(int64_t bytes) {
  g_stack.top -= bytes;
  if (g_stack.top == g_stack.first) [[unlikely]]
    popPast();
}
