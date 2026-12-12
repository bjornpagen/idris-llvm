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

// The runner waits for the program to finish before it resumes.
struct FrameStack {
  char *first;
  char *top;
  char *limit;
  Chunk *newest;
  Chunk *spare;
};

FrameStack frames{};

char *framesOf(Chunk *chunk) { return reinterpret_cast<char *>(chunk + 1); }

size_t bytesOf(const Chunk *chunk) {
  return static_cast<size_t>(chunk->end - reinterpret_cast<const char *>(chunk));
}

// A chunk given back: the larger of it and the spare is kept.
void giveBack(Chunk *chunk) {
  auto *spare = frames.spare;
  if (spare != nullptr && bytesOf(spare) >= bytesOf(chunk)) {
    rt::alloc::release(chunk);
    return;
  }
  if (spare != nullptr)
    rt::alloc::release(spare);
  frames.spare = chunk;
}

// A push the newest chunk has no room for: the spare when it holds the
// frame, else a new chunk, sized as every chunk of a chain is
// (rt::alloc::chunkBytes), after the newest.
[[gnu::noinline]] char *pushPast(int64_t bytes) {
  size_t frame = static_cast<size_t>(bytes);
  auto *chunk = frames.spare;
  auto *newest = frames.newest;
  if (chunk != nullptr && bytesOf(chunk) - sizeof(Chunk) >= frame) {
    frames.spare = nullptr;
  } else {
    size_t size = rt::alloc::chunkBytes(
        newest == nullptr ? 0 : bytesOf(newest), frame, sizeof(Chunk));
    chunk = static_cast<Chunk *>(rt::alloc::allocate(size));
    chunk->end = reinterpret_cast<char *>(chunk) + size;
  }
  chunk->older = newest;
  chunk->olderTop = frames.top;
  frames.newest = chunk;
  frames.first = framesOf(chunk);
  frames.limit = chunk->end;
  frames.top = frames.first + frame;
  return frames.first;
}

// A pop that emptied the newest chunk: the chunk below it, where there is
// one, is the newest again, its top where it stood, and the emptied chunk
// is kept as the spare or given back. The oldest chunk stays the newest
// when it empties, so a push after it takes no chunk.
[[gnu::noinline]] void popPast() {
  auto *chunk = frames.newest;
  if (chunk->older == nullptr)
    return;
  frames.newest = chunk->older;
  auto *next = frames.newest;
  frames.first = framesOf(next);
  frames.limit = next->end;
  frames.top = chunk->olderTop;
  giveBack(chunk);
}

} // namespace

namespace rt::alloc {

void releaseFrames() noexcept {
  if (frames.spare != nullptr)
    release(frames.spare);
  for (auto *chunk = frames.newest; chunk != nullptr;) {
    Chunk *older = chunk->older;
    release(chunk);
    chunk = older;
  }
  frames = {};
}

} // namespace rt::alloc

// The next frame's `bytes` on the stack, contiguous: a bump of the top
// when the newest chunk holds them. The frame's first byte.
extern "C" [[gnu::always_inline]] char *idris_rt_frame_push(int64_t bytes) {
  if (bytes <= frames.limit - frames.top) [[likely]] {
    char *frame = frames.top;
    frames.top += bytes;
    return frame;
  }
  return pushPast(bytes);
}

// Where the top frame ends: its fields lie below, at the offsets of its
// kind's size, and its tag just below.
extern "C" [[gnu::always_inline]] char *idris_rt_frame_top(void) { return frames.top; }

// The top frame's `bytes` given back: the top put back by them, one
// compare telling whether that emptied the newest chunk.
extern "C" [[gnu::always_inline]] void idris_rt_frame_pop(int64_t bytes) {
  frames.top -= bytes;
  if (frames.top == frames.first) [[unlikely]]
    popPast();
}
