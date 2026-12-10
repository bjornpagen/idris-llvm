// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The thread's frame stack (runtime/Alloc/Frames.cpp) against a model of
// what the runtime says it means: a stack of frames, each the bytes its
// push took, contiguous within a chunk, read below where the top frame ends
// (idris_rt_frame_top) and given back by its size (idris_rt_frame_pop).
// Each case runs operations as compiled code does: a push of a frame of a
// size drawn from a word to past a chunk, whose bytes it writes; a pop,
// which reads the top frame where it ends, checks every byte of it, and
// gives it back; and a bounce, pushes and pops alternating, which at a
// chunk's edge takes the spare. After every push the top is where the new
// frame ends, and after every pop where the frame below ends. At a case's
// end every frame is popped. A fixed list of cases foresees only the chunk
// edges its author thought of; this searches them.
#include "checked.h"
#include "prop.h"
#include "runtime.h"

#include <stddef.h>
#include <stdint.h>

namespace {

// The fault the property must notice, planted in its model (prop.h): a pop
// that leaves the top where the popped frame ended, as a pop that gave
// nothing back would. Planted, the model expects that top after every pop
// with a frame below, and the runtime, which gives the frame back, differs.
constexpr prop::Mutant popKeepsTop{"leaves the top where the popped frame ended"};

// A word, the unit every frame is a multiple of, as the compiler sizes it.
constexpr size_t word = 8;
// The most frames a case keeps pushed, and the most operations it runs.
constexpr unsigned frameLimit = 256;
constexpr unsigned stepLimit = 300;

// A case's classes: whether its frames stayed within one chunk or crossed a
// chunk's edge.
constexpr const char *edgeNames[] = {"within one chunk", "crossed a chunk's edge"};
constexpr prop::Classes edges = prop::classesOf<edgeNames>();

// A frame the model holds: where its push put it, its size, and the seed of
// the bytes written there.
struct Frame {
  char *base;
  size_t size;
  uint8_t seed;
};

uint8_t byteOf(const Frame &frame, size_t at) {
  return static_cast<uint8_t>(frame.seed + at * 7u);
}

class Model {
public:
  bool runCase(FuzzedDataProvider &provider, prop::Tally &tally) {
    depth_ = 0;
    crossed_ = false;
    bool holds = true;
    for (unsigned step = 0; holds && step < stepLimit && provider.remaining_bytes() > 0; ++step) {
      switch (provider.ConsumeIntegralInRange<unsigned>(0, 2)) {
      case 0:
        holds = depth_ < frameLimit ? push(sizeOf(provider), provider.ConsumeIntegral<uint8_t>())
                                    : pop();
        break;
      case 1:
        holds = depth_ > 0 ? pop() : push(sizeOf(provider), provider.ConsumeIntegral<uint8_t>());
        break;
      default:
        holds = bounce(sizeOf(provider), provider.ConsumeIntegralInRange<unsigned>(1, 4));
        break;
      }
    }
    while (holds && depth_ > 0)
      holds = pop();
    tally.classify({&edges, crossed_ ? 1u : 0u});
    return holds;
  }

private:
  // A word to a few hundred bytes most often; one draw in sixteen, up to
  // past a chunk: the first chunk is at least a page, and each after it at
  // least twice the one below.
  static size_t sizeOf(FuzzedDataProvider &provider) {
    size_t most = provider.ConsumeIntegralInRange<unsigned>(0, 15) == 0 ? 48 * 1024 : 512;
    return word * provider.ConsumeIntegralInRange<size_t>(1, most / word);
  }

  bool push(size_t size, uint8_t seed) {
    char *before = idris_rt_frame_top();
    char *base = idris_rt_frame_push(static_cast<int64_t>(size));
    if (reinterpret_cast<uintptr_t>(base) % word != 0) {
      prop::explain("push of %zu at depth %u: its frame starts off a word, at %p", size, depth_,
                    static_cast<void *>(base));
      return false;
    }
    // A frame not at the old top is in a new chunk or the spare.
    if (base != before)
      crossed_ = true;
    if (idris_rt_frame_top() != base + size) {
      prop::explain("push of %zu at depth %u: the top is not where the frame ends", size, depth_);
      return false;
    }
    Frame frame{base, size, seed};
    for (size_t at = 0; at < size; ++at)
      base[at] = static_cast<char>(byteOf(frame, at));
    frames_[depth_++] = frame;
    return true;
  }

  bool pop() {
    Frame frame = frames_[--depth_];
    char *top = idris_rt_frame_top();
    if (top != frame.base + frame.size) {
      prop::explain("pop at depth %u: the top is not where the top frame, of %zu, ends", depth_,
                    frame.size);
      return false;
    }
    const char *start = top - frame.size;
    for (size_t at = 0; at < frame.size; ++at)
      if (static_cast<uint8_t>(start[at]) != byteOf(frame, at)) {
        prop::explain("pop at depth %u: byte %zu of a frame of %zu is not the one its push wrote",
                      depth_, at, frame.size);
        return false;
      }
    idris_rt_frame_pop(static_cast<int64_t>(frame.size));
    if (depth_ == 0)
      return true;
    const Frame &below = frames_[depth_ - 1];
    char *expected =
        prop::planted(popKeepsTop) ? frame.base + frame.size : below.base + below.size;
    if (idris_rt_frame_top() != expected) {
      prop::explain("pop at depth %u: the top is not where the frame below, of %zu, ends", depth_,
                    below.size);
      return false;
    }
    return true;
  }

  // Pushes and pops alternating, each frame of `size`: at a chunk's edge,
  // the chunk each push takes is the one the pop before it kept.
  bool bounce(size_t size, unsigned times) {
    for (unsigned i = 0; i < times && depth_ < frameLimit; ++i)
      if (!push(size, static_cast<uint8_t>(i)) || !pop())
        return false;
    return true;
  }

  Frame frames_[frameLimit];
  unsigned depth_ = 0;
  bool crossed_ = false;
};

Model model;

int properties(int argc, char **argv) {
  prop::Run run(argc, argv);
  run.property("frame-stack", popKeepsTop, [](FuzzedDataProvider &provider, prop::Tally &tally) {
    return model.runCase(provider, tally);
  });
  return run.finish();
}

} // namespace

int main(int argc, char **argv) {
  return prop::onRuntime(argc, argv, "frame-stack", properties);
}
