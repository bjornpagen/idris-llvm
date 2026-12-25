// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The thread's frame stack (runtime/rust/frames.rs) against a model of
// what the runtime says it means: a stack of frames, each the bytes its
// push took, contiguous within a chunk, read below where the top frame ends
// (idris_rt_frame_top) and given back by its size (idris_rt_frame_pop).
// Each case draws pushes and pops, and ends when every frame is popped. A
// frame is a word to past a chunk, written whole and checked byte for byte
// before its pop. After a push the top is where the new frame ends, and
// after a pop where the frame below ends. One descent is also made twice in
// a heap with room for it: the second needs no more.
#include "checked.h"
#include "prop.h"
#include "runtime.h"

#include <stddef.h>
#include <stdint.h>
#include <sys/resource.h>

// The runtime reads its heap's size from the host's limit on address space.
// Linked before the system's, this states one on a host that takes none.
// It is written to agree with glibc's declaration too, which differs in the
// first parameter and in noexcept, but it has not been compiled on Linux.
extern "C" int getrlimit(decltype(RLIMIT_AS), struct rlimit *limit)
    noexcept(noexcept(getrlimit(RLIMIT_AS, nullptr))) {
  limit->rlim_cur = limit->rlim_max = 128 << 20;
  return 0;
}

namespace {

// The fault the property must notice, planted in its model (prop.h): a pop
// that leaves the top where the popped frame ended, as a pop that gave
// nothing back would. Planted, the model expects that top after every pop
// with a frame below, and the runtime, which gives the frame back, differs.
constexpr prop::Mutant popKeepsTop{"leaves the top where the popped frame ended"};

// A word, the unit every frame is a multiple of, as the compiler sizes it.
constexpr size_t word = 8;
// The most operations a case draws, and so the most frames it holds.
constexpr unsigned stepLimit = 300;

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
  bool runCase(FuzzedDataProvider &provider) {
    depth_ = 0;
    bool holds = true;
    for (unsigned step = 0; holds && step < stepLimit && provider.remaining_bytes() > 0; ++step)
      holds = depth_ == 0 || provider.ConsumeBool()
                  ? push(sizeOf(provider), provider.ConsumeIntegral<uint8_t>())
                  : pop();
    while (holds && depth_ > 0)
      holds = pop();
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
    char *base = idris_rt_frame_push(static_cast<int64_t>(size));
    if (reinterpret_cast<uintptr_t>(base) % word != 0) {
      prop::explain("push of %zu at depth %u: its frame starts off a word, at %p", size, depth_,
                    static_cast<void *>(base));
      return false;
    }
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
    for (size_t at = 0; at < frame.size; ++at)
      if (static_cast<uint8_t>(frame.base[at]) != byteOf(frame, at)) {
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

  Frame frames_[stepLimit];
  unsigned depth_ = 0;
};

Model model;

// Out of memory ends the process, with status 111.
void descend() {
  constexpr unsigned frames = 900'000;
  for (unsigned i = 0; i < frames; ++i)
    idris_rt_frame_push(48);
  for (unsigned i = 0; i < frames; ++i)
    idris_rt_frame_pop(48);
}

int properties(int argc, char **argv) {
  prop::Run run(argc, argv);
  run.property("frame-stack", popKeepsTop, [](FuzzedDataProvider &provider, prop::Tally &) {
    return model.runCase(provider);
  });
  // After the cases: a pop that loses its place would hide its fault from them.
  descend();
  descend();
  return run.finish();
}

} // namespace

int main(int argc, char **argv) {
  return prop::onRuntime(argc, argv, "frame-stack", properties);
}
