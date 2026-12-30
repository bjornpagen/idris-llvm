// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Frame stack property against contiguous LIFO chunk model.
#include "checked.h"
#include "prop.h"
#include "runtime.h"

#include <stddef.h>
#include <stdint.h>
#include <sys/resource.h>

extern "C" int getrlimit(decltype(RLIMIT_AS), struct rlimit *limit)
    noexcept(noexcept(getrlimit(RLIMIT_AS, nullptr))) {
  limit->rlim_cur = limit->rlim_max = 128 << 20;
  return 0;
}

namespace {

constexpr prop::Mutant popKeepsTop{"leaves the top where the popped frame ended"};
constexpr size_t word = 8;
constexpr unsigned stepLimit = 300;

struct Frame { char *base; size_t size; uint8_t seed; };
uint8_t byteOf(const Frame &f, size_t at) { return static_cast<uint8_t>(f.seed + at * 7u); }

class Model {
public:
  bool runCase(FuzzedDataProvider &p) {
    depth_ = 0;
    bool holds = true;
    for (unsigned step = 0; holds && step < stepLimit && p.remaining_bytes() > 0; ++step)
      holds = depth_ == 0 || p.ConsumeBool() ? push(sizeOf(p), p.ConsumeIntegral<uint8_t>()) : pop();
    while (holds && depth_ > 0) holds = pop();
    return holds;
  }

private:
  static size_t sizeOf(FuzzedDataProvider &p) {
    size_t most = p.ConsumeIntegralInRange<unsigned>(0, 15) == 0 ? 48 * 1024 : 512;
    return word * p.ConsumeIntegralInRange<size_t>(1, most / word);
  }

  bool push(size_t size, uint8_t seed) {
    char *base = idris_rt_frame_push(static_cast<int64_t>(size));
    if (reinterpret_cast<uintptr_t>(base) % word != 0) {
      prop::explain("push %zu at depth %u misaligned (%p)", size, depth_, static_cast<void *>(base));
      return false;
    }
    if (idris_rt_frame_top() != base + size) {
      prop::explain("push %zu at depth %u: top mismatch", size, depth_);
      return false;
    }
    Frame f{base, size, seed};
    for (size_t at = 0; at < size; ++at) base[at] = static_cast<char>(byteOf(f, at));
    frames_[depth_++] = f;
    return true;
  }

  bool pop() {
    Frame f = frames_[--depth_];
    for (size_t at = 0; at < f.size; ++at)
      if (static_cast<uint8_t>(f.base[at]) != byteOf(f, at)) {
        prop::explain("pop at depth %u: byte %zu/%zu corrupted", depth_, at, f.size);
        return false;
      }
    idris_rt_frame_pop(static_cast<int64_t>(f.size));
    if (depth_ == 0) return true;
    const Frame &below = frames_[depth_ - 1];
    char *expected = prop::planted(popKeepsTop) ? f.base + f.size : below.base + below.size;
    if (idris_rt_frame_top() != expected) {
      prop::explain("pop at depth %u: top mismatch", depth_);
      return false;
    }
    return true;
  }

  Frame frames_[stepLimit];
  unsigned depth_ = 0;
};

Model model;

void descend() {
  constexpr unsigned frames = 900'000;
  for (unsigned i = 0; i < frames; ++i) idris_rt_frame_push(48);
  for (unsigned i = 0; i < frames; ++i) idris_rt_frame_pop(48);
}

int properties(int argc, char **argv) {
  prop::Run run(argc, argv);
  run.property("frame-stack", popKeepsTop, [](FuzzedDataProvider &p) { return model.runCase(p); });
  descend();
  descend();
  return run.finish();
}

} // namespace

int main(int argc, char **argv) { return prop::onRuntime(argc, argv, "frame-stack", properties); }