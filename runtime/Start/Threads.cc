// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// A tool's other threads, which the tools' runtime alone has (Threads::Many,
// Alloc/Alloc.h): a program runs on one thread, so the runtime a program
// links has no way to start another that uses the heap, and a tool linked
// against it fails to link.
#include "Alloc/Alloc.h"
#include "End/End.h"
#include "Platform/Platform.h"
#include "Start/Start.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

static_assert(rt::alloc::threads == rt::alloc::Threads::Many,
              "only the tools' runtime, whose heap serves many threads, starts one");

namespace {

// A thread a tool's pool starts, as idris_rt_start_thread sets it up: the
// guard the C library put below its stack, which is what the thread keeps,
// and the region of its signal stack, given back when the thread ends. It
// lies at the region's top.
struct alignas(16) Worker {
  rt::platform::Guard guard;
  char *region;
  size_t bytes;
  rt::alloc::FrameStack frames;
};
static_assert(offsetof(Worker, guard) == 0, "a worker's kept guard is the worker");

// What the runner gave its thread, kept while fn runs. One runner runs at a
// time in a process.
rt::start::Given kept{};

// A worker ends with its guard kept: its frame chunks are freed from the
// `Worker`-owned `FrameStack` (still live even after macOS `dyld` clears TLV),
// then its signal stack is dropped before its region goes back.
void endWorker(rt::platform::Guard *guard) {
  auto *worker = reinterpret_cast<Worker *>(guard);
  rt::alloc::releaseFrameStack(worker->frames);
  rt::platform::dropSignalStack();
  rt::platform::release(worker->region, worker->bytes);
}

} // namespace

bool rt::start::PerThread<rt::alloc::Threads::Many>::prepare() noexcept {
  return rt::platform::guardsEnd(endWorker);
}

void rt::start::PerThread<rt::alloc::Threads::Many>::keep(const Given &given) noexcept {
  kept = given;
}

// The size the runner gave its thread, kept: a tool's other threads take
// it, and never read the host's part again.
extern "C" uint64_t idris_rt_thread_stack_bytes(void) { return kept.stack; }

// A tool's worker, on it, as it starts: a signal stack of the runner's
// thread's need behind a guard as large as its, the worker's record above
// it; the C library's guard below the worker's stack kept as the thread's,
// so reaching it ends the tool as reaching the runner's guard does; and the
// heap adopted, as the runner's thread adopts it, before the worker runs
// anything. Nothing wraps: run fitted the runner's two guards, stack and
// signal stack, rounded, in one region, and this is less.
extern "C" void idris_rt_start_thread(void) {
  size_t signal = rt::platform::roundUp(kept.signal + sizeof(Worker), rt::platform::pageSize());
  size_t bytes = kept.guard + signal;
  char *region = rt::platform::reserve(bytes);
  if (region == nullptr || !rt::platform::commit(region + kept.guard, signal))
    rt::end::end(rt::end::OutOfMemory{});
  auto *worker = reinterpret_cast<Worker *>(region + bytes) - 1;
  *worker = Worker{rt::platform::libraryGuard(), region, bytes, rt::alloc::FrameStack{}};
  rt::platform::useSignalStack(region + kept.guard, signal - sizeof(Worker));
  rt::platform::keepGuard(&worker->guard);
  rt::alloc::adoptThread();
  rt::alloc::bindThreadFrames(&worker->frames);
}
