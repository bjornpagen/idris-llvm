// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Running a function on a stack of its known size, behind a guard whose
// fault is the runtime's internal error, with a signal stack of its own
// behind a guard of its own; and the heap set up before it, once.
#include "Alloc/Alloc.h"
#include "End/End.h"
#include "Platform/Platform.h"
#include "Start/Start.h"
#include "cpu_features.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

// What code outside the compiled code takes on a stack below any of its
// frames, which no compiler sizes: the C library's, GMP's and compiler-rt's
// frames, measured for the target and kept in its entry (CMakeLists.txt).
// One margin, which the runner adds to a program's plan and a tool's alike.
#ifndef IDRIS_RT_OUTSIDE_STACK_BYTES
#error "the target entry gives the stack outside code takes (IDRIS_RT_OUTSIDE_STACK_BYTES)"
#endif

// The program CPU's features as LLVM names them, from the target's entry
// (CMakeLists.txt): what the target's programs are compiled to use.
#ifndef IDRIS_RT_PROGRAM_CPU_FEATURES
#error "the target entry gives the program CPU's features (IDRIS_RT_PROGRAM_CPU_FEATURES)"
#endif

namespace {

constexpr size_t outsideBytes = IDRIS_RT_OUTSIDE_STACK_BYTES;

// The processor features a tool needs, as the startup check's bits: the
// runtime's native code it links calls the target's simdutf kernels, whose
// features are the program CPU's. A constant of the runtime's build, which
// is the target's, so no tool restates it.
constexpr uint64_t toolCpuFeatures = rt::platform::featureBitsOf(IDRIS_RT_PROGRAM_CPU_FEATURES);

// What the runner keeps for the threads that run the runtime's code: a
// name of its own, since inside rt::start `PerThread` is the template.
using Kept = rt::start::PerThread<rt::alloc::threads>;

// A fault on its thread's stack guard: the compiler sized the stack from
// every frame the code on it can stack, so reaching the guard is its bug,
// or the runtime's. Any other fault is not the runner's, and returning gives
// it the action it had before.
void onFault(uintptr_t address) {
  if (const rt::platform::Guard *guard = Kept::keptGuard();
      guard != nullptr && guard->holds(address))
    rt::end::end(rt::end::StackExhausted{});
}

struct Task {
  void (*fn)(void *);
  void *arg;
  char *signalStack;
  size_t signalSize;
  rt::platform::Guard guard;
};

// The thread adopts the heap before fn runs, as a tool's worker does as it
// starts. The task's guard lies in the runner's region, which run gives
// back, so the thread keeps it only while fn runs.
void *runTask(void *argument) {
  auto &task = *static_cast<Task *>(argument);
  rt::platform::useSignalStack(task.signalStack, task.signalSize);
  Kept::keepGuard(&task.guard);
  rt::alloc::adoptThread();
  task.fn(task.arg);
  rt::alloc::releaseThreadFrames();
  Kept::keepGuard(nullptr);
  return nullptr;
}

// `a + b` rounded up to whole pages, or false where it wraps.
bool pages(size_t a, size_t b, size_t &rounded) {
  constexpr size_t page = rt::platform::pageSize();
  size_t sum;
  if (__builtin_add_overflow(a, b, &sum) || __builtin_add_overflow(sum, page - 1, &sum))
    return false;
  rounded = sum / page * page;
  return true;
}

} // namespace

idris_rt_ran rt::start::run(void (*fn)(void *), void *arg, const idris_rt_stack_plan &plan,
                            size_t limit) noexcept {
  if (!rt::alloc::initialise(limit))
    return IDRIS_RT_REFUSED;
  pointGmp();
  // Each part a whole number of pages: the guard at least a page and at
  // least the largest frame, so no frame steps over it; the stack and the
  // signal stack what the plan says, with what outside code, the host's
  // thread and its signal delivery take on them.
  size_t guard, own, stack, need, signal, region;
  if (!pages(plan.frame_bytes > 0 ? plan.frame_bytes : 1, 0, guard) ||
      __builtin_add_overflow(plan.stack_bytes, outsideBytes, &own) ||
      !pages(own, rt::platform::threadStackMinimum(), stack) ||
      __builtin_add_overflow(plan.signal_bytes, outsideBytes, &need) ||
      __builtin_add_overflow(need, rt::platform::signalStackMinimum(), &need) ||
      !pages(need, 0, signal) || __builtin_add_overflow(guard * 2, stack, &region) ||
      __builtin_add_overflow(region, signal, &region) || !Kept::prepare())
    return IDRIS_RT_REFUSED;
  char *base = rt::alloc::reserveFirst(region);
  if (base == nullptr)
    return IDRIS_RT_REFUSED;
  char *stackLow = base + guard;
  char *signalLow = stackLow + stack + guard;
  if (!rt::platform::commit(stackLow, stack) || !rt::platform::commit(signalLow, signal)) {
    rt::platform::release(base, region);
    return IDRIS_RT_REFUSED;
  }
  Kept::keep({guard, stack, need});
  rt::platform::catchFaults(onFault);
  auto low = reinterpret_cast<uintptr_t>(base);
  Task task{fn, arg, signalLow, signal, {low, low + guard}};
  bool ran = rt::platform::runThread(runTask, &task, stackLow, stack);
  Kept::keep({});
  rt::platform::release(base, region);
  return ran ? IDRIS_RT_RAN : IDRIS_RT_REFUSED;
}

// The tools' runner: their stack is their build's measured need (idris-llvm
// and its sibling tools pass it), their name the one every message of the
// runtime's begins with, and their heap bounded by nothing but the machine.
// The tools run here without idris_rt_start, so it passes the same startup
// check first, against what the runtime's own native code needs.
extern "C" idris_rt_ran idris_rt_run_on_stack(void (*fn)(void *), void *arg,
                                              const idris_rt_stack_plan *plan, const char *name,
                                              size_t name_bytes) {
  rt::end::name(name, name_bytes);
  rt::start::checkMachine(toolCpuFeatures);
  return rt::start::run(fn, arg, *plan, SIZE_MAX);
}

// The bytes a process may still commit before its host kills it, as a
// Linux host's cgroup files under `root` state it: "" for this host's own,
// a directory a test planted a host's tree in (its proc/self/cgroup,
// proc/self/mountinfo, proc/meminfo and the cgroup hierarchy they name)
// otherwise; UINT64_MAX where no limit holds. The same reader on every
// target, so a test plants the same trees on all of them.
extern "C" uint64_t idris_rt_commit_limit(const char *root) {
  return rt::platform::cgroupLimit(root);
}
