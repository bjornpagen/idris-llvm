// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Running on a stack of the runtime's own, on a POSIX system.
#include "Platform/Platform.h"

#include <pthread.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <unistd.h>

namespace {

// The slot each thread's guard is kept in, and what takes one still kept
// when its thread ends.
pthread_key_t guardSlot;
void (*guardEnd)(rt::platform::Guard *) = nullptr;

void endGuard(void *guard) { guardEnd(static_cast<rt::platform::Guard *>(guard)); }

} // namespace

namespace rt::platform {

// The thread's start is the caller's own, of the thread library's start
// type: a start and the task it runs are two kinds of function, and
// only the task's kind is ever called through a pointer the runtime
// itself holds.
bool runThread(void *(*fn)(void *), void *arg, char *stack, size_t size) noexcept {
  pthread_attr_t attributes;
  if (pthread_attr_init(&attributes) != 0)
    return false;
  pthread_t id;
  bool started = pthread_attr_setstack(&attributes, stack, size) == 0 &&
                 pthread_create(&id, &attributes, fn, arg) == 0;
  pthread_attr_destroy(&attributes);
  if (!started)
    return false;
  // The calling thread only waits, so every signal sent to the process (a
  // timeout's, an interrupt) is the running thread's: its handlers say where
  // the run is, which a thread waiting to join it cannot. The running thread
  // took the mask it was made with, which blocked none of them.
  sigset_t every;
  sigset_t before;
  sigfillset(&every);
  pthread_sigmask(SIG_BLOCK, &every, &before);
  pthread_join(id, nullptr);
  pthread_sigmask(SIG_SETMASK, &before, nullptr);
  return true;
}

void useSignalStack(char *p, size_t n) noexcept {
  stack_t alternate{};
  alternate.ss_sp = p;
  alternate.ss_size = n;
  sigaltstack(&alternate, nullptr);
}

void dropSignalStack() noexcept {
  stack_t none{};
  none.ss_flags = SS_DISABLE;
  sigaltstack(&none, nullptr);
}

// A thread's own slot, which the fault handler reads on the faulting thread
// without allocating: a thread that never kept a guard reads null.
bool guardsEnd(void (*atEnd)(Guard *guard)) noexcept {
  if (guardEnd == nullptr && pthread_key_create(&guardSlot, endGuard) != 0)
    return false;
  guardEnd = atEnd;
  return true;
}

void keepGuard(Guard *guard) noexcept { pthread_setspecific(guardSlot, guard); }

Guard *keptGuard() noexcept { return static_cast<Guard *>(pthread_getspecific(guardSlot)); }

// POSIX's least stack a thread may be given, which the C library sizes by
// what it keeps at the stack's top: its thread's descriptor and the static
// thread-local storage.
size_t threadStackMinimum() noexcept {
  long minimum = sysconf(_SC_THREAD_STACK_MIN);
  return minimum > 0 ? static_cast<size_t>(minimum) : 0;
}

} // namespace rt::platform
