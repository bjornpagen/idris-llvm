// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The system's clocks, through POSIX's clock_gettime, whose clock ids Linux
// and macOS both define.
#include "Platform/Platform.h"
#include "Platform/Posix/Conventions.h"

#include <stdint.h>
#include <time.h>

namespace {

// Each kind's clock id, for every kind of the specification's.
constexpr clockid_t clockOf(idr::clocks::ClockKind kind) {
  switch (kind) {
  case idr::clocks::ClockKind::Monotonic:
    return CLOCK_MONOTONIC;
  case idr::clocks::ClockKind::Utc:
    return CLOCK_REALTIME;
  case idr::clocks::ClockKind::Process:
    return CLOCK_PROCESS_CPUTIME_ID;
  case idr::clocks::ClockKind::Thread:
    return CLOCK_THREAD_CPUTIME_ID;
  }
}

} // namespace

namespace rt::platform {

Outcome<Instant> readClock(idr::clocks::ClockKind clock) noexcept {
  struct timespec reading {};
  Failure failure = posix::status(clock_gettime(clockOf(clock), &reading));
  return {{static_cast<int64_t>(reading.tv_sec), static_cast<int64_t>(reading.tv_nsec)}, failure};
}

} // namespace rt::platform
