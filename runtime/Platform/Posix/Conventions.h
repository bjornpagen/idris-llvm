// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The C library's ways of saying that a call failed, each read into the
// Failure the platform's calls give (Platform.h): errno read at once,
// beside the result it explains, before anything else can set it.
#pragma once

#include "Platform/Platform.h"

#include <errno.h>
#include <sys/types.h>

namespace rt::platform::posix {

// A call that gives 0, or -1 and errno.
inline Failure status(int result) noexcept { return {result == 0 ? 0 : errno}; }

// A call that gives a pointer, or null and errno.
template <class T>
Outcome<T *> pointer(T *result) noexcept {
  return {result, {result != nullptr ? 0 : errno}};
}

// A call that gives a descriptor, or -1 and errno.
inline Outcome<int> descriptor(int result) noexcept { return {result, {result >= 0 ? 0 : errno}}; }

// A call that gives a count, or -1 and errno.
inline Outcome<size_t> count(ssize_t result) noexcept {
  return result >= 0 ? Outcome<size_t>{static_cast<size_t>(result), {0}}
                     : Outcome<size_t>{0, {errno}};
}

} // namespace rt::platform::posix
