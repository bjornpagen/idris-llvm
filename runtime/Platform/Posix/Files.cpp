// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Files by descriptor, reading and writing a descriptor, and what the system
// says of an open descriptor, on a POSIX system. The names of a stat's
// times, where Linux and macOS differ, are the operating system's unit's
// (statTimes).
#include "Platform/Platform.h"
#include "Platform/Posix/Conventions.h"
#include "idris_rt.h"

#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/select.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>

namespace {

// The flags open takes for each access, as fopen opens its mode.
constexpr int flagsOf(rt::platform::Access access) {
  using enum rt::platform::Access;
  switch (access) {
  case Read:
    return O_RDONLY;
  case WriteTruncate:
    return O_WRONLY | O_CREAT | O_TRUNC;
  case Append:
    return O_WRONLY | O_CREAT | O_APPEND;
  case ReadWrite:
    return O_RDWR;
  case ReadWriteTruncate:
    return O_RDWR | O_CREAT | O_TRUNC;
  case ReadAppend:
    return O_RDWR | O_CREAT | O_APPEND;
  }
}

// What a file made by open may be: read and written by everyone, less the
// process's umask, as fopen makes one.
constexpr mode_t madeMode = S_IRUSR | S_IWUSR | S_IRGRP | S_IWGRP | S_IROTH | S_IWOTH;

} // namespace

namespace rt::platform {

using posix::count;
using posix::descriptor;
using posix::status;

Outcome<int> openFile(const char *path, Access access) noexcept {
  return descriptor(open(path, flagsOf(access), madeMode));
}

Failure closeFile(int fd) noexcept { return status(close(fd)); }

bool seekBack(int fd, size_t n) noexcept {
  return lseek(fd, -static_cast<off_t>(n), SEEK_CUR) != -1;
}

// C's remove: a file unlinked, an empty directory removed.
Failure removeFile(const char *path) noexcept { return status(remove(path)); }

Failure changeMode(const char *path, int64_t mode) noexcept {
  return status(chmod(path, static_cast<mode_t>(mode)));
}

Outcome<int64_t> fileSize(int fd) noexcept {
  struct stat file {};
  if (Failure failure = status(fstat(fd, &file)))
    return {0, failure};
  return {static_cast<int64_t>(file.st_size), {0}};
}

Outcome<FileTimes> fileTimes(int fd) noexcept {
  struct stat file {};
  if (Failure failure = status(fstat(fd, &file)))
    return {{}, failure};
  const StatTimes stamps = statTimes(file);
  using enum idr::files::FileTimeField;
  FileTimes times{};
  times[AccessSeconds] = static_cast<int64_t>(stamps.access.tv_sec);
  times[AccessNanoseconds] = static_cast<int64_t>(stamps.access.tv_nsec);
  times[ModifiedSeconds] = static_cast<int64_t>(stamps.modified.tv_sec);
  times[ModifiedNanoseconds] = static_cast<int64_t>(stamps.modified.tv_nsec);
  times[StatusSeconds] = static_cast<int64_t>(stamps.changed.tv_sec);
  times[StatusNanoseconds] = static_cast<int64_t>(stamps.changed.tv_nsec);
  return {times, {0}};
}

Outcome<int64_t> waitForInput(int fd) noexcept {
  if (fd < 0 || fd >= FD_SETSIZE)
    return {0, {EINVAL}};
  fd_set ready;
  FD_ZERO(&ready);
  FD_SET(fd, &ready);
  struct timeval second {};
  second.tv_sec = 1;
  int found = select(fd + 1, &ready, nullptr, nullptr, &second);
  return {found, {found >= 0 ? 0 : errno}};
}

bool isTerminal(int fd) noexcept { return isatty(fd) == 1; }

// A write a signal interrupts before it wrote anything is tried again, as
// the C library's stdio does; any other failure abandons the rest. A write
// that wrote nothing and did not fail is tried again too, as musl's and
// glibc's stdio loops take it: its count is the progress, and only -1 is a
// failure, with a code. errno is read here, inline, so nothing it calls
// leaves the baseline.
IDRIS_RT_BASELINE Failure writeAll(int fd, const char *p, size_t n) noexcept {
  while (n > 0) {
    ssize_t written = write(fd, p, n);
    if (written < 0 && errno == EINTR)
      continue;
    if (written < 0)
      return {errno};
    p += written;
    n -= static_cast<size_t>(written);
  }
  return {0};
}

// A read a signal interrupts before it read anything is asked again, as a
// write is.
Outcome<size_t> readSome(int fd, char *p, size_t n) noexcept {
  ssize_t got;
  do
    got = read(fd, p, n);
  while (got < 0 && errno == EINTR);
  return count(got);
}

} // namespace rt::platform
