// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Directories and the current one, on a POSIX system: Linux and macOS
// alike.
#include "Platform/Platform.h"
#include "Platform/Posix/Conventions.h"

#include <dirent.h>
#include <errno.h>
#include <stddef.h>
#include <sys/stat.h>
#include <unistd.h>

namespace rt::platform {

using posix::pointer;
using posix::status;

Outcome<Directory *> openDirectory(const char *path) noexcept { return pointer(opendir(path)); }

Failure closeDirectory(Directory *directory) noexcept { return status(closedir(directory)); }

// readdir gives null both at the end, errno left alone, and on a failure,
// errno set; so errno is cleared first, and what it holds after tells them
// apart.
Outcome<const char *> nextEntry(Directory *directory) noexcept {
  errno = 0;
  const dirent *entry = readdir(directory);
  if (entry == nullptr)
    return {nullptr, {errno}};
  return {entry->d_name, {0}};
}

Failure currentDirectory(char *buffer, size_t size) noexcept {
  return pointer(getcwd(buffer, size)).failure;
}

Failure changeDirectory(const char *path) noexcept { return status(chdir(path)); }

Failure createDirectory(const char *path) noexcept {
  return status(mkdir(path, S_IRWXU | S_IRWXG | S_IRWXO));
}

Failure removeDirectory(const char *path) noexcept { return status(rmdir(path)); }

} // namespace rt::platform
