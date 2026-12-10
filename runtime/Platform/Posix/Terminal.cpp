// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The terminal of standard input and output, on a POSIX system: raw mode
// through termios, and its size through TIOCGWINSZ, which Linux and macOS
// both define.
#include "Platform/Platform.h"
#include "Platform/Posix/Conventions.h"

#include <stdint.h>
#include <sys/ioctl.h>
#include <termios.h>
#include <unistd.h>

namespace {

// Standard input's mode before raw mode was first asked for, which
// restoreMode puts back.
struct termios initialMode;
bool modeSaved = false;

} // namespace

namespace rt::platform {

Failure rawMode() noexcept {
  struct termios mode {};
  if (Failure failure = posix::status(tcgetattr(STDIN_FILENO, &mode)))
    return failure;
  if (!modeSaved) {
    initialMode = mode;
    modeSaved = true;
  }
  mode.c_lflag &= ~static_cast<tcflag_t>(ECHO | ICANON);
  return posix::status(tcsetattr(STDIN_FILENO, TCSAFLUSH, &mode));
}

void restoreMode() noexcept {
  if (modeSaved)
    tcsetattr(STDIN_FILENO, TCSAFLUSH, &initialMode);
}

bool terminalSize(int64_t &columns, int64_t &rows) noexcept {
  struct winsize size {};
  if (ioctl(STDIN_FILENO, TIOCGWINSZ, &size) != 0 &&
      ioctl(STDOUT_FILENO, TIOCGWINSZ, &size) != 0)
    return false;
  columns = size.ws_col;
  rows = size.ws_row;
  return true;
}

} // namespace rt::platform
