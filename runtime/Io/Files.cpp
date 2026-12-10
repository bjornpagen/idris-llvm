// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Base's files (System.File): opening a file, which reads base's mode text
// once into what it is opened for; what base asks of any stream; and the
// files at a path. An open file is a slot of the handle table holding its
// channel (Channels.cpp); the standard streams are the table's first
// slots, and stay open.
#include "Io/Io.h"
#include "Platform/Platform.h"
#include "idris_rt.h"

#include <errno.h>
#include <stddef.h>
#include <stdint.h>

namespace {

using rt::platform::Access;

// Base's mode text, read at the open into what the file is opened for:
// `r`, `w` or `a`, then `+` for reading and writing both, with any `b`,
// which a POSIX file ignores, as fopen reads them. False for any other
// text, which fopen refuses.
bool accessOf(const idris_rt_str *mode, Access &access) {
  const char *text = idris_rt_str_bytes(mode);
  size_t n = mode->bytes;
  if (n == 0)
    return false;
  bool plus = false;
  for (size_t i = 1; i < n; ++i) {
    if (text[i] == '+' && !plus)
      plus = true;
    else if (text[i] != 'b')
      return false;
  }
  switch (text[0]) {
  case 'r':
    access = plus ? Access::ReadWrite : Access::Read;
    return true;
  case 'w':
    access = plus ? Access::ReadWriteTruncate : Access::WriteTruncate;
    return true;
  case 'a':
    access = plus ? Access::ReadAppend : Access::Append;
    return true;
  default:
    return false;
  }
}

} // namespace

namespace rt::io {

int64_t pollDescriptor(int descriptor) { return status(rt::platform::waitForInput(descriptor)); }

} // namespace rt::io

// fopen's: the file at a path, opened for the mode base's Mode writes ("r",
// "w", "a", with "+" or "b" as fopen takes them), as a new file handle;
// null when it cannot be opened, with EINVAL for a mode that is none.
extern "C" int64_t idris_rt_io_file_open(const idris_rt_str *path, const idris_rt_str *mode) {
  Access access;
  if (!accessOf(mode, access)) {
    rt::io::fail({EINVAL});
    return idr::handles::nullHandle;
  }
  rt::platform::Outcome<int> opened = rt::platform::openFile(rt::io::CText(path).get(), access);
  if (opened.failure) {
    rt::io::fail(opened.failure);
    return idr::handles::nullHandle;
  }
  int64_t handle = rt::io::newSlot(rt::io::Kind::File);
  rt::io::slotOf(handle).channel = rt::io::openChannel(opened.value, access);
  return handle;
}

// fclose's: closes a file, writing what it has pending, and frees its
// handle. A standard stream stays open, since the runtime writes and reads
// it: closing standard output writes what it has pending.
extern "C" void idris_rt_io_file_close(int64_t file) {
  rt::io::withStream(file, [](const rt::io::Stream auto &stream) { stream.close(); });
}

// ferror's: 1 once a read or a write on the stream failed, else 0. A handle
// that is not open has failed (EBADF).
extern "C" int64_t idris_rt_io_file_error(int64_t file) {
  return rt::io::withStream(file, [](const rt::io::Stream auto &stream) -> int64_t {
    return stream.failed() ? 1 : 0;
  });
}

// feof's: 1 when the last read of the stream's descriptor met the end of
// its input, else 0: standard input's, or an open file's. Standard output
// and error have none, and a handle that is not open has none either
// (EBADF).
extern "C" int64_t idris_rt_io_eof(int64_t handle) {
  return rt::io::withStream(handle, [](const rt::io::Stream auto &stream) -> int64_t {
    return stream.ended() ? 1 : 0;
  });
}

// fflush's: writes what the stream has pending, 0, or -1 when that failed or
// the handle is not open. Standard output writes its buffer, a file its
// channel's; standard input and error have nothing pending.
extern "C" int64_t idris_rt_io_file_flush(int64_t file) {
  return rt::io::withStream(file, [](const rt::io::Stream auto &stream) -> int64_t {
    return stream.flush() ? 0 : -1;
  });
}

// remove's: 0, or -1 when the file at the path cannot be removed.
extern "C" int64_t idris_rt_io_file_remove(const idris_rt_str *path) {
  return rt::io::status(rt::platform::removeFile(rt::io::CText(path).get()));
}

// chmod's: sets the permission bits of the file at the path to `mode`; 0, or
// -1 when it cannot.
extern "C" int64_t idris_rt_io_file_chmod(const idris_rt_str *path, int64_t mode) {
  return rt::io::status(rt::platform::changeMode(rt::io::CText(path).get(), mode));
}

// The size in bytes of the file the handle names, as fstat gives it (what a
// file's channel has pending is not in it yet), or -1 when it cannot be
// read. A handle that is not open has no descriptor, which fstat refuses as
// such.
extern "C" int64_t idris_rt_io_file_size(int64_t file) {
  return rt::io::status(rt::platform::fileSize(rt::io::descriptorOf(file)));
}

// Whether the stream has input ready, waiting up to a second for it, as
// select says: 1 when it has, 0 when it has not, -1 on a failure or when the
// handle is not open. A channel's bytes read ahead are ready at once.
extern "C" int64_t idris_rt_io_file_poll(int64_t file) {
  return rt::io::withStream(file, [](const rt::io::Stream auto &stream) { return stream.poll(); });
}

// isatty's: 1 when the stream is a terminal, else 0, as for a handle that is
// not open, whose missing descriptor isatty refuses.
extern "C" int64_t idris_rt_io_file_is_tty(int64_t file) {
  return rt::platform::isTerminal(rt::io::descriptorOf(file)) ? 1 : 0;
}
