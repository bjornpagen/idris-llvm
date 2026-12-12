// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Writing and reading a range of a byte array on a handle: Data.Buffer's
// transfers.
#include "Io/Io.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

// Writes the bytes [offset, offset + count) of a byte array to a handle's
// stream, in order with every other write to it: standard output through its
// buffer, standard error after what standard output has pending, a file
// through its channel. Gives the count written: 0 when the write failed or
// the handle is no stream to write to.
extern "C" int64_t idris_rt_io_write_bytes(int64_t handle, idris_rt_array *buffer, int64_t offset,
                                           int64_t count) {
  const char *bytes = idris_rt_array_bytes(buffer) + offset;
  auto n = static_cast<size_t>(count);
  return static_cast<int64_t>(rt::io::withStream(
      handle, [&](const rt::io::Stream auto &stream) { return stream.write(bytes, n).count; }));
}

// Reads bytes from a handle's stream into [offset, offset + count) of a byte
// array, waiting until that many or the end of its input: standard input
// and a file through their channels, what one holds copied and a remainder
// of a buffer's worth or more read straight into the array. Gives the count
// read: fewer at the end of input or when the read failed, and 0 when the
// handle is no stream to read from.
extern "C" int64_t idris_rt_io_read_bytes(int64_t handle, idris_rt_array *buffer, int64_t offset,
                                          int64_t count) {
  char *bytes = idris_rt_array_bytes(buffer) + offset;
  auto n = static_cast<size_t>(count);
  return static_cast<int64_t>(rt::io::withStream(
      handle, [&](const rt::io::Stream auto &stream) { return rt::io::read(stream, bytes, n); }));
}
