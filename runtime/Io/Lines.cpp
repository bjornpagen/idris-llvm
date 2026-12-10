// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The text a program reads and writes: the Prelude's getLine and getChar on
// standard input, and the lines, characters and strings base reads from and
// writes to a handle (System.File.ReadWrite). Each goes through the
// handle's stream, by the one reading of every stream (Io.h), so standard
// input is read through its one buffer whichever reads it, and standard
// output and error are written as putStr writes them, in order with it.
#include "Io/Io.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

namespace {

using rt::io::ByteRead;
using rt::io::Filled;

// A string handle of the program's, holding the bytes decoded as any bytes
// from outside the program are.
int64_t programString(const char *bytes, size_t n) {
  return rt::io::newString(idris_rt_str_from_bytes(bytes, n));
}

// Standard input's stream, which the Prelude's reads read.
rt::io::InputStream preludeInput() { return {{rt::io::standardInput()}}; }

} // namespace

// The Prelude's getChar: one byte, or 255 at the end of input, which the
// Prelude's Char has no room to tell apart.
extern "C" int32_t idris_rt_io_get_byte(void) {
  ByteRead read = rt::io::readByte(preludeInput());
  return read.got == ByteRead::Got::Byte ? read.byte : 255;
}

// The Prelude's getLine: a line of input without its end, a new string. A
// line ends at '\n', as POSIX reads text, or at the "\r\n" that ends the
// lines of text written elsewhere: the bytes up to the next '\n', which is
// consumed, without that '\n' or the "\r\n" it ends; the rest of the input
// when no '\n' is left, and the empty string at the end of input. A '\r'
// anywhere else is the line's own. The bytes are decoded as
// idris_rt_str_from_bytes decodes them.
extern "C" const idris_rt_str *idris_rt_io_get_line(void) {
  return rt::io::readLine(preludeInput(), [](const char *bytes, size_t n, Filled how) {
    if (how == Filled::More) {
      --n;
      if (n > 0 && bytes[n - 1] == '\r')
        --n;
    }
    return idris_rt_str_from_bytes(bytes, n);
  });
}

// The next line of a stream, through its '\n' when it has one, as a string
// handle the program owns: as POSIX's getline reads it. At the end of the
// stream it is the empty string; it is null when a read failed before any
// byte of the line, or the handle is no stream to read from.
extern "C" int64_t idris_rt_io_file_read_line(int64_t file) {
  return rt::io::withStream(file, [](const rt::io::Stream auto &stream) -> int64_t {
    return rt::io::readLine(stream, [](const char *bytes, size_t n, Filled how) -> int64_t {
      if (how == Filled::Failure && n == 0)
        return idr::handles::nullHandle;
      return programString(bytes, n);
    });
  });
}

// Up to `max` bytes of a stream, fewer only at its end, as a string handle
// the program owns, as fread reads them. A character cut at the end is
// decoded as any bytes from outside are. When the stream's buffer holds
// them all, they are the string at once; otherwise they are gathered a
// buffer's worth at a time, so no more is held than was read. Null when
// nothing was read: at the end, on a failure, when the handle is no stream
// to read from, or for a `max` of 0 or less, which reads nothing and asks
// nothing of the handle.
extern "C" int64_t idris_rt_io_file_read_chars(int64_t max, int64_t file) {
  if (max <= 0)
    return idr::handles::nullHandle;
  auto wanted = static_cast<size_t>(max);
  return rt::io::withStream(file, [wanted](const rt::io::Stream auto &stream) -> int64_t {
    rt::io::Span bytes;
    if (rt::io::held(stream, bytes) != Filled::More)
      return idr::handles::nullHandle;
    if (bytes.length >= wanted) {
      int64_t chars = programString(bytes.bytes, wanted);
      stream.consume(wanted);
      return chars;
    }
    rt::io::Gathered chars;
    while (chars.size() < wanted) {
      size_t left = wanted - chars.size();
      size_t step = left < rt::io::bufferSize ? left : rt::io::bufferSize;
      size_t got = rt::io::read(stream, chars.room(step), step);
      chars.wrote(got);
      if (got < step)
        break;
    }
    return programString(chars.bytes(), chars.size());
  });
}

// fgetc's: the next byte of a stream, 0 to 255, or -1 at its end, on a
// failure, or when the handle is no stream to read from.
extern "C" int64_t idris_rt_io_file_read_char(int64_t file) {
  ByteRead read = rt::io::withStream(
      file, [](const rt::io::Stream auto &stream) { return rt::io::readByte(stream); });
  return read.got == ByteRead::Got::Byte ? read.byte : -1;
}

// Skips a stream through its next '\n': 0, also at its end; -1 when a read
// failed or the handle is no stream to read from.
extern "C" int64_t idris_rt_io_file_seek_line(int64_t file) {
  return rt::io::withStream(file, [](const rt::io::Stream auto &stream) -> int64_t {
    return rt::io::skipLine(stream) == Filled::Failure ? -1 : 0;
  });
}

// Writes all of a string's bytes to a stream, as fPutStr asks: 1 when they
// were written, 0 when the write failed or the handle is no stream to write
// to, even for the empty string.
extern "C" int64_t idris_rt_io_file_write_line(int64_t file, const idris_rt_str *line) {
  rt::io::Written written = rt::io::withStream(file, [&](const rt::io::Stream auto &stream) {
    return stream.write(idris_rt_str_bytes(line), line->bytes);
  });
  return written.failed ? 0 : 1;
}
