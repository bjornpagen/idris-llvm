// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The decimal text of an integer, as a text's piece of it is written: its
// bytes, its write into a string being built, and its write to standard
// output, each of the one formatter's text (rt::strings::Decimal): its
// bytes known before a digit is written, so counting writes nothing and
// the digits are written once, where they go.
#include "Io/Io.h"
#include "Strings/Strings.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

namespace {

using rt::strings::Decimal;

int64_t bytesOf(const Decimal &text) { return static_cast<int64_t>(text.bytes); }

int64_t putInto(idris_rt_str *s, int64_t at, const Decimal &text) {
  text.writeAt(rt::strings::mutableBytes(s) + at);
  return at + bytesOf(text);
}

void putOut(const Decimal &text) {
  text.writeAt(rt::io::outputRoom(text.bytes));
  rt::io::outputWritten(text.bytes);
}

} // namespace

extern "C" int64_t idris_rt_text_bytes_s(int64_t value) {
  return bytesOf(rt::strings::decimalOf(value));
}

extern "C" int64_t idris_rt_str_put_s(idris_rt_str *s, int64_t at, int64_t value) {
  return putInto(s, at, rt::strings::decimalOf(value));
}

extern "C" void idris_rt_io_put_s(int64_t value) { putOut(rt::strings::decimalOf(value)); }

extern "C" int64_t idris_rt_text_bytes_u(uint64_t value) {
  return bytesOf(rt::strings::decimalOf(value));
}

extern "C" int64_t idris_rt_str_put_u(idris_rt_str *s, int64_t at, uint64_t value) {
  return putInto(s, at, rt::strings::decimalOf(value));
}

extern "C" void idris_rt_io_put_u(uint64_t value) { putOut(rt::strings::decimalOf(value)); }
