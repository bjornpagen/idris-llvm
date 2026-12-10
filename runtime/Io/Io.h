// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// rt::io: the program's input and output. Every stream reads and writes a
// descriptor through a buffer of the runtime's: standard input and every
// open file through a channel (Channels.cpp), standard output through a
// static buffer of its own, which the fault handler may write. Base's
// files, directories, process, terminal, errors and clocks are over the
// platform layer (rt::platform), and their pointers are handles of one
// table. A write that a gone reader refuses ends the program (rt::end).
#pragma once

#include "Platform/Platform.h"
#include "Tables/Handles.h.inc"
#include "idris_rt.h"

#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include <concepts>

namespace rt::io {

// The size of every stream's buffer: one page of the target's, the unit
// the kernel moves a pipe's or a file's bytes in, so a full buffer is one
// write the kernel takes whole and a fill is one read. It bounds one
// write's worth of pending output; a test reaches every boundary of the
// buffers by writing past one.
inline constexpr size_t bufferSize = rt::platform::pageSize();
static_assert(bufferSize >= 4, "the output buffer holds a character's longest UTF-8, which "
                               "idris_rt_io_put_char encodes in place");

// Errors (Errors.cpp): the errno base reads after a call that failed.

// The errno of the last failing call. A call that succeeds leaves it.
extern int64_t savedErrno;

// A call failed: one of the system's, with the code it gave, or one of the
// runtime's, named as C names it.
void fail(rt::platform::Failure failure);

// A write's failure, as the program sees it: a reader gone (EPIPE) ends the
// program by the signal Unix tools die of, its other files written first;
// nothing else does.
void endIfPiped(rt::platform::Failure failure);

// A call's result as base's C functions give it: 0, or the value, and -1
// on a failure, which is saved.
inline int64_t status(rt::platform::Failure failure) {
  if (!failure)
    return 0;
  fail(failure);
  return -1;
}
inline int64_t status(rt::platform::Outcome<int64_t> outcome) {
  if (!outcome.failure)
    return outcome.value;
  fail(outcome.failure);
  return -1;
}

// Gathered bytes (Gathered.cpp): bytes being gathered on the heap before
// they become a string, for a read longer than one fill of its stream's
// buffer and the current directory's path. Empty, it holds no block.
class Gathered {
public:
  Gathered() = default;
  Gathered(const Gathered &) = delete;
  Gathered &operator=(const Gathered &) = delete;
  ~Gathered();

  // Room for n more bytes after those gathered, which the caller writes and
  // then counts (wrote).
  char *room(size_t n);
  void wrote(size_t n) { length += n; }
  void append(const char *p, size_t n) {
    memcpy(room(n), p, n);
    length += n;
  }
  const char *bytes() const { return block; }
  size_t size() const { return length; }

private:
  char *block = nullptr;
  size_t length = 0;
  size_t capacity = 0;
};

// A string as the C library takes one (Gathered.cpp): its bytes and a NUL
// after them, in a block of their own, given back with it. A NUL in the
// string ends it there, as C reads it.
class CText {
public:
  explicit CText(const idris_rt_str *s);
  CText(const CText &) = delete;
  CText &operator=(const CText &) = delete;
  ~CText();

  const char *get() const { return text; }

private:
  char *text;
};

// A channel (Channels.cpp): a descriptor read and written through a buffer
// of bufferSize bytes, right after the channel in the same memory. The
// buffer holds either bytes read ahead and not yet taken, [position,
// length), or bytes written and not yet sent, [0, length). It never holds
// both, since a read and a write share the descriptor's one offset. What
// the channel may do is its access. Its indicators are C's feof and ferror:
// ended says whether the last read that reached the descriptor met the end
// of its input, and failed, once set, stays set, since a read or a write
// on the channel failed. Standard input's channel is static; an open
// file's is made with it.
enum class Holds : uint8_t { Unread, Unwritten };

struct Channel {
  int descriptor;
  rt::platform::Access access;
  Holds holds;
  bool ended;
  bool failed;
  size_t position;
  size_t length;
};

// The buffer, right after its channel.
inline char *bufferOf(Channel *channel) { return reinterpret_cast<char *>(channel + 1); }

// Standard input's channel, with its buffer after it.
Channel *standardInput();

// A new channel for an open descriptor, for `access`, its buffer empty.
Channel *openChannel(int descriptor, rt::platform::Access access);

// The channel closed: what it has pending sent, its descriptor closed, its
// memory given back. Sending's failure first, then closing's.
rt::platform::Failure closeChannel(Channel *channel);

// The handle table (Handles.cpp). Its null handle and the standard
// streams' handles are the specification's (idr::handles), which a
// program's constants are written from too, so neither side restates them.

// What a slot holds: a standard stream, which the table is made with and
// never frees; an open file or an open directory; a file's times, read at
// once; or a string. A string is either the program's, which freeing its
// handle releases, or the runtime's (Kept), which only the next call of its
// kind or the end of the program releases.
enum class Kind : uint8_t {
  Free,
  Input,
  Output,
  Error,
  File,
  Directory,
  FileTimes,
  String,
  KeptString
};

// An open directory, and the handle of the string slot that holds its last
// entry's name: made with it, holding the empty string until it has one.
struct DirectoryPayload {
  rt::platform::Directory *stream;
  int64_t entry;
};

struct Slot {
  Kind kind;
  union {
    // An open file's channel, which the slot owns.
    Channel *channel;
    DirectoryPayload directory;
    // A file's times, in memory of their own, which the slot owns.
    rt::platform::FileTimes *times;
    // A string of either kind: one reference, the slot's.
    const idris_rt_str *string;
    // The next free slot's handle, or null.
    int64_t nextFree;
  };
};

// The runtime's string slot for the environment, which the table is made
// with after the standard streams.
inline constexpr int64_t environmentHandle =
    static_cast<int64_t>(idr::EnumTraits<idr::handles::StandardStream>::count);

// The slot of a handle. A handle past the table, null among them, has a
// free one, which nothing writes. Valid until the slot is freed: the table
// grows by blocks, and no slot moves.
Slot &slotOf(int64_t handle);

// The slot of a handle open as `kind`, or null after saving EBADF.
Slot *openSlot(int64_t handle, Kind kind);

// A new slot of `kind`, the program's, whose payload the caller writes.
int64_t newSlot(Kind kind);

// A new string slot holding s, whose reference it takes: the program's.
int64_t newString(const idris_rt_str *s);

// The runtime's string slot `handle` holding s instead of what it held.
void keepString(int64_t handle, const idris_rt_str *s);

// Releases what the slot holds, and with a directory the slot of its entry,
// and frees the slot for the next newSlot; the failure of closing a file,
// which writes what it has pending.
rt::platform::Failure releaseSlot(int64_t handle);

// Closing a file's failure, as the program sees it: a reader gone ends the
// program, its other files written first; any other failure is the saved
// errno.
void closed(rt::platform::Failure failure);

// Releases what every slot holds: open files are closed, which writes what
// they have pending, and the strings the runtime keeps lose their reference.
// The table is then as it was made. This runs when the program ends,
// however it ends but by an internal error, so that what it wrote to a
// file before its end is in the file; a failure here changes nothing of how
// it ends.
void releaseHandles();

// Writes standard output's pending bytes (Output.cpp), and its failure:
// what every ending writes first.
rt::platform::Failure writePending();

// The same as the program's own output, a reader gone ending the program:
// before any read waits on a descriptor, before standard error's every
// write, when a write would not fit, and when the stream is flushed.
void flushOutput();

// Standard output's writes (Output.cpp): the n bytes at p after what is
// pending, through the buffer, or at once when they are more than it holds;
// and, for text formatted where it goes, room for n bytes, at most the
// buffer's, after a flush when they would not fit, whose first n bytes
// outputWritten then makes pending.
void putOutput(const char *p, size_t n);
char *outputRoom(size_t n);
void outputWritten(size_t n);

// Streams: what a handle that names one reads and writes. The kinds of
// stream are a closed set, each a type of its own with the operations every
// stream has (Stream): standard input and an open file, each a channel;
// standard output and error; and the stream of a handle that names none
// open. Which one a handle names is read once, from its slot, by
// withStream, which hands it to the caller's code, compiled for each kind.
// An operation the stream cannot do fails as the C library fails it on a
// stream not open for it, with EBADF. Reading is written once, over what
// every stream gives (readByte, read, readLine, skipLine, below).

// What a write did: the bytes it wrote, and whether it failed before it
// wrote them all (errno saved). A write to a stream that is not open for
// writing fails having written none, even of none.
struct Written {
  size_t count;
  bool failed;
};

// The bytes a stream holds unread, in its buffer.
struct Span {
  const char *bytes;
  size_t length;
};

// How a fill went: the stream holds bytes now, or its input ended, or the
// read failed or the stream is not open for reading (errno saved).
enum class Filled : uint8_t { More, End, Failure };

// What reading a byte gave: a byte, the end of the stream's input, or a
// failure (errno saved).
struct ByteRead {
  enum class Got : uint8_t { Byte, End, Failure };
  Got got;
  unsigned char byte;
};

// What every kind of stream does:
// - write: the n bytes at p, in order with every other write to the stream;
// - unread: the bytes it holds unread, which a reader takes some of
//   (consume);
// - fill: with none held unread, one read of its descriptor into its
//   buffer, once what is pending to be written anywhere (its own, standard
//   output's) is written, since the program may wait now;
// - readInto: with none held unread, up to n bytes read straight into p,
//   waiting until n bytes or the end: fewer only at the end or on a
//   failure (errno saved);
// - flush: writes what the stream has pending; false when that failed
//   (errno saved);
// - close: a file's handle is freed, and a standard stream stays open,
//   since the runtime writes and reads it;
// - failed: C's ferror, a read or a write on the stream failed;
// - ended: C's feof, the last read of its descriptor met the end of its
//   input;
// - descriptor: the stream's descriptor, or -1 when it has none;
// - poll: whether the stream has input ready, waiting up to a second for
//   it, as select says: 1 when it has, 0 when it has not, -1 on a failure.
template <class S>
concept Stream = requires(const S &stream, const char *from, char *into, size_t n) {
  { stream.write(from, n) } -> std::same_as<Written>;
  { stream.unread() } -> std::same_as<Span>;
  { stream.consume(n) } -> std::same_as<void>;
  { stream.fill() } -> std::same_as<Filled>;
  { stream.readInto(into, n) } -> std::same_as<size_t>;
  { stream.flush() } -> std::same_as<bool>;
  { stream.close() } -> std::same_as<void>;
  { stream.failed() } -> std::same_as<bool>;
  { stream.ended() } -> std::same_as<bool>;
  { stream.descriptor() } -> std::same_as<int>;
  { stream.poll() } -> std::same_as<int64_t>;
};

// Whether a descriptor has input ready, as select says (Stream's poll).
int64_t pollDescriptor(int descriptor);

// What standard input and an open file share: a channel, read and written
// through its buffer (Channels.cpp).
struct ChannelStream {
  Channel *channel;

  Written write(const char *p, size_t n) const;
  Span unread() const {
    size_t held = channel->holds == Holds::Unread ? channel->length - channel->position : 0;
    return {bufferOf(channel) + channel->position, held};
  }
  void consume(size_t n) const { channel->position += n; }
  Filled fill() const;
  size_t readInto(char *p, size_t n) const;
  bool flush() const;
  bool failed() const { return channel->failed; }
  bool ended() const { return channel->ended; }
  int descriptor() const { return channel->descriptor; }
  int64_t poll() const;
};

// Standard input, the handle 0: its channel, which closing leaves open.
struct InputStream : ChannelStream {
  void close() const {}
};

// An open file: its channel, and its handle, which closing it frees.
struct FileStream : ChannelStream {
  int64_t handle;
  void close() const;
};

// What a stream that is not open for reading gives a read: nothing held,
// and a fill or a read that fails as the C library fails a read of a
// stream not open for it, with EBADF.
struct Unreadable {
  Span unread() const { return {"", 0}; }
  void consume(size_t) const {}
  Filled fill() const {
    fail({EBADF});
    return Filled::Failure;
  }
  size_t readInto(char *, size_t) const {
    fail({EBADF});
    return 0;
  }
};

// What standard output and error share: their writes never fail, since a
// reader gone ends the program; they have no input to end, and are never
// read (Unreadable); their descriptor is their stream's.
template <idr::handles::StandardStream S>
struct WrittenStandard : Unreadable {
  bool failed() const { return false; }
  bool ended() const { return false; }
  int descriptor() const { return rt::platform::descriptorOf(S); }
  int64_t poll() const { return pollDescriptor(descriptor()); }
};

// Standard output (Output.cpp).
struct OutputStream : WrittenStandard<idr::handles::StandardStream::Output> {
  Written write(const char *p, size_t n) const;
  bool flush() const;
  void close() const;
};

// Standard error (Output.cpp).
struct ErrorStream : WrittenStandard<idr::handles::StandardStream::Error> {
  Written write(const char *p, size_t n) const;
  bool flush() const;
  void close() const;
};

// The stream of a handle that names none open. withStream saved EBADF when
// it found one, and each operation then fails as the C library fails such a
// stream: nothing written or read, a failure, no end, no descriptor.
struct NotOpenStream : Unreadable {
  Written write(const char *, size_t) const { return {0, true}; }
  bool flush() const { return false; }
  void close() const {}
  bool failed() const { return true; }
  bool ended() const { return false; }
  int descriptor() const { return -1; }
  int64_t poll() const { return -1; }
};

// The kinds of stream, each a Stream: what withStream hands its caller's
// code, which is compiled for each.
template <Stream... Kinds>
struct StreamKinds {
  template <class Use>
  static constexpr bool usedBy = (std::invocable<Use &, const Kinds &> && ...);
};
using EveryStream =
    StreamKinds<InputStream, OutputStream, ErrorStream, FileStream, NotOpenStream>;

template <class Use>
concept UsesStream = EveryStream::usedBy<Use>;

// The stream a handle names, given to `use`: a standard stream or an open
// file. Any other handle (null, closed, or one of a directory, a file time
// or a string) names the stream that is not open: EBADF is saved here, and
// every operation on it then fails as the C library fails a stream that is
// not open, without another test.
template <UsesStream Use>
decltype(auto) withStream(int64_t handle, Use &&use) {
  Slot &slot = slotOf(handle);
  switch (slot.kind) {
  case Kind::Input:
    return use(InputStream{{standardInput()}});
  case Kind::Output:
    return use(OutputStream{});
  case Kind::Error:
    return use(ErrorStream{});
  case Kind::File:
    return use(FileStream{{slot.channel}, handle});
  case Kind::Free:
  case Kind::Directory:
  case Kind::FileTimes:
  case Kind::String:
  case Kind::KeptString:
    break;
  }
  fail({EBADF});
  return use(NotOpenStream{});
}

// The descriptor of the stream a handle names, which fstat and isatty
// take: -1, with EBADF saved, for a handle that names none open, which
// they then refuse as such.
inline int descriptorOf(int64_t handle) {
  return withStream(handle, [](const Stream auto &stream) { return stream.descriptor(); });
}

// Reading, once for every stream.

// The bytes a stream holds unread, a fill first when it holds none; empty
// with how the fill went when it gives none.
template <Stream S>
Filled held(const S &stream, Span &bytes) {
  bytes = stream.unread();
  if (bytes.length != 0)
    return Filled::More;
  Filled filled = stream.fill();
  bytes = stream.unread();
  return filled;
}

// The next byte, consumed.
template <Stream S>
ByteRead readByte(const S &stream) {
  Span bytes;
  switch (held(stream, bytes)) {
  case Filled::More:
    stream.consume(1);
    return {ByteRead::Got::Byte, static_cast<unsigned char>(bytes.bytes[0])};
  case Filled::End:
    return {ByteRead::Got::End, 0};
  case Filled::Failure:
    return {ByteRead::Got::Failure, 0};
  }
}

// Up to n bytes into p, waiting until n bytes or the end: fewer only at the
// end or on a failure (errno saved). What the buffer holds is copied; a
// remainder of a buffer's worth or more is read straight into p.
template <Stream S>
size_t read(const S &stream, char *p, size_t n) {
  size_t got = 0;
  while (got < n) {
    Span bytes = stream.unread();
    if (bytes.length == 0) {
      if (n - got >= bufferSize)
        return got + stream.readInto(p + got, n - got);
      if (stream.fill() != Filled::More)
        return got;
      continue;
    }
    size_t step = bytes.length < n - got ? bytes.length : n - got;
    memcpy(p + got, bytes.bytes, step);
    stream.consume(step);
    got += step;
  }
  return got;
}

// The next line of a stream, through its '\n' where it has one, given to
// `take` with how its read ended: More where it found its '\n', End or
// Failure where the stream ended or failed first, the line then the bytes
// before. One memchr over what each fill gave: a line that lies in the
// buffer is given from there, and only one that spans fills is gathered.
// Its bytes are valid while `take` runs.
template <Stream S, std::invocable<const char *, size_t, Filled> Take>
auto readLine(const S &stream, Take take) {
  Gathered gathered;
  // Each fill is read until the one that holds the line's '\n'.
  const void *newline;
  do {
    Span bytes;
    // Nothing gathered is the empty line, at the stream's own bytes, which
    // are never null.
    if (Filled filled = held(stream, bytes); filled != Filled::More)
      return take(gathered.size() == 0 ? bytes.bytes : gathered.bytes(), gathered.size(), filled);
    newline = memchr(bytes.bytes, '\n', bytes.length);
    size_t through = newline == nullptr ? bytes.length
                                        : static_cast<size_t>(static_cast<const char *>(newline) -
                                                              bytes.bytes) +
                                              1;
    stream.consume(through);
    if (newline != nullptr && gathered.size() == 0)
      return take(bytes.bytes, through, Filled::More);
    gathered.append(bytes.bytes, through);
  } while (newline == nullptr);
  return take(gathered.bytes(), gathered.size(), Filled::More);
}

// Skips a stream through its next '\n': More where it found one, else how
// the stream ended or failed first.
template <Stream S>
Filled skipLine(const S &stream) {
  // Each fill is consumed until the one that holds the line's '\n'.
  const void *newline;
  do {
    Span bytes;
    if (Filled filled = held(stream, bytes); filled != Filled::More)
      return filled;
    newline = memchr(bytes.bytes, '\n', bytes.length);
    stream.consume(newline == nullptr
                       ? bytes.length
                       : static_cast<size_t>(static_cast<const char *>(newline) - bytes.bytes) + 1);
  } while (newline == nullptr);
  return Filled::More;
}

} // namespace rt::io
