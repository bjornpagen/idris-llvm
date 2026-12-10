// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Channels: standard input and every open file, a descriptor read and
// written through a buffer of the runtime's (Io.h), so a reader finds a
// line by one memchr over what one read gave, and a run of writes is one
// write of the kernel's.
#include "Alloc/Alloc.h"
#include "End/End.h"
#include "Io/Io.h"
#include "Platform/Platform.h"
#include "idris_rt.h"

#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

namespace {

using rt::io::Channel;
using rt::io::Filled;
using rt::io::Holds;
using rt::platform::Access;

// Whether a file opened for `access` may be read, and written.
constexpr bool mayRead(Access access) {
  switch (access) {
  case Access::Read:
  case Access::ReadWrite:
  case Access::ReadWriteTruncate:
  case Access::ReadAppend:
    return true;
  case Access::WriteTruncate:
  case Access::Append:
    return false;
  }
}
constexpr bool mayWrite(Access access) {
  switch (access) {
  case Access::Read:
    return false;
  case Access::WriteTruncate:
  case Access::Append:
  case Access::ReadWrite:
  case Access::ReadWriteTruncate:
  case Access::ReadAppend:
    return true;
  }
}

// Standard input's channel, its buffer right after it: open for reading, on
// its stream's descriptor, holding nothing until the program first reads
// it.
struct StandardInput {
  Channel channel;
  char buffer[rt::io::bufferSize];
};
static_assert(offsetof(StandardInput, buffer) == sizeof(Channel),
              "standard input's buffer lies right after its channel, as every channel's does");
constinit StandardInput input{
    {rt::platform::descriptorOf(idr::handles::StandardStream::Input), Access::Read, Holds::Unread,
     false, false, 0, 0},
    {}};

// A write of the channel's own, as the program sees it: true when every
// byte went. A reader gone ends the program; any other failure sets the
// channel's indicator, errno saved.
bool sent(Channel &channel, rt::platform::Failure failure) {
  if (!failure)
    return true;
  rt::io::endIfPiped(failure);
  rt::io::fail(failure);
  channel.failed = true;
  return false;
}

// The bytes written and not yet sent, sent: true when they all went.
bool sendPending(Channel &channel) {
  if (channel.holds != Holds::Unwritten || channel.length == 0)
    return true;
  size_t n = channel.length;
  channel.length = 0;
  return sent(channel, rt::platform::writeAll(channel.descriptor, rt::io::bufferOf(&channel), n));
}

// A read of the channel's that failed: its indicator set, errno saved.
Filled readFailed(Channel &channel, rt::platform::Failure failure) {
  rt::io::fail(failure);
  channel.failed = true;
  return Filled::Failure;
}

// The channel made ready for a read that may wait on its descriptor, the
// buffer empty: what it wrote is sent, and so is what standard output
// holds, since the program may wait now. It fails as a stream not open for
// reading fails, or as the sending did.
bool readyToRead(Channel &channel) {
  if (!mayRead(channel.access)) {
    rt::io::fail({EBADF});
    channel.failed = true;
    return false;
  }
  if (!sendPending(channel))
    return false;
  rt::io::flushOutput();
  channel.holds = Holds::Unread;
  channel.position = 0;
  channel.length = 0;
  return true;
}

} // namespace

namespace rt::io {

Channel *standardInput() { return &input.channel; }

// The channel and its buffer, one block of the heap's.
Channel *openChannel(int descriptor, Access access) {
  auto *channel = static_cast<Channel *>(rt::alloc::allocate(sizeof(Channel) + bufferSize));
  *channel = Channel{descriptor, access, Holds::Unread, false, false, 0, 0};
  return channel;
}

rt::platform::Failure closeChannel(Channel *channel) {
  int descriptor = channel->descriptor;
  rt::platform::Failure sending{0};
  if (channel->holds == Holds::Unwritten && channel->length != 0)
    sending = rt::platform::writeAll(descriptor, bufferOf(channel), channel->length);
  rt::alloc::release(channel);
  rt::platform::Failure closing = rt::platform::closeFile(descriptor);
  return sending ? sending : closing;
}

// One read of the descriptor into the buffer: what it gave is held unread,
// or its end met, or its failure.
Filled ChannelStream::fill() const {
  if (!readyToRead(*channel))
    return Filled::Failure;
  rt::platform::Outcome<size_t> got =
      rt::platform::readSome(channel->descriptor, bufferOf(channel), bufferSize);
  if (got.failure)
    return readFailed(*channel, got.failure);
  channel->ended = got.value == 0;
  channel->length = got.value;
  return got.value == 0 ? Filled::End : Filled::More;
}

// Reads straight into p until n bytes, the end or a failure.
size_t ChannelStream::readInto(char *p, size_t n) const {
  if (!readyToRead(*channel))
    return 0;
  size_t got = 0;
  while (got < n) {
    rt::platform::Outcome<size_t> step =
        rt::platform::readSome(channel->descriptor, p + got, n - got);
    if (step.failure) {
      (void)readFailed(*channel, step.failure);
      break;
    }
    channel->ended = step.value == 0;
    if (step.value == 0)
      break;
    got += step.value;
  }
  return got;
}

// Bytes read ahead are given back to the descriptor before a write, so the
// write lands where the program stands; a descriptor with no offset (a
// pipe, a terminal) reads and writes apart, and keeps them, the write going
// out at once. Then the bytes go after what is pending, the pending ones
// first when the buffer would not hold them, and a write of a buffer's
// worth or more at once.
Written ChannelStream::write(const char *p, size_t n) const {
  Channel &c = *channel;
  if (!mayWrite(c.access)) {
    fail({EBADF});
    c.failed = true;
    return {0, true};
  }
  if (c.holds == Holds::Unread) {
    if (size_t ahead = c.length - c.position;
        ahead != 0 && !rt::platform::seekBack(c.descriptor, ahead))
      return sent(c, rt::platform::writeAll(c.descriptor, p, n)) ? Written{n, false}
                                                                  : Written{0, true};
    c.holds = Holds::Unwritten;
    c.position = 0;
    c.length = 0;
  }
  if (n > bufferSize - c.length) {
    if (!sendPending(c))
      return {0, true};
    if (n >= bufferSize)
      return sent(c, rt::platform::writeAll(c.descriptor, p, n)) ? Written{n, false}
                                                                  : Written{0, true};
  }
  memcpy(bufferOf(&c) + c.length, p, n);
  c.length += n;
  return {n, false};
}

bool ChannelStream::flush() const { return sendPending(*channel); }

// Bytes held unread are input ready.
int64_t ChannelStream::poll() const {
  return unread().length != 0 ? 1 : pollDescriptor(channel->descriptor);
}

void FileStream::close() const { closed(releaseSlot(handle)); }

} // namespace rt::io
