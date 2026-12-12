// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The handle table, which stands for every pointer base holds. A handle is
// an int64_t: null, every bit set, numbers no slot, and any other is the
// slot of the table it numbers. The table is made with four slots: the
// standard streams, at the handles the specification gives them, which it
// never frees, and after them the runtime's string slot for the environment. A
// slot the program opens holds a file, a directory, a file's times or a
// string. No address reaches the program, and a freed slot is the next one
// taken, so a program that opens and closes files without end keeps a table
// of the size it had open at once. The table grows by blocks that never
// move, so opening a slot frees nothing older than its call, and LLVM is
// told so of every function that opens one.
//
// A string slot is the program's or the runtime's. One read from a file or
// naming the current directory is the program's: base frees it
// (idris_rt_io_handle_free) once it has read it. One from the environment or
// a directory's entries is the runtime's, as getenv's and readdir's bytes are
// the C library's: the runtime keeps one slot for the environment, made with
// the table, and one per open directory, made with it, which the next call
// of its kind refills, and freeing such a handle does nothing.
// releaseHandles releases them all when the program ends.
//
// An operation given a handle that is not open as what it takes (a closed
// file, a directory where a file goes) fails as the C library fails a stream
// that is not open, with EBADF: withStream decides it once for every
// operation on a stream, openSlot for the others. Reading a handle as a
// string is asked only of one that holds a string: the guard at its call
// site asks first, and crashes there, at the program's place, when it holds
// none.
#include "Alloc/Alloc.h"
#include "Io/Io.h"
#include "Platform/Platform.h"
#include "Rc/Rc.h"
#include "Strings/Strings.h"
#include "idris_rt.h"

#include <bit>
#include <errno.h>
#include <limits>
#include <stddef.h>
#include <stdint.h>

namespace {

using idr::handles::StandardStream;
using rt::io::Kind;
using rt::io::Slot;

// The slots the table is made with, in the order of their handles.
struct Seed {
  Slot slots[4];
};
constexpr Seed seed{{
    {Kind::Input, {}},
    {Kind::Output, {}},
    {Kind::Error, {}},
    {Kind::KeptString, {.string = &rt::strings::emptyString}},
}};
constexpr size_t seedSlots = sizeof seed.slots / sizeof seed.slots[0];
// A program writes a standard stream's handle as the specification numbers
// it, so the seed holds each stream at that slot.
constexpr Kind seededAt(StandardStream stream) { return seed.slots[static_cast<size_t>(stream)].kind; }
static_assert(seededAt(StandardStream::Input) == Kind::Input &&
                  seededAt(StandardStream::Output) == Kind::Output &&
                  seededAt(StandardStream::Error) == Kind::Error,
              "each standard stream is seeded at the slot its handle numbers");
static_assert(seed.slots[rt::io::environmentHandle].kind == Kind::KeptString,
              "the environment's handle is its slot in the seed");

// The table: blocks of slots, the first the seed's storage, which is static
// and constant-initialized (the runtime has no static constructor), each
// later one as large as every block before it, made when every slot is
// used. A slot never moves, so growing frees nothing, and a handle's block
// is the bit width of its handle over the seed's size: block b > 0 holds
// the handles from seedSlots << (b - 1) on.
static_assert(std::has_single_bit(seedSlots), "a handle's block is read off its bits");
constexpr unsigned seedShift = static_cast<unsigned>(std::countr_zero(seedSlots));
constexpr size_t blockCount = std::numeric_limits<uint64_t>::digits - seedShift + 1;
constinit Seed seeded = seed;
constinit Slot *blocks[blockCount] = {seeded.slots};
size_t blocksMade = 1;
size_t slotsUsed = seedSlots;
size_t slotsHeld = seedSlots;
int64_t freeHandle = idr::handles::nullHandle;

// What slotOf gives for a handle past the table, null among them: a free
// slot, which every lookup reads as no slot open as what it takes, and
// which nothing writes.
constinit Slot none{Kind::Free, {}};

// The slot of a handle within the table.
Slot &at(int64_t handle) {
  auto number = static_cast<uint64_t>(handle);
  auto block = static_cast<unsigned>(std::bit_width(number >> seedShift));
  uint64_t first = block == 0 ? 0 : uint64_t{seedSlots} << (block - 1);
  return blocks[block][number - first];
}

// A block as large as the table so far, after it.
void grow() {
  blocks[blocksMade++] = static_cast<Slot *>(rt::alloc::allocate(slotsHeld * sizeof(Slot)));
  slotsHeld *= 2;
}

// What the slot holds, released: a file closed, which writes what it has
// pending, and its failure; a directory closed, whose failure is the saved
// errno; a file's times given back; a string losing the slot's reference.
// A directory's entry slot is a slot of its own, and a standard stream's
// state is its own, not the slot's.
rt::platform::Failure releasePayload(Slot &slot) {
  switch (slot.kind) {
  case Kind::File:
    return rt::io::closeChannel(slot.channel);
  case Kind::Directory:
    if (rt::platform::Failure failure = rt::platform::closeDirectory(slot.directory.stream))
      rt::io::fail(failure);
    return {0};
  case Kind::FileTimes:
    rt::alloc::release(slot.times);
    return {0};
  case Kind::String:
  case Kind::KeptString:
    rt::rc::dropLeaf<rt::rc::CellWord>(slot.string);
    return {0};
  case Kind::Input:
  case Kind::Output:
  case Kind::Error:
  case Kind::Free:
    return {0};
  }
}

// Releases what the slot holds and frees it for the next newSlot.
rt::platform::Failure freeSlot(int64_t handle) {
  Slot &slot = at(handle);
  rt::platform::Failure released = releasePayload(slot);
  slot.kind = Kind::Free;
  slot.nextFree = freeHandle;
  freeHandle = handle;
  return released;
}

} // namespace

namespace rt::io {

Slot &slotOf(int64_t handle) {
  return static_cast<uint64_t>(handle) < slotsUsed ? at(handle) : none;
}

Slot *openSlot(int64_t handle, Kind kind) {
  Slot &slot = slotOf(handle);
  if (slot.kind == kind)
    return &slot;
  fail({EBADF});
  return nullptr;
}

int64_t newSlot(Kind kind) {
  int64_t handle = freeHandle;
  if (handle != idr::handles::nullHandle) {
    freeHandle = at(handle).nextFree;
  } else {
    if (slotsUsed == slotsHeld)
      grow();
    handle = static_cast<int64_t>(slotsUsed++);
  }
  at(handle).kind = kind;
  return handle;
}

int64_t newString(const idris_rt_str *s) {
  int64_t handle = newSlot(Kind::String);
  at(handle).string = s;
  return handle;
}

void keepString(int64_t handle, const idris_rt_str *s) {
  Slot &slot = at(handle);
  rt::rc::dropLeaf<rt::rc::CellWord>(slot.string);
  slot.string = s;
}

// A directory owns the slot of its entry, made with it, which goes after
// it: the slot is read before freeing writes over it.
rt::platform::Failure releaseSlot(int64_t handle) {
  Slot released = at(handle);
  rt::platform::Failure failure = freeSlot(handle);
  if (released.kind == Kind::Directory)
    (void)freeSlot(released.directory.entry);
  return failure;
}

void closed(rt::platform::Failure failure) {
  if (!failure)
    return;
  endIfPiped(failure);
  fail(failure);
}

void releaseHandles() {
  for (size_t i = 0; i < slotsUsed; ++i)
    (void)releasePayload(at(static_cast<int64_t>(i)));
  // The seed's storage is the table's own, never allocated.
  for (size_t block = 1; block < blocksMade; ++block)
    rt::alloc::release(blocks[block]);
  seeded = seed;
  blocksMade = 1;
  slotsUsed = slotsHeld = seedSlots;
  freeHandle = idr::handles::nullHandle;
}

} // namespace rt::io

// Whether a handle holds a string, the program's or the runtime's: what the
// guard before base's getString asks, crashing at the program's place when
// it does not.
extern "C" bool idris_rt_handle_holds_string(int64_t handle) {
  rt::io::Kind kind = rt::io::slotOf(handle).kind;
  return kind == rt::io::Kind::String || kind == rt::io::Kind::KeptString;
}

// Base's getString: the string a string handle holds, with one more
// reference, of a handle its guard found to hold one.
extern "C" const idris_rt_str *idris_rt_handle_string(int64_t handle) {
  const rt::io::Slot &slot = rt::io::slotOf(handle);
  rt::rc::incCell(slot.string);
  return slot.string;
}

// Base's free of a pointer: releases the slot and what it holds, when it is
// the program's. The runtime's own, the standard streams and the strings it
// keeps, and a handle with no open slot, null among them, are left alone.
extern "C" void idris_rt_io_handle_free(int64_t handle) {
  switch (rt::io::slotOf(handle).kind) {
  case rt::io::Kind::File:
  case rt::io::Kind::Directory:
  case rt::io::Kind::FileTimes:
  case rt::io::Kind::String:
    rt::io::closed(rt::io::releaseSlot(handle));
    return;
  case rt::io::Kind::Input:
  case rt::io::Kind::Output:
  case rt::io::Kind::Error:
  case rt::io::Kind::KeptString:
  case rt::io::Kind::Free:
    return;
  }
}
