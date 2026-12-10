// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The one way out of a process, and the C entries that end a program: its
// crashes at a site, its exit, and running out of memory.
#include "End/End.h"
#include "Io/Io.h"
#include "Platform/Platform.h"
#include "Strings/Strings.h"
#include "cpu_features.h"
#include "idris_rt.h"

#include <concepts>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include <__verbose_abort>
#include <string_view>
#include <type_traits>

namespace {

using namespace rt::end;

// The name every message begins with; empty until a host of the runtime
// sets it, which each does before anything can end.
const char *programName = "";
size_t programNameLength = 0;

// A message, a run of pieces written to standard error with write(2): what
// an ending says, which allocates nothing and formats its numbers into its
// own room, so that the fault handler may say it.
class Message {
public:
  IDRIS_RT_BASELINE void add(const char *bytes, size_t length) noexcept {
    pieces[count++] = {bytes, length};
  }
  template <size_t N>
  IDRIS_RT_BASELINE void add(const char (&text)[N]) noexcept {
    add(text, N - 1);
  }
  IDRIS_RT_BASELINE void add(const idris_rt_text *text) noexcept {
    add(idris_rt_text_bytes(text), text->length);
  }
  void add(std::string_view text) noexcept { add(text.data(), text.size()); }

  // A NUL-terminated text a library gave.
  void addTerminated(const char *text) noexcept {
    size_t length = 0;
    while (text[length] != '\0')
      ++length;
    add(text, length);
  }

  // A number's decimal text, by the runtime's one formatter of integers,
  // written into this message's own room.
  IDRIS_RT_BASELINE void number(const rt::strings::Decimal &text) noexcept {
    text.writeAt(digits[numbers]);
    add(digits[numbers++], text.bytes);
  }

  // `<program>: fatal: `, the pieces, and a newline, on standard error. A
  // write that fails here changes nothing of how the process ends.
  IDRIS_RT_BASELINE void write() const noexcept {
    static constexpr char fatal[] = ": fatal: ";
    constexpr int error = rt::platform::descriptorOf(idr::handles::StandardStream::Error);
    (void)rt::platform::writeAll(error, programName, programNameLength);
    (void)rt::platform::writeAll(error, fatal, sizeof fatal - 1);
    for (size_t i = 0; i < count; ++i)
      (void)rt::platform::writeAll(error, pieces[i].bytes, pieces[i].length);
    (void)rt::platform::writeAll(error, "\n", 1);
  }

private:
  struct Piece {
    const char *bytes;
    size_t length;
  };
  // The longest message an ending says: a processor that lacks every one of
  // the 64 bits a program may require, each named or numbered, and the two
  // pieces around them.
  static constexpr size_t featureBits = 64;
  Piece pieces[2 + 2 * featureBits];
  size_t count = 0;
  // Room for every number a message holds, each the longest text of a
  // 64-bit integer: at most one per feature bit.
  char digits[featureBits][rt::strings::decimalMax];
  size_t numbers = 0;
};

// The cause's phrase from the table, after its site's place; a missing
// clause's names the function its site lies in.
void say(Message &m, const Failed &ending) noexcept {
  m.add(ending.site.place);
  m.add(idr::endings::causePhrase[ending.cause]);
  if (idr::endings::causeNaming[ending.cause] == idr::endings::CauseNaming::WithFunction) {
    m.add(" ");
    m.add(ending.site.function);
  }
}

// The cause's phrase, the operand its guard found false and the rest of
// its line from the table, after its site's place.
void say(Message &m, const FailedOn &ending) noexcept {
  m.add(ending.site.place);
  m.add(idr::endings::causePhrase[ending.cause]);
  m.add(" ");
  m.number(rt::strings::decimalOf(ending.operand));
  m.add(" ");
  m.add(idr::endings::causeAfterOperand[ending.cause]);
}

void say(Message &m, const Said &ending) noexcept {
  m.add(ending.site.place);
  m.add(idris_rt_str_bytes(ending.message), ending.message->bytes);
}

void say(Message &m, const OutOfMemory &) noexcept { m.add("out of memory"); }

// A parent sees one ending: the stack refused says what out of memory says.
void say(Message &m, const StackRefused &) noexcept { say(m, OutOfMemory{}); }

// Each missing feature by its name, and a bit no feature of the target's
// list names (a program built against another list) by its number.
IDRIS_RT_BASELINE void say(Message &m, const MissingFeatures &ending) noexcept {
  m.add("this processor lacks");
#define IDRIS_RT_CPU_NAME(bit, test, name)                                                       \
  if ((ending.missing >> (bit) & 1) != 0)                                                        \
    m.add(" " name);
  IDRIS_RT_CPU_FEATURES(IDRIS_RT_CPU_NAME)
#undef IDRIS_RT_CPU_NAME
#define IDRIS_RT_CPU_BIT(bit, test, name) | uint64_t{1} << (bit)
  constexpr uint64_t named = 0 IDRIS_RT_CPU_FEATURES(IDRIS_RT_CPU_BIT);
#undef IDRIS_RT_CPU_BIT
  for (uint64_t unnamed = ending.missing & ~named; unnamed != 0; unnamed &= unnamed - 1) {
    m.add(" bit ");
    m.number(rt::strings::decimalOf(static_cast<uint64_t>(__builtin_ctzll(unnamed))));
  }
  m.add(", which the program was compiled to use");
}

IDRIS_RT_BASELINE void say(Message &m, const WrongPage &ending) noexcept {
  m.add("the runtime is built for a ");
  m.number(rt::strings::decimalOf(static_cast<uint64_t>(ending.built)));
  m.add("-byte page, and this system has a ");
  m.number(rt::strings::decimalOf(static_cast<uint64_t>(ending.system)));
  m.add("-byte page");
}

// An internal error: its phrase from the table, then the detail it carries.
void internal(Message &m, idr::endings::Internal which) noexcept {
  m.add("internal error: ");
  m.add(idr::endings::internalPhrase[which]);
}

void say(Message &m, const StackExhausted &) noexcept {
  internal(m, idr::endings::Internal::StackExhausted);
}
void say(Message &m, const CellsLeaked &ending) noexcept {
  internal(m, idr::endings::Internal::CellsLeaked);
  m.add(" ");
  m.number(rt::strings::decimalOf(ending.cells));
}
void say(Message &m, const CountOfDeadCell &) noexcept {
  internal(m, idr::endings::Internal::CountOfDeadCell);
}
void say(Message &m, const ClaimedCellReferenced &) noexcept {
  internal(m, idr::endings::Internal::ClaimedCellReferenced);
}
void say(Message &m, const FrameBoundExceeded &ending) noexcept {
  internal(m, idr::endings::Internal::FrameBoundExceeded);
  m.add(" ");
  m.add(ending.function);
  m.add(" held ");
  m.number(rt::strings::decimalOf(ending.held));
  m.add(", its bound ");
  m.number(rt::strings::decimalOf(ending.bound));
}
void say(Message &m, const AllocatorFailed &ending) noexcept {
  internal(m, idr::endings::Internal::AllocatorFailed);
  m.add(" ");
  m.addTerminated(ending.text);
}
void say(Message &m, const LibraryFailed &ending) noexcept {
  internal(m, idr::endings::Internal::LibraryFailed);
  m.add(" ");
  m.addTerminated(ending.text);
}

// What an ending writes first, from the table of its way out: each way's
// endings are a closed set of the specification's, so the type of an
// ending's kind picks the table.
consteval idr::endings::Writes writesOf(idr::endings::FixedEnding kind) {
  return idr::endings::fixedWrites[kind];
}
consteval idr::endings::Writes writesOf(idr::endings::ChosenEnding kind) {
  return idr::endings::chosenWrites[kind];
}
consteval idr::endings::Writes writesOf(idr::endings::SignalEnding kind) {
  return idr::endings::signalWrites[kind];
}

// An ending whose kind is a case of the closed set of the way out `Way`.
template <class E, class Way>
concept LeavesBy = std::same_as<std::remove_cv_t<decltype(E::kind)>, Way>;

// What an ending says: a silent one (a return, an exit, a reader gone)
// says nothing. Declared after the say overloads, since a call in a concept
// finds by ordinary lookup only what precedes the concept.
template <class E>
concept Says = requires(const E &ending, Message &message) { say(message, ending); };

} // namespace

namespace rt::end {

IDRIS_RT_BASELINE void name(const char *bytes, size_t length) noexcept {
  programName = bytes;
  programNameLength = length;
}

template <class E>
[[noreturn]] IDRIS_RT_BASELINE void end(const E &ending) noexcept {
  // What the program wrote before its end, in the order it wrote it:
  // standard output's pending bytes, then its files, closed.
  constexpr idr::endings::Writes writes = writesOf(E::kind);
  if constexpr (writes != idr::endings::Writes::Nothing)
    (void)rt::io::writePending();
  if constexpr (writes == idr::endings::Writes::Everything)
    rt::io::releaseHandles();
  if constexpr (Says<E>) {
    Message message;
    say(message, ending);
    message.write();
  }
  // By a signal, by the status the program chose, or else by a fixed
  // status, which fixedStatus reads for its own set's cases alone, so a kind
  // of no way's set does not compile.
  if constexpr (LeavesBy<E, idr::endings::SignalEnding>)
    rt::platform::raiseSignal(idr::endings::signalOf[E::kind]);
  else if constexpr (LeavesBy<E, idr::endings::ChosenEnding>)
    rt::platform::exitProcess(ending.status);
  else
    rt::platform::exitProcess(idr::endings::statusCode[idr::endings::fixedStatus[E::kind]]);
}

template void end(const Returned &) noexcept;
template void end(const Exited &) noexcept;
template void end(const Failed &) noexcept;
template void end(const FailedOn &) noexcept;
template void end(const Said &) noexcept;
template void end(const OutOfMemory &) noexcept;
template void end(const StackRefused &) noexcept;
template void end(const MissingFeatures &) noexcept;
template void end(const WrongPage &) noexcept;
template void end(const Piped &) noexcept;
template void end(const StackExhausted &) noexcept;
template void end(const CellsLeaked &) noexcept;
template void end(const CountOfDeadCell &) noexcept;
template void end(const ClaimedCellReferenced &) noexcept;
template void end(const FrameBoundExceeded &) noexcept;
template void end(const AllocatorFailed &) noexcept;
template void end(const LibraryFailed &) noexcept;

} // namespace rt::end

// A crash of a cause of the closed set, its position in the specification's
// list, at its site: the function it lies in and its place, each one static
// text of the program.
extern "C" void idris_rt_crash_at(int32_t cause, const idris_rt_text *function,
                                  const idris_rt_text *place) {
  rt::end::end(rt::end::Failed{static_cast<idr::endings::CrashCause>(cause), {function, place}});
}

// A crash of a cause whose line reads the operand its guard found false,
// with the operand, at its site: the lowering passes an operand for such a
// cause alone, as the ending table says.
extern "C" void idris_rt_crash_operand_at(int32_t cause, int64_t operand,
                                          const idris_rt_text *function,
                                          const idris_rt_text *place) {
  rt::end::end(rt::end::FailedOn{static_cast<idr::endings::CrashCause>(cause), operand,
                                 {function, place}});
}

// A crash of the text a trusted library gave idris_crash, at its site.
extern "C" void idris_rt_crash_message_at(const idris_rt_str *message,
                                          const idris_rt_text *function,
                                          const idris_rt_text *place) {
  rt::end::end(rt::end::Said{message, {function, place}});
}

// Base's exit, with a status a parent reads: a byte, since the exit's guard
// ends any other status as a crash at its site first, naming the status
// (idris_rt_crash_operand_at), and the lowering passes the rest as one.
// What the program wrote is written and its files closed, and the process
// ends with it.
extern "C" void idris_rt_exit(uint8_t status) { rt::end::end(rt::end::Exited{status}); }

// Memory no allocation can meet, for a size the lowering found too large or
// a tool's own allocator that ran out: the out-of-memory ending.
extern "C" void idris_rt_out_of_memory(void) { rt::end::end(rt::end::OutOfMemory{}); }

// libc++'s hardening, on in every configuration, calls this when one of
// its checks fails, in the runtime and in idris-llvm alike (it overrides
// libc++'s own, which is weak): a bug of the runtime's or the compiler's,
// whichever host runs, ended as the runtime's internal error with the
// check's own text. Not in a signal handler, so the C library may format it.
void std::__libcpp_verbose_abort(const char *format, ...) noexcept {
  static char text[1024];
  va_list arguments;
  va_start(arguments, format);
  vsnprintf(text, sizeof text, format, arguments);
  va_end(arguments);
  rt::end::end(rt::end::LibraryFailed{text});
}
