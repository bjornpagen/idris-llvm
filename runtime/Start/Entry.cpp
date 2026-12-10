// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The program's entry, idris_rt_start, or the checked runtime's
// idris_rt_start_checked, each of the record of the program the lowering
// makes for its runtime: the machine's checks, the program's arguments
// kept, the host's limit, its stack, and its end. It alone reads
// what the driver knows of the program (idris_rt_program_built), which a
// tool, linking the runtime without it, has no definition of.
#include "Alloc/Alloc.h"
#include "End/End.h"
#include "Io/Io.h"
#include "Platform/Platform.h"
#include "Rc/Rc.h"
#include "Start/Start.h"
#include "idris_rt.h"

#include <stddef.h>
#include <stdint.h>

namespace {

template <class Program>
void runProgram(void *argument) { static_cast<const Program *>(argument)->body(); }

// The program's entry, of the record of the program the lowering made for
// this runtime (its body, the IDRIS_RT_CPU_FEATURES bits its target
// enables; for the checked runtime, the release of its program-level
// cells), and @main's own argc and argv, which the runtime keeps for
// idris_rt_io_arg_count and idris_rt_io_arg; what the driver knows of it
// (its stack, its largest frame, its signal stack, its name) is
// idris_rt_program_built. The startup check runs first (a machine that
// cannot run the program ends the process before it runs), so this and what
// it calls before it stay compiled for the target's baseline, which
// idris-mlir keeps. Then the program runs on its stack, the heap kept to the
// host's limit; when its main returns, the process ends as returned. It
// never returns.
template <class Program>
[[noreturn, gnu::always_inline]] IDRIS_RT_BASELINE inline void start(const Program *program,
                                                                     int32_t argc, char **argv) {
  const idris_rt_built &built = idris_rt_program_built;
  rt::end::name(built.name, built.name_bytes);
  rt::start::checkMachine(program->cpu_features);
  rt::start::keepArguments(argc, argv);
  rt::platform::ignoreBrokenPipes();
  // The program's own frames, the runtime's among them, are the driver's
  // count; the runner adds what outside code takes.
  idris_rt_stack_plan plan{built.stack_bytes, built.frame_bytes, built.signal_bytes};
  // The runner hands its argument to runProgram untouched, which reads the
  // record as the constant it is.
  if (rt::start::run(runProgram<Program>, const_cast<Program *>(program), plan,
                     rt::platform::commitLimit()) != IDRIS_RT_RAN)
    rt::end::end(rt::end::OutOfMemory{});
  // The checked runtime's count of the cells the program holds, once the
  // program-level cells have given back what their forces moved into them,
  // which the program held while it ran, each by its type (release_cells,
  // which the lowering builds), and the handle table the strings the runtime
  // holds for it: one still live when main returns was leaked, which
  // counting placed wrong.
  if constexpr (rt::alloc::checked) {
    program->release_cells();
    rt::io::releaseHandles();
    if (rt::alloc::cellsHeld != 0)
      rt::end::end(rt::end::CellsLeaked{rt::alloc::cellsHeld});
  }
  rt::end::end(rt::end::Returned{});
}

} // namespace

// Each runtime defines its own start, of its own record, so a program the
// lowering made for one runtime links with no other: the record's fields
// are the runtime's, and only the checked runtime's holds the release of
// the program's cells. Which start and which record are idris_rt.h's, by
// the runtime this unit is compiled for.
extern "C" [[gnu::noinline]] IDRIS_RT_BASELINE void
idris_rt_joined_start(const idris_rt_joined_program *program, int32_t argc, char **argv) {
  start(program, argc, argv);
}
