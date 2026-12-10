// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// idris-llvm's command line, read once into what the invocation does: each
// action holds the options it reads, and an option of the driver's given
// to an action that does not read it is a usage error. The options are
// Options.cpp's, defined in one unit so that they register, and --help
// lists them, in the order they are written there; but a test's checks,
// which every tool that takes them declares once (Checks.h). Also a usage
// error's exit status and the triple compiled for. IDRIS_LLVM_RUNTIME, the
// runtime the build prepared, IDRIS_LLVM_PINNED_CC, the clang that links
// programs, IDRIS_LLVM_IDRIS_PREFIX, the Idris prefix the frontend reads,
// and the target's triple and CPU are compile definitions of the driver.
#ifndef IDR_DRIVER_OPTIONS_H
#define IDR_DRIVER_OPTIONS_H

#include "idr/Driver/Artifacts.h"
#include "idr/Driver/Checks.h"

#include "llvm/ADT/StringRef.h"
#include "llvm/Support/Error.h"

#include <string>
#include <variant>
#include <vector>

namespace idr::driver {

// The runtime the build prepared (--prepare-runtime), which every
// executable links and every compilation reads unless --runtime names
// another.
inline constexpr llvm::StringLiteral preparedRuntime = IDRIS_LLVM_RUNTIME;

// Compile the plan's input into its product: with the runtime at
// `runtime`, what --prepare-runtime wrote, whose bitcode joins the program
// and which an executable links; on a pool of `threads` threads, at least
// one, which the output bytes do not depend on; with -log-actions-to
// logging only the actions of `tags`, every one when there are none;
// with the checks a test asks for (Checks.h).
struct Compile {
  Plan plan;
  std::string runtime;
  unsigned threads;
  std::vector<std::string> tags;
  Checks checks;
};

// Prepare the runtime archive at `archive` once, for every program, into
// the object at `output` (--prepare-runtime).
struct Prepare {
  std::string output;
  std::string archive;
};

// What the build decided, which a --print option asks and the answer
// prints: the runtime it prepared, the target triple, the arguments that
// link a program for the target, and the flags of the CPU code is compiled
// for.
enum class Question { Runtime, TargetTriple, LinkFlags, CpuFlags };
struct Print {
  Question question;
};

// What one invocation does.
using Invocation = std::variant<Compile, Prepare, Print>;

// The invocation the command line asks for, read once
// ParseCommandLineOptions has parsed it: an option outside its action, a
// compilation without an input or -o or whose outputs collide, the
// frontend's options for a module, and what MLIR's own options ask that
// the command line alone rules out are each a usage error, said in the
// Error, before anything runs or is written.
llvm::Expected<Invocation> readInvocation();

// The pinned clang, which links every program for the target (its
// configuration file gives the target's C library, the runtimes, lld and
// the kind of executable).
inline constexpr llvm::StringLiteral pinnedCc = IDRIS_LLVM_PINNED_CC;

} // namespace idr::driver

#endif // IDR_DRIVER_OPTIONS_H
