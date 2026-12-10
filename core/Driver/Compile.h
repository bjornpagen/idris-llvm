// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// One compilation, the whole chain: the frontend for Idris source, the
// pipeline and LLVM in process, and the link by the pinned clang, each
// timed under one root, so that -mlir-timing reports the whole command.
// Every step that fails says why in the compilation's diagnostic engine,
// which folds each diagnostic into the verdict and prints it.
#ifndef IDR_DRIVER_COMPILE_H
#define IDR_DRIVER_COMPILE_H

#include "idr/Driver/Artifacts.h"
#include "idr/Driver/Options.h"
// The target entry's link flags, an X-macro.
#include "idr/TargetEntry.h"

#include "mlir/IR/Diagnostics.h"
#include "mlir/Support/LLVM.h"

#include "llvm/ADT/StringRef.h"
#include "llvm/Support/SourceMgr.h"

#include <cstdint>
#include <string>

namespace mlir {
class MLIRContext;
class TimingScope;
} // namespace mlir

namespace llvm {
class Target;
class ThreadPoolInterface;
class Triple;
} // namespace llvm

namespace idr::driver {

class Outcome;

// What links a program for the target entry, after its objects, the
// runtime and -o: --target with the triple, then the entry's executable and
// program link flags and GMP. The link and --print-link-flags read this one
// list.
inline constexpr llvm::StringLiteral linkFlags[] = {
#define IDR_LINK_FLAG(flag) flag,
    IDRIS_MLIR_LINK_FLAGS(IDR_LINK_FLAG)
#undef IDR_LINK_FLAG
};

// The pinned C compiler's flags for the CPU programs are compiled for, the
// target entry's, from which the build derived the program's CPU
// (idr::target::programCpu): what compiles C for the same machine, as
// bench/run.sh's C versions are; --print-cpu-flags prints it.
inline constexpr llvm::StringLiteral programCpuFlags[] = {
#define IDR_CPU_FLAG(flag) flag,
    IDRIS_MLIR_PROGRAM_CPU_FLAGS(IDR_CPU_FLAG)
#undef IDR_CPU_FLAG
};

// idris-mlir-front beside this executable, by its real path: the build
// links the frontend there, and a copy of idris-mlir alone runs no other
// frontend, nor one found on PATH.
std::string frontendBeside(const char *argv0);

// The chain, from the plan's input to its artifacts, which are kept only
// when the verdict is accepted, and to the report, written whatever the
// verdict; the exit status of the verdict.
int compile(llvm::StringRef frontendPath, Compile invocation);

// What made the module a compilation reads: the input itself, a module
// given, which no frontend made; or the frontend, as it left it, an
// accepted program's, or a refused one's, which holds its refusals. The
// frontend writes its module and then exits with the status of one of
// these two verdicts (exitStatus, the one table both read); any other
// status is an ending that left none, so no value of this type stands for
// it, and nothing reads a path the frontend did not write, an earlier
// compilation's module there among them.
enum class MadeBy : std::uint8_t { Input, FrontendAccepted, FrontendRefused };

// The module the artifacts name into the objects of its bins, written where
// the artifacts say, on `context`, whose diagnostics fold into `outcome`:
// the refusals a module written by the frontend holds, re-emitted; a
// handoff module through the pipeline, whose first pass is idr-target, and
// LLVM; a module of the LLVM dialect alone, the pipeline's output, through
// idr-target and LLVM. `made` says what made the module: a refused
// program's must hold a refusal, and only an accepted one the frontend made
// holds the frontend's promise. The parse adds the module's file to
// `sources`.
// Each pass and stage is timed under `rootTiming`, and every pass statistic
// is folded into `outcome`. Failure once a step has said why.
mlir::LogicalResult run(MadeBy made, const Compile &invocation, Artifacts &artifacts,
                        mlir::MLIRContext &context, llvm::SourceMgr &sources,
                        llvm::ThreadPoolInterface &pool, mlir::TimingScope &rootTiming,
                        Outcome &outcome);

// A compilation's diagnostics, folded and printed, from its context's
// making until just before the context goes: every diagnostic folds into
// `outcome` (foldDiagnostics, Fold.h), then one located in a file goes to MLIR's
// SourceMgrDiagnosticHandler, which shows its line, and any other error is
// printed in the driver's own form (Report.h's), `<tool>: <message>`,
// with `internal error: ` before a message that names no rule. The class
// printed and the verdict folded are one predicate's. The driver's own
// refusals carry the dialect's rule (idr::refuse), so the context holds the
// idr dialect from here on.
class Diagnostics {
public:
  Diagnostics(mlir::MLIRContext &context, Outcome &outcome);

  // Where the parse adds the file it reads, so its lines can be shown.
  llvm::SourceMgr &sources() { return sourceMgr; }

private:
  llvm::SourceMgr sourceMgr;
  mlir::SourceMgrDiagnosticHandler located;
  mlir::ScopedDiagnosticHandler unlocated;
};

// LLVM's target for the triple, with its code generator and assembly
// parser (the runtime carries inline assembly) initialized; an error in
// `context` when LLVM has none.
mlir::FailureOr<const llvm::Target *> nativeTarget(const llvm::Triple &triple,
                                                   mlir::MLIRContext &context);

} // namespace idr::driver

#endif // IDR_DRIVER_COMPILE_H
