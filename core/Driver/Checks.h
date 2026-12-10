// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The options a compilation's tools share (idris-mlir, idris-mlir-opt),
// declared and read here alone, so each means one thing in every tool that
// takes it: a test's checks, installed and finished here too, the
// contracts of every step the compilation takes (--idr-contracts), each
// pass's as it runs (idr/Transforms/Contracts.h) and the frontend's
// promise of a module it made, and the properties a test states of the
// stages (--idr-expect-at, idr/Transforms/Expect.h), never a choice of how
// a program is compiled; and the runtime variant the compilation lowers
// for (--runtime), whose default is each tool's own, since a default is no
// meaning. The archive idris-mlir's --prepare-runtime prepares is another
// fact, its own option (Options.cpp). The options register in every tool
// that reads them, which links this unit by reading them.
#ifndef IDR_DRIVER_CHECKS_H
#define IDR_DRIVER_CHECKS_H

#include "idr/Transforms/Contracts.h"
#include "idr/Transforms/Expect.h"

#include "mlir/IR/BuiltinOps.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Support/LLVM.h"

#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/Error.h"

#include <cstdint>
#include <optional>
#include <string>

namespace idr::driver {

// What is checked of each step: the verifier, always, and with it the
// contracts (--idr-contracts), which the tests ask for.
enum class PassChecks : std::uint8_t { Verifier, Contracts };

// The checks a command line asks for.
struct Checks {
  PassChecks passes;
  llvm::SmallVector<idr::expect::StageRequest> stages;
};

// The checks the command line asks for, read once it is parsed: a stage or
// a property --idr-expect-at names that is none is a usage error, said in
// the Error, on a scratch context, before anything runs.
llvm::Expected<Checks> readChecks();

// The runtime variant the compilation lowers for, the prepared runtime the
// command line names (--runtime): what the program is lowered for, its
// record and its start, and what an executable links. None where it names
// none, whose meaning is the tool's default: idris-mlir's, the runtime the
// build prepared; idris-mlir-opt's, none, its pipelines being partial.
std::optional<std::string> namedRuntime();

// The options declared here, for a tool that rules which of its actions
// read an option (idris-mlir).
llvm::ArrayRef<const llvm::cl::Option *> sharedOptions();

// The frontend's promise of a module it made, under the contracts: every
// function it wrote is reached from the program's roots (idr-expect's
// `reached`), so it writes none the program never calls. Checked on the
// module the tool already holds, before the pipeline's first pass, which
// removes what no root reaches; a function it names is the frontend's
// fault, an internal error. Only a tool that runs the frontend has such a
// module.
mlir::LogicalResult checkFrontendPromise(const Checks &checks, mlir::ModuleOp module);

// The checks installed in one pass manager, each with its last word on the
// module the manager's pipeline left, which the pass manager instruments no
// end of: the contracts' universal properties of it, and every request of
// the stage it ended at that never held.
class Installed {
public:
  mlir::LogicalResult finish(mlir::ModuleOp module);

private:
  friend std::optional<Installed> install(const Checks &checks, mlir::PassManager &pm);
  // Each check the command line asks for; none where it asks none.
  idr::ContractInstrumentation *contracts = nullptr;
  idr::expect::StageInstrumentation *stages = nullptr;
};

// `checks` installed into `pm`, ahead of every instrumentation added after
// it (the profile's, which then times each pass without them); none where
// the command line asks no check, so that nothing of them runs.
std::optional<Installed> install(const Checks &checks, mlir::PassManager &pm);

} // namespace idr::driver

#endif // IDR_DRIVER_CHECKS_H
