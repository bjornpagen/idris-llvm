// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The options a compilation's tools share (Checks.h), declared once for
// every tool, and their reading; a test's checks' installation into a pass
// manager and their last word on the module its pipeline left.

#include "idr/Driver/Checks.h"

#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/MLIRContext.h"
#include "mlir/Pass/AnalysisManager.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/StringRef.h"

#include <memory>
#include <optional>
#include <string>
#include <utility>

namespace cl = llvm::cl;

namespace {

// A test's check of every step of a compilation as it runs, never a
// choice of how a program is compiled.
cl::opt<bool> contracts("idr-contracts",
                        cl::desc("Check the contracts of every step: that every function a "
                                 "frontend wrote is reached, and after every pass on the module "
                                 "or the program the relations it must keep; fail naming the "
                                 "step that broke one"),
                        cl::init(false));

// A test's statement of what holds at a stage of the pipeline, checked in
// the compilation itself after every pass that leaves the program at it.
cl::list<std::string> expectAt(
    "idr-expect-at",
    cl::desc("Check properties of a stage after every pass that leaves the program at it: "
             "<stage>:<property>,..."));

// The runtime variant the compilation lowers for, in every tool; its default
// is each tool's own (namedRuntime).
cl::opt<std::string> runtimeVariant("runtime",
                                    cl::desc("The prepared runtime the compilation lowers the "
                                             "program for, and an executable links (idris-mlir: by "
                                             "default the one the build prepared)"),
                                    cl::value_desc("prepared runtime"));

const cl::Option *const options[] = {std::addressof(contracts), std::addressof(expectAt),
                                     std::addressof(runtimeVariant)};

} // namespace

llvm::Expected<idr::driver::Checks> idr::driver::readChecks() {
  mlir::MLIRContext scratch;
  std::string said;
  mlir::ScopedDiagnosticHandler capture(&scratch, [&](mlir::Diagnostic &diagnostic) {
    said = diagnostic.str();
    return mlir::success();
  });
  llvm::SmallVector<idr::expect::StageRequest> stages;
  for (const std::string &written : expectAt) {
    mlir::FailureOr<llvm::SmallVector<idr::expect::StageRequest>> read =
        idr::expect::parseStageRequests(&scratch, written);
    if (mlir::failed(read))
      return llvm::createStringError(llvm::StringRef(said).rtrim());
    llvm::append_range(stages, *read);
  }
  return Checks{contracts ? PassChecks::Contracts : PassChecks::Verifier, std::move(stages)};
}

std::optional<std::string> idr::driver::namedRuntime() {
  if (runtimeVariant.getNumOccurrences() == 0)
    return std::nullopt;
  return runtimeVariant.getValue();
}

llvm::ArrayRef<const cl::Option *> idr::driver::sharedOptions() { return options; }

mlir::LogicalResult idr::driver::checkFrontendPromise(const Checks &checks,
                                                      mlir::ModuleOp module) {
  if (checks.passes != PassChecks::Contracts)
    return mlir::success();
  mlir::ModuleAnalysisManager mam(module, /*passInstrumentor=*/nullptr);
  mlir::AnalysisManager analyses = mam;
  idr::expect::Nothing none;
  return idr::expect::reached(idr::expect::Request<idr::expect::Nothing>{
      module, analyses, idr::expect::CheckRow<&idr::expect::reached>::value, none});
}

std::optional<idr::driver::Installed> idr::driver::install(const Checks &checks,
                                                          mlir::PassManager &pm) {
  if (checks.passes == PassChecks::Verifier && checks.stages.empty())
    return std::nullopt;
  Installed installed;
  if (checks.passes == PassChecks::Contracts) {
    auto owned = std::make_unique<idr::ContractInstrumentation>();
    installed.contracts = owned.get();
    pm.addInstrumentation(std::move(owned));
  }
  if (!checks.stages.empty()) {
    auto owned = std::make_unique<idr::expect::StageInstrumentation>(checks.stages);
    installed.stages = owned.get();
    pm.addInstrumentation(std::move(owned));
  }
  return installed;
}

mlir::LogicalResult idr::driver::Installed::finish(mlir::ModuleOp module) {
  if (contracts != nullptr && mlir::failed(contracts->finish(module)))
    return mlir::failure();
  if (stages != nullptr && mlir::failed(stages->finish(module)))
    return mlir::failure();
  return mlir::success();
}
