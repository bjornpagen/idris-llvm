// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The runtime a program links, which the driver decides from the prepared
// runtime it is given and writes on the program before its pipeline, and
// idris-llvm-opt for --runtime: the build's archives by digest
// (BuiltRuntime.h) and the variant each is. A tool includes this without
// the driver's own definitions (Options.h's), which only the driver's
// library is compiled with; the driver's library defines both
// (LinkRuntime.cpp).
#ifndef IDR_DRIVER_VARIANT_H
#define IDR_DRIVER_VARIANT_H

#include "idr/IR/IdrDialect.h"

#include "mlir/IR/BuiltinOps.h"
#include "mlir/Support/LLVM.h"

#include "llvm/ADT/StringRef.h"

namespace mlir {
class MLIRContext;
} // namespace mlir

namespace idr::driver {

// The runtime the prepared runtime at `path` is: the variant of the build's
// archive it was prepared from, which the driver writes on the program it
// compiles with it; a runtime prepared from no archive of the build is
// refused, as the link refuses it.
mlir::FailureOr<idr::RuntimeVariant> runtimeVariantOf(llvm::StringRef path,
                                                      mlir::MLIRContext &context);

// The runtime the program of `module` links, decided once, from the
// prepared runtime at `path` (runtimeVariantOf), and written on the
// program, where idr-lower and idr-entry read it (what the lowering makes
// for that runtime, and its start): idris-llvm's step before its pipeline
// on a module the frontend wrote, and idris-llvm-opt's for --runtime. A
// module that holds no program has none to write it on, and is refused.
mlir::LogicalResult decideRuntime(mlir::ModuleOp module, llvm::StringRef path);

} // namespace idr::driver

#endif // IDR_DRIVER_VARIANT_H
