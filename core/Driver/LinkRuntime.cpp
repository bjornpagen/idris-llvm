// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The prepared runtime's bitcode linked into the program's module: the
// runtime idris-mlir is built with, and no other.

#include "idr/Driver/Runtime.h"
#include "idr/IR/IdrDialect.h"
#include "idr/Target/Allocator.h"
#include "idr/Target/Target.h"

#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/Location.h"
#include "mlir/IR/MLIRContext.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/ADT/Twine.h"
#include "llvm/IR/Attributes.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalValue.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/Module.h"
#include "llvm/Linker/Linker.h"

#include <memory>
#include <string>
#include <string_view>
#include <utility>

using namespace idr::driver;

// The build's archive the runtime read from `path` was prepared from, for
// the program's CPU: one idris-mlir is built with. A runtime prepared from
// another archive or for another CPU would make a program's runtime code
// other than what the compiler is: it is refused, by what differs.
static mlir::FailureOr<const BuiltArchive *> builtArchiveOf(const Identity &read,
                                                            llvm::StringRef path,
                                                            mlir::Location at) {
  llvm::SmallVector<std::string, 3> differs;
  llvm::ArrayRef<BuiltArchive> archives = builtArchives();
  const BuiltArchive *built = llvm::find_if(
      archives, [&](const BuiltArchive &archive) { return archive.digest == read.archive; });
  // A digest is shown in hex, for a reader; it is compared as its bytes.
  if (built == archives.end()) {
    auto hex = [](const ArchiveDigest &digest) { return llvm::toHex(digest, /*LowerCase=*/true); };
    auto named = [&](const BuiltArchive &archive) {
      return (llvm::Twine(hex(archive.digest)) + " (" + archive.name + ")").str();
    };
    differs.push_back("its archive's digest is " + hex(read.archive) +
                      ", and the build's archives' " +
                      llvm::join(llvm::map_range(archives, named), ", "));
  }
  const idr::target::Cpu &program = idr::target::programCpu;
  if (read.cpu != program.name)
    differs.push_back("its CPU is " + read.cpu + ", and the program's " + program.name.str());
  if (read.features != program.features)
    differs.push_back("its features are " + read.features + ", and the program's " +
                      program.features.str());
  if (differs.empty())
    return built;
  mlir::InFlightDiagnostic refusal = idr::refuse(at, idr::Rule::Runtime);
  refusal << "runtime " << path << " is not the runtime idris-mlir is built with: "
          << llvm::join(differs, "; ");
  return refusal;
}

mlir::FailureOr<idr::RuntimeVariant> idr::driver::runtimeVariantOf(llvm::StringRef path,
                                                                   mlir::MLIRContext &context) {
  mlir::FailureOr<Identity> identity = preparedIdentity(path, context);
  if (mlir::failed(identity))
    return mlir::failure();
  mlir::FailureOr<const BuiltArchive *> built =
      builtArchiveOf(*identity, path, mlir::UnknownLoc::get(&context));
  if (mlir::failed(built))
    return mlir::failure();
  return (*built)->variant;
}

mlir::LogicalResult idr::driver::decideRuntime(mlir::ModuleOp module, llvm::StringRef path) {
  auto programs = module.getOps<idr::ProgramOp>();
  if (programs.empty())
    return mlir::emitError(module.getLoc())
           << "a runtime is given for the program to link, and the module holds no idr.program";
  mlir::FailureOr<idr::RuntimeVariant> variant = runtimeVariantOf(path, *module.getContext());
  if (mlir::failed(variant))
    return mlir::failure();
  (*programs.begin()).setRuntime(*variant);
  return mlir::success();
}

mlir::LogicalResult idr::driver::linkRuntime(llvm::Module &program, mlir::MLIRContext &context,
                                             llvm::StringRef path) {
  mlir::Location at = mlir::UnknownLoc::get(&context);
  mlir::FailureOr<Prepared> read = readPrepared(path, program.getContext(), context);
  if (mlir::failed(read))
    return mlir::failure();
  if (mlir::failed(builtArchiveOf(read->identity, path, at)))
    return mlir::failure();
  // A program function past the budget calls the runtime
  // (idr::target::inlineCallerInstructions). Its calls out of the program
  // are known before the link, where every body the module holds is the
  // program's and every function it calls outside the program a
  // declaration: those calls are taken here, and the link gives the ones
  // into the runtime their callee's body.
  llvm::SmallVector<llvm::CallBase *> outward;
  // The essential traversal: every call out of the program is taken before the link.
  for (llvm::Function &function : program) {
    if (function.isDeclaration() ||
        function.getInstructionCount() <= idr::target::inlineCallerInstructions)
      continue;
    for (llvm::Instruction &instruction : llvm::instructions(function))
      if (auto *call = llvm::dyn_cast<llvm::CallBase>(&instruction))
        if (const llvm::Function *callee = call->getCalledFunction();
            callee && callee->isDeclaration())
          outward.push_back(call);
  }
  std::unique_ptr<llvm::Module> runtime = std::move(read->module);
  // A body the program joins becomes program code, whose frames code
  // generation sizes and the build checks against the guard: it takes no
  // stack probe, and it would give one to every program function it
  // inlines into. The runtime's native half keeps its own.
  for (llvm::Function &function : *runtime) {
    function.removeFnAttr("probe-stack");
    function.removeFnAttr("stack-probe-size");
  }
  if (llvm::Linker::linkModules(program, std::move(runtime), llvm::Linker::LinkOnlyNeeded))
    return mlir::emitError(at) << "linking the runtime into the program failed";
  // An allocator function's body joins as program code, not as the native
  // half's: never inlined while the program is optimized, it is inlined
  // after (idr::target::optimize), and an available_externally body would
  // be gone by then, LLVM dropping them before its last passes. Its copy
  // goes once every call of it is inlined.
  for (std::string_view symbol : idr::target::allocatorHelpers)
    if (llvm::Function *helper = program.getFunction(llvm::StringRef(symbol));
        helper != nullptr && !helper->isDeclaration())
      helper->setLinkage(llvm::GlobalValue::InternalLinkage);
  // Each of those calls whose callee the link gave a body calls the
  // runtime, and is never inlined, but where the runtime marks the body
  // always inline, whose call would cost more than it does: among them the
  // frame-bound account's entries, empty in the shipped runtime, which no
  // shipped program may name. A call's own noinline outranks its callee's
  // alwaysinline, so such a call is never marked. A body the runtime marks
  // never inline is no inliner's to weigh: the allocator's, which the
  // step after O3 inlines into every caller, their fast paths a free-list
  // pop and one call.
  for (llvm::CallBase *call : outward)
    if (const llvm::Function *callee = call->getCalledFunction();
        callee && !callee->isDeclaration() &&
        !callee->hasFnAttribute(llvm::Attribute::AlwaysInline) &&
        !callee->hasFnAttribute(llvm::Attribute::NoInline))
      call->setIsNoInline();
  return mlir::success();
}
