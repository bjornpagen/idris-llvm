// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// MLIR's side of the target: idr-target, which writes it on the module once.
// The triple and the program's CPU with its features are the target
// entry's description (idr/TargetEntry.h), and LLVM derives the data
// layout from them, so nothing about a target is decided here, and a module
// made for another target is refused, never retargeted. Where it writes the
// target, it puts the target's operating system in each idr.platform.os's
// place, the one place that fact goes into the program.

#include "idr/Target/Target.h"

#include "idr/IR/Fold.h"
#include "idr/IR/IdrDialect.h"
#include "idr/IR/Ops/Folds.h"

#include "mlir/Dialect/DLTI/DLTI.h"
#include "mlir/Dialect/LLVMIR/LLVMAttrs.h"
#include "mlir/Dialect/LLVMIR/LLVMDialect.h"
#include "mlir/IR/BuiltinAttributes.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/PatternMatch.h"
#include "mlir/Interfaces/DataLayoutInterfaces.h"
#include "mlir/Target/LLVMIR/Import.h"
#include "mlir/Target/LLVMIR/Transforms/TargetUtils.h"

#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"

#include <array>
#include <cassert>

using namespace mlir;

#define GEN_PASS_DEF_IDRTARGET
#include "idr/IR/Generated/PassDialects.h.inc"

namespace idr {
#include "idr/Transforms/Passes.h.inc"
} // namespace idr

namespace {

struct TargetPass : idr::impl::IdrTargetBase<TargetPass> {
  using IdrTargetBase::IdrTargetBase;

  // The steps of LLVM's target-to-data-layout pass, written out: nested,
  // it and this pass after it would verify the whole unoptimized module
  // again. Unlike it, the pass never combines a data layout the module
  // holds with the target's: a module holds each fact of the target as the
  // build has it, or not at all. Beside the module's own attributes it
  // changes only each idr.platform.os, which it replaces by its string: a
  // module that holds none (a lowered one, one that asks no OS) keeps every
  // analysis, and the manager skips the verifier after it.
  void runOnOperation() override {
    ModuleOp module = getOperation();
    MLIRContext *ctx = &getContext();
    LLVM::detail::initializeBackendsOnce();
    LLVM::TargetAttr target = idr::target::programTarget(ctx);
    FailureOr<llvm::DataLayout> layout = LLVM::detail::getDataLayout(target);
    if (failed(layout)) {
      module.emitError() << "failed to obtain llvm::DataLayout for " << target;
      return signalPassFailure();
    }

    // Each fact of the build's target, as the module holds it once this pass
    // has run (LLVM's target and the data layout LLVM derives for it), and
    // what the module holds of it as every later step reads it: the target
    // by its name; the data layout as MLIR's data layout finds it, the
    // module's first attribute of the spec's interface, whatever its name.
    // The facts of its CPU the schedules read are the target entry's
    // constants (idr/Target/Target.h), which no module holds. This pass is
    // the one place a module's target is held to the build's, and no pass
    // after it changes one, so every layout made later places pointers as
    // the build's target does, whose words the runtime's object slots are
    // when the compiler is built (idris_rt.h).
    struct Fact {
      NamedAttribute built;
      Attribute held;
    };
    const std::array<Fact, 2> facts{
        Fact{NamedAttribute(LLVM::LLVMDialect::getTargetAttrName(), target),
             module->getDiscardableAttr(LLVM::LLVMDialect::getTargetAttrName())},
        Fact{NamedAttribute(DLTIDialect::kDataLayoutAttrName, translateDataLayout(*layout, ctx)),
             module.getDataLayoutSpec()}};

    // A module the frontend writes holds none of them and gets the build's.
    // One that holds any of them otherwise (a module written for
    // idris-mlir-opt, or one another build targeted) was made for another
    // target, and retargeting it would compile something other than what
    // it says, so that a test written for one target would check another
    // on every other host: it is refused, naming each fact it holds
    // otherwise, as it holds it and as the build has it.
    SmallVector<Fact, 2> others;
    for (const Fact &fact : facts)
      if (fact.held && fact.held != fact.built.getValue())
        others.push_back(fact);
    if (!others.empty()) {
      InFlightDiagnostic error = idr::refuse(module, idr::Rule::OtherTarget)
                                 << "the module is for another target than idris-mlir";
      llvm::StringRef separator = ": ";
      for (const Fact &fact : others) {
        error << separator << "its " << fact.built.getName().getValue() << " is " << fact.held
              << ", and idris-mlir's " << fact.built.getValue();
        separator = "; ";
      }
      return signalPassFailure();
    }
    // A fact the module holds is the build's already, so setting it leaves
    // the module as it was.
    for (const Fact &fact : facts)
      module->setDiscardableAttr(fact.built.getName(), fact.built.getValue());

    // The target's operating system is known here, where the target is
    // written, so each op that asks it is its string from now on: no fold
    // climbs to the module to learn it again. The essential traversal: each
    // op that asks it.
    SmallVector<idr::PlatformOsOp> asked;
    module.walk([&](idr::PlatformOsOp os) { asked.push_back(os); });
    if (asked.empty()) {
      markAllAnalysesPreserved();
      return;
    }
    IRRewriter rewriter(ctx);
    StringAttr os = idr::platform::systemOs(ctx);
    for (idr::PlatformOsOp each : asked) {
      rewriter.setInsertionPoint(each);
      Value made = idr::fold::constantAt(rewriter, each.getLoc(),
                                         idr::Standing<idr::PlatformOsOp>(each), os,
                                         each.getType());
      assert(made && "the OS's string stands as static data where the op's type is asked");
      rewriter.replaceOp(each, made);
    }
  }
};

} // namespace

mlir::LLVM::TargetAttr idr::target::programTarget(MLIRContext *context) {
  return LLVM::TargetAttr::get(
      context, StringAttr::get(context, triple), StringAttr::get(context, programCpu.name),
      LLVM::TargetFeaturesAttr::get(context, llvm::StringRef(programCpu.features)));
}
