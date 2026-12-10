// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// LLVM's side of the target: the machine a program is compiled for, and
// LLVM's pipeline for it.

#include "idr/Target/Target.h"

#include "idr/Support/Profile.h"
#include "idr/Target/Allocator.h"

#include "llvm/ADT/STLExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/ADT/Twine.h"
#include "llvm/Analysis/AssumptionCache.h"
#include "llvm/Analysis/CGSCCPassManager.h"
#include "llvm/Analysis/LoopAnalysisManager.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PassManager.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Support/CodeGen.h"
#include "llvm/Target/TargetOptions.h"
#include "llvm/TargetParser/Triple.h"
#include "llvm/Transforms/InstCombine/InstCombine.h"
#include "llvm/Transforms/Scalar/SimplifyCFG.h"
#include "llvm/Transforms/Utils/Cloning.h"

#include <cassert>
#include <memory>
#include <optional>
#include <string_view>

// No fast-math and no FP contraction anywhere: `+` and `*` are IEEE
// operations, never fused. LLVM fuses a multiply and an add only where the
// IR allows it, an operation with the `contract` flag or a call of
// llvm.fmuladd (which the vector dialect makes of vector.fma), and neither
// the lowering nor the runtime (-ffp-contract=off) writes either, so no
// option says it.
static llvm::TargetOptions targetOptions() {
  llvm::TargetOptions options;
  options.FunctionSections = true;
  options.DataSections = true;
  return options;
}

llvm::Expected<std::unique_ptr<llvm::TargetMachine>>
idr::target::machine(const llvm::Target &target) {
  std::unique_ptr<llvm::TargetMachine> made(target.createTargetMachine(
      llvm::Triple(triple), programCpu.name, programCpu.features, targetOptions(),
      llvm::Reloc::PIC_, std::nullopt, llvm::CodeGenOptLevel::Aggressive));
  if (!made)
    return llvm::createStringError(llvm::Twine("LLVM has no target machine for ") + triple +
                                   " (" + programCpu.name + ")");
  return made;
}

namespace {

// The step after the optimizer's passes: every call of one of the
// allocator's functions whose body the module holds is inlined, and each
// caller it changed is tidied, the constants it now has folded (a cell's
// constant size gives its size class) and its blocks simplified. Until here
// each was a call, so every pass that asks whether memory aliases saw a
// fresh block where one is made and an object end where one is freed.
// LLVM's GlobalDCE, after this step, deletes the helpers' copies. A module
// whose allocator functions nothing calls, the runtime's own as it is
// prepared, is left as it is.
class InlineAllocator : public llvm::RequiredPassInfoMixin<InlineAllocator> {
public:
  llvm::PreservedAnalyses run(llvm::Module &module, llvm::ModuleAnalysisManager &mam) {
    llvm::SmallVector<llvm::Function *, idr::target::allocatorHelpers.size()> helpers;
    for (std::string_view symbol : idr::target::allocatorHelpers)
      if (llvm::Function *helper = module.getFunction(llvm::StringRef(symbol));
          helper != nullptr && !helper->isDeclaration())
        helpers.push_back(helper);
    if (helpers.empty())
      return llvm::PreservedAnalyses::all();
    llvm::FunctionAnalysisManager &fam =
        mam.getResult<llvm::FunctionAnalysisManagerModuleProxy>(module).getManager();
    auto assumptions = [&](llvm::Function &function) -> llvm::AssumptionCache & {
      return fam.getResult<llvm::AssumptionAnalysis>(function);
    };
    llvm::FunctionPassManager tidy;
    tidy.addPass(llvm::InstCombinePass());
    tidy.addPass(llvm::SimplifyCFGPass());
    llvm::SmallVector<llvm::CallBase *> calls;
    bool changed = false;
    // The essential traversal: every call of a helper is inlined.
    for (llvm::Function &caller : module) {
      if (caller.isDeclaration() || llvm::is_contained(helpers, &caller))
        continue;
      calls.clear();
      for (llvm::Instruction &instruction : llvm::instructions(caller))
        if (auto *call = llvm::dyn_cast<llvm::CallBase>(&instruction);
            call != nullptr && llvm::is_contained(helpers, call->getCalledFunction()))
          calls.push_back(call);
      if (calls.empty())
        continue;
      for (llvm::CallBase *call : calls) {
        llvm::InlineFunctionInfo info(assumptions);
        [[maybe_unused]] bool inlined = llvm::InlineFunction(*call, info).isSuccess();
        assert(inlined && "an allocator function's call is a plain call of a body the module holds");
      }
      fam.invalidate(caller, llvm::PreservedAnalyses::none());
      tidy.run(caller, fam);
      changed = true;
    }
    return changed ? llvm::PreservedAnalyses::none() : llvm::PreservedAnalyses::all();
  }
};

} // namespace

void idr::target::optimize(llvm::Module &module, llvm::TargetMachine &machine) {
  llvm::LoopAnalysisManager lam;
  llvm::FunctionAnalysisManager fam;
  llvm::CGSCCAnalysisManager cgam;
  llvm::ModuleAnalysisManager mam;
  llvm::PipelineTuningOptions tuning;
  tuning.MergeFunctions = true;
  // Every pass and analysis of the pipeline is a zone of the trace, when
  // one is started; the callbacks are null until then.
  llvm::PassBuilder builder(module.getContext(), &machine, tuning, std::nullopt,
                            idr::profile::llvmCallbacks());
  builder.registerModuleAnalyses(mam);
  builder.registerCGSCCAnalyses(cgam);
  builder.registerFunctionAnalyses(fam);
  builder.registerLoopAnalyses(lam);
  builder.crossRegisterProxies(lam, fam, cgam, mam);
  builder.registerOptimizerLastEPCallback(
      [](llvm::ModulePassManager &mpm, llvm::OptimizationLevel, llvm::ThinOrFullLTOPhase) {
        mpm.addPass(InlineAllocator());
      });
  builder.buildPerModuleDefaultPipeline(llvm::OptimizationLevel::O3).run(module, mam);
}
