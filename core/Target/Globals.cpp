// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// The optimized module, read once (Globals.h): every instruction
// of every function and every constant every global holds, walked one
// time, for the partition, the bins and the stack's graph after it.

#include "idr/Target/Globals.h"

#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/IR/Constants.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/GlobalAlias.h"
#include "llvm/IR/GlobalIFunc.h"
#include "llvm/IR/GlobalVariable.h"
#include "llvm/IR/InstIterator.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Module.h"

#include <cassert>
#include <limits>
#include <vector>

using namespace llvm;
using idr::target::byGlobalKind;
using idr::target::Call;
using idr::target::Globals;

Globals Globals::of(Module &module) {
  Globals globals;
  // The essential traversal: the one walk of the module, numbering each global.
  for (GlobalValue &value : module.global_values())
    globals.at.push_back(&value);
  assert(globals.at.size() <= std::numeric_limits<unsigned>::max() &&
         "LLVM numbers a module's values as unsigned");
  unsigned count = globals.size();
  for (unsigned each = 0; each < count; ++each)
    globals.numbered[globals.at[each]] = each;
  globals.read.resize(count);

  // Each value's constants, each entering once per value, then the globals
  // they name, through every constant expression and aggregate.
  SmallPtrSet<const Constant *, 16> met;
  std::vector<const Constant *> constants;
  auto collect = [&](const Value *operand) {
    if (auto *constant = dyn_cast<Constant>(operand); constant && met.insert(constant).second)
      constants.push_back(constant);
  };
  for (unsigned each = 0; each < count; ++each) {
    GlobalValue &value = *globals.at[each];
    Held &held = globals.read[each];
    met.clear();
    constants.clear();
    byGlobalKind(
        value,
        [&](Function &function) {
          for (const Use &operand : function.operands())
            collect(operand.get());
          for (const Instruction &instruction : instructions(function)) {
            ++held.instructions;
            for (const Use &operand : instruction.operands())
              collect(operand.get());
            if (const auto *alloca = dyn_cast<AllocaInst>(&instruction);
                alloca && !alloca->isStaticAlloca())
              held.frame = Frame::RunTimeSized;
            const auto *site = dyn_cast<CallBase>(&instruction);
            if (site == nullptr || site->isInlineAsm())
              continue;
            Call call = site->isMustTailCall() ? Call::MustTail : Call::Grows;
            if (const Function *callee = site->getCalledFunction()) {
              if (!callee->isIntrinsic())
                held.calls.push_back({globals.numbered.lookup(callee), call});
              continue;
            }
            held.calls.push_back({site->getFunctionType(), call});
          }
        },
        [&](GlobalVariable &variable) {
          if (variable.hasInitializer())
            collect(variable.getInitializer());
        },
        [&](GlobalAlias &alias) { collect(alias.getAliasee()); },
        [&](GlobalIFunc &ifunc) { collect(ifunc.getResolver()); });
    while (!constants.empty()) {
      const Constant *constant = constants.back();
      constants.pop_back();
      if (auto *global = dyn_cast<GlobalValue>(constant)) {
        held.refs.push_back(globals.numbered.lookup(global));
        continue;
      }
      for (const Use &operand : constant->operands())
        collect(operand.get());
    }
  }
  return globals;
}

unsigned Globals::placeOf(const GlobalValue &value) const {
  auto found = numbered.find(&value);
  assert(found != numbered.end() && "a global the module holds has a place");
  return found->second;
}
