// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Iterative Tarjan SCC detection for mutually recursive sums and O(1)-stack
// register-counted tailcc SCC release helpers (__idris_release_step_* / pop).

#include "Emit/LLVM/Emitter.h"

namespace idr::ll {

namespace {

std::optional<std::pair<uint32_t, bool>> extractSumRef(const Ty &ty) {
  if (ty.tag == TyTag::TSum) return std::make_pair(ty.meta, false);
  if (ty.tag == TyTag::TMemo && !ty.elems.empty() && ty.elems[0].tag == TyTag::TSum)
    return std::make_pair(ty.elems[0].meta, true);
  return std::nullopt;
}

llvm::Function *ensureSccPopFn(LlvmEmitter &e) {
  if (e.sccPopFn) return e.sccPopFn;
  e.sccPopFn = e.createHelperFn(e.voidTy, {e.ptrTy, e.i64Ty}, "__idris_release_scc_pop", false, true);
  e.sccPopFn->setCallingConv(llvm::CallingConv::Tail);
  e.emitHelperBody(e.sccPopFn, [&] {
    llvm::Value *itemPtr = e.builder.CreateInBoundsGEP(
        e.i8Ty, e.builder.CreateCall(e.declRt("idris_rt_frame_top", e.ptrTy, {}), {}),
        {llvm::ConstantInt::getSigned(e.i64Ty, -16)});
    llvm::Value *curCell = e.loadAt(e.ptrTy, itemPtr, 0u), *curStep = e.loadAt(e.ptrTy, itemPtr, 8u);
    e.builder.CreateCall(e.declRt("idris_rt_frame_pop", e.voidTy, {e.i64Ty}), {e.ci64(16u)});
    llvm::Value *rem = e.builder.CreateSub(e.sccPopFn->getArg(1), e.ci64(1u), "", false, true);
    e.emitMustTailVoid(llvm::FunctionType::get(e.voidTy, {e.ptrTy, e.i64Ty}, false), curStep, {curCell, rem});
  });
  return e.sccPopFn;
}

} // namespace

void LlvmEmitter::ensureSumSccsComputed() {
  if (sumSccsComputed) return;
  sumSccsComputed = true;
  const size_t n = layouts.sums.size();
  if (n == 0u) return;

  std::unordered_map<uint32_t, uint32_t> idxBySum;
  idxBySum.reserve(n);
  for (size_t i = 0u; i < n; ++i) idxBySum.emplace(layouts.sums[i].sumId, static_cast<uint32_t>(i));

  std::vector<std::vector<uint32_t>> adj(n);
  std::vector<uint8_t> hasSelfMemo(n, 0u);
  for (size_t i = 0u; i < n; ++i) {
    const SumLayoutInfo &si = layouts.sums[i];
    if (si.maxCellBytes == 0u) continue;
    for (const CtorLayout &cl : si.ctors)
      if (!cl.isAtom)
        for (const FieldSlot &slot : cl.fields)
          if (auto ref = extractSumRef(slot.ty))
            if (auto it = idxBySum.find(ref->first); it != idxBySum.end()) {
              adj[i].push_back(it->second);
              if (ref->second && it->second == i) hasSelfMemo[i] = 1u;
            }
    std::sort(adj[i].begin(), adj[i].end());
    adj[i].erase(std::unique(adj[i].begin(), adj[i].end()), adj[i].end());
  }

  uint32_t nextGroup = 1u;
  for (const auto &comp : computeTarjanSccs(adj))
    if (comp.size() > 1u || (comp.size() == 1u && hasSelfMemo[comp[0]] != 0u)) {
      const uint32_t gid = nextGroup++;
      for (uint32_t w : comp) sumSccGroup.emplace(layouts.sums[w].sumId, gid);
    }
}

llvm::Function *LlvmEmitter::ensureSumSccStepHelper(uint32_t sid) {
  if (auto it = sumSccStepHelpers.find(sid); it != sumSccStepHelpers.end()) return it->second;
  llvm::Function *stepFn = createHelperFn(voidTy, {ptrTy, i64Ty}, "__idris_release_step_" + std::to_string(sid), false, true);
  stepFn->setCallingConv(llvm::CallingConv::Tail);
  setCellArgAttrs(*stepFn, 0u, 8u);
  sumSccStepHelpers.emplace(sid, stepFn);

  emitHelperBody(stepFn, [&] {
    llvm::FunctionType *stepTy = llvm::FunctionType::get(voidTy, {ptrTy, i64Ty}, false);
    llvm::BasicBlock *entryBB = builder.GetInsertBlock(), *defBB = mkBB("def", stepFn),
                     *popOrRetBB = mkBB("pop.ret", stepFn), *retBB = mkBB("ret", stepFn), *popBB = mkBB("pop", stepFn);
    builder.SetInsertPoint(popOrRetBB);
    llvm::PHINode *popPushedPhi = builder.CreatePHI(i64Ty, 4, "pushed");
    builder.CreateCondBr(builder.CreateICmpEQ(popPushedPhi, ci64(0u)), retBB, popBB);
    builder.SetInsertPoint(retBB); builder.CreateRetVoid();
    builder.SetInsertPoint(popBB); emitMustTailVoid(stepTy, ensureSccPopFn(*this), {nullPtr(), popPushedPhi});

    llvm::Value *curCell = stepFn->getArg(0), *initPushed = stepFn->getArg(1);
    builder.SetInsertPoint(defBB); builder.CreateCall(rtFreeToken(), {curCell});
    popPushedPhi->addIncoming(initPushed, defBB); builder.CreateBr(popOrRetBB);

    builder.SetInsertPoint(entryBB);
    const SumLayoutInfo *si = layouts.findSum(sid);
    if (!si) { builder.CreateBr(defBB); return; }

    const uint32_t myGroup = sumSccGroup.at(sid);
    auto isSccField = [&](const Ty &ty) -> bool {
      auto ref = extractSumRef(ty);
      if (!ref) return false;
      auto it = sumSccGroup.find(ref->first);
      return it != sumSccGroup.end() && it->second == myGroup;
    };
    bool needsMultiSlots = false;
    for (const CtorLayout &cl : si->ctors) if (!cl.isAtom) {
      uint32_t sccCnt = 0u; bool hasMemo = false;
      for (const FieldSlot &s : cl.fields) if (isSccField(s.ty)) { ++sccCnt; hasMemo |= (s.ty.tag == TyTag::TMemo); }
      if (sccCnt > 1u || hasMemo) { needsMultiSlots = true; break; }
    }
    llvm::AllocaInst *nextCellSlot = needsMultiSlots ? builder.CreateAlloca(ptrTy, nullptr, "nc") : nullptr,
                     *nextStepSlot = needsMultiSlots ? builder.CreateAlloca(ptrTy, nullptr, "ns") : nullptr,
                     *pushedSlot = needsMultiSlots ? builder.CreateAlloca(i64Ty, nullptr, "np") : nullptr;
    auto fPush = declRt("idris_rt_frame_push", ptrTy, {i64Ty});

    auto tailOrPop = [&](llvm::Value *cond, llvm::Value *fnPtr, llvm::Value *cell, llvm::Value *pushed) {
      llvm::BasicBlock *goBB = mkBB("scc.go", stepFn);
      popPushedPhi->addIncoming(pushed, builder.GetInsertBlock());
      builder.CreateCondBr(cond, goBB, popOrRetBB);
      builder.SetInsertPoint(goBB);
      emitMustTailVoid(stepTy, fnPtr, {cell, pushed});
    };

    emitSumCtorFieldSwitch(stepFn, curCell, *si, "c", defBB, [&](const CtorLayout &cl) {
      llvm::SmallVector<std::pair<const FieldSlot *, llvm::Value *>, 4> sccFields;
      forEachManagedField(curCell, cl, [&](const FieldSlot &slot, llvm::Value *fVal) {
        if (isSccField(slot.ty)) sccFields.emplace_back(&slot, fVal);
        else emitDropOfTy(fVal, slot.ty, DropKind::Full);
      });
      if (sccFields.empty()) {
        emitFreeSized(curCell, cl.totalBytes); popPushedPhi->addIncoming(initPushed, builder.GetInsertBlock()); builder.CreateBr(popOrRetBB); return;
      }
      if (sccFields.size() == 1u && sccFields[0].first->ty.tag == TyTag::TSum) {
        const uint32_t childSid = sccFields[0].first->ty.meta; llvm::Value *fVal = sccFields[0].second;
        llvm::Value *dying = emitIsDyingSum(fVal, layouts.findSum(childSid));
        emitFreeSized(curCell, cl.totalBytes);
        tailOrPop(dying, ensureSumSccStepHelper(childSid), fVal, initPushed); return;
      }
      builder.CreateStore(nullPtr(), nextCellSlot); builder.CreateStore(nullPtr(), nextStepSlot); builder.CreateStore(initPushed, pushedSlot);
      auto enqueue = [&](llvm::Value *val, uint32_t childSid, bool mayHavePrev) {
        llvm::Function *chStep = ensureSumSccStepHelper(childSid);
        emitOnSumHeap(val, layouts.findSum(childSid), "scc.h", [&] {
          emitIfTrue(emitLastCellFast(val), "scc.p", [&] {
            if (mayHavePrev) {
              llvm::Value *prev = builder.CreateLoad(ptrTy, nextCellSlot);
              emitIfTrue(builder.CreateICmpNE(prev, nullPtr()), "scc.sp", [&] {
                llvm::Value *slot = builder.CreateCall(fPush, {ci64(16u)});
                storeAt(prev, slot, 0u); storeAt(builder.CreateLoad(ptrTy, nextStepSlot), slot, 8u);
                builder.CreateStore(builder.CreateAdd(builder.CreateLoad(i64Ty, pushedSlot), ci64(1u)), pushedSlot);
              });
            }
            builder.CreateStore(val, nextCellSlot); builder.CreateStore(chStep, nextStepSlot);
          });
        });
      };
      for (size_t i = 0; i < sccFields.size(); ++i) {
        const FieldSlot &slot = *sccFields[i].first; llvm::Value *fVal = sccFields[i].second;
        if (slot.ty.tag == TyTag::TSum) { enqueue(fVal, slot.ty.meta, i > 0u); continue; }
        const uint32_t elSid = slot.ty.elems[0].meta;
        emitIfTrue(emitLastMaybeCellFast(fVal), "scc.memo", [&] {
          llvm::Value *stPtr = gep8(fVal, 4u);
          emitIfElse(
              builder.CreateICmpEQ(builder.CreateLoad(i32Ty, stPtr), ci32(2u)), "scc.m",
              [&] {
                builder.CreateStore(ci32(3u), stPtr);
                llvm::Value *rv = loadAt(lowerTy(slot.ty.elems[0]), fVal, memoPayloadOffset());
                if (opts.checkedRuntime) builder.CreateCall(ensureMemoUntrackFn(), {fVal});
                builder.CreateCall(rtFreeToken(), {fVal}); enqueue(rv, elSid, i > 0u);
              },
              [&] { emitCallMemoDrop(fVal); });
        });
      }
      emitFreeSized(curCell, cl.totalBytes);
      llvm::Value *nc = builder.CreateLoad(ptrTy, nextCellSlot), *np = builder.CreateLoad(i64Ty, pushedSlot);
      tailOrPop(builder.CreateICmpNE(nc, nullPtr()), builder.CreateLoad(ptrTy, nextStepSlot), nc, np);
    });
  });
  return stepFn;
}

} // namespace idr::ll
