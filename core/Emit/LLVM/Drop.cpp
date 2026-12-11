// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Typed O(1)-stack release helpers (0-self direct, 1-self spine loop,
// multi-self dying-list worklist), shared ctor-field switch, and container drops.

#include "Emit/LLVM/Emitter.h"

namespace idr::ll {

bool LlvmEmitter::sumNeedsReleaseHelper(const SumLayoutInfo &sumInfo) const {
  if (sumInfo.maxCellBytes == 0u) return false;
  for (const CtorLayout &cl : sumInfo.ctors)
    if (!cl.isAtom)
      for (const FieldSlot &slot : cl.fields)
        if (isManagedTy(slot.ty)) return true;
  return false;
}

void LlvmEmitter::emitSumCtorFieldSwitch(llvm::Function *fn, llvm::Value *cell, const SumLayoutInfo &si,
                                         llvm::StringRef armPrefix, llvm::BasicBlock *defBB,
                                         llvm::function_ref<void(const CtorLayout &)> onCtor) {
  llvm::SmallVector<const CtorLayout *, 8> pCtors;
  for (const CtorLayout &cl : si.ctors) if (!cl.isAtom) pCtors.push_back(&cl);
  if (pCtors.empty()) { builder.CreateBr(defBB); return; }
  if (pCtors.size() == 1) { onCtor(*pCtors[0]); return; }
  llvm::Value *tag = builder.CreateAnd(loadAt(i32Ty, cell, 4u), ci32(0xFFFFu));
  llvm::SwitchInst *sw = builder.CreateSwitch(tag, defBB, static_cast<unsigned>(pCtors.size()));
  for (const CtorLayout *cl : pCtors) {
    llvm::BasicBlock *armBB = mkBB(armPrefix + std::to_string(cl->ctorId), fn);
    sw->addCase(ci32(cl->ctorId), armBB);
    builder.SetInsertPoint(armBB);
    onCtor(*cl);
  }
}

void LlvmEmitter::emitDropIfNonNull(llvm::Value *elem, const Ty &elTy) {
  if (!isManagedTy(elTy)) return;
  if (elTy.tag == TyTag::TSum)
    if (const SumLayoutInfo *si = layouts.findSum(elTy.meta); si && si->maxCellBytes == 0u) return;
  if (elTy.tag == TyTag::TProd) {
    forEachManagedProdField(elem, elTy, [&](llvm::Value *f, const Ty &ft) { emitDropIfNonNull(f, ft); });
    return;
  }
  llvm::Type *elLlvm = elem->getType();
  auto drop = [&] { emitDropOfTy(elem, elTy, DropKind::Full); };
  if (elLlvm->isPointerTy()) emitIfTrue(builder.CreateICmpNE(elem, nullPtr()), "drop.nn", drop);
  else if (elLlvm->isIntegerTy()) emitIfTrue(builder.CreateICmpNE(elem, llvm::ConstantInt::get(elLlvm, 0u)), "drop.nz", drop);
  else drop();
}

void LlvmEmitter::emitDropOfTy(llvm::Value *val, const Ty &ty, DropKind dk) {
  if (!isManagedTy(ty) && ty.tag != TyTag::TReuseTok) return;
  if (dk == DropKind::Token || dk == DropKind::MaybeToken) {
    builder.CreateCall(dk == DropKind::Token ? rtFreeToken() : declFreeRt("idris_rt_free_maybe_token", {ptrTy}, false), {val});
    return;
  }
  if (ty.tag == TyTag::TProd) { forEachManagedProdField(val, ty, [&](llvm::Value *f, const Ty &ft) { emitDropOfTy(f, ft, dk); }); return; }
  if (ty.tag == TyTag::TBuilder) {
    llvm::Value *cell = builder.CreateExtractValue(val, {0u});
    emitIfTrue(builder.CreateCall(declRt("idris_rt_last_maybe_cell", i1Ty, {ptrTy}), {cell}), "drop.bld", [&] { builder.CreateCall(rtFreeToken(), {cell}); });
    return;
  }
  if (dk == DropKind::Unshare) {
    const SumLayoutInfo *si = (ty.tag == TyTag::TSum) ? layouts.findSum(ty.meta) : nullptr;
    if (!si || si->maxCellBytes > 0u) emitOnSumHeap(val, si, "unsh", [&] { emitUnshareFast(val); });
    return;
  }
  if (ty.tag == TyTag::TBig) { emitIfTrue(emitLastBigFast(val), "drop.big", [&] { builder.CreateCall(rtFreeToken(), {builder.CreateIntToPtr(val, ptrTy)}); }); return; }
  if (ty.tag == TyTag::TSum) {
    const SumLayoutInfo *si = layouts.findSum(ty.meta);
    if (!si || si->maxCellBytes == 0u) return;
    emitOnSumHeap(val, si, "niche", [&] {
      emitIfTrue(emitLastCellFast(val), "drop.sum", [&] {
        if (sumNeedsReleaseHelper(*si)) { builder.CreateCall(ensureSumReleaseHelper(*si), {val}); return; }
        uint32_t uniformSz = 0u;
        for (const CtorLayout &cl : si->ctors) if (!cl.isAtom) {
          if (uniformSz == 0u) uniformSz = cl.totalBytes;
          else if (uniformSz != cl.totalBytes) { uniformSz = 0u; break; }
        }
        if (uniformSz > 0u) emitFreeSized(val, uniformSz); else builder.CreateCall(rtFreeToken(), {val});
      });
    });
    return;
  }
  emitIfTrue(emitLastMaybeCellFast(val), "drop.cell", [&] {
    if (ty.tag == TyTag::TMemo) { emitCallMemoDrop(val); return; }
    if (ty.tag == TyTag::TIORef && !ty.elems.empty() && isManagedTy(ty.elems[0])) {
      emitDropIfNonNull(loadAt(lowerTy(ty.elems[0]), val, 8u, std::max<uint32_t>(layouts.tyAlign(ty.elems[0]), 1u)), ty.elems[0]);
      emitFreeSized(val, 8ULL + layouts.tySize(ty.elems[0])); return;
    }
    if (isObjectArrayTy(ty)) {
      const Ty &elTy = ty.elems[0]; const uint32_t eb = std::max<uint32_t>(layouts.tySize(elTy), 1u), al = std::max<uint32_t>(layouts.tyAlign(elTy), 1u);
      llvm::Value *len = loadAt(i64Ty, val, 8u, 8u);
      llvm::BasicBlock *preBB = builder.GetInsertBlock(), *condBB = mkBB("drop.oarr.cond"), *bodyBB = mkBB("drop.oarr.body"), *doneBB = mkBB("drop.oarr.done");
      builder.CreateBr(condBB); builder.SetInsertPoint(condBB);
      llvm::PHINode *iv = builder.CreatePHI(i64Ty, 2, "drop.oarr.i"); iv->addIncoming(ci64(0u), preBB);
      builder.CreateCondBr(builder.CreateICmpSLT(iv, len), bodyBB, doneBB); builder.SetInsertPoint(bodyBB);
      emitDropIfNonNull(loadAt(lowerTy(elTy), emitElemPtr(val, iv, eb, 16ULL), 0u, al), elTy);
      iv->addIncoming(builder.CreateAdd(iv, ci64(1u), "", true, true), builder.GetInsertBlock());
      builder.CreateBr(condBB); builder.SetInsertPoint(doneBB);
    }
    builder.CreateCall(rtFreeToken(), {val});
  });
}

llvm::Function *LlvmEmitter::ensureSumReleaseChildrenHelper(const SumLayoutInfo &sumInfo) {
  if (auto it = sumReleaseChildHelpers.find(sumInfo.sumId); it != sumReleaseChildHelpers.end()) return it->second;
  llvm::Function *helper = createHelperFn(voidTy, {ptrTy}, "__idris_release_children_sum_" + std::to_string(sumInfo.sumId), true, true);
  setCellArgAttrs(*helper, 0u, 8u);
  sumReleaseChildHelpers[sumInfo.sumId] = helper;
  emitHelperBody(helper, [&] {
    llvm::BasicBlock *exitBB = mkBB("exit", helper);
    llvm::Value *cur = helper->getArg(0);
    emitSumCtorFieldSwitch(helper, cur, sumInfo, "relc.c", exitBB, [&](const CtorLayout &cl) {
      forEachManagedField(cur, cl, [&](const FieldSlot &slot, llvm::Value *fVal) { emitDropOfTy(fVal, slot.ty, DropKind::Full); });
      builder.CreateBr(exitBB);
    });
    builder.SetInsertPoint(exitBB); builder.CreateRetVoid();
  });
  return helper;
}

llvm::Function *LlvmEmitter::ensureSumReleaseHelper(const SumLayoutInfo &sumInfo) {
  if (auto it = sumReleaseHelpers.find(sumInfo.sumId); it != sumReleaseHelpers.end()) return it->second;
  ensureSumSccsComputed();
  llvm::Function *helper = createHelperFn(voidTy, {ptrTy}, "__idris_release_sum_" + std::to_string(sumInfo.sumId), true, true);
  setCellArgAttrs(*helper, 0u, 8u);
  sumReleaseHelpers[sumInfo.sumId] = helper;
  if (sumSccGroup.contains(sumInfo.sumId)) {
    llvm::Function *stepFn = ensureSumSccStepHelper(sumInfo.sumId);
    emitHelperBody(helper, [&] {
      builder.CreateCall(stepFn, {helper->getArg(0), ci64(0u)})->setCallingConv(llvm::CallingConv::Tail);
      builder.CreateRetVoid();
    });
    return helper;
  }

  uint32_t maxSelf = 0u;
  for (const CtorLayout &cl : sumInfo.ctors)
    if (!cl.isAtom) {
      uint32_t n = 0u;
      for (const FieldSlot &s : cl.fields) if (s.ty.tag == TyTag::TSum && s.ty.meta == sumInfo.sumId) ++n;
      maxSelf = std::max(maxSelf, n);
    }

  emitHelperBody(helper, [&] {
    llvm::BasicBlock *entryBB = builder.GetInsertBlock(), *defBB = mkBB("def", helper);
    if (maxSelf == 0u) {
      llvm::Value *cur = helper->getArg(0);
      emitSumCtorFieldSwitch(helper, cur, sumInfo, "rel.c", defBB, [&](const CtorLayout &cl) {
        forEachManagedField(cur, cl, [&](const FieldSlot &slot, llvm::Value *fVal) { emitDropOfTy(fVal, slot.ty, DropKind::Full); });
        emitFreeSized(cur, cl.totalBytes); builder.CreateRetVoid();
      });
      builder.SetInsertPoint(defBB); builder.CreateCall(rtFreeToken(), {cur}); builder.CreateRetVoid();
      return;
    }

    const bool needWl = (maxSelf > 1u);
    llvm::BasicBlock *loopBB = mkBB("loop", helper), *popBB = needWl ? mkBB("pop", helper) : nullptr, *exitBB = mkBB("exit", helper);
    builder.CreateBr(loopBB);
    builder.SetInsertPoint(loopBB);
    llvm::PHINode *curPhi = builder.CreatePHI(ptrTy, 3, "cur"), *wlPhi = needWl ? builder.CreatePHI(ptrTy, 3, "wl") : nullptr, *popWlPhi = nullptr;
    curPhi->addIncoming(helper->getArg(0), entryBB);
    if (wlPhi) wlPhi->addIncoming(nullPtr(), entryBB);
    auto branchDone = [&](llvm::Value *wl) {
      if (popBB) { popWlPhi->addIncoming(wl, builder.GetInsertBlock()); builder.CreateBr(popBB); }
      else builder.CreateBr(exitBB);
    };
    if (popBB) {
      builder.SetInsertPoint(popBB);
      popWlPhi = builder.CreatePHI(ptrTy, static_cast<unsigned>(sumInfo.ctors.size() + 1), "pop.wl");
      llvm::BasicBlock *takeBB = mkBB("take", helper);
      builder.CreateCondBr(builder.CreateICmpNE(popWlPhi, nullPtr()), takeBB, exitBB);
      builder.SetInsertPoint(takeBB);
      curPhi->addIncoming(popWlPhi, takeBB);
      wlPhi->addIncoming(builder.CreateCall(declRt("idris_rt_dying_next", ptrTy, {ptrTy}), {popWlPhi}), takeBB);
      builder.CreateBr(loopBB);
    }
    builder.SetInsertPoint(defBB); builder.CreateCall(rtFreeToken(), {curPhi}); branchDone(wlPhi);

    builder.SetInsertPoint(loopBB);
    emitSumCtorFieldSwitch(helper, curPhi, sumInfo, "rel.c", defBB, [&](const CtorLayout &cl) {
      llvm::SmallVector<llvm::Value *, 4> selfVals;
      forEachManagedField(curPhi, cl, [&](const FieldSlot &slot, llvm::Value *fVal) {
        if (slot.ty.tag == TyTag::TSum && slot.ty.meta == sumInfo.sumId) selfVals.push_back(fVal);
        else emitDropOfTy(fVal, slot.ty, DropKind::Full);
      });
      llvm::Value *nextCur = nullPtr(), *wl = wlPhi;
      for (size_t i = 0; i < selfVals.size(); ++i) {
        llvm::Value *fVal = selfVals[i], *dying = emitIsDyingSum(fVal, &sumInfo);
        if (i == 0u) { nextCur = builder.CreateSelect(dying, fVal, nullPtr()); continue; }
        llvm::BasicBlock *preBB = builder.GetInsertBlock(), *dBB = mkBB("sd", helper), *mBB = mkBB("sm", helper);
        builder.CreateCondBr(dying, dBB, mBB); builder.SetInsertPoint(dBB);
        llvm::Value *newWl = emitIfValue(builder.CreateICmpNE(nextCur, nullPtr()), wl, "sp", [&] {
          return builder.CreateCall(declRt("idris_rt_dying_push", ptrTy, {ptrTy, ptrTy}), {nextCur, wl});
        });
        llvm::BasicBlock *dEnd = builder.GetInsertBlock(); builder.CreateBr(mBB); builder.SetInsertPoint(mBB);
        auto *ncPhi = builder.CreatePHI(ptrTy, 2); ncPhi->addIncoming(nextCur, preBB); ncPhi->addIncoming(fVal, dEnd);
        auto *wPhi = builder.CreatePHI(ptrTy, 2); wPhi->addIncoming(wl, preBB); wPhi->addIncoming(newWl, dEnd);
        nextCur = ncPhi; wl = wPhi;
      }
      emitFreeSized(curPhi, cl.totalBytes);
      if (selfVals.empty()) { branchDone(wl); return; }
      llvm::BasicBlock *endBB = builder.GetInsertBlock();
      curPhi->addIncoming(nextCur, endBB); if (wlPhi) wlPhi->addIncoming(wl, endBB); if (popBB) popWlPhi->addIncoming(wl, endBB);
      builder.CreateCondBr(builder.CreateICmpNE(nextCur, nullPtr()), loopBB, popBB ? popBB : exitBB);
    });
    builder.SetInsertPoint(exitBB); builder.CreateRetVoid();
  });
  return helper;
}

} // namespace idr::ll
