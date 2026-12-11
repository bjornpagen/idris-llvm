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

void LlvmEmitter::emitSumCtorFieldSwitch(
    llvm::Function *fn, llvm::Value *cell, const SumLayoutInfo &si, llvm::StringRef armPrefix,
    llvm::BasicBlock *defBB, llvm::function_ref<void(const CtorLayout &)> onCtor,
    llvm::function_ref<void(llvm::BasicBlock *)> onDefEdge) {
  llvm::SmallVector<const CtorLayout *, 8> pCtors;
  for (const CtorLayout &cl : si.ctors) if (!cl.isAtom) pCtors.push_back(&cl);
  if (pCtors.empty()) { if (onDefEdge) onDefEdge(builder.GetInsertBlock()); builder.CreateBr(defBB); return; }
  if (pCtors.size() == 1) { onCtor(*pCtors[0]); return; }
  llvm::Value *tag = builder.CreateAnd(loadAt(i32Ty, cell, 4u), ci32(0xFFFFu));
  if (onDefEdge) onDefEdge(builder.GetInsertBlock());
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
  if (elTy.tag == TyTag::TProd) {
    for (uint32_t i = 0; i < static_cast<uint32_t>(elTy.elems.size()); ++i)
      if (isManagedTy(elTy.elems[i])) emitDropIfNonNull(builder.CreateExtractValue(elem, {i}), elTy.elems[i]);
    return;
  }
  llvm::Type *elLlvm = elem->getType();
  auto drop = [&] { emitDropOfTy(elem, elTy, DropKind::Full); };
  if (elLlvm->isPointerTy()) emitIfTrue(builder.CreateICmpNE(elem, nullPtr()), "drop.nn", drop);
  else if (elLlvm->isIntegerTy())
    emitIfTrue(builder.CreateICmpNE(elem, llvm::ConstantInt::get(elLlvm, 0u)), "drop.nz", drop);
  else drop();
}

void LlvmEmitter::emitDropOfTy(llvm::Value *val, const Ty &ty, DropKind dk) {
  if (!isManagedTy(ty) && ty.tag != TyTag::TReuseTok) return;
  if (dk == DropKind::Token) { builder.CreateCall(rtFreeToken(), {val}); return; }
  if (dk == DropKind::MaybeToken) {
    builder.CreateCall(declRt("idris_rt_free_maybe_token", voidTy, {ptrTy}), {val}); return;
  }
  if (ty.tag == TyTag::TProd) {
    for (uint32_t i = 0; i < static_cast<uint32_t>(ty.elems.size()); ++i)
      if (isManagedTy(ty.elems[i])) emitDropOfTy(builder.CreateExtractValue(val, {i}), ty.elems[i], dk);
    return;
  }
  if (ty.tag == TyTag::TBuilder) {
    llvm::Value *cell = builder.CreateExtractValue(val, {0u});
    emitIfTrue(builder.CreateCall(declRt("idris_rt_last_maybe_cell", i1Ty, {ptrTy}), {cell}),
               "drop.bld", [&] { builder.CreateCall(rtFreeToken(), {cell}); });
    return;
  }
  if (dk == DropKind::Unshare) {
    const SumLayoutInfo *si = (ty.tag == TyTag::TSum) ? layouts.findSum(ty.meta) : nullptr;
    if (si && si->maxCellBytes == 0u) return;
    emitOnSumHeap(val, si, "unsh", [&] { emitUnshareFast(val); });
    return;
  }
  if (ty.tag == TyTag::TBig) {
    emitIfTrue(emitLastBigFast(val), "drop.big",
               [&] { builder.CreateCall(rtFreeToken(), {builder.CreateIntToPtr(val, ptrTy)}); });
    return;
  }
  if (ty.tag == TyTag::TSum) {
    const SumLayoutInfo *si = layouts.findSum(ty.meta);
    if (!si || si->maxCellBytes == 0u) return;
    emitOnSumHeap(val, si, "niche", [&] {
      emitIfTrue(emitLastCellFast(val), "drop.sum", [&] {
        if (sumNeedsReleaseHelper(*si)) { builder.CreateCall(ensureSumReleaseHelper(*si), {val}); return; }
        uint32_t uniformSz = 0u;
        for (const CtorLayout &cl : si->ctors) {
          if (cl.isAtom) continue;
          if (uniformSz == 0u) uniformSz = cl.totalBytes;
          else if (uniformSz != cl.totalBytes) { uniformSz = 0u; break; }
        }
        if (uniformSz > 0u) emitFreeSized(val, uniformSz);
        else builder.CreateCall(rtFreeToken(), {val});
      });
    });
    return;
  }
  if (ty.tag == TyTag::TMemo) {
    emitIfTrue(emitLastMaybeCellFast(val), "drop.memo", [&] {
      builder.CreateCall(llvm::FunctionType::get(voidTy, {ptrTy}, false), loadAt(ptrTy, val, 16u), {val});
    });
    return;
  }
  if (ty.tag == TyTag::TIORef && !ty.elems.empty() && isManagedTy(ty.elems[0])) {
    emitIfTrue(emitLastMaybeCellFast(val), "drop.ioref", [&] {
      emitDropIfNonNull(loadAt(lowerTy(ty.elems[0]), val, 8u), ty.elems[0]);
      emitFreeSized(val, 8ULL + layouts.tySize(ty.elems[0]));
    });
    return;
  }
  if (isObjectArrayTy(ty)) {
    emitIfTrue(emitLastMaybeCellFast(val), "drop.oarr", [&] {
      const Ty &elTy = ty.elems[0];
      const uint32_t eb = std::max<uint32_t>(layouts.tySize(elTy), 1u);
      llvm::Value *len = loadAt(i64Ty, val, 8u);
      llvm::BasicBlock *preBB = builder.GetInsertBlock(), *condBB = mkBB("drop.oarr.cond"),
                       *bodyBB = mkBB("drop.oarr.body"), *doneBB = mkBB("drop.oarr.done");
      builder.CreateBr(condBB);
      builder.SetInsertPoint(condBB);
      llvm::PHINode *iv = builder.CreatePHI(i64Ty, 2, "drop.oarr.i");
      iv->addIncoming(ci64(0u), preBB);
      builder.CreateCondBr(builder.CreateICmpSLT(iv, len), bodyBB, doneBB);
      builder.SetInsertPoint(bodyBB);
      emitDropIfNonNull(builder.CreateLoad(lowerTy(elTy), emitElemPtr(val, iv, eb, 16ULL)), elTy);
      iv->addIncoming(builder.CreateAdd(iv, ci64(1u), "", true, true), builder.GetInsertBlock());
      builder.CreateBr(condBB);
      builder.SetInsertPoint(doneBB);
      builder.CreateCall(rtFreeToken(), {val});
    });
    return;
  }
  emitIfTrue(emitLastMaybeCellFast(val), "drop.cell", [&] { builder.CreateCall(rtFreeToken(), {val}); });
}

llvm::Function *LlvmEmitter::ensureSumReleaseChildrenHelper(const SumLayoutInfo &sumInfo) {
  if (auto it = sumReleaseChildHelpers.find(sumInfo.sumId); it != sumReleaseChildHelpers.end()) return it->second;
  llvm::Function *helper = createHelperFn(
      voidTy, {ptrTy}, "__idris_release_children_sum_" + std::to_string(sumInfo.sumId), true, true);
  sumReleaseChildHelpers[sumInfo.sumId] = helper;
  auto savedIp = builder.saveIP();
  llvm::BasicBlock *entryBB = mkBB("entry", helper), *exitBB = mkBB("exit", helper);
  builder.SetInsertPoint(entryBB);
  llvm::Value *cur = helper->getArg(0);
  emitSumCtorFieldSwitch(helper, cur, sumInfo, "relc.c", exitBB, [&](const CtorLayout &cl) {
    forEachManagedField(cur, cl, [&](const FieldSlot &slot, llvm::Value *fVal) {
      emitDropOfTy(fVal, slot.ty, DropKind::Full);
    });
    builder.CreateBr(exitBB);
  });
  builder.SetInsertPoint(exitBB);
  builder.CreateRetVoid();
  builder.restoreIP(savedIp);
  return helper;
}

llvm::Function *LlvmEmitter::ensureSumReleaseHelper(const SumLayoutInfo &sumInfo) {
  if (auto it = sumReleaseHelpers.find(sumInfo.sumId); it != sumReleaseHelpers.end()) return it->second;
  ensureSumSccsComputed();
  if (sumSccGroup.contains(sumInfo.sumId)) {
    llvm::Function *w = createHelperFn(voidTy, {ptrTy}, "__idris_release_sum_" + std::to_string(sumInfo.sumId), true, true);
    sumReleaseHelpers.emplace(sumInfo.sumId, w);
    llvm::Function *stepFn = ensureSumSccStepHelper(sumInfo.sumId);
    auto sip = builder.saveIP();
    builder.SetInsertPoint(mkBB("entry", w));
    auto *call = builder.CreateCall(stepFn, {w->getArg(0), ci64(0u)});
    call->setCallingConv(llvm::CallingConv::Tail);
    builder.CreateRetVoid();
    builder.restoreIP(sip);
    return w;
  }

  uint32_t maxSelf = 0u;
  for (const CtorLayout &cl : sumInfo.ctors)
    if (!cl.isAtom) {
      uint32_t n = 0u;
      for (const FieldSlot &s : cl.fields) if (s.ty.tag == TyTag::TSum && s.ty.meta == sumInfo.sumId) ++n;
      maxSelf = std::max(maxSelf, n);
    }

  llvm::Function *helper = createHelperFn(voidTy, {ptrTy}, "__idris_release_sum_" + std::to_string(sumInfo.sumId), true, true);
  sumReleaseHelpers[sumInfo.sumId] = helper;
  auto savedIp = builder.saveIP();
  llvm::BasicBlock *entryBB = mkBB("entry", helper), *defBB = mkBB("def", helper);
  if (maxSelf == 0u) {
    builder.SetInsertPoint(entryBB);
    llvm::Value *cur = helper->getArg(0);
    emitSumCtorFieldSwitch(helper, cur, sumInfo, "rel.c", defBB, [&](const CtorLayout &cl) {
      forEachManagedField(cur, cl, [&](const FieldSlot &slot, llvm::Value *fVal) { emitDropOfTy(fVal, slot.ty, DropKind::Full); });
      emitFreeSized(cur, cl.totalBytes); builder.CreateRetVoid();
    });
    builder.SetInsertPoint(defBB); builder.CreateCall(rtFreeToken(), {cur}); builder.CreateRetVoid();
    builder.restoreIP(savedIp); return helper;
  }

  const bool needWl = (maxSelf > 1u);
  llvm::BasicBlock *loopBB = mkBB("loop", helper), *popBB = needWl ? mkBB("pop", helper) : nullptr, *exitBB = mkBB("exit", helper);
  builder.SetInsertPoint(entryBB); builder.CreateBr(loopBB);
  builder.SetInsertPoint(loopBB);
  llvm::PHINode *curPhi = builder.CreatePHI(ptrTy, 3, "cur"), *wlPhi = needWl ? builder.CreatePHI(ptrTy, 3, "wl") : nullptr, *popWlPhi = nullptr;
  curPhi->addIncoming(helper->getArg(0), entryBB);
  if (wlPhi) wlPhi->addIncoming(nullPtr(), entryBB);
  if (popBB) {
    builder.SetInsertPoint(popBB);
    popWlPhi = builder.CreatePHI(ptrTy, static_cast<unsigned>(sumInfo.ctors.size() + 1), "pop.wl");
    llvm::BasicBlock *takeBB = mkBB("take", helper);
    builder.CreateCondBr(builder.CreateICmpNE(popWlPhi, nullPtr()), takeBB, exitBB);
    builder.SetInsertPoint(takeBB);
    curPhi->addIncoming(popWlPhi, takeBB); wlPhi->addIncoming(builder.CreateCall(rtDyingNext(), {popWlPhi}), takeBB);
    builder.CreateBr(loopBB);
  }
  builder.SetInsertPoint(defBB); builder.CreateCall(rtFreeToken(), {curPhi});
  if (popBB) { popWlPhi->addIncoming(wlPhi, defBB); builder.CreateBr(popBB); } else builder.CreateBr(exitBB);

  auto isDyingSelf = [&](llvm::Value *fVal) -> llvm::Value * {
    return (sumInfo.kind == SumLayoutKind::Niched)
               ? emitIfValue(emitIsHeapCell(fVal, sumInfo), llvm::ConstantInt::getFalse(ctx), "sh", [&] { return emitLastCellFast(fVal); })
               : emitLastCellFast(fVal);
  };
  builder.SetInsertPoint(loopBB);
  emitSumCtorFieldSwitch(helper, curPhi, sumInfo, "rel.c", defBB, [&](const CtorLayout &cl) {
    llvm::SmallVector<llvm::Value *, 4> selfVals;
    forEachManagedField(curPhi, cl, [&](const FieldSlot &slot, llvm::Value *fVal) {
      if (slot.ty.tag == TyTag::TSum && slot.ty.meta == sumInfo.sumId) selfVals.push_back(fVal);
      else emitDropOfTy(fVal, slot.ty, DropKind::Full);
    });
    llvm::Value *nextCur = nullPtr(), *wl = wlPhi;
    for (size_t i = 0; i < selfVals.size(); ++i) {
      llvm::Value *fVal = selfVals[i], *dying = isDyingSelf(fVal);
      if (i == 0u) { nextCur = builder.CreateSelect(dying, fVal, nullPtr()); continue; }
      llvm::BasicBlock *preBB = builder.GetInsertBlock(), *dBB = mkBB("sd", helper), *mBB = mkBB("sm", helper);
      builder.CreateCondBr(dying, dBB, mBB); builder.SetInsertPoint(dBB);
      llvm::Value *newWl = emitIfValue(builder.CreateICmpNE(nextCur, nullPtr()), wl, "sp", [&] { return builder.CreateCall(rtDyingPush(), {nextCur, wl}); });
      llvm::BasicBlock *dEnd = builder.GetInsertBlock(); builder.CreateBr(mBB); builder.SetInsertPoint(mBB);
      auto *ncPhi = builder.CreatePHI(ptrTy, 2); ncPhi->addIncoming(nextCur, preBB); ncPhi->addIncoming(fVal, dEnd);
      auto *wPhi = builder.CreatePHI(ptrTy, 2); wPhi->addIncoming(wl, preBB); wPhi->addIncoming(newWl, dEnd);
      nextCur = ncPhi; wl = wPhi;
    }
    emitFreeSized(curPhi, cl.totalBytes);
    llvm::BasicBlock *endBB = builder.GetInsertBlock();
    if (selfVals.empty()) { if (popBB) { popWlPhi->addIncoming(wl, endBB); builder.CreateBr(popBB); } else builder.CreateBr(exitBB); return; }
    curPhi->addIncoming(nextCur, endBB); if (wlPhi) wlPhi->addIncoming(wl, endBB); if (popBB) popWlPhi->addIncoming(wl, endBB);
    builder.CreateCondBr(builder.CreateICmpNE(nextCur, nullPtr()), loopBB, popBB ? popBB : exitBB);
  });
  builder.SetInsertPoint(exitBB); builder.CreateRetVoid(); builder.restoreIP(savedIp);
  return helper;
}

} // namespace idr::ll
