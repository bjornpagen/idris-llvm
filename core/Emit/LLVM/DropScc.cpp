// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Iterative Tarjan SCC detection for mutually recursive sums and O(1)-stack
// register-counted tailcc SCC release helpers (__idris_release_step_* / pop).

#include "Emit/LLVM/Emitter.h"

#include "llvm/IR/CallingConv.h"

namespace idr::ll {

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
        for (const FieldSlot &slot : cl.fields) {
          uint32_t tgt = 0u;
          bool isMemo = false;
          if (slot.ty.tag == TyTag::TSum) tgt = slot.ty.meta;
          else if (slot.ty.tag == TyTag::TMemo && !slot.ty.elems.empty() && slot.ty.elems[0].tag == TyTag::TSum) {
            tgt = slot.ty.elems[0].meta; isMemo = true;
          } else continue;
          if (auto it = idxBySum.find(tgt); it != idxBySum.end()) {
            adj[i].push_back(it->second);
            if (isMemo && it->second == i) hasSelfMemo[i] = 1u;
          }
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

llvm::Function *LlvmEmitter::ensureSccPopFn() {
  if (sccPopFn) return sccPopFn;
  sccPopFn = createHelperFn(voidTy, {ptrTy, i64Ty}, "__idris_release_scc_pop", false, true);
  sccPopFn->setCallingConv(llvm::CallingConv::Tail);
  auto savedIp = builder.saveIP();
  builder.SetInsertPoint(mkBB("entry", sccPopFn));
  llvm::Value *itemPtr = builder.CreateInBoundsGEP(
      i8Ty, builder.CreateCall(declRt("idris_rt_frame_top", ptrTy, {}), {}),
      {llvm::ConstantInt::getSigned(i64Ty, -16)});
  llvm::Value *curCell = loadAt(ptrTy, itemPtr, 0u), *curStep = loadAt(ptrTy, itemPtr, 8u);
  builder.CreateCall(declRt("idris_rt_frame_pop", voidTy, {i64Ty}), {ci64(16u)});
  llvm::Value *rem = builder.CreateSub(sccPopFn->getArg(1), ci64(1u), "", false, true);
  auto *tc = builder.CreateCall(llvm::FunctionType::get(voidTy, {ptrTy, i64Ty}, false), curStep, {curCell, rem});
  tc->setCallingConv(llvm::CallingConv::Tail);
  tc->setTailCallKind(llvm::CallInst::TCK_MustTail);
  builder.CreateRetVoid();
  builder.restoreIP(savedIp);
  return sccPopFn;
}

llvm::Function *LlvmEmitter::ensureSumSccStepHelper(uint32_t sid) {
  if (auto it = sumSccStepHelpers.find(sid); it != sumSccStepHelpers.end()) return it->second;
  llvm::Function *stepFn = createHelperFn(voidTy, {ptrTy, i64Ty}, "__idris_release_step_" + std::to_string(sid), false, true);
  stepFn->setCallingConv(llvm::CallingConv::Tail);
  sumSccStepHelpers.emplace(sid, stepFn);

  auto savedIp = builder.saveIP();
  llvm::FunctionType *stepTy = llvm::FunctionType::get(voidTy, {ptrTy, i64Ty}, false);
  llvm::BasicBlock *entryBB = mkBB("entry", stepFn), *defBB = mkBB("def", stepFn),
                   *popOrRetBB = mkBB("pop.ret", stepFn), *retBB = mkBB("ret", stepFn), *popBB = mkBB("pop", stepFn);
  builder.SetInsertPoint(popOrRetBB);
  llvm::PHINode *popPushedPhi = builder.CreatePHI(i64Ty, 4, "pushed");
  builder.CreateCondBr(builder.CreateICmpEQ(popPushedPhi, ci64(0u)), retBB, popBB);
  builder.SetInsertPoint(retBB); builder.CreateRetVoid();
  builder.SetInsertPoint(popBB);
  auto *popCall = builder.CreateCall(ensureSccPopFn(), {nullPtr(), popPushedPhi});
  popCall->setCallingConv(llvm::CallingConv::Tail); popCall->setTailCallKind(llvm::CallInst::TCK_MustTail);
  builder.CreateRetVoid();

  llvm::Value *curCell = stepFn->getArg(0), *initPushed = stepFn->getArg(1);
  builder.SetInsertPoint(defBB); builder.CreateCall(rtFreeToken(), {curCell});
  popPushedPhi->addIncoming(initPushed, defBB); builder.CreateBr(popOrRetBB);

  auto emitTailJump = [&](llvm::Value *fnPtr, llvm::Value *cell, llvm::Value *pushed) {
    auto *tc = builder.CreateCall(stepTy, fnPtr, {cell, pushed});
    tc->setCallingConv(llvm::CallingConv::Tail); tc->setTailCallKind(llvm::CallInst::TCK_MustTail);
    builder.CreateRetVoid();
  };
  builder.SetInsertPoint(entryBB);
  const SumLayoutInfo *si = layouts.findSum(sid);
  if (!si) { builder.CreateBr(defBB); } else {
    const uint32_t myGroup = sumSccGroup.at(sid);
    auto inMyScc = [&](uint32_t targetSid) { auto it = sumSccGroup.find(targetSid); return it != sumSccGroup.end() && it->second == myGroup; };
    auto isSccField = [&](const Ty &ty) -> bool {
      return ty.tag == TyTag::TSum ? inMyScc(ty.meta)
             : (ty.tag == TyTag::TMemo && !ty.elems.empty() && ty.elems[0].tag == TyTag::TSum && inMyScc(ty.elems[0].meta));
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
        const SumLayoutInfo *chSi = layouts.findSum(childSid);
        llvm::Value *dying = (chSi && chSi->kind == SumLayoutKind::Niched)
                                 ? emitIfValue(emitIsHeapCell(fVal, *chSi), llvm::ConstantInt::getFalse(ctx), "sh", [&] { return emitLastCellFast(fVal); })
                                 : emitLastCellFast(fVal);
        emitFreeSized(curCell, cl.totalBytes);
        llvm::BasicBlock *goBB = mkBB("scc.go", stepFn); popPushedPhi->addIncoming(initPushed, builder.GetInsertBlock());
        builder.CreateCondBr(dying, goBB, popOrRetBB); builder.SetInsertPoint(goBB);
        emitTailJump(ensureSumSccStepHelper(childSid), fVal, initPushed); return;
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
          llvm::BasicBlock *cachedBB = mkBB("scc.mc", stepFn), *otherBB = mkBB("scc.mo", stepFn), *contBB = mkBB("scc.mk", stepFn);
          builder.CreateCondBr(builder.CreateICmpEQ(builder.CreateLoad(i32Ty, stPtr), ci32(2u)), cachedBB, otherBB);
          builder.SetInsertPoint(cachedBB); builder.CreateStore(ci32(3u), stPtr);
          llvm::Value *rv = loadAt(lowerTy(slot.ty.elems[0]), fVal, memoPayloadOffset());
          if (opts.checkedRuntime) builder.CreateCall(ensureMemoUntrackFn(), {fVal});
          builder.CreateCall(rtFreeToken(), {fVal}); enqueue(rv, elSid, i > 0u); builder.CreateBr(contBB);
          builder.SetInsertPoint(otherBB);
          builder.CreateCall(llvm::FunctionType::get(voidTy, {ptrTy}, false), loadAt(ptrTy, fVal, 16u), {fVal});
          builder.CreateBr(contBB); builder.SetInsertPoint(contBB);
        });
      }
      emitFreeSized(curCell, cl.totalBytes);
      llvm::Value *nc = builder.CreateLoad(ptrTy, nextCellSlot), *np = builder.CreateLoad(i64Ty, pushedSlot);
      llvm::BasicBlock *goBB = mkBB("scc.go", stepFn); popPushedPhi->addIncoming(np, builder.GetInsertBlock());
      builder.CreateCondBr(builder.CreateICmpNE(nc, nullPtr()), goBB, popOrRetBB); builder.SetInsertPoint(goBB);
      emitTailJump(builder.CreateLoad(ptrTy, nextStepSlot), nc, np);
    });
  }
  builder.restoreIP(savedIp);
  return stepFn;
}

} // namespace idr::ll
