// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Iterative Tarjan SCC detection for mutually recursive sums and O(1)-stack
// shared frame-stack release loop (__idris_release_scc_loop / step helpers).

#include "Emit/LLVM/Emitter.h"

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
    if (si.kind == SumLayoutKind::ZeroWord) continue;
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

  std::vector<uint32_t> disc(n, 0u), low(n, 0u), st;
  std::vector<uint8_t> onSt(n, 0u);
  uint32_t timer = 0u, nextGroup = 1u;
  std::vector<std::pair<uint32_t, size_t>> callSt;
  for (uint32_t root = 0u; root < n; ++root) {
    if (disc[root] != 0u) continue;
    disc[root] = low[root] = ++timer;
    st.push_back(root); onSt[root] = 1u; callSt.push_back({root, 0u});
    while (!callSt.empty()) {
      auto &[u, ei] = callSt.back();
      if (ei < adj[u].size()) {
        const uint32_t v = adj[u][ei++];
        if (disc[v] == 0u) {
          disc[v] = low[v] = ++timer;
          st.push_back(v); onSt[v] = 1u; callSt.push_back({v, 0u});
        } else if (onSt[v]) low[u] = std::min(low[u], disc[v]);
      } else {
        const uint32_t doneU = u;
        callSt.pop_back();
        if (!callSt.empty()) low[callSt.back().first] = std::min(low[callSt.back().first], low[doneU]);
        if (low[doneU] == disc[doneU]) {
          std::vector<uint32_t> comp;
          for (;;) {
            const uint32_t w = st.back(); st.pop_back(); onSt[w] = 0u; comp.push_back(w);
            if (w == doneU) break;
          }
          if (comp.size() > 1u || (comp.size() == 1u && hasSelfMemo[comp[0]] != 0u)) {
            const uint32_t gid = nextGroup++;
            for (uint32_t w : comp) sumSccGroup.emplace(layouts.sums[w].sumId, gid);
          }
        }
      }
    }
  }
}

llvm::Function *LlvmEmitter::ensureSccLoopFn() {
  if (sccLoopFn) return sccLoopFn;
  sccLoopFn = createHelperFn(voidTy, {ptrTy, ptrTy}, "__idris_release_scc_loop", true, true);
  auto savedIp = builder.saveIP();
  auto fPush = declRt("idris_rt_frame_push", ptrTy, {i64Ty});
  auto fTop = declRt("idris_rt_frame_top", ptrTy, {});
  auto fPop = declRt("idris_rt_frame_pop", voidTy, {i64Ty});
  auto pushItem = [&](llvm::Value *cellPtr, llvm::Value *stepFn) {
    llvm::Value *slot = builder.CreateCall(fPush, {ci64(16u)});
    storeAt(cellPtr, slot, 0u); storeAt(stepFn, slot, 8u);
  };
  llvm::BasicBlock *entryBB = mkBB("entry", sccLoopFn), *loopBB = mkBB("loop", sccLoopFn),
                   *bodyBB = mkBB("body", sccLoopFn), *exitBB = mkBB("exit", sccLoopFn);
  builder.SetInsertPoint(entryBB);
  pushItem(nullPtr(), nullPtr());
  pushItem(sccLoopFn->getArg(0), sccLoopFn->getArg(1));
  builder.CreateBr(loopBB);
  builder.SetInsertPoint(loopBB);
  llvm::Value *itemPtr = builder.CreateInBoundsGEP(
      i8Ty, builder.CreateCall(fTop, {}), {llvm::ConstantInt::getSigned(i64Ty, -16)});
  llvm::Value *curCell = loadAt(ptrTy, itemPtr, 0u), *curStep = loadAt(ptrTy, itemPtr, 8u);
  builder.CreateCall(fPop, {ci64(16u)});
  builder.CreateCondBr(builder.CreateICmpNE(curCell, nullPtr()), bodyBB, exitBB);
  builder.SetInsertPoint(bodyBB);
  builder.CreateCall(llvm::FunctionType::get(voidTy, {ptrTy}, false), curStep, {curCell});
  builder.CreateBr(loopBB);
  builder.SetInsertPoint(exitBB);
  builder.CreateRetVoid();
  builder.restoreIP(savedIp);
  return sccLoopFn;
}

llvm::Function *LlvmEmitter::ensureSumSccStepHelper(uint32_t sid) {
  if (auto it = sumSccStepHelpers.find(sid); it != sumSccStepHelpers.end()) return it->second;
  llvm::Function *stepFn = createHelperFn(voidTy, {ptrTy}, "__idris_release_step_" + std::to_string(sid), true, true);
  sumSccStepHelpers.emplace(sid, stepFn);

  auto savedIp = builder.saveIP();
  llvm::BasicBlock *entryBB = mkBB("entry", stepFn), *exitBB = mkBB("exit", stepFn);
  builder.SetInsertPoint(entryBB);
  llvm::Value *curCell = stepFn->getArg(0);
  const SumLayoutInfo *si = layouts.findSum(sid);
  if (!si) {
    builder.CreateBr(exitBB);
  } else {
    const uint32_t myGroup = sumSccGroup.at(sid);
    auto fPush = declRt("idris_rt_frame_push", ptrTy, {i64Ty});
    auto pushIfLastInScc = [&](llvm::Value *val, uint32_t childSid, llvm::StringRef heapTag, llvm::StringRef pushTag) {
      emitOnSumHeap(val, layouts.findSum(childSid), heapTag, [&] {
        emitIfTrue(emitLastCellFast(val), pushTag, [&] {
          llvm::Function *chStep = ensureSumSccStepHelper(childSid);
          llvm::Value *slot = builder.CreateCall(fPush, {ci64(16u)});
          storeAt(val, slot, 0u); storeAt(chStep, slot, 8u);
        });
      });
    };
    auto inMyScc = [&](uint32_t targetSid) {
      auto it = sumSccGroup.find(targetSid);
      return it != sumSccGroup.end() && it->second == myGroup;
    };
    emitSumCtorFieldSwitch(stepFn, curCell, *si, "c", exitBB, [&](const CtorLayout &cl) {
      forEachManagedField(curCell, cl, [&](const FieldSlot &slot, llvm::Value *fVal) {
        if (slot.ty.tag == TyTag::TSum && inMyScc(slot.ty.meta)) {
          pushIfLastInScc(fVal, slot.ty.meta, "scc.heap", "scc.push");
        } else if (slot.ty.tag == TyTag::TMemo && !slot.ty.elems.empty() &&
                   slot.ty.elems[0].tag == TyTag::TSum && inMyScc(slot.ty.elems[0].meta)) {
          const uint32_t elSid = slot.ty.elems[0].meta;
          emitIfTrue(emitLastMaybeCellFast(fVal), "scc.memo", [&] {
            llvm::Value *stPtr = gep8(fVal, 4u);
            llvm::BasicBlock *cachedBB = mkBB("scc.mc", stepFn), *otherBB = mkBB("scc.mo", stepFn),
                             *contBB = mkBB("scc.mk", stepFn);
            builder.CreateCondBr(builder.CreateICmpEQ(builder.CreateLoad(i32Ty, stPtr), ci32(2u)), cachedBB, otherBB);
            builder.SetInsertPoint(cachedBB);
            builder.CreateStore(ci32(3u), stPtr);
            llvm::Value *rv = loadAt(lowerTy(slot.ty.elems[0]), fVal, memoPayloadOffset());
            if (opts.checkedRuntime) builder.CreateCall(ensureMemoUntrackFn(), {fVal});
            builder.CreateCall(rtFreeToken(), {fVal});
            pushIfLastInScc(rv, elSid, "scc.mh", "scc.mp");
            builder.CreateBr(contBB);
            builder.SetInsertPoint(otherBB);
            builder.CreateCall(llvm::FunctionType::get(voidTy, {ptrTy}, false), loadAt(ptrTy, fVal, 16u), {fVal});
            builder.CreateBr(contBB);
            builder.SetInsertPoint(contBB);
          });
        } else emitDropOfTy(fVal, slot.ty, DropKind::Full);
      });
      builder.CreateBr(exitBB);
    });
  }
  builder.SetInsertPoint(exitBB);
  builder.CreateCall(rtFreeToken(), {curCell});
  builder.CreateRetVoid();
  builder.restoreIP(savedIp);
  return stepFn;
}

} // namespace idr::ll
