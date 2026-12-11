// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Lazy memo thunks, string concatenation/builders, and runtime ExtCall lowering.

#include "Emit/LLVM/Emitter.h"

namespace idr::ll {

llvm::GlobalVariable *LlvmEmitter::ensureLiveMemoHead() {
  if (!liveMemoHead) {
    liveMemoHead = new llvm::GlobalVariable(mod, ptrTy, false, llvm::GlobalValue::InternalLinkage,
                                            nullPtr(), "__idris_live_memos");
    liveMemoHead->setAlignment(llvm::Align(8));
  }
  return liveMemoHead;
}

llvm::Function *LlvmEmitter::ensureMemoTrackFn() {
  if (memoTrackFn) return memoTrackFn;
  memoTrackFn = createHelperFn(voidTy, {ptrTy}, "__idris_memo_track");
  auto saved = builder.saveIP();
  builder.SetInsertPoint(mkBB("entry", memoTrackFn));
  llvm::Value *cell = memoTrackFn->getArg(0);
  llvm::GlobalVariable *headGv = ensureLiveMemoHead();
  llvm::Value *oldHead = builder.CreateLoad(ptrTy, headGv);
  storeAt(nullPtr(), cell, 24u);
  storeAt(oldHead, cell, 32u);
  emitIfTrue(builder.CreateICmpNE(oldHead, nullPtr()), "mt", [&] { storeAt(cell, oldHead, 24u); });
  builder.CreateStore(cell, headGv);
  builder.CreateRetVoid();
  builder.restoreIP(saved);
  return memoTrackFn;
}

llvm::Function *LlvmEmitter::ensureMemoUntrackFn() {
  if (memoUntrackFn) return memoUntrackFn;
  memoUntrackFn = createHelperFn(voidTy, {ptrTy}, "__idris_memo_untrack");
  auto saved = builder.saveIP();
  builder.SetInsertPoint(mkBB("entry", memoUntrackFn));
  llvm::Value *cell = memoUntrackFn->getArg(0);
  llvm::GlobalVariable *headGv = ensureLiveMemoHead();
  llvm::Value *prev = loadAt(ptrTy, cell, 24u), *next = loadAt(ptrTy, cell, 32u);
  llvm::BasicBlock *hasPrev = mkBB("mu.prev", memoUntrackFn), *isHead = mkBB("mu.head", memoUntrackFn),
                   *aftPrev = mkBB("mu.aftp", memoUntrackFn);
  builder.CreateCondBr(builder.CreateICmpNE(prev, nullPtr()), hasPrev, isHead);
  builder.SetInsertPoint(hasPrev); storeAt(next, prev, 32u); builder.CreateBr(aftPrev);
  builder.SetInsertPoint(isHead);
  emitIfTrue(builder.CreateICmpEQ(builder.CreateLoad(ptrTy, headGv), cell), "mu.h",
             [&] { builder.CreateStore(next, headGv); });
  builder.CreateBr(aftPrev);
  builder.SetInsertPoint(aftPrev);
  emitIfTrue(builder.CreateICmpNE(next, nullPtr()), "mu.n", [&] { storeAt(prev, next, 24u); });
  storeAt(nullPtr(), cell, 24u); storeAt(nullPtr(), cell, 32u);
  builder.CreateRetVoid();
  builder.restoreIP(saved);
  return memoUntrackFn;
}

void LlvmEmitter::emitClearLiveMemos(llvm::Function *relFn) {
  llvm::BasicBlock *scanStart = mkBB("memo.scan.start", relFn), *scanLoop = mkBB("memo.scan.loop", relFn),
                   *scanBody = mkBB("memo.scan.body", relFn), *scanClear = mkBB("memo.scan.clear", relFn),
                   *scanNext = mkBB("memo.scan.next", relFn), *scanDone = mkBB("memo.scan.done", relFn);
  builder.CreateBr(scanStart);
  builder.SetInsertPoint(scanStart);
  llvm::Value *headVal = builder.CreateLoad(ptrTy, liveMemoHead);
  builder.CreateBr(scanLoop);
  builder.SetInsertPoint(scanLoop);
  llvm::PHINode *curPhi = builder.CreatePHI(ptrTy, 2, "mcur");
  curPhi->addIncoming(headVal, scanStart);
  builder.CreateCondBr(builder.CreateICmpNE(curPhi, nullPtr()), scanBody, scanDone);
  builder.SetInsertPoint(scanBody);
  llvm::Value *stPtr = gep8(curPhi, 4u);
  builder.CreateCondBr(builder.CreateICmpEQ(builder.CreateLoad(i32Ty, stPtr), ci32(2u)), scanClear, scanNext);
  builder.SetInsertPoint(scanClear);
  builder.CreateStore(ci32(4u), stPtr);
  builder.CreateCall(llvm::FunctionType::get(voidTy, {ptrTy}, false), loadAt(ptrTy, curPhi, 16u), {curPhi});
  builder.CreateBr(scanStart);
  builder.SetInsertPoint(scanNext);
  curPhi->addIncoming(loadAt(ptrTy, curPhi, 32u), scanNext);
  builder.CreateBr(scanLoop);
  builder.SetInsertPoint(scanDone);
}

Result<llvm::Value *> LlvmEmitter::emitMemoDelay(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> caps) {
  const uint64_t payOff = memoPayloadOffset();
  const RegionId memoRgn = nd.arg.b;
  if (memoRgn >= fs.rgnById.size() || !fs.rgnById[memoRgn])
    return std::unexpected("Op::MemoDelay missing body region");
  Ty resTy = !nd.ty.elems.empty() ? nd.ty.elems[0] : Ty::unit();
  llvm::Type *resLlvm = lowerTy(resTy);
  llvm::Function *evalFn = createHelperFn(resLlvm, {ptrTy}, "__idris_memo_" + std::to_string(uniqueCounter++));
  auto savedIp = builder.saveIP();
  llvm::BasicBlock *evalEntry = mkBB("entry", evalFn);
  builder.SetInsertPoint(evalEntry);

  FnState subFs = fs;
  subFs.llvmFn = evalFn;
  subFs.vals.assign(fs.vals.size(), nullptr);
  subFs.rgnEntryBB.clear(); subFs.rgnPhis.clear();
  const RegionNode *rn = fs.rgnById[memoRgn];
  std::vector<Ty> capTys;
  capTys.reserve(rn->params.size());
  for (size_t i = 0; i < rn->params.size(); ++i) {
    const Ty &cTy = fs.nodeById[rn->params[i]]->ty;
    capTys.push_back(cTy);
    subFs.vals[rn->params[i]] = loadAt(lowerTy(cTy), evalFn->getArg(0), payOff + i * 8ULL);
  }
  llvm::BasicBlock *retBB = mkBB("memo.ret", evalFn);
  builder.SetInsertPoint(retBB);
  llvm::PHINode *retPhi = builder.CreatePHI(resLlvm, 2);
  builder.CreateRet(retPhi);
  subFs.rgnEntryBB[memoRgn] = evalEntry;
  auto subRes = lowerRegionTree(subFs, memoRgn, ReturnMode::InlineExit, retBB, retPhi);
  builder.restoreIP(savedIp);
  if (!subRes) return std::unexpected(subRes.error());

  const bool isCaf = (nd.arg.flag != 0u) && caps.empty();
  llvm::Function *dropFn =
      createHelperFn(voidTy, {ptrTy}, "__idris_memo_drop_" + std::to_string(uniqueCounter++), true, true);
  {
    auto dropSavedIp = builder.saveIP();
    llvm::BasicBlock *dEntry = mkBB("entry", dropFn), *dUneval = mkBB("memo.drop.uneval", dropFn),
                     *dCached = mkBB("memo.drop.cached", dropFn), *dClear = mkBB("memo.drop.clear", dropFn),
                     *dFree = mkBB("memo.drop.free", dropFn);
    builder.SetInsertPoint(dEntry);
    llvm::Value *th = dropFn->getArg(0), *stPtr = gep8(th, 4u);
    llvm::SwitchInst *sw = builder.CreateSwitch(builder.CreateLoad(i32Ty, stPtr), dFree, 3);
    sw->addCase(ci32(0u), dUneval); sw->addCase(ci32(2u), dCached); sw->addCase(ci32(4u), dClear);
    builder.SetInsertPoint(dUneval);
    for (size_t i = 0; i < capTys.size(); ++i)
      if (isManagedTy(capTys[i]))
        emitDropOfTy(loadAt(lowerTy(capTys[i]), th, payOff + i * 8ULL), capTys[i], DropKind::Full);
    builder.CreateBr(dFree);
    auto dropCached = [&] {
      builder.CreateStore(ci32(3u), stPtr);
      if (isManagedTy(resTy)) emitDropOfTy(loadAt(resLlvm, th, payOff), resTy, DropKind::Full);
    };
    builder.SetInsertPoint(dCached); dropCached(); builder.CreateBr(dFree);
    builder.SetInsertPoint(dClear); dropCached(); builder.CreateRetVoid();
    builder.SetInsertPoint(dFree);
    if (!isCaf) {
      if (opts.checkedRuntime) builder.CreateCall(ensureMemoUntrackFn(), {th});
      builder.CreateCall(rtFreeToken(), {th});
    }
    builder.CreateRetVoid();
    builder.restoreIP(dropSavedIp);
  }

  uint64_t valBytes = std::max<uint64_t>(std::max<uint64_t>(layouts.tySize(resTy), 8ULL), caps.size() * 8ULL);
  if (isCaf) {
    llvm::Type *padTy = llvm::ArrayType::get(i8Ty, (payOff - 24ULL) + valBytes);
    llvm::StructType *cafSt = llvm::StructType::get(ctx, {headerTy, ptrTy, ptrTy, padTy});
    auto *gv = new llvm::GlobalVariable(
        mod, cafSt, false, llvm::GlobalValue::PrivateLinkage,
        llvm::ConstantStruct::get(cafSt, {staticHeader(), evalFn, dropFn, llvm::ConstantAggregateZero::get(padTy)}),
        "__idris_caf_" + std::to_string(uniqueCounter++));
    gv->setAlignment(llvm::Align(8));
    cafGlobals.emplace_back(gv, dropFn);
    return gv;
  }
  llvm::Value *cell = builder.CreateLaunderInvariantGroup(builder.CreateCall(rtCell(), {ci64(payOff + valBytes)}));
  storeHeader(cell, 1u, 0u); storeAt(evalFn, cell, 8u); storeAt(dropFn, cell, 16u);
  if (opts.checkedRuntime) builder.CreateCall(ensureMemoTrackFn(), {cell});
  for (size_t i = 0; i < caps.size(); ++i) storeAt(caps[i], cell, payOff + i * 8ULL);
  return cell;
}

Result<llvm::Value *> LlvmEmitter::emitMemoForce(const UOpNode &nd, llvm::Value *thunk) {
  const uint64_t payOff = memoPayloadOffset();
  llvm::Type *resLlvm = lowerTy(nd.ty);
  llvm::BasicBlock *cachedBB = mkBB("memo.cached"), *evalBB = mkBB("memo.eval"),
                   *bhBB = mkBB("memo.bh"), *doneBB = mkBB("memo.done");
  llvm::Value *infoPtr = gep8(thunk, 4u);
  llvm::SwitchInst *sw = builder.CreateSwitch(builder.CreateLoad(i32Ty, infoPtr), cachedBB, 2);
  sw->addCase(ci32(0u), evalBB); sw->addCase(ci32(1u), bhBB);

  builder.SetInsertPoint(bhBB);
  builder.CreateCall(declRt("idris_rt_crash_at", voidTy, {i32Ty, ptrTy, ptrTy}, std::nullopt, true, true),
                     {ci32(static_cast<uint32_t>(CrashCause::SuspensionForcedItself)),
                      internTextConstant("memo_force"), internTextConstant("")});
  builder.CreateUnreachable();

  builder.SetInsertPoint(evalBB);
  builder.CreateStore(ci32(1u), infoPtr);
  llvm::Value *computed = builder.CreateCall(
      llvm::FunctionType::get(resLlvm, {ptrTy}, false), loadAt(ptrTy, thunk, 8u), {thunk});
  if (static_cast<MemoMode>(nd.arg.sub) == MemoMode::Consume) builder.CreateStore(ci32(3u), infoPtr);
  else { storeAt(computed, thunk, payOff); builder.CreateStore(ci32(2u), infoPtr); emitDup(computed, nd.ty); }
  llvm::BasicBlock *evalEndBB = builder.GetInsertBlock();
  builder.CreateBr(doneBB);

  builder.SetInsertPoint(cachedBB);
  llvm::Value *cached = loadAt(resLlvm, thunk, payOff);
  emitDup(cached, nd.ty);
  llvm::BasicBlock *cachedEndBB = builder.GetInsertBlock();
  builder.CreateBr(doneBB);

  builder.SetInsertPoint(doneBB);
  llvm::PHINode *phi = builder.CreatePHI(resLlvm, 2);
  phi->addIncoming(computed, evalEndBB); phi->addIncoming(cached, cachedEndBB);
  return phi;
}

llvm::Value *LlvmEmitter::emitStrConcat(llvm::ArrayRef<llvm::Value *> parts) {
  if (parts.empty()) return internStrConstant("");
  llvm::Value *totB = ci64(0u), *totS = ci64(0u);
  for (llvm::Value *p : parts) {
    totB = builder.CreateAdd(totB, builder.CreateCall(rtStrBytesLen(), {p}));
    totS = builder.CreateAdd(totS, builder.CreateCall(rtStrLen(), {p}));
  }
  llvm::Value *out = builder.CreateCall(
      declRt("idris_rt_str_alloc", ptrTy, {i64Ty, i64Ty}, std::nullopt, false, false, true), {totB, totS});
  llvm::Value *off = ci64(0u);
  llvm::FunctionCallee putStr = declRt("idris_rt_str_put_str", i64Ty, {ptrTy, i64Ty, ptrTy});
  for (llvm::Value *p : parts) off = builder.CreateCall(putStr, {out, off, p});
  return out;
}

llvm::Value *LlvmEmitter::emitStrWrite(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  llvm::Value *cell = builder.CreateExtractValue(srcs[0], {0u}), *bytes = builder.CreateExtractValue(srcs[0], {1u}),
              *scalars = builder.CreateExtractValue(srcs[0], {2u}), *room = builder.CreateExtractValue(srcs[0], {3u});
  for (size_t i = 1; i < srcs.size(); ++i) {
    const Ty &pTy = fs.nodeById[nd.src[i]]->ty;
    llvm::Value *putArg = srcs[i], *addB = nullptr, *addS = nullptr;
    llvm::StringRef putName;
    llvm::Type *putArgTy = nullptr;
    auto setNum = [&](llvm::StringRef bFn, llvm::StringRef pFn, llvm::Type *aTy, llvm::MemoryEffects eff) {
      addB = addS = builder.CreateCall(declRt(bFn, i64Ty, {aTy}, eff), {putArg});
      putName = pFn; putArgTy = aTy;
    };
    switch (pTy.tag) {
    case TyTag::TStr:
      addB = builder.CreateCall(rtStrBytesLen(), {putArg}); addS = builder.CreateCall(rtStrLen(), {putArg});
      putName = "idris_rt_str_put_str"; putArgTy = ptrTy; break;
    case TyTag::TChar:
      addB = builder.CreateCall(declRt("idris_rt_str_scalar_bytes", i64Ty, {i32Ty}, llvm::MemoryEffects::none()), {putArg});
      addS = ci64(1u); putName = "idris_rt_str_put_char"; putArgTy = i32Ty; break;
    case TyTag::TInt: {
      bool s = (pTy.sign == Signedness::Signed);
      if (putArg->getType() != i64Ty)
        putArg = s ? builder.CreateSExt(putArg, i64Ty) : builder.CreateZExt(putArg, i64Ty);
      setNum(s ? "idris_rt_text_bytes_s" : "idris_rt_text_bytes_u",
             s ? "idris_rt_str_put_s" : "idris_rt_str_put_u", i64Ty, llvm::MemoryEffects::none());
      break;
    }
    case TyTag::TF64: setNum("idris_rt_text_bytes_f64", "idris_rt_str_put_f64", f64Ty, llvm::MemoryEffects::none()); break;
    case TyTag::TBig: setNum("idris_rt_text_bytes_big", "idris_rt_str_put_big", i64Ty, llvm::MemoryEffects::readOnly()); break;
    default: continue;
    }
    llvm::Value *need = builder.CreateAdd(bytes, addB);
    llvm::BasicBlock *preBB = builder.GetInsertBlock(), *growBB = mkBB("strb.grow", fs.llvmFn),
                     *putBB = mkBB("strb.put", fs.llvmFn);
    builder.CreateCondBr(builder.CreateICmpSGT(need, room), growBB, putBB);
    builder.SetInsertPoint(growBB);
    llvm::Value *newCell = builder.CreateCall(declRt("idris_rt_str_grow", ptrTy, {ptrTy, i64Ty}), {cell, need});
    llvm::Value *newRoom = loadAt(i64Ty, newCell, 8u);
    builder.CreateBr(putBB);
    builder.SetInsertPoint(putBB);
    llvm::PHINode *cPhi = builder.CreatePHI(ptrTy, 2), *rPhi = builder.CreatePHI(i64Ty, 2);
    cPhi->addIncoming(cell, preBB); cPhi->addIncoming(newCell, growBB);
    rPhi->addIncoming(room, preBB); rPhi->addIncoming(newRoom, growBB);
    cell = cPhi; room = rPhi;
    bytes = builder.CreateCall(declRt(putName, i64Ty, {ptrTy, i64Ty, putArgTy}), {cell, bytes, putArg});
    scalars = builder.CreateAdd(scalars, addS);
  }
  llvm::Value *res = llvm::PoisonValue::get(builderTy);
  res = builder.CreateInsertValue(res, cell, {0u}); res = builder.CreateInsertValue(res, bytes, {1u});
  res = builder.CreateInsertValue(res, scalars, {2u}); return builder.CreateInsertValue(res, room, {3u});
}

Result<llvm::Value *> LlvmEmitter::emitExtCall(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const ExtSym *sym = resolveExtSym(nd.arg);
  std::string_view symName = sym ? sym->name : std::string_view(nd.arg.name);
  if (symName.empty()) return std::unexpected("Op::ExtCall missing symbol name");
  if (symName == "idris_rt_ioarray_len" && srcs.size() == 1) {
    llvm::LoadInst *lenLd = loadAt(i64Ty, srcs[0], 8u, 8u);
    lenLd->setMetadata(llvm::LLVMContext::MD_invariant_group, invariantGroupMd());
    return lenLd;
  }
  if (symName == "idris_rt_str_freeze" && srcs.size() == 1)
    return builder.CreateCall(declRt("idris_rt_str_freeze", ptrTy, {ptrTy, i64Ty, i64Ty}),
                              {builder.CreateExtractValue(srcs[0], {0u}), builder.CreateExtractValue(srcs[0], {1u}),
                               builder.CreateExtractValue(srcs[0], {2u})});
  if (symName == "idris_rt_arena_open" && srcs.size() == 1)
    return builder.CreatePtrToInt(builder.CreateCall(declRt("idris_rt_arena_open", ptrTy, {i64Ty}), {srcs[0]}), i64Ty);
  if (symName == "idris_rt_arena_close" && srcs.size() == 1) {
    builder.CreateCall(declRt("idris_rt_arena_close", voidTy, {ptrTy}), {builder.CreateIntToPtr(srcs[0], ptrTy)});
    return unitVal();
  }
  if (symName == "idris_rt_memref_copy" && srcs.size() == 4) {
    builder.CreateCall(declRt("idris_rt_memref_copy", voidTy, {i64Ty, i32Ty, ptrTy, ptrTy}),
                       {srcs[0], srcs[1], builder.CreateIntToPtr(srcs[2], ptrTy), builder.CreateIntToPtr(srcs[3], ptrTy)});
    return unitVal();
  }

  llvm::SmallVector<llvm::Type *, 8> argTys;
  for (llvm::Value *v : srcs) argTys.push_back(v->getType());
  const bool returnsUnit = (nd.ty.tag == TyTag::TUnit);
  llvm::Type *cRetTy = returnsUnit ? voidTy : lowerTy(nd.ty);
  std::optional<llvm::MemoryEffects> memEff;
  bool noRet = false, cold = false, fresh = false;
  if (sym) {
    if (sym->mem == MemEffect::MemNone) memEff = llvm::MemoryEffects::none();
    else if (sym->mem == MemEffect::MemRead) memEff = llvm::MemoryEffects::readOnly();
    else if (sym->mem == MemEffect::MemArgMemRead) memEff = llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref);
    noRet = sym->noReturn; cold = sym->cold;
    fresh = sym->allocates && !returnsUnit && cRetTy == ptrTy;
  }
  llvm::CallInst *ci = builder.CreateCall(declRt(symName, cRetTy, argTys, memEff, noRet, cold, fresh), srcs);
  return returnsUnit ? unitVal() : static_cast<llvm::Value *>(ci);
}

} // namespace idr::ll
