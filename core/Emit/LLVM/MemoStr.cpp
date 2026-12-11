// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Lazy memo thunks, string concatenation/builders, and runtime ExtCall lowering.

#include "Emit/LLVM/Emitter.h"

#include "llvm/Support/ModRef.h"

namespace idr::ll {

namespace {

llvm::GlobalVariable *ensureLiveMemoHead(LlvmEmitter &e) {
  if (!e.liveMemoHead) {
    e.liveMemoHead = new llvm::GlobalVariable(e.mod, e.ptrTy, false, llvm::GlobalValue::InternalLinkage, e.nullPtr(), "__idris_live_memos");
    e.liveMemoHead->setAlignment(llvm::Align(8));
  }
  return e.liveMemoHead;
}

llvm::Function *ensureMemoTrackFn(LlvmEmitter &e) {
  if (e.memoTrackFn) return e.memoTrackFn;
  e.memoTrackFn = e.createHelperFn(e.voidTy, {e.ptrTy}, "__idris_memo_track");
  e.emitHelperBody(e.memoTrackFn, [&] {
    llvm::Value *cell = e.memoTrackFn->getArg(0); llvm::GlobalVariable *headGv = ensureLiveMemoHead(e);
    llvm::Value *oldHead = e.builder.CreateLoad(e.ptrTy, headGv);
    e.storeAt(e.nullPtr(), cell, 24u); e.storeAt(oldHead, cell, 32u);
    e.emitIfTrue(e.builder.CreateICmpNE(oldHead, e.nullPtr()), "mt", [&] { e.storeAt(cell, oldHead, 24u); });
    e.builder.CreateStore(cell, headGv); e.builder.CreateRetVoid();
  });
  return e.memoTrackFn;
}

} // namespace

llvm::Function *LlvmEmitter::ensureMemoUntrackFn() {
  if (memoUntrackFn) return memoUntrackFn;
  memoUntrackFn = createHelperFn(voidTy, {ptrTy}, "__idris_memo_untrack");
  emitHelperBody(memoUntrackFn, [&] {
    llvm::Value *cell = memoUntrackFn->getArg(0); llvm::GlobalVariable *headGv = ensureLiveMemoHead(*this);
    llvm::Value *prev = loadAt(ptrTy, cell, 24u), *next = loadAt(ptrTy, cell, 32u);
    emitIfElse(builder.CreateICmpNE(prev, nullPtr()), "mu.p", [&] { storeAt(next, prev, 32u); },
               [&] { emitIfTrue(builder.CreateICmpEQ(builder.CreateLoad(ptrTy, headGv), cell), "mu.h", [&] { builder.CreateStore(next, headGv); }); });
    emitIfTrue(builder.CreateICmpNE(next, nullPtr()), "mu.n", [&] { storeAt(prev, next, 24u); });
    storeAt(nullPtr(), cell, 24u); storeAt(nullPtr(), cell, 32u); builder.CreateRetVoid();
  });
  return memoUntrackFn;
}

void LlvmEmitter::emitClearLiveMemos(llvm::Function *relFn) {
  llvm::BasicBlock *scanStart = mkBB("memo.scan.start", relFn), *scanLoop = mkBB("memo.scan.loop", relFn),
                   *scanBody = mkBB("memo.scan.body", relFn), *scanClear = mkBB("memo.scan.clear", relFn),
                   *scanNext = mkBB("memo.scan.next", relFn), *scanDone = mkBB("memo.scan.done", relFn);
  builder.CreateBr(scanStart); builder.SetInsertPoint(scanStart);
  llvm::Value *headVal = builder.CreateLoad(ptrTy, liveMemoHead);
  builder.CreateBr(scanLoop); builder.SetInsertPoint(scanLoop);
  llvm::PHINode *curPhi = builder.CreatePHI(ptrTy, 2, "mcur"); curPhi->addIncoming(headVal, scanStart);
  builder.CreateCondBr(builder.CreateICmpNE(curPhi, nullPtr()), scanBody, scanDone);
  builder.SetInsertPoint(scanBody); llvm::Value *stPtr = gep8(curPhi, 4u);
  builder.CreateCondBr(builder.CreateICmpEQ(builder.CreateLoad(i32Ty, stPtr), ci32(2u)), scanClear, scanNext);
  builder.SetInsertPoint(scanClear); builder.CreateStore(ci32(4u), stPtr); emitCallMemoDrop(curPhi); builder.CreateBr(scanStart);
  builder.SetInsertPoint(scanNext); curPhi->addIncoming(loadAt(ptrTy, curPhi, 32u), scanNext); builder.CreateBr(scanLoop);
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
  setCellArgAttrs(*evalFn, 0u, 24u); applyTyAttrs(*evalFn, std::nullopt, resTy);
  std::vector<Ty> capTys;
  Result<void> subRes;
  emitHelperBody(evalFn, [&] {
    llvm::BasicBlock *evalEntry = builder.GetInsertBlock();
    FnState subFs = fs;
    subFs.llvmFn = evalFn; subFs.vals.assign(fs.vals.size(), nullptr);
    subFs.rgnEntryBB.clear(); subFs.rgnPhis.clear();
    const RegionNode *rn = fs.rgnById[memoRgn];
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
    subRes = lowerRegionTree(subFs, memoRgn, ReturnMode::InlineExit, retBB, retPhi);
  });
  if (!subRes) return std::unexpected(subRes.error());

  const bool isCaf = (nd.arg.flag != 0u) && caps.empty();
  const uint64_t valBytes = std::max<uint64_t>(std::max<uint64_t>(layouts.tySize(resTy), 8ULL), caps.size() * 8ULL);
  const uint64_t totalMemoBytes = payOff + valBytes;
  llvm::Function *dropFn = createHelperFn(voidTy, {ptrTy}, "__idris_memo_drop_" + std::to_string(uniqueCounter++), true, true);
  setCellArgAttrs(*dropFn, 0u, 24u);
  emitHelperBody(dropFn, [&] {
    llvm::BasicBlock *dUneval = mkBB("memo.drop.uneval", dropFn), *dCached = mkBB("memo.drop.cached", dropFn),
                     *dClear = mkBB("memo.drop.clear", dropFn), *dFree = mkBB("memo.drop.free", dropFn);
    llvm::Value *th = dropFn->getArg(0), *stPtr = gep8(th, 4u);
    llvm::LoadInst *stLd = builder.CreateLoad(i32Ty, stPtr); setRangeMd(stLd, 32u, 0u, 5u);
    llvm::SwitchInst *sw = builder.CreateSwitch(stLd, dFree, 3);
    sw->addCase(ci32(0u), dUneval); sw->addCase(ci32(2u), dCached); sw->addCase(ci32(4u), dClear);
    builder.SetInsertPoint(dUneval);
    for (size_t i = 0; i < capTys.size(); ++i)
      if (isManagedTy(capTys[i])) emitDropOfTy(loadAt(lowerTy(capTys[i]), th, payOff + i * 8ULL), capTys[i], DropKind::Full);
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
      emitFreeSized(th, totalMemoBytes);
    }
    builder.CreateRetVoid();
  });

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
  llvm::Value *cell = emitAllocCell(ci64(totalMemoBytes));
  storeHeader(cell, 1u, 0u); storeAt(evalFn, cell, 8u); storeAt(dropFn, cell, 16u);
  if (opts.checkedRuntime) builder.CreateCall(ensureMemoTrackFn(*this), {cell});
  for (size_t i = 0; i < caps.size(); ++i) storeAt(caps[i], cell, payOff + i * 8ULL);
  return cell;
}

Result<llvm::Value *> LlvmEmitter::emitMemoForce(FnState &fs, const UOpNode &nd, llvm::Value *thunk) {
  const uint64_t payOff = memoPayloadOffset();
  llvm::Type *resLlvm = lowerTy(nd.ty);
  llvm::BasicBlock *cachedBB = mkBB("memo.cached"), *evalBB = mkBB("memo.eval"),
                   *bhBB = mkBB("memo.bh"), *doneBB = mkBB("memo.done");
  llvm::Value *infoPtr = gep8(thunk, 4u);
  llvm::LoadInst *stLd = builder.CreateLoad(i32Ty, infoPtr); setRangeMd(stLd, 32u, 0u, 5u);
  llvm::SwitchInst *sw = builder.CreateSwitch(stLd, cachedBB, 2);
  sw->addCase(ci32(0u), evalBB); sw->addCase(ci32(1u), bhBB);

  builder.SetInsertPoint(bhBB);
  emitCrashCall(fs, CrashCause::SuspensionForcedItself, nd.arg.loc, {});
  builder.CreateUnreachable();

  builder.SetInsertPoint(evalBB);
  builder.CreateStore(ci32(1u), infoPtr);
  llvm::Value *computed = builder.CreateCall(llvm::FunctionType::get(resLlvm, {ptrTy}, false), loadAt(ptrTy, thunk, 8u), {thunk});
  if (static_cast<MemoMode>(nd.arg.sub) == MemoMode::Consume) builder.CreateStore(ci32(3u), infoPtr);
  else { storeAt(computed, thunk, payOff); builder.CreateStore(ci32(2u), infoPtr); emitDup(computed, nd.ty); }
  llvm::BasicBlock *evalEndBB = builder.GetInsertBlock(); builder.CreateBr(doneBB);

  builder.SetInsertPoint(cachedBB);
  llvm::Value *cached = loadAt(resLlvm, thunk, payOff);
  emitDup(cached, nd.ty);
  llvm::BasicBlock *cachedEndBB = builder.GetInsertBlock(); builder.CreateBr(doneBB);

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
  llvm::Value *out = builder.CreateCall(declRt("idris_rt_str_alloc", ptrTy, {i64Ty, i64Ty}, std::nullopt, false, false, true), {totB, totS});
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
      if (putArg->getType() != i64Ty) putArg = s ? builder.CreateSExt(putArg, i64Ty) : builder.CreateZExt(putArg, i64Ty);
      setNum(s ? "idris_rt_text_bytes_s" : "idris_rt_text_bytes_u", s ? "idris_rt_str_put_s" : "idris_rt_str_put_u", i64Ty, llvm::MemoryEffects::none());
      break;
    }
    case TyTag::TF64: setNum("idris_rt_text_bytes_f64", "idris_rt_str_put_f64", f64Ty, llvm::MemoryEffects::none()); break;
    case TyTag::TBig: setNum("idris_rt_text_bytes_big", "idris_rt_str_put_big", i64Ty, llvm::MemoryEffects::readOnly()); break;
    default: continue;
    }
    llvm::Value *need = builder.CreateAdd(bytes, addB);
    llvm::BasicBlock *preBB = builder.GetInsertBlock(), *growBB = mkBB("strb.grow", fs.llvmFn), *putBB = mkBB("strb.put", fs.llvmFn);
    builder.CreateCondBr(builder.CreateICmpSGT(need, room), growBB, putBB);
    builder.SetInsertPoint(growBB);
    llvm::Value *newCell = builder.CreateCall(declRt("idris_rt_str_grow", ptrTy, {ptrTy, i64Ty}, std::nullopt, false, true, false), {cell, need});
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
  uint32_t fi = 0;
  for (llvm::Value *v : {cell, bytes, scalars, room}) res = builder.CreateInsertValue(res, v, {fi++});
  return res;
}

Result<llvm::Value *> LlvmEmitter::emitExtCall(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const ExtSym *sym = resolveExtSym(nd.arg);
  std::string_view symName = sym ? sym->name : std::string_view(nd.arg.name);
  if (symName.empty()) return std::unexpected("Op::ExtCall missing symbol name");
  const BuiltinSym bsym = sym ? static_cast<BuiltinSym>(sym->symId) : BuiltinSym::Unknown;
  if (bsym == BuiltinSym::IoArrayLen && srcs.size() == 1) {
    llvm::LoadInst *ld = loadInv(i64Ty, srcs[0], 8u, 8u);
    setRangeMd(ld, 64u, 0u, uint64_t{1} << 63u);
    return ld;
  }
  if ((sym && (sym->symId == 4u || sym->symId == 5u)) && srcs.size() == 1)
    return builder.CreateCall(declStrLenRt(symName), srcs);
  if (bsym == BuiltinSym::StrFreeze && srcs.size() == 1)
    return builder.CreateCall(declRt("idris_rt_str_freeze", ptrTy, {ptrTy, i64Ty, i64Ty}),
                              {builder.CreateExtractValue(srcs[0], {0u}), builder.CreateExtractValue(srcs[0], {1u}),
                               builder.CreateExtractValue(srcs[0], {2u})});

  llvm::SmallVector<llvm::Type *, 8> argTys;
  for (llvm::Value *v : srcs) argTys.push_back(v->getType());
  const bool returnsUnit = (nd.ty.tag == TyTag::TUnit);
  llvm::Type *cRetTy = returnsUnit ? voidTy : lowerTy(nd.ty);
  static const std::optional<llvm::MemoryEffects> kMem[4] = {
      llvm::MemoryEffects::none(), llvm::MemoryEffects::readOnly(),
      llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref), std::nullopt};
  const auto memEff = sym ? kMem[static_cast<size_t>(sym->mem) & 3u] : std::nullopt;
  const bool fresh = sym && sym->allocates && !returnsUnit && cRetTy == ptrTy;
  llvm::FunctionCallee fc = declRt(symName, cRetTy, argTys, memEff, sym && sym->noReturn, sym && sym->cold, fresh);
  if (sym)
    if (auto *fn = llvm::dyn_cast<llvm::Function>(fc.getCallee())) {
      if (!returnsUnit) applyTyAttrs(*fn, std::nullopt, nd.ty);
      const bool roPtr = (sym->mem == MemEffect::MemRead || sym->mem == MemEffect::MemArgMemRead);
      for (unsigned i = 0; i < static_cast<unsigned>(sym->params.size()) && i < fn->arg_size(); ++i) {
        applyTyAttrs(*fn, i, sym->params[i].ty);
        if (roPtr && fn->getFunctionType()->getParamType(i)->isPointerTy()) {
          fn->addParamAttr(i, llvm::Attribute::ReadOnly);
          fn->addParamAttr(i, llvm::Attribute::getWithCaptureInfo(ctx, llvm::CaptureInfo::none()));
        }
      }
    }
  llvm::CallInst *ci = builder.CreateCall(fc, srcs);
  return returnsUnit ? unitVal() : static_cast<llvm::Value *>(ci);
}

} // namespace idr::ll
