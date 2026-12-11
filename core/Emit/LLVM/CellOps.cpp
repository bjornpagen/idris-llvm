// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Heap cell, constructor, reuse, TRMC hole, LIFO frame, and buffer/array
// memory op lowering (Con, Reuse, Hole, FrameOp, Alloc, Load, Store, Exchange, Swap).

#include "Emit/LLVM/Emitter.h"

namespace idr::ll {

namespace {

llvm::AllocaInst *entryAlloca(llvm::Module &m, llvm::Function *fn, llvm::Type *ty, llvm::StringRef name) {
  llvm::IRBuilder<> entryB(m);
  entryB.SetInsertPoint(fn->getEntryBlock().begin());
  return entryB.CreateAlloca(ty, nullptr, name);
}

} // namespace

void LlvmEmitter::storeHeader(llvm::Value *cell, uint32_t count, uint32_t info) {
  storeAt(ci32(count), cell, 0u, 4u);
  storeAt(ci32(info), cell, 4u, 4u);
}

Result<void> LlvmEmitter::storeCtorFields(llvm::Value *cell, const CtorLayout &cl, llvm::ArrayRef<llvm::Value *> vals,
                                          uint64_t skipMask, bool compactSources) {
  size_t srcPos = 0;
  for (uint32_t i = 0; i < static_cast<uint32_t>(cl.fields.size()); ++i) {
    if (((skipMask >> i) & 1ULL) != 0) continue;
    const FieldSlot *slot = cl.findLogicalField(i);
    const size_t idx = compactSources ? srcPos++ : static_cast<size_t>(i);
    if (!slot || idx >= vals.size()) return std::unexpected("constructor field slot/operand mismatch");
    if (slot->byteSize != 0u) storeAt(vals[idx], cell, slot->byteOffset, std::max<uint32_t>(slot->align, 1u));
  }
  return {};
}

llvm::Value *LlvmEmitter::emitBufSlotPtr(const Ty &bufTy, llvm::Value *buf, llvm::Value *idx, const Ty &elTy) {
  if (!idx) return gep8(buf, 8u);
  return emitElemPtr(buf, idx, (bufTy.tag == TyTag::TBuffer) ? 1u : layouts.tySize(elTy), arrayHeaderBytes(bufTy));
}

Result<llvm::Value *> LlvmEmitter::emitCon(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const SumLayoutInfo *si = layouts.findSum(nd.arg.a);
  const CtorLayout *cl = si ? si->findCtor(nd.arg.b) : nullptr;
  if (!cl) return std::unexpected("Op::Con unknown sum/ctor layout");
  if (cl->isAtom || si->kind == SumLayoutKind::ZeroWord) return emitAtomConstant(nd.arg.a, nd.arg.b);
  if ((nd.flags & NF_STATIC_CELL) != 0 && nd.arg.mask == 0 && srcs.size() == cl->fields.size()) {
    llvm::SmallVector<llvm::Constant *, 8> constFields;
    for (llvm::Value *v : srcs) {
      if (auto *c = llvm::dyn_cast<llvm::Constant>(v)) constFields.push_back(c);
      else { constFields.clear(); break; }
    }
    if (constFields.size() == srcs.size()) return emitStaticCellConstant(*cl, constFields);
  }
  llvm::Value *cell = builder.CreateLaunderInvariantGroup(builder.CreateCall(rtCell(), {ci64(cl->totalBytes)}));
  storeHeader(cell, 1u, nd.arg.b);
  if (auto r = storeCtorFields(cell, *cl, srcs, nd.arg.mask, true); !r) return std::unexpected(r.error());
  return cell;
}

Result<llvm::Value *> LlvmEmitter::emitReuse(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const SumLayoutInfo *si = layouts.findSum(nd.arg.a);
  const CtorLayout *cl = si ? si->findCtor(nd.arg.b) : nullptr;
  if (!cl) return std::unexpected("Op::Reuse unknown sum/ctor layout");
  llvm::Value *tok = srcs[0];
  llvm::ArrayRef<llvm::Value *> fieldVals = srcs.drop_front(1);
  if (cl->isAtom || si->kind == SumLayoutKind::ZeroWord) {
    builder.CreateCall(declRt("idris_rt_free_maybe_token", voidTy, {ptrTy}), {tok});
    return emitAtomConstant(nd.arg.a, nd.arg.b);
  }
  llvm::BasicBlock *fastBB = mkBB("reuse.fast"), *allocBB = mkBB("reuse.alloc"), *mergeBB = mkBB("reuse.merge");
  builder.CreateCondBr(builder.CreateICmpNE(tok, nullPtr()), fastBB, allocBB);

  builder.SetInsertPoint(fastBB);
  llvm::Value *recycled = builder.CreateLaunderInvariantGroup(tok);
  storeAt(ci32(nd.arg.b), recycled, 4u, 4u);
  if (auto r = storeCtorFields(recycled, *cl, fieldVals, nd.arg.mask, false); !r) return std::unexpected(r.error());
  builder.CreateBr(mergeBB);

  builder.SetInsertPoint(allocBB);
  llvm::Value *fresh = builder.CreateLaunderInvariantGroup(builder.CreateCall(rtCell(), {ci64(cl->totalBytes)}));
  storeHeader(fresh, 1u, nd.arg.b);
  if (auto r = storeCtorFields(fresh, *cl, fieldVals, 0ULL, false); !r) return std::unexpected(r.error());
  builder.CreateBr(mergeBB);

  builder.SetInsertPoint(mergeBB);
  llvm::PHINode *phi = builder.CreatePHI(ptrTy, 2, "reused");
  phi->addIncoming(recycled, fastBB); phi->addIncoming(fresh, allocBB);
  return phi;
}

Result<llvm::Value *> LlvmEmitter::emitHole(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  switch (static_cast<HoleKind>(nd.arg.sub)) {
  case HoleKind::Root: {
    llvm::Type *elemTy = !nd.ty.elems.empty() ? lowerTy(nd.ty.elems[0]) : static_cast<llvm::Type *>(ptrTy);
    llvm::AllocaInst *slot = entryAlloca(mod, fs.llvmFn, elemTy, "trmc.root");
    builder.CreateStore(llvm::Constant::getNullValue(elemTy), slot);
    return slot;
  }
  case HoleKind::Field: {
    const UOpNode *srcNd = fs.nodeById[nd.src[0]];
    const uint32_t fIdx = nd.arg.a;
    uint32_t offset = 8u + fIdx * 8u;
    if (srcNd->ty.tag == TyTag::TSum)
      if (const SumLayoutInfo *si = layouts.findSum(srcNd->ty.meta)) {
        const FieldSlot *slot = nullptr;
        if (srcNd->op == Op::Con || srcNd->op == Op::Reuse)
          if (const CtorLayout *cl = si->findCtor(srcNd->arg.b); cl && !cl->isAtom) slot = cl->findLogicalField(fIdx);
        if (!slot)
          for (const CtorLayout &cand : si->ctors)
            if (!cand.isAtom && (slot = cand.findLogicalField(fIdx)) != nullptr) break;
        if (slot) offset = slot->byteOffset;
      }
    return gep8(srcs[0], offset);
  }
  case HoleKind::Fill: builder.CreateStore(srcs[1], srcs[0]); return unitVal();
  case HoleKind::Take: return builder.CreateLoad(lowerTy(nd.ty), srcs[0]);
  }
  return std::unexpected("unhandled HoleKind");
}

llvm::Value *LlvmEmitter::emitFrameOp(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const uint64_t bytesOrOff = nd.arg.a;
  auto asPtr = [&](llvm::Value *v) { return (v->getType() == ptrTy) ? v : builder.CreateIntToPtr(v, ptrTy); };
  auto maybeInt = [&](llvm::Value *p) {
    return (nd.ty.tag == TyTag::THandle || nd.ty.tag == TyTag::TInt) ? builder.CreatePtrToInt(p, i64Ty) : p;
  };
  switch (static_cast<FrameKind>(nd.arg.sub)) {
  case FrameKind::Push: return maybeInt(builder.CreateCall(declRt("idris_rt_frame_push", ptrTy, {i64Ty}), {ci64(bytesOrOff)}));
  case FrameKind::Top: return maybeInt(builder.CreateCall(declRt("idris_rt_frame_top", ptrTy, {}), {}));
  case FrameKind::Pop: builder.CreateCall(declRt("idris_rt_frame_pop", voidTy, {i64Ty}), {ci64(bytesOrOff)}); return unitVal();
  case FrameKind::FieldLoad: return loadAt(lowerTy(nd.ty), asPtr(srcs[0]), bytesOrOff);
  case FrameKind::FieldStore: storeAt(srcs[1], asPtr(srcs[0]), bytesOrOff); return unitVal();
  }
  return unitVal();
}

llvm::Value *LlvmEmitter::emitAlloc(FnState &fs, const UOpNode &nd, llvm::Value *countVal) {
  const AllocKind ak = static_cast<AllocKind>(nd.arg.sub);
  const bool isObjArr = isObjectArrayTy(nd.ty);
  const uint64_t hdrBytes = arrayHeaderBytes(nd.ty);
  const bool storesLen = (hdrBytes == 16ULL);
  const uint32_t eb = (nd.ty.tag == TyTag::TBuffer || nd.ty.elems.empty())
                          ? 1u : std::max<uint32_t>(layouts.tySize(nd.ty.elems[0]), 1u);
  llvm::Value *safeCount = countVal;
  if (nd.ty.tag == TyTag::TIOArray || nd.ty.tag == TyTag::TBuffer) {
    llvm::Value *zero = ci64(0u);
    safeCount = builder.CreateSelect(builder.CreateICmpSLT(countVal, zero), zero, countVal, "len.nn");
  }
  if (ak == AllocKind::Local && !storesLen)
    if (auto *ci = llvm::dyn_cast<llvm::ConstantInt>(safeCount)) {
      const uint64_t payloadSz = ci->getZExtValue() * eb;
      llvm::AllocaInst *localBuf = entryAlloca(mod, fs.llvmFn, llvm::ArrayType::get(i8Ty, 8ULL + payloadSz), "local.buf");
      if (nd.ty.tag == TyTag::TBuffer)
        builder.CreateMemSet(gep8(localBuf, 8u), llvm::ConstantInt::get(i8Ty, 0u), ci64(payloadSz), llvm::MaybeAlign(1));
      return localBuf;
    }
  llvm::Value *payload = (nd.ty.tag == TyTag::TIORef) ? static_cast<llvm::Value *>(ci64(eb))
                                                      : builder.CreateMul(safeCount, ci64(eb));
  llvm::Value *cell = builder.CreateLaunderInvariantGroup(
      builder.CreateCall(rtCell(), {builder.CreateAdd(ci64(hdrBytes), payload)}));
  storeHeader(cell, (ak == AllocKind::HeapUncounted || ak == AllocKind::Arena) ? 0u : 1u, 0u);
  if (storesLen) storeAt(safeCount, cell, 8u, 8u);
  if (isObjArr || nd.ty.tag == TyTag::TIORef || nd.ty.tag == TyTag::TBuffer || nd.ty.tag == TyTag::TIOArray)
    builder.CreateMemSet(gep8(cell, hdrBytes), llvm::ConstantInt::get(i8Ty, 0u), payload, llvm::MaybeAlign(8));
  return cell;
}

llvm::Value *LlvmEmitter::emitLoad(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  llvm::Value *ptr = emitBufSlotPtr(fs.nodeById[nd.src[0]]->ty, srcs[0], srcs.size() == 1 ? nullptr : srcs[1], nd.ty);
  const uint32_t align = static_cast<LoadMode>(nd.arg.sub) == LoadMode::UnalignedBytes
                             ? 1u : std::max<uint32_t>(layouts.tyAlign(nd.ty), 1u);
  return loadAt(lowerTy(nd.ty), ptr, 0u, align);
}

void LlvmEmitter::emitStore(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const Ty &bufTy = fs.nodeById[nd.src[0]]->ty, &valTy = fs.nodeById[nd.src.back()]->ty;
  llvm::Value *ptr = emitBufSlotPtr(bufTy, srcs[0], srcs.size() == 2 ? nullptr : srcs[1], valTy);
  const uint32_t align = static_cast<StoreMode>(nd.arg.sub) == StoreMode::UnalignedBytes
                             ? 1u : std::max<uint32_t>(layouts.tyAlign(valTy), 1u);
  if (isManagedTy(valTy) && (bufTy.tag == TyTag::TIORef || bufTy.tag == TyTag::TIOArray ||
                             bufTy.tag == TyTag::TArray || bufTy.tag == TyTag::TLArray)) {
    emitDup(srcs.back(), valTy);
    llvm::Value *old = loadAt(lowerTy(valTy), ptr, 0u, align);
    storeAt(srcs.back(), ptr, 0u, align);
    emitDropIfNonNull(old, valTy);
    return;
  }
  storeAt(srcs.back(), ptr, 0u, align);
}

llvm::Value *LlvmEmitter::emitExchange(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  llvm::Value *ptr = emitBufSlotPtr(fs.nodeById[nd.src[0]]->ty, srcs[0], srcs.size() == 2 ? nullptr : srcs[1], nd.ty);
  llvm::Value *old = builder.CreateLoad(lowerTy(nd.ty), ptr);
  builder.CreateStore(srcs.back(), ptr);
  return old;
}

void LlvmEmitter::emitSwap(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const Ty &bufTy = fs.nodeById[nd.src[0]]->ty;
  Ty elemTy = !bufTy.elems.empty() ? bufTy.elems[0] : Ty::i64();
  const uint32_t eb = layouts.tySize(elemTy);
  const uint64_t hdrBytes = arrayHeaderBytes(bufTy);
  llvm::Value *pi = emitElemPtr(srcs[0], srcs[1], eb, hdrBytes), *pj = emitElemPtr(srcs[0], srcs[2], eb, hdrBytes);
  llvm::Value *vi = builder.CreateLoad(lowerTy(elemTy), pi), *vj = builder.CreateLoad(lowerTy(elemTy), pj);
  builder.CreateStore(vj, pi);
  builder.CreateStore(vi, pj);
}

} // namespace idr::ll
