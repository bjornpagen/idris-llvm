// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Inline Perceus reference-count fast paths (matching runtime/Rc/Rc.h) and
// Op::Dup / Op::IsUnique / Op::Reset lowering.

#include "Emit/LLVM/Emitter.h"

namespace idr::ll {

void LlvmEmitter::emitAdjustCountFast(llvm::Value *cell, bool inc) {
  if (opts.checkedRuntime) {
    builder.CreateCall(declRt(inc ? "idris_rt_inc_cell" : "idris_rt_unshare", voidTy, {ptrTy}), {cell});
    return;
  }
  llvm::Value *cnt = loadAt(i32Ty, cell, 0u, 4u);
  llvm::Value *sub1 = builder.CreateSub(cnt, ci32(1u));
  emitIfTrue(builder.CreateICmpULT(sub1, ci32(0xFFFFFFFEu)), inc ? "inc.f" : "unsh.f",
             [&] { storeAt(inc ? builder.CreateAdd(cnt, ci32(1u)) : sub1, cell, 0u, 4u); });
}

llvm::Value *LlvmEmitter::emitIsUniqueFast(llvm::Value *cell) {
  if (opts.checkedRuntime)
    return builder.CreateCall(
        declRt("idris_rt_is_unique", i1Ty, {ptrTy}, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref)),
        {cell});
  return builder.CreateICmpEQ(loadAt(i32Ty, cell, 0u, 4u), ci32(1u));
}

llvm::Value *LlvmEmitter::emitLastCellFast(llvm::Value *cell) {
  if (opts.checkedRuntime)
    return builder.CreateCall(declRt("idris_rt_last_cell", i1Ty, {ptrTy}), {cell});
  llvm::Value *cnt = loadAt(i32Ty, cell, 0u, 4u);
  llvm::BasicBlock *preBB = builder.GetInsertBlock();
  llvm::BasicBlock *notOneBB = mkBB("last.not1"), *decBB = mkBB("last.dec"), *doneBB = mkBB("last.done");
  builder.CreateCondBr(builder.CreateICmpEQ(cnt, ci32(1u)), doneBB, notOneBB);
  builder.SetInsertPoint(notOneBB);
  llvm::Value *sub1 = builder.CreateSub(cnt, ci32(1u));
  builder.CreateCondBr(builder.CreateICmpULT(sub1, ci32(0xFFFFFFFEu)), decBB, doneBB);
  builder.SetInsertPoint(decBB);
  storeAt(sub1, cell, 0u, 4u);
  builder.CreateBr(doneBB);
  builder.SetInsertPoint(doneBB);
  llvm::PHINode *phi = builder.CreatePHI(i1Ty, 3, "is.last");
  phi->addIncoming(llvm::ConstantInt::getTrue(ctx), preBB);
  phi->addIncoming(llvm::ConstantInt::getFalse(ctx), notOneBB);
  phi->addIncoming(llvm::ConstantInt::getFalse(ctx), decBB);
  return phi;
}

void LlvmEmitter::emitIncMaybeCellFast(llvm::Value *cell) {
  if (opts.checkedRuntime) {
    builder.CreateCall(declRt("idris_rt_inc_maybe_cell", voidTy, {ptrTy}), {cell});
    return;
  }
  emitIfTrue(builder.CreateICmpNE(cell, nullPtr()), "incm", [&] { emitIncCellFast(cell); });
}

llvm::Value *LlvmEmitter::emitLastMaybeCellFast(llvm::Value *cell) {
  if (opts.checkedRuntime)
    return builder.CreateCall(declRt("idris_rt_last_maybe_cell", i1Ty, {ptrTy}), {cell});
  return emitIfValue(builder.CreateICmpNE(cell, nullPtr()), llvm::ConstantInt::getFalse(ctx),
                     "lastm", [&] { return emitLastCellFast(cell); });
}

void LlvmEmitter::emitIncBigFast(llvm::Value *word) {
  if (opts.checkedRuntime) {
    builder.CreateCall(declRt("idris_rt_inc_big", voidTy, {i64Ty}), {word});
    return;
  }
  llvm::Value *isHeap = builder.CreateICmpEQ(builder.CreateAnd(word, ci64(1u)), ci64(0u));
  emitIfTrue(isHeap, "incb", [&] { emitIncCellFast(builder.CreateIntToPtr(word, ptrTy)); });
}

llvm::Value *LlvmEmitter::emitLastBigFast(llvm::Value *word) {
  if (opts.checkedRuntime)
    return builder.CreateCall(declRt("idris_rt_last_big", i1Ty, {i64Ty}), {word});
  llvm::Value *isHeap = builder.CreateICmpEQ(builder.CreateAnd(word, ci64(1u)), ci64(0u));
  return emitIfValue(isHeap, llvm::ConstantInt::getFalse(ctx), "lastb",
                     [&] { return emitLastCellFast(builder.CreateIntToPtr(word, ptrTy)); });
}

void LlvmEmitter::emitDup(llvm::Value *val, const Ty &ty) {
  if (!isManagedTy(ty)) return;
  if (ty.tag == TyTag::TProd) {
    for (uint32_t i = 0; i < static_cast<uint32_t>(ty.elems.size()); ++i)
      if (isManagedTy(ty.elems[i])) emitDup(builder.CreateExtractValue(val, {i}), ty.elems[i]);
    return;
  }
  if (ty.tag == TyTag::TBig) { emitIncBigFast(val); return; }
  if (ty.tag == TyTag::TSum) {
    const SumLayoutInfo *si = layouts.findSum(ty.meta);
    if (!si || si->kind == SumLayoutKind::ZeroWord) return;
    emitOnSumHeap(val, si, "dup", [&] { emitIncCellFast(val); });
    return;
  }
  emitIncMaybeCellFast(val);
}

llvm::Value *LlvmEmitter::emitIsUnique(llvm::Value *val, const Ty &ty) {
  if (ty.tag == TyTag::TSum) {
    const SumLayoutInfo *si = layouts.findSum(ty.meta);
    if (!si || si->kind == SumLayoutKind::ZeroWord) return llvm::ConstantInt::getFalse(ctx);
    if (si->kind == SumLayoutKind::Niched)
      return emitIfValue(emitIsHeapCell(val, *si), llvm::ConstantInt::getFalse(ctx), "uniq",
                         [&] { return emitIsUniqueFast(val); });
  }
  return emitIsUniqueFast(val);
}

llvm::Value *LlvmEmitter::emitReset(llvm::Value *cell, const Ty &ty) {
  const SumLayoutInfo *si = (ty.tag == TyTag::TSum) ? layouts.findSum(ty.meta) : nullptr;
  if (si && si->kind == SumLayoutKind::ZeroWord) return nullPtr();
  auto resetHeap = [&]() -> llvm::Value * {
    llvm::BasicBlock *uniqBB = mkBB("reset.uniq"), *sharedBB = mkBB("reset.shared"),
                     *doneBB = mkBB("reset.done");
    builder.CreateCondBr(emitIsUniqueFast(cell), uniqBB, sharedBB);
    builder.SetInsertPoint(uniqBB);
    if (si && sumNeedsReleaseHelper(*si))
      builder.CreateCall(ensureSumReleaseChildrenHelper(*si), {cell});
    llvm::BasicBlock *uniqEnd = builder.GetInsertBlock();
    builder.CreateBr(doneBB);
    builder.SetInsertPoint(sharedBB);
    emitUnshareFast(cell);
    llvm::BasicBlock *sharedEnd = builder.GetInsertBlock();
    builder.CreateBr(doneBB);
    builder.SetInsertPoint(doneBB);
    llvm::PHINode *phi = builder.CreatePHI(ptrTy, 2, "reuse.tok");
    phi->addIncoming(cell, uniqEnd);
    phi->addIncoming(nullPtr(), sharedEnd);
    return phi;
  };
  return (si && si->kind == SumLayoutKind::Niched)
             ? emitIfValue(emitIsHeapCell(cell, *si), nullPtr(), "reset.heap", resetHeap)
             : resetHeap();
}

} // namespace idr::ll
