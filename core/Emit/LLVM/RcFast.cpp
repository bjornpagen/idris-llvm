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
  llvm::Value *cnt = loadAt(i32Ty, cell, 0u, 4u), *sub1 = builder.CreateSub(cnt, ci32(1u));
  emitIfTrue(builder.CreateICmpULT(sub1, ci32(0xFFFFFFFEu)), inc ? "inc.f" : "unsh.f",
             [&] { storeAt(inc ? builder.CreateAdd(cnt, ci32(1u)) : sub1, cell, 0u, 4u); });
}

llvm::Value *LlvmEmitter::emitIsUniqueFast(llvm::Value *cell) {
  if (opts.checkedRuntime)
    return builder.CreateCall(declRt("idris_rt_is_unique", i1Ty, {ptrTy}, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref)), {cell});
  return builder.CreateICmpEQ(loadAt(i32Ty, cell, 0u, 4u), ci32(1u));
}

llvm::Value *LlvmEmitter::emitLastCellFast(llvm::Value *cell) {
  if (opts.checkedRuntime) return builder.CreateCall(declRt("idris_rt_last_cell", i1Ty, {ptrTy}), {cell});
  llvm::Value *cnt = loadAt(i32Ty, cell, 0u, 4u);
  return emitIfElseValue(
      builder.CreateICmpEQ(cnt, ci32(1u)), "last",
      [&] { return llvm::ConstantInt::getTrue(ctx); },
      [&] {
        llvm::Value *sub1 = builder.CreateSub(cnt, ci32(1u));
        emitIfTrue(builder.CreateICmpULT(sub1, ci32(0xFFFFFFFEu)), "last.dec", [&] { storeAt(sub1, cell, 0u, 4u); });
        return llvm::ConstantInt::getFalse(ctx);
      });
}

llvm::Value *LlvmEmitter::emitLastMaybeCellFast(llvm::Value *cell) {
  if (opts.checkedRuntime) return builder.CreateCall(declRt("idris_rt_last_maybe_cell", i1Ty, {ptrTy}), {cell});
  return emitIfValue(builder.CreateICmpNE(cell, nullPtr()), llvm::ConstantInt::getFalse(ctx), "lastm", [&] { return emitLastCellFast(cell); });
}

llvm::Value *LlvmEmitter::emitLastBigFast(llvm::Value *word) {
  if (opts.checkedRuntime) return builder.CreateCall(declRt("idris_rt_last_big", i1Ty, {i64Ty}), {word});
  return emitIfValue(builder.CreateICmpEQ(builder.CreateAnd(word, ci64(1u)), ci64(0u)),
                     llvm::ConstantInt::getFalse(ctx), "lastb",
                     [&] { return emitLastCellFast(builder.CreateIntToPtr(word, ptrTy)); });
}

void LlvmEmitter::emitDup(llvm::Value *val, const Ty &ty) {
  if (!isManagedTy(ty)) return;
  if (ty.tag == TyTag::TProd) { forEachManagedProdField(val, ty, [&](llvm::Value *f, const Ty &ft) { emitDup(f, ft); }); return; }
  if (ty.tag == TyTag::TBig) {
    if (opts.checkedRuntime) builder.CreateCall(declRt("idris_rt_inc_big", voidTy, {i64Ty}), {val});
    else emitIfTrue(builder.CreateICmpEQ(builder.CreateAnd(val, ci64(1u)), ci64(0u)), "incb",
                    [&] { emitAdjustCountFast(builder.CreateIntToPtr(val, ptrTy), true); });
    return;
  }
  if (ty.tag == TyTag::TSum) {
    if (const SumLayoutInfo *si = layouts.findSum(ty.meta); si && si->maxCellBytes > 0u)
      emitOnSumHeap(val, si, "dup", [&] { emitAdjustCountFast(val, true); });
    return;
  }
  if (opts.checkedRuntime) builder.CreateCall(declRt("idris_rt_inc_maybe_cell", voidTy, {ptrTy}), {val});
  else emitIfTrue(builder.CreateICmpNE(val, nullPtr()), "incm", [&] { emitAdjustCountFast(val, true); });
}

llvm::Value *LlvmEmitter::emitIsUnique(llvm::Value *val, const Ty &ty) {
  if (ty.tag == TyTag::TSum) {
    const SumLayoutInfo *si = layouts.findSum(ty.meta);
    if (!si || si->maxCellBytes == 0u) return llvm::ConstantInt::getFalse(ctx);
    return emitOnSumHeapValue(val, si, llvm::ConstantInt::getFalse(ctx), "uniq", [&] { return emitIsUniqueFast(val); });
  }
  return emitIsUniqueFast(val);
}

llvm::Value *LlvmEmitter::emitReset(llvm::Value *cell, const Ty &ty) {
  const SumLayoutInfo *si = (ty.tag == TyTag::TSum) ? layouts.findSum(ty.meta) : nullptr;
  if (si && si->maxCellBytes == 0u) return nullPtr();
  return emitOnSumHeapValue(cell, si, nullPtr(), "reset.heap", [&] {
    return emitIfElseValue(
        emitIsUniqueFast(cell), "reset",
        [&]() -> llvm::Value * {
          if (si && sumNeedsReleaseHelper(*si)) builder.CreateCall(ensureSumReleaseChildrenHelper(*si), {cell});
          return cell;
        },
        [&]() -> llvm::Value * { emitUnshareFast(cell); return nullPtr(); });
  });
}

} // namespace idr::ll
