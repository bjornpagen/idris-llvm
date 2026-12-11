// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Structured loop and array construction lowering: Range, Reduce, ArrayUpdate, ArrayBuild.

#include "Emit/LLVM/Emitter.h"

namespace idr::ll {

Result<void> LlvmEmitter::emitCountedLoop(
    FnState &fs, RegionId bodyRgn, llvm::Value *ext, llvm::StringRef tag, llvm::Type *yieldTy,
    llvm::function_ref<void(llvm::BasicBlock *)> onCond,
    llvm::function_ref<void(llvm::Value *, llvm::PHINode *, llvm::BasicBlock *)> onLatch) {
  if (bodyRgn >= fs.rgnById.size() || !fs.rgnById[bodyRgn])
    return std::unexpected("loop op missing body region");
  llvm::BasicBlock *preBB = builder.GetInsertBlock();
  llvm::BasicBlock *condBB = mkBB(tag + ".cond", fs.llvmFn), *bodyBB = mkBB(tag + ".body", fs.llvmFn),
                   *latchBB = mkBB(tag + ".latch", fs.llvmFn), *afterBB = mkBB(tag + ".after", fs.llvmFn);
  builder.CreateBr(condBB);
  builder.SetInsertPoint(condBB);
  llvm::PHINode *iv = builder.CreatePHI(i64Ty, 2, tag + ".iv");
  iv->addIncoming(ci64(0u), preBB);
  if (onCond) onCond(preBB);
  builder.CreateCondBr(builder.CreateICmpSLT(iv, ext), bodyBB, afterBB);

  llvm::PHINode *yieldPhi = nullptr;
  if (yieldTy) {
    builder.SetInsertPoint(latchBB);
    yieldPhi = builder.CreatePHI(yieldTy, 2, tag + ".val");
  }
  if (!fs.rgnById[bodyRgn]->params.empty()) fs.vals[fs.rgnById[bodyRgn]->params[0]] = iv;
  fs.rgnEntryBB[bodyRgn] = bodyBB;
  if (auto r = lowerRegionTree(fs, bodyRgn, ReturnMode::InlineExit, latchBB, yieldPhi); !r) return r;

  builder.SetInsertPoint(latchBB);
  if (onLatch) onLatch(iv, yieldPhi, latchBB);
  iv->addIncoming(builder.CreateAdd(iv, ci64(1u), "", true, true), latchBB);
  builder.CreateBr(condBB);
  builder.SetInsertPoint(afterBB);
  return {};
}

Result<void> LlvmEmitter::emitRange(FnState &fs, const UOpNode &nd, llvm::Value *ext) {
  return emitCountedLoop(fs, nd.arg.b, ext, "range", nullptr, {}, {});
}

Result<llvm::Value *> LlvmEmitter::emitReduce(FnState &fs, const UOpNode &nd, llvm::Value *ext,
                                              llvm::Value *initVal) {
  llvm::Type *accTy = lowerTy(nd.ty);
  llvm::PHINode *acc = nullptr;
  auto r = emitCountedLoop(
      fs, nd.arg.b, ext, "red", accTy,
      [&](llvm::BasicBlock *pre) { (acc = builder.CreatePHI(accTy, 2, "red.acc"))->addIncoming(initVal, pre); },
      [&](llvm::Value *, llvm::PHINode *elem, llvm::BasicBlock *latch) {
        acc->addIncoming(combineAcOp(static_cast<AcOp>(nd.arg.sub), nd.ty, acc, elem), latch);
      });
  if (!r) return std::unexpected(r.error());
  return acc;
}

llvm::Value *LlvmEmitter::combineAcOp(AcOp ac, const Ty &ty, llvm::Value *lhs, llvm::Value *rhs) {
  bool isFlt = isFloatTy(ty);
  switch (ac) {
  case AcOp::Add: return isFlt ? builder.CreateFAdd(lhs, rhs) : builder.CreateAdd(lhs, rhs);
  case AcOp::Mul: return isFlt ? builder.CreateFMul(lhs, rhs) : builder.CreateMul(lhs, rhs);
  case AcOp::Min: return emitMinMax(true, ty, lhs, rhs);
  case AcOp::Max: return emitMinMax(false, ty, lhs, rhs);
  case AcOp::And: return builder.CreateAnd(lhs, rhs);
  case AcOp::Or: return builder.CreateOr(lhs, rhs);
  case AcOp::Xor: return builder.CreateXor(lhs, rhs);
  }
  return lhs;
}

Result<void> LlvmEmitter::emitArrayUpdate(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const RegionId updRgn = nd.arg.b;
  if (updRgn >= fs.rgnById.size() || !fs.rgnById[updRgn])
    return std::unexpected("Op::ArrayUpdate missing body region");
  const Ty &bufTy = fs.nodeById[nd.src[0]]->ty;
  Ty elemTy = !bufTy.elems.empty() ? bufTy.elems[0] : Ty::i64();
  llvm::Type *eLlvm = lowerTy(elemTy);
  llvm::Value *ptr = emitElemPtr(srcs[0], srcs[1], layouts.tySize(elemTy), arrayHeaderBytes(bufTy));
  llvm::Value *oldVal = builder.CreateLoad(eLlvm, ptr);
  llvm::BasicBlock *bodyBB = mkBB("upd.body", fs.llvmFn), *afterBB = mkBB("upd.after", fs.llvmFn);
  builder.CreateBr(bodyBB);
  builder.SetInsertPoint(afterBB);
  llvm::PHINode *newValPhi = builder.CreatePHI(eLlvm, 2, "upd.new");
  if (!fs.rgnById[updRgn]->params.empty()) fs.vals[fs.rgnById[updRgn]->params[0]] = oldVal;
  fs.rgnEntryBB[updRgn] = bodyBB;
  if (auto r = lowerRegionTree(fs, updRgn, ReturnMode::InlineExit, afterBB, newValPhi); !r) return r;
  builder.SetInsertPoint(afterBB);
  builder.CreateStore(newValPhi, ptr);
  return {};
}

Result<llvm::Value *> LlvmEmitter::emitArrayBuild(FnState &fs, const UOpNode &nd,
                                                  llvm::ArrayRef<llvm::Value *> exts) {
  const RegionId bodyRgn = nd.arg.b;
  if (bodyRgn >= fs.rgnById.size() || !fs.rgnById[bodyRgn])
    return std::unexpected("Op::ArrayBuild missing body region");
  Ty elemTy = !nd.ty.elems.empty() ? nd.ty.elems[0] : Ty::i64();
  const bool isObjArr = isObjectArrayTy(nd.ty);
  const uint64_t hdrBytes = isObjArr ? 16ULL : 8ULL;
  const uint32_t eb = std::max<uint32_t>(layouts.tySize(elemTy), 1u);
  llvm::Value *totalElems = ci64(1u);
  for (llvm::Value *e : exts) totalElems = builder.CreateMul(totalElems, e);
  llvm::Value *payload = builder.CreateMul(totalElems, ci64(eb));
  llvm::Value *cell = builder.CreateLaunderInvariantGroup(
      builder.CreateCall(rtCell(), {builder.CreateAdd(ci64(hdrBytes), payload)}));
  storeHeader(cell, 1u, 0u);
  if (isObjArr) {
    storeAt(totalElems, cell, 8u, 8u);
    if (exts.size() != 1)
      builder.CreateMemSet(gep8(cell, hdrBytes), llvm::ConstantInt::get(i8Ty, 0u), payload, llvm::MaybeAlign(8));
  }
  if (exts.size() == 1) {
    auto r = emitCountedLoop(
        fs, bodyRgn, exts[0], "ab", lowerTy(elemTy), {},
        [&](llvm::Value *iv, llvm::PHINode *valPhi, llvm::BasicBlock *) {
          builder.CreateStore(valPhi, emitElemPtr(cell, iv, eb, hdrBytes));
        });
    if (!r) return std::unexpected(r.error());
  }
  return cell;
}

} // namespace idr::ll
