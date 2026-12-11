// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Structured loop and array construction lowering: Range, Reduce, ArrayUpdate, ArrayBuild.

#include "Emit/LLVM/Emitter.h"

namespace idr::ll {

namespace {

bool loopBodyTerminates(const LlvmEmitter::FnState &fs, RegionId bodyRgn) {
  auto inSub = [&](RegionId r) {
    for (RegionId cur = r;;) {
      if (cur == bodyRgn) return true;
      if (cur >= fs.rgnById.size() || !fs.rgnById[cur] || !fs.rgnById[cur]->parent) return false;
      cur = *fs.rgnById[cur]->parent;
    }
  };
  for (const UOpNode &n : fs.fg->nodes) if (inSub(n.home))
    switch (n.op) {
    case Op::Loop: case Op::Call: case Op::TailCall: case Op::MemoForce: case Op::Wait: case Op::Apply: return false;
    case Op::ExtCall: if (const ExtSym *s = resolveExtSym(n.arg); !s || (s->effects & (EFF_DIVERGE | EFF_WAIT)) != 0u) return false; break;
    default: break;
    }
  return true;
}

Result<void> emitCountedLoop(
    LlvmEmitter &e, LlvmEmitter::FnState &fs, RegionId bodyRgn, llvm::Value *ext, llvm::StringRef tag,
    llvm::Type *yieldTy, AxisKind axis, llvm::function_ref<void(llvm::BasicBlock *)> onCond,
    llvm::function_ref<void(llvm::Value *, llvm::PHINode *, llvm::BasicBlock *)> onLatch) {
  if (bodyRgn >= fs.rgnById.size() || !fs.rgnById[bodyRgn]) return std::unexpected("loop op missing body region");
  llvm::BasicBlock *preBB = e.builder.GetInsertBlock(), *condBB = e.mkBB(tag + ".cond", fs.llvmFn),
                   *bodyBB = e.mkBB(tag + ".body", fs.llvmFn), *latchBB = e.mkBB(tag + ".latch", fs.llvmFn), *afterBB = e.mkBB(tag + ".after", fs.llvmFn);
  e.builder.CreateBr(condBB); e.builder.SetInsertPoint(condBB);
  llvm::PHINode *iv = e.builder.CreatePHI(e.i64Ty, 2, tag + ".iv"); iv->addIncoming(e.ci64(0u), preBB);
  if (onCond) onCond(preBB);
  e.builder.CreateCondBr(e.builder.CreateICmpSLT(iv, ext), bodyBB, afterBB);
  llvm::PHINode *yieldPhi = nullptr;
  if (yieldTy) { e.builder.SetInsertPoint(latchBB); yieldPhi = e.builder.CreatePHI(yieldTy, 2, tag + ".val"); }
  if (!fs.rgnById[bodyRgn]->params.empty()) fs.vals[fs.rgnById[bodyRgn]->params[0]] = iv;
  fs.rgnEntryBB[bodyRgn] = bodyBB;
  if (auto r = e.lowerRegionTree(fs, bodyRgn, ReturnMode::InlineExit, latchBB, yieldPhi); !r) return r;
  e.builder.SetInsertPoint(latchBB);
  if (onLatch) onLatch(iv, yieldPhi, latchBB);
  iv->addIncoming(e.builder.CreateAdd(iv, e.ci64(1u), "", true, true), latchBB);
  auto *backBr = e.builder.CreateBr(condBB);
  llvm::SmallVector<llvm::Metadata *, 4> lops{nullptr};
  auto addMd = [&](llvm::StringRef s) { lops.push_back(llvm::MDNode::get(e.ctx, {llvm::MDString::get(e.ctx, s)})); };
  if (loopBodyTerminates(fs, bodyRgn)) addMd("llvm.loop.mustprogress");
  if (axis == AxisKind::Upcast) addMd("llvm.loop.vectorize.enable");
  else if (axis == AxisKind::Unroll) addMd("llvm.loop.unroll.enable");
  if (lops.size() > 1u) { auto *lid = llvm::MDNode::getDistinct(e.ctx, lops); lid->replaceOperandWith(0u, lid); backBr->setMetadata(llvm::LLVMContext::MD_loop, lid); }
  e.builder.SetInsertPoint(afterBB); return {};
}

llvm::Value *combineAcOp(LlvmEmitter &e, AcOp ac, const Ty &ty, llvm::Value *lhs, llvm::Value *rhs) {
  bool isFlt = isFloatTy(ty);
  switch (ac) {
  case AcOp::Add: return isFlt ? e.builder.CreateFAdd(lhs, rhs) : e.builder.CreateAdd(lhs, rhs);
  case AcOp::Mul: return isFlt ? e.builder.CreateFMul(lhs, rhs) : e.builder.CreateMul(lhs, rhs);
  case AcOp::Min: return e.emitMinMax(true, ty, lhs, rhs);  case AcOp::Max: return e.emitMinMax(false, ty, lhs, rhs);
  case AcOp::And: return e.builder.CreateAnd(lhs, rhs);     case AcOp::Or: return e.builder.CreateOr(lhs, rhs);
  case AcOp::Xor: return e.builder.CreateXor(lhs, rhs);
  }
  return lhs;
}

} // namespace

Result<void> LlvmEmitter::emitRange(FnState &fs, const UOpNode &nd, llvm::Value *ext) {
  return emitCountedLoop(*this, fs, nd.arg.b, ext, "range", nullptr, static_cast<AxisKind>(nd.arg.sub), {}, {});
}

Result<llvm::Value *> LlvmEmitter::emitReduce(FnState &fs, const UOpNode &nd, llvm::Value *ext,
                                              llvm::Value *initVal) {
  llvm::Type *accTy = lowerTy(nd.ty);
  llvm::PHINode *acc = nullptr;
  auto r = emitCountedLoop(
      *this, fs, nd.arg.b, ext, "red", accTy, AxisKind::Loop,
      [&](llvm::BasicBlock *pre) { (acc = builder.CreatePHI(accTy, 2, "red.acc"))->addIncoming(initVal, pre); },
      [&](llvm::Value *, llvm::PHINode *elem, llvm::BasicBlock *latch) {
        acc->addIncoming(combineAcOp(*this, static_cast<AcOp>(nd.arg.sub), nd.ty, acc, elem), latch);
      });
  if (!r) return std::unexpected(r.error());
  return acc;
}

Result<void> LlvmEmitter::emitArrayUpdate(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const RegionId updRgn = nd.arg.b;
  if (updRgn >= fs.rgnById.size() || !fs.rgnById[updRgn]) return std::unexpected("Op::ArrayUpdate missing body region");
  const Ty &bufTy = fs.nodeById[nd.src[0]]->ty;
  Ty elemTy = !bufTy.elems.empty() ? bufTy.elems[0] : Ty::i64();
  const uint32_t al = std::max<uint32_t>(layouts.tyAlign(elemTy), 1u);
  llvm::Type *eLlvm = lowerTy(elemTy);
  llvm::Value *ptr = emitElemPtr(srcs[0], srcs[1], layouts.tySize(elemTy), arrayHeaderBytes(bufTy));
  llvm::Value *oldVal = decorateLoad(loadAt(eLlvm, ptr, 0u, al), elemTy, false);
  llvm::BasicBlock *bodyBB = mkBB("upd.body", fs.llvmFn), *afterBB = mkBB("upd.after", fs.llvmFn);
  builder.CreateBr(bodyBB);
  builder.SetInsertPoint(afterBB);
  llvm::PHINode *newValPhi = builder.CreatePHI(eLlvm, 2, "upd.new");
  if (!fs.rgnById[updRgn]->params.empty()) fs.vals[fs.rgnById[updRgn]->params[0]] = oldVal;
  fs.rgnEntryBB[updRgn] = bodyBB;
  if (auto r = lowerRegionTree(fs, updRgn, ReturnMode::InlineExit, afterBB, newValPhi); !r) return r;
  builder.SetInsertPoint(afterBB);
  storeAt(newValPhi, ptr, 0u, al);
  return {};
}

Result<llvm::Value *> LlvmEmitter::emitArrayBuild(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> exts) {
  const RegionId bodyRgn = nd.arg.b;
  if (bodyRgn >= fs.rgnById.size() || !fs.rgnById[bodyRgn]) return std::unexpected("Op::ArrayBuild missing body region");
  Ty elemTy = !nd.ty.elems.empty() ? nd.ty.elems[0] : Ty::i64();
  const bool isObjArr = isObjectArrayTy(nd.ty);
  const uint64_t hdrBytes = isObjArr ? 16ULL : 8ULL;
  const uint32_t eb = std::max<uint32_t>(layouts.tySize(elemTy), 1u), al = std::max<uint32_t>(layouts.tyAlign(elemTy), 1u);
  llvm::Value *totalElems = ci64(1u);
  for (llvm::Value *e : exts) totalElems = builder.CreateMul(totalElems, e);
  llvm::Value *payload = builder.CreateMul(totalElems, ci64(eb));
  llvm::Value *cell = emitAllocCell(builder.CreateAdd(ci64(hdrBytes), payload));
  storeHeader(cell, 1u, 0u);
  if (isObjArr) {
    storeInv(totalElems, cell, 8u, 8u);
    if (exts.size() != 1)
      builder.CreateMemSet(gep8(cell, hdrBytes), llvm::ConstantInt::get(i8Ty, 0u), payload, llvm::MaybeAlign(8));
  }
  if (exts.size() == 1) {
    auto r = emitCountedLoop(
        *this, fs, bodyRgn, exts[0], "ab", lowerTy(elemTy), AxisKind::Upcast, {},
        [&](llvm::Value *iv, llvm::PHINode *valPhi, llvm::BasicBlock *) {
          storeAt(valPhi, emitElemPtr(cell, iv, eb, hdrBytes), 0u, al);
        });
    if (!r) return std::unexpected(r.error());
  }
  return cell;
}

} // namespace idr::ll
