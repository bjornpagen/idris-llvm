// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal LlvmEmitter class and shared helpers for Emit/LLVM/*.cpp.
#ifndef IDR_EMIT_LLVM_EMITTER_H
#define IDR_EMIT_LLVM_EMITTER_H

#include "EmitLLVM.h"

#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/ADT/Twine.h"
#include "llvm/IR/Attributes.h"
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Metadata.h"
#include "llvm/IR/Module.h"
#include "llvm/Support/Alignment.h"

#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace idr::ll {

enum class ReturnMode : uint8_t { FnReturn, InlineExit };

llvm::ConstantInt *makeMaskedIntConst(llvm::IntegerType *intTy, uint64_t raw);
std::optional<uint64_t> nicheValueForAtom(const SumLayoutInfo &sumInfo, uint32_t ctorId);

class LlvmEmitter {
public:
  LlvmEmitter(const UIRModule &uMod, const LayoutTable &layoutTab, const LlvmEmitOptions &emitOpts,
              llvm::LLVMContext &llvmCtx, llvm::Module &llvmMod);
  Result<void> emitAll();

private:
  const UIRModule &uir;
  const LayoutTable &layouts;
  const LlvmEmitOptions &opts;
  llvm::LLVMContext &ctx;
  llvm::Module &mod;
  llvm::IRBuilder<> builder;

  llvm::PointerType *ptrTy;
  llvm::IntegerType *i1Ty, *i8Ty, *i32Ty, *i64Ty;
  llvm::Type *f64Ty, *voidTy;
  llvm::StructType *headerTy, *builderTy;

  std::vector<bool> usesTailCC;
  std::vector<llvm::Function *> fnDeclByIdx;
  std::unordered_map<std::string, llvm::Function *> fnMap;
  std::unordered_map<std::string, llvm::GlobalVariable *> strPool, textPool;
  std::unordered_map<uint64_t, llvm::GlobalVariable *> atomPool;
  std::unordered_map<uint32_t, llvm::Function *> sumReleaseHelpers, sumReleaseChildHelpers, sumSccStepHelpers;
  std::unordered_map<uint32_t, uint32_t> sumSccGroup;
  bool sumSccsComputed = false;
  llvm::Function *sccPopFn = nullptr, *memoTrackFn = nullptr, *memoUntrackFn = nullptr;
  std::vector<std::pair<llvm::GlobalVariable *, llvm::Function *>> cafGlobals;
  llvm::GlobalVariable *liveMemoHead = nullptr;
  uint32_t uniqueCounter = 0;

  struct FnState {
    const FnGraph *fg = nullptr;
    llvm::Function *llvmFn = nullptr;
    std::vector<llvm::Value *> vals;
    std::unordered_map<RegionId, llvm::BasicBlock *> rgnEntryBB;
    std::unordered_map<RegionId, std::vector<llvm::PHINode *>> rgnPhis;
    std::unordered_map<RegionId, std::vector<UOpId>> pureByRegion;
    std::unordered_map<UOpId, bool> isStmtNode;
    std::vector<const UOpNode *> nodeById;
    std::vector<const RegionNode *> rgnById;
  };

  static bool isKernelFn(const FnGraph &fg) {
    for (const UOpNode &nd : fg.nodes) if ((nd.flags & NF_GPU_KERNEL) != 0) return true;
    return false;
  }
  static bool isObjectArrayTy(const Ty &ty) {
    return (ty.tag == TyTag::TIOArray || ty.tag == TyTag::TArray || ty.tag == TyTag::TLArray) &&
           !ty.elems.empty() && isManagedTy(ty.elems[0]);
  }
  static uint64_t arrayHeaderBytes(const Ty &bufTy) {
    return (isObjectArrayTy(bufTy) || bufTy.tag == TyTag::TIOArray) ? 16ULL : 8ULL;
  }
  static bool isInlineSubRegionKind(RegionKind rk) {
    return rk == RegionKind::RangeBody || rk == RegionKind::ReduceBody ||
           rk == RegionKind::UpdateBody || rk == RegionKind::ArrayBody ||
           rk == RegionKind::Lambda || rk == RegionKind::Memo;
  }
  static Result<void> assignVal(FnState &fs, UOpId uid, Result<llvm::Value *> r) {
    if (!r) return std::unexpected(r.error());
    fs.vals[uid] = *r;
    return {};
  }

  uint64_t memoPayloadOffset() const { return opts.checkedRuntime ? 40ULL : 24ULL; }
  llvm::Value *unitVal() { return llvm::ConstantInt::get(i8Ty, 0u); }
  llvm::ConstantInt *ci32(uint32_t v) { return llvm::ConstantInt::get(i32Ty, v); }
  llvm::ConstantInt *ci64(uint64_t v) { return llvm::ConstantInt::get(i64Ty, v); }
  llvm::Constant *nullPtr() { return llvm::ConstantPointerNull::get(ptrTy); }
  llvm::Constant *staticHeader(uint32_t info = 0u) { return llvm::ConstantStruct::get(headerTy, {ci32(0u), ci32(info)}); }
  llvm::MDNode *invariantGroupMd() { return llvm::MDNode::get(ctx, {}); }
  llvm::BasicBlock *mkBB(const llvm::Twine &name, llvm::Function *fn = nullptr) {
    return llvm::BasicBlock::Create(ctx, name, fn ? fn : builder.GetInsertBlock()->getParent());
  }
  llvm::Value *gep8(llvm::Value *p, uint64_t off) { return off ? builder.CreateConstInBoundsGEP1_64(i8Ty, p, off) : p; }
  llvm::LoadInst *loadAt(llvm::Type *t, llvm::Value *p, uint64_t off, uint32_t align = 0u) {
    llvm::LoadInst *ld = builder.CreateLoad(t, gep8(p, off));
    if (align) ld->setAlignment(llvm::Align(align));
    return ld;
  }
  llvm::StoreInst *storeAt(llvm::Value *v, llvm::Value *p, uint64_t off, uint32_t align = 0u) {
    llvm::StoreInst *st = builder.CreateStore(v, gep8(p, off));
    if (align) st->setAlignment(llvm::Align(align));
    return st;
  }

  template <class BodyFn>
  void emitIfTrue(llvm::Value *cond, llvm::StringRef tag, BodyFn &&body) {
    llvm::BasicBlock *thenBB = mkBB(tag + ".then"), *doneBB = mkBB(tag + ".done");
    builder.CreateCondBr(cond, thenBB, doneBB);
    builder.SetInsertPoint(thenBB);
    body();
    if (!builder.GetInsertBlock()->hasTerminator()) builder.CreateBr(doneBB);
    builder.SetInsertPoint(doneBB);
  }
  template <class ThenFn>
  llvm::Value *emitIfValue(llvm::Value *cond, llvm::Value *elseVal, llvm::StringRef tag, ThenFn &&thenFn) {
    llvm::BasicBlock *preBB = builder.GetInsertBlock(), *thenBB = mkBB(tag + ".then"), *doneBB = mkBB(tag + ".done");
    builder.CreateCondBr(cond, thenBB, doneBB);
    builder.SetInsertPoint(thenBB);
    llvm::Value *thenVal = thenFn();
    llvm::BasicBlock *thenEnd = builder.GetInsertBlock();
    builder.CreateBr(doneBB);
    builder.SetInsertPoint(doneBB);
    llvm::PHINode *phi = builder.CreatePHI(elseVal->getType(), 2);
    phi->addIncoming(elseVal, preBB); phi->addIncoming(thenVal, thenEnd);
    return phi;
  }
  template <class BodyFn>
  void emitOnSumHeap(llvm::Value *cell, const SumLayoutInfo *si, llvm::StringRef tag, BodyFn &&body) {
    if (si && si->kind == SumLayoutKind::Niched) emitIfTrue(emitIsHeapCell(cell, *si), tag, body);
    else body();
  }
  template <class FieldFn>
  void forEachManagedField(llvm::Value *cell, const CtorLayout &cl, FieldFn &&onField) {
    for (const FieldSlot &slot : cl.fields)
      if (isManagedTy(slot.ty))
        onField(slot, loadAt(lowerTy(slot.ty), cell, slot.byteOffset, std::max<uint32_t>(slot.align, 1u)));
  }

  llvm::FunctionCallee rtCell() { return declRt("idris_rt_cell", ptrTy, {i64Ty}, std::nullopt, false, false, true); }
  llvm::FunctionCallee rtFreeToken() { return declRt("idris_rt_free_token", voidTy, {ptrTy}); }
  llvm::FunctionCallee rtFreeSized() { return declRt("idris_rt_free_sized", voidTy, {ptrTy, i64Ty}); }
  void emitFreeSized(llvm::Value *cell, uint64_t bytes) { builder.CreateCall(rtFreeSized(), {cell, ci64(bytes)}); }
  llvm::FunctionCallee rtDyingPush() { return declRt("idris_rt_dying_push", ptrTy, {ptrTy, ptrTy}); }
  llvm::FunctionCallee rtDyingNext() { return declRt("idris_rt_dying_next", ptrTy, {ptrTy}); }
  llvm::FunctionCallee rtStrBytesLen() {
    return declRt("idris_rt_str_bytes_length", i64Ty, {ptrTy}, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref));
  }
  llvm::FunctionCallee rtStrLen() {
    return declRt("idris_rt_str_length", i64Ty, {ptrTy}, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref));
  }

  // Constants.cpp
  void computeTailCallConventions();
  void applyTargetAttrs(llvm::Function &fn);
  void addNvvmKernelAnnotation(llvm::Function *fn);
  llvm::Function *createHelperFn(llvm::Type *retTy, llvm::ArrayRef<llvm::Type *> argTys, const llvm::Twine &name, bool cold = false, bool noInline = false);
  llvm::GlobalVariable *makeConstGlobal(llvm::Constant *init, const llvm::Twine &name, uint64_t align);
  llvm::Type *lowerTy(const Ty &ty);
  llvm::Value *emitIsHeapCell(llvm::Value *cell, const SumLayoutInfo &si);
  llvm::Value *emitElemPtr(llvm::Value *base, llvm::Value *idx, uint32_t elemBytes, uint64_t hdrBytes = 8ULL);
  llvm::FunctionCallee declRt(llvm::StringRef name, llvm::Type *retTy, llvm::ArrayRef<llvm::Type *> argTys,
                              std::optional<llvm::MemoryEffects> memEff = std::nullopt, bool noReturn = false, bool cold = false, bool freshAlloc = false);
  llvm::GlobalVariable *internStrConstant(std::string_view s);
  llvm::GlobalVariable *internTextConstant(std::string_view s);
  llvm::Constant *emitBigIntConst(const BigIntVal &bi);
  llvm::Constant *emitAtomConstant(uint32_t sumId, uint32_t ctorId);
  llvm::Constant *emitStaticCellConstant(const CtorLayout &cl, llvm::ArrayRef<llvm::Constant *> fieldVals);
  void emitRuntimeEntry(llvm::Function *entryFn, const Ty &entryRetTy);

  // RcFast.cpp
  void emitAdjustCountFast(llvm::Value *cell, bool inc);
  llvm::Value *emitIsUniqueFast(llvm::Value *cell);
  void emitIncCellFast(llvm::Value *cell) { emitAdjustCountFast(cell, true); }
  void emitUnshareFast(llvm::Value *cell) { emitAdjustCountFast(cell, false); }
  llvm::Value *emitLastCellFast(llvm::Value *cell);
  void emitIncMaybeCellFast(llvm::Value *cell);
  llvm::Value *emitLastMaybeCellFast(llvm::Value *cell);
  void emitIncBigFast(llvm::Value *word);
  llvm::Value *emitLastBigFast(llvm::Value *word);
  void emitDup(llvm::Value *val, const Ty &ty);
  llvm::Value *emitIsUnique(llvm::Value *val, const Ty &ty);
  llvm::Value *emitReset(llvm::Value *cell, const Ty &ty);

  // Drop.cpp & DropScc.cpp
  bool sumNeedsReleaseHelper(const SumLayoutInfo &sumInfo) const;
  void emitSumCtorFieldSwitch(llvm::Function *fn, llvm::Value *cell, const SumLayoutInfo &si, llvm::StringRef armPrefix,
                              llvm::BasicBlock *defBB, llvm::function_ref<void(const CtorLayout &)> onCtor,
                              llvm::function_ref<void(llvm::BasicBlock *)> onDefEdge = {});
  void emitDropIfNonNull(llvm::Value *elem, const Ty &elTy);
  void emitDropOfTy(llvm::Value *val, const Ty &ty, DropKind dk);
  llvm::Function *ensureSumReleaseChildrenHelper(const SumLayoutInfo &sumInfo);
  llvm::Function *ensureSumReleaseHelper(const SumLayoutInfo &sumInfo);
  void ensureSumSccsComputed();
  llvm::Function *ensureSccPopFn();
  llvm::Function *ensureSumSccStepHelper(uint32_t sumId);

  // ScalarOps.cpp
  Result<llvm::Value *> emitPureNode(FnState &fs, const UOpNode &nd);
  Result<llvm::Value *> emitConst(const UOpNode &nd);
  llvm::Value *emitFloatConst(const Ty &ty, uint64_t bits);
  llvm::Value *emitTotalShift(llvm::Value *a, llvm::Value *places, bool left, bool isSigned);
  llvm::Value *emitEuclid(llvm::Value *a, llvm::Value *b, bool isMod);
  llvm::Value *emitMinMax(bool isMin, const Ty &ty, llvm::Value *lhs, llvm::Value *rhs);
  Result<llvm::Value *> emitAlu(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitCast(FnState &fs, const UOpNode &nd, llvm::Value *srcVal);
  Result<llvm::Value *> emitField(const UOpNode &nd, llvm::Value *cell);
  Result<llvm::Value *> emitTag(FnState &fs, const UOpNode &nd, llvm::Value *cell);
  Result<llvm::Value *> emitArrayIndex(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitArrayView(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);

  // Control.cpp
  Result<void> emitFunction(const FnGraph &fg, llvm::Function *llvmFn);
  Result<void> lowerRegionTree(FnState &fs, RegionId treeRoot, ReturnMode retMode, llvm::BasicBlock *inlineExitBB, llvm::PHINode *inlineExitPhi);
  Result<llvm::Value *> materializeVal(FnState &fs, UOpId uid);
  Result<llvm::SmallVector<llvm::Value *, 8>> materializeSrcs(FnState &fs, const UOpNode &nd);
  Result<void> emitNode(FnState &fs, UOpId uid, ReturnMode retMode, llvm::BasicBlock *inlineExitBB, llvm::PHINode *inlineExitPhi);
  Result<size_t> tryEmitFusedUnpack(FnState &fs, const RegionNode &rn, size_t startIdx, ReturnMode retMode,
                                    llvm::BasicBlock *inlineExitBB, llvm::PHINode *inlineExitPhi);
  llvm::Function *resolveCallee(const UOpNode &nd);
  void emitCrashCall(FnState &fs, CrashCause cause, const Loc &loc, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitGuard(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);

  // CellOps.cpp
  void storeHeader(llvm::Value *cell, uint32_t count, uint32_t info);
  Result<void> storeCtorFields(llvm::Value *cell, const CtorLayout &cl, llvm::ArrayRef<llvm::Value *> vals, uint64_t skipMask, bool compactSources);
  llvm::Value *emitBufSlotPtr(const Ty &bufTy, llvm::Value *buf, llvm::Value *idx, const Ty &elTy);
  Result<llvm::Value *> emitCon(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitReuse(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitHole(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  llvm::Value *emitFrameOp(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  llvm::Value *emitAlloc(FnState &fs, const UOpNode &nd, llvm::Value *countVal);
  llvm::Value *emitLoad(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  void emitStore(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  llvm::Value *emitExchange(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  void emitSwap(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);

  // Loops.cpp
  Result<void> emitCountedLoop(FnState &fs, RegionId bodyRgn, llvm::Value *ext, llvm::StringRef tag, llvm::Type *yieldTy,
                               llvm::function_ref<void(llvm::BasicBlock *)> onCond,
                               llvm::function_ref<void(llvm::Value *, llvm::PHINode *, llvm::BasicBlock *)> onLatch);
  Result<void> emitRange(FnState &fs, const UOpNode &nd, llvm::Value *ext);
  Result<llvm::Value *> emitReduce(FnState &fs, const UOpNode &nd, llvm::Value *ext, llvm::Value *initVal);
  llvm::Value *combineAcOp(AcOp ac, const Ty &ty, llvm::Value *lhs, llvm::Value *rhs);
  Result<void> emitArrayUpdate(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitArrayBuild(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> exts);

  // MemoStr.cpp
  llvm::GlobalVariable *ensureLiveMemoHead();
  llvm::Function *ensureMemoTrackFn();
  llvm::Function *ensureMemoUntrackFn();
  void emitClearLiveMemos(llvm::Function *relFn);
  Result<llvm::Value *> emitMemoDelay(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> caps);
  Result<llvm::Value *> emitMemoForce(FnState &fs, const UOpNode &nd, llvm::Value *thunk);
  llvm::Value *emitStrConcat(llvm::ArrayRef<llvm::Value *> parts);
  llvm::Value *emitStrWrite(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitExtCall(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
};

} // namespace idr::ll

#endif // IDR_EMIT_LLVM_EMITTER_H
