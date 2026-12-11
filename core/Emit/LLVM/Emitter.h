// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal LlvmEmitter struct and cross-TU interface for Emit/LLVM/*.cpp.
#ifndef IDR_EMIT_LLVM_EMITTER_H
#define IDR_EMIT_LLVM_EMITTER_H

#include "EmitLLVM.h"

#include "llvm/ADT/ArrayRef.h"
#include "llvm/ADT/STLFunctionalExtras.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/ADT/StringRef.h"
#include "llvm/ADT/Twine.h"
#include "llvm/IR/Attributes.h"
#include "llvm/IR/CallingConv.h"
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
struct PtrFacts { bool nonNull = false; uint32_t align = 0u; uint64_t derefBytes = 0u; };
struct IntRange { uint32_t bits = 0u; uint64_t hi = 0u; };
llvm::ConstantInt *makeMaskedIntConst(llvm::IntegerType *intTy, uint64_t raw);

struct LlvmEmitter {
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
    std::vector<uint8_t> isStmtNode;
    std::vector<const UOpNode *> nodeById;
    std::vector<const RegionNode *> rgnById;
  };

  LlvmEmitter(const UIRModule &uMod, const LayoutTable &layoutTab, const LlvmEmitOptions &emitOpts,
              llvm::LLVMContext &llvmCtx, llvm::Module &llvmMod);
  Result<void> emitAll();

  static bool isObjectArrayTy(const Ty &ty) {
    return (ty.tag == TyTag::TIOArray || ty.tag == TyTag::TArray || ty.tag == TyTag::TLArray) &&
           !ty.elems.empty() && isManagedTy(ty.elems[0]);
  }
  static uint64_t arrayHeaderBytes(const Ty &bufTy) {
    return (isObjectArrayTy(bufTy) || bufTy.tag == TyTag::TIOArray) ? 16ULL : 8ULL;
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
    llvm::LoadInst *ld = builder.CreateLoad(t, gep8(p, off)); if (align) ld->setAlignment(llvm::Align(align)); return ld;
  }
  llvm::LoadInst *loadInv(llvm::Type *t, llvm::Value *p, uint64_t off, uint32_t align = 0u) {
    llvm::LoadInst *ld = loadAt(t, p, off, align); ld->setMetadata(llvm::LLVMContext::MD_invariant_group, invariantGroupMd()); return ld;
  }
  llvm::StoreInst *storeAt(llvm::Value *v, llvm::Value *p, uint64_t off, uint32_t align = 0u) {
    llvm::StoreInst *st = builder.CreateStore(v, gep8(p, off)); if (align) st->setAlignment(llvm::Align(align)); return st;
  }
  llvm::StoreInst *storeInv(llvm::Value *v, llvm::Value *p, uint64_t off, uint32_t align = 0u) {
    llvm::StoreInst *st = storeAt(v, p, off, align); st->setMetadata(llvm::LLVMContext::MD_invariant_group, invariantGroupMd()); return st;
  }
  template <class BodyFn> void emitHelperBody(llvm::Function *fn, BodyFn &&body) {
    auto savedIp = builder.saveIP(); builder.SetInsertPoint(mkBB("entry", fn)); body(); builder.restoreIP(savedIp);
  }
  template <class BodyFn> void emitIfTrue(llvm::Value *cond, llvm::StringRef tag, BodyFn &&body) {
    llvm::BasicBlock *thenBB = mkBB(tag + ".then"), *doneBB = mkBB(tag + ".done");
    builder.CreateCondBr(cond, thenBB, doneBB); builder.SetInsertPoint(thenBB); body();
    if (!builder.GetInsertBlock()->hasTerminator()) builder.CreateBr(doneBB);
    builder.SetInsertPoint(doneBB);
  }
  template <class ThenFn, class ElseFn> void emitIfElse(llvm::Value *cond, llvm::StringRef tag, ThenFn &&thenFn, ElseFn &&elseFn) {
    llvm::BasicBlock *thenBB = mkBB(tag + ".t"), *elseBB = mkBB(tag + ".f"), *doneBB = mkBB(tag + ".d");
    builder.CreateCondBr(cond, thenBB, elseBB);
    builder.SetInsertPoint(thenBB); thenFn(); if (!builder.GetInsertBlock()->hasTerminator()) builder.CreateBr(doneBB);
    builder.SetInsertPoint(elseBB); elseFn(); if (!builder.GetInsertBlock()->hasTerminator()) builder.CreateBr(doneBB);
    builder.SetInsertPoint(doneBB);
  }
  template <class ThenFn> llvm::Value *emitIfValue(llvm::Value *cond, llvm::Value *elseVal, llvm::StringRef tag, ThenFn &&thenFn) {
    llvm::BasicBlock *preBB = builder.GetInsertBlock(), *thenBB = mkBB(tag + ".then"), *doneBB = mkBB(tag + ".done");
    builder.CreateCondBr(cond, thenBB, doneBB);
    builder.SetInsertPoint(thenBB); llvm::Value *tv = thenFn(); llvm::BasicBlock *tEnd = builder.GetInsertBlock();
    builder.CreateBr(doneBB); builder.SetInsertPoint(doneBB);
    llvm::PHINode *phi = builder.CreatePHI(elseVal->getType(), 2); phi->addIncoming(elseVal, preBB); phi->addIncoming(tv, tEnd); return phi;
  }
  template <class ThenFn, class ElseFn> llvm::Value *emitIfElseValue(llvm::Value *cond, llvm::StringRef tag, ThenFn &&thenFn, ElseFn &&elseFn) {
    llvm::BasicBlock *thenBB = mkBB(tag + ".t"), *elseBB = mkBB(tag + ".f"), *doneBB = mkBB(tag + ".d");
    builder.CreateCondBr(cond, thenBB, elseBB);
    builder.SetInsertPoint(thenBB); llvm::Value *tv = thenFn(); llvm::BasicBlock *tEnd = builder.GetInsertBlock(); builder.CreateBr(doneBB);
    builder.SetInsertPoint(elseBB); llvm::Value *fv = elseFn(); llvm::BasicBlock *fEnd = builder.GetInsertBlock(); builder.CreateBr(doneBB);
    builder.SetInsertPoint(doneBB);
    llvm::PHINode *phi = builder.CreatePHI(tv->getType(), 2); phi->addIncoming(tv, tEnd); phi->addIncoming(fv, fEnd); return phi;
  }
  template <class BodyFn> void emitOnSumHeap(llvm::Value *cell, const SumLayoutInfo *si, llvm::StringRef tag, BodyFn &&body) {
    if (si && si->kind == SumLayoutKind::Niched) emitIfTrue(emitIsHeapCell(cell, *si), tag, body); else body();
  }
  template <class ThenFn> llvm::Value *emitOnSumHeapValue(llvm::Value *cell, const SumLayoutInfo *si, llvm::Value *elseVal, llvm::StringRef tag, ThenFn &&fn) {
    return (si && si->kind == SumLayoutKind::Niched) ? emitIfValue(emitIsHeapCell(cell, *si), elseVal, tag, fn) : fn();
  }
  llvm::Value *emitIsDyingSum(llvm::Value *cell, const SumLayoutInfo *si) {
    return emitOnSumHeapValue(cell, si, llvm::ConstantInt::getFalse(ctx), "sh", [&] { return emitLastCellFast(cell); });
  }
  template <class FieldFn> void forEachManagedField(llvm::Value *cell, const CtorLayout &cl, FieldFn &&onField) {
    for (const FieldSlot &slot : cl.fields)
      if (isManagedTy(slot.ty)) onField(slot, decorateLoad(loadAt(lowerTy(slot.ty), cell, slot.byteOffset, std::max<uint32_t>(slot.align, 1u)), slot.ty, true));
  }
  template <class Fn> void forEachManagedProdField(llvm::Value *val, const Ty &ty, Fn &&onField) {
    for (uint32_t i = 0; i < static_cast<uint32_t>(ty.elems.size()); ++i)
      if (isManagedTy(ty.elems[i])) onField(builder.CreateExtractValue(val, {i}), ty.elems[i]);
  }

  llvm::FunctionCallee rtCell();
  llvm::Value *emitAllocCell(llvm::Value *bytes) { return builder.CreateLaunderInvariantGroup(builder.CreateCall(rtCell(), {bytes})); }
  llvm::FunctionCallee declFreeRt(llvm::StringRef name, llvm::ArrayRef<llvm::Type *> argTys, bool nonNullArg0);
  llvm::FunctionCallee rtFreeToken() { return declFreeRt("idris_rt_free_token", {ptrTy}, true); }
  void emitFreeSized(llvm::Value *cell, uint64_t bytes) { builder.CreateCall(declFreeRt("idris_rt_free_sized", {ptrTy, i64Ty}, true), {cell, ci64(bytes)}); }
  void emitCallMemoDrop(llvm::Value *cell) { builder.CreateCall(llvm::FunctionType::get(voidTy, {ptrTy}, false), loadAt(ptrTy, cell, 16u), {cell}); }
  void emitMustTailVoid(llvm::FunctionType *ft, llvm::Value *callee, llvm::ArrayRef<llvm::Value *> args) {
    auto *tc = builder.CreateCall(ft, callee, args);
    tc->setCallingConv(llvm::CallingConv::Tail); tc->setTailCallKind(llvm::CallInst::TCK_MustTail); builder.CreateRetVoid();
  }
  llvm::FunctionCallee declStrLenRt(llvm::StringRef name);
  llvm::FunctionCallee rtStrBytesLen() { return declStrLenRt("idris_rt_str_bytes_length"); }
  llvm::FunctionCallee rtStrLen() { return declStrLenRt("idris_rt_str_length"); }

  // Cross-TU entry points implemented in Constants/RcFast/Drop/DropScc/ScalarOps/Control/CellOps/Loops/MemoStr.cpp
  PtrFacts ptrFactsFor(const Ty &ty) const;
  std::optional<IntRange> intRangeFor(const Ty &ty) const;
  void applyTyAttrs(llvm::Function &fn, std::optional<unsigned> argNo, const Ty &ty, bool addNoAlias = false);
  void setCellArgAttrs(llvm::Function &fn, unsigned idx, uint64_t derefBytes = 8u);
  void setRangeMd(llvm::LoadInst *ld, uint32_t bits, uint64_t lo, uint64_t hi);
  llvm::LoadInst *decorateLoad(llvm::LoadInst *ld, const Ty &ty, bool attachPtrFacts);
  void applyTargetAttrs(llvm::Function &fn);
  llvm::Function *createHelperFn(llvm::Type *retTy, llvm::ArrayRef<llvm::Type *> argTys, const llvm::Twine &name, bool cold = false, bool noInline = false);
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

  void emitAdjustCountFast(llvm::Value *cell, bool inc);
  void emitUnshareFast(llvm::Value *cell) { emitAdjustCountFast(cell, false); }
  llvm::Value *emitIsUniqueFast(llvm::Value *cell);
  llvm::Value *emitLastCellFast(llvm::Value *cell);
  llvm::Value *emitLastMaybeCellFast(llvm::Value *cell);
  llvm::Value *emitLastBigFast(llvm::Value *word);
  void emitDup(llvm::Value *val, const Ty &ty);
  llvm::Value *emitIsUnique(llvm::Value *val, const Ty &ty);
  llvm::Value *emitReset(llvm::Value *cell, const Ty &ty);

  bool sumNeedsReleaseHelper(const SumLayoutInfo &sumInfo) const;
  void emitSumCtorFieldSwitch(llvm::Function *fn, llvm::Value *cell, const SumLayoutInfo &si, llvm::StringRef armPrefix,
                              llvm::BasicBlock *defBB, llvm::function_ref<void(const CtorLayout &)> onCtor);
  void emitDropIfNonNull(llvm::Value *elem, const Ty &elTy);
  void emitDropOfTy(llvm::Value *val, const Ty &ty, DropKind dk);
  llvm::Function *ensureSumReleaseChildrenHelper(const SumLayoutInfo &sumInfo);
  llvm::Function *ensureSumReleaseHelper(const SumLayoutInfo &sumInfo);
  void ensureSumSccsComputed();
  llvm::Function *ensureSumSccStepHelper(uint32_t sumId);

  Result<llvm::Value *> emitPureNode(FnState &fs, const UOpNode &nd);
  llvm::Value *emitMinMax(bool isMin, const Ty &ty, llvm::Value *lhs, llvm::Value *rhs);

  Result<void> emitFunction(const FnGraph &fg, llvm::Function *llvmFn);
  Result<void> lowerRegionTree(FnState &fs, RegionId treeRoot, ReturnMode retMode, llvm::BasicBlock *inlineExitBB, llvm::PHINode *inlineExitPhi);
  Result<llvm::SmallVector<llvm::Value *, 8>> materializeSrcs(FnState &fs, const UOpNode &nd);
  void emitCrashCall(FnState &fs, CrashCause cause, const Loc &loc, llvm::ArrayRef<llvm::Value *> srcs);

  void storeHeader(llvm::Value *cell, uint32_t count, uint32_t info, bool invInfo = false);
  Result<llvm::Value *> emitCon(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitReuse(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitHole(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  llvm::Value *emitFrameOp(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  llvm::Value *emitAlloc(FnState &fs, const UOpNode &nd, llvm::Value *countVal);
  llvm::Value *emitLoad(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  void emitStore(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  llvm::Value *emitExchange(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  void emitSwap(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);

  Result<void> emitRange(FnState &fs, const UOpNode &nd, llvm::Value *ext);
  Result<llvm::Value *> emitReduce(FnState &fs, const UOpNode &nd, llvm::Value *ext, llvm::Value *initVal);
  Result<void> emitArrayUpdate(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs);
  Result<llvm::Value *> emitArrayBuild(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> exts);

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
