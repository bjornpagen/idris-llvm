// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// LLVM type lowering, runtime ABI declarations, static string/bigint/atom/cell
// pools, module-level orchestration, and runtime entry trampoline.

#include "Emit/LLVM/Emitter.h"

#include "llvm/IR/CallingConv.h"

namespace idr::ll {

namespace {

uint64_t utf8ScalarCount(std::string_view text) {
  uint64_t count = 0;
  for (char ch : text) if ((static_cast<uint8_t>(ch) & 0xC0u) != 0x80u) ++count;
  return count;
}

} // namespace

llvm::ConstantInt *makeMaskedIntConst(llvm::IntegerType *intTy, uint64_t raw) {
  const unsigned bw = intTy->getBitWidth();
  return llvm::ConstantInt::get(intTy, (bw >= 64u) ? raw : (raw & ((uint64_t{1} << bw) - 1ULL)));
}

std::optional<uint64_t> nicheValueForAtom(const SumLayoutInfo &sumInfo, uint32_t ctorId) {
  uint32_t rank = 0;
  for (const CtorLayout &cl : sumInfo.ctors) {
    if (!cl.isAtom) continue;
    if (cl.ctorId == ctorId) return static_cast<uint64_t>(sumInfo.firstNiche) + rank;
    ++rank;
  }
  return std::nullopt;
}

LlvmEmitter::LlvmEmitter(const UIRModule &uMod, const LayoutTable &layoutTab,
                         const LlvmEmitOptions &emitOpts, llvm::LLVMContext &llvmCtx,
                         llvm::Module &llvmMod)
    : uir(uMod), layouts(layoutTab), opts(emitOpts), ctx(llvmCtx), mod(llvmMod),
      builder(llvmMod), ptrTy(llvm::PointerType::getUnqual(llvmCtx)),
      i1Ty(llvm::Type::getInt1Ty(llvmCtx)), i8Ty(llvm::Type::getInt8Ty(llvmCtx)),
      i32Ty(llvm::Type::getInt32Ty(llvmCtx)), i64Ty(llvm::Type::getInt64Ty(llvmCtx)),
      f64Ty(llvm::Type::getDoubleTy(llvmCtx)), voidTy(llvm::Type::getVoidTy(llvmCtx)),
      headerTy(llvm::StructType::get(llvmCtx, {i32Ty, i32Ty})),
      builderTy(llvm::StructType::get(llvmCtx, {ptrTy, i64Ty, i64Ty, i64Ty})) {}

Result<void> LlvmEmitter::emitAll() {
  computeTailCallConventions();
  fnMap.reserve(uir.fns.size());
  fnDeclByIdx.resize(uir.fns.size(), nullptr);
  for (size_t i = 0; i < uir.fns.size(); ++i) {
    const FnGraph &fg = uir.fns[i];
    llvm::SmallVector<llvm::Type *, 8> paramTys;
    paramTys.reserve(fg.params.size());
    for (const FnParam &p : fg.params) paramTys.push_back(lowerTy(p.ty));
    llvm::Function *fn = llvm::Function::Create(
        llvm::FunctionType::get(lowerTy(fg.retTy), paramTys, false),
        llvm::GlobalValue::ExternalLinkage, fg.fnName, &mod);
    if (usesTailCC[i]) fn->setCallingConv(llvm::CallingConv::Tail);
    applyTargetAttrs(*fn);
    fnDeclByIdx[i] = fn;
    fnMap[fg.fnName] = fn;
  }
  if (!opts.emitNvptxIr)
    for (const SumLayoutInfo &sInfo : layouts.sums)
      if (sumNeedsReleaseHelper(sInfo)) ensureSumReleaseHelper(sInfo);

  for (size_t i = 0; i < uir.fns.size(); ++i) {
    if (auto res = emitFunction(uir.fns[i], fnDeclByIdx[i]); !res) return res;
    if (opts.emitNvptxIr && isKernelFn(uir.fns[i])) addNvvmKernelAnnotation(fnDeclByIdx[i]);
  }
  if (!opts.emitNvptxIr && !uir.entryName.empty()) {
    const FnGraph *entryFg = uir.findFn(uir.entryName);
    auto it = fnMap.find(uir.entryName);
    if (entryFg && it != fnMap.end() && entryFg->params.empty())
      emitRuntimeEntry(it->second, entryFg->retTy);
  }
  return {};
}

void LlvmEmitter::computeTailCallConventions() {
  usesTailCC.assign(uir.fns.size(), false);
  if (opts.emitNvptxIr) return;
  std::unordered_map<std::string_view, size_t> nameToIdx;
  for (size_t i = 0; i < uir.fns.size(); ++i) nameToIdx[uir.fns[i].fnName] = i;
  for (bool changed = true; changed;) {
    changed = false;
    for (size_t i = 0; i < uir.fns.size(); ++i)
      for (const UOpNode &nd : uir.fns[i].nodes) {
        if (nd.op != Op::TailCall || (nd.flags & NF_MUST_TAIL) == 0) continue;
        auto it = nameToIdx.find(nd.arg.name);
        if (it == nameToIdx.end() || uir.fns[i].retTy != uir.fns[it->second].retTy) continue;
        if (!usesTailCC[i]) { usesTailCC[i] = true; changed = true; }
        if (!usesTailCC[it->second]) { usesTailCC[it->second] = true; changed = true; }
      }
  }
}

void LlvmEmitter::applyTargetAttrs(llvm::Function &fn) {
  std::string_view cpu = opts.emitNvptxIr ? std::string_view("sm_86") : opts.target.cpu;
  std::string_view feat = opts.emitNvptxIr ? std::string_view("+ptx80") : opts.target.features;
  if (!cpu.empty()) fn.addFnAttr("target-cpu", cpu);
  if (!feat.empty()) fn.addFnAttr("target-features", feat);
  if (!opts.emitNvptxIr && opts.target.prefer256BitVec) fn.addFnAttr("prefer-vector-width", "256");
  if (!opts.emitNvptxIr) fn.addFnAttr("warn-stack-size", "0");
}

void LlvmEmitter::addNvvmKernelAnnotation(llvm::Function *fn) {
  llvm::Metadata *ops[] = {llvm::ValueAsMetadata::get(fn), llvm::MDString::get(ctx, "kernel"),
                           llvm::ConstantAsMetadata::get(ci32(1u))};
  mod.getOrInsertNamedMetadata("nvvm.annotations")->addOperand(llvm::MDNode::get(ctx, ops));
}

llvm::Function *LlvmEmitter::createHelperFn(llvm::Type *retTy, llvm::ArrayRef<llvm::Type *> argTys,
                                            const llvm::Twine &name, bool cold, bool noInline) {
  llvm::Function *fn = llvm::Function::Create(
      llvm::FunctionType::get(retTy, argTys, false), llvm::GlobalValue::InternalLinkage, name, &mod);
  applyTargetAttrs(*fn);
  if (cold) fn->addFnAttr(llvm::Attribute::Cold);
  if (noInline) fn->addFnAttr(llvm::Attribute::NoInline);
  return fn;
}

llvm::GlobalVariable *LlvmEmitter::makeConstGlobal(llvm::Constant *init, const llvm::Twine &name, uint64_t align) {
  auto *gv = new llvm::GlobalVariable(mod, init->getType(), true, llvm::GlobalValue::PrivateLinkage, init, name);
  gv->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
  gv->setAlignment(llvm::Align(align));
  return gv;
}

llvm::Type *LlvmEmitter::lowerTy(const Ty &ty) {
  switch (ty.tag) {
  case TyTag::TUnit: return i8Ty;
  case TyTag::TBool: return i1Ty;
  case TyTag::TInt: return llvm::IntegerType::get(ctx, widthBits(ty.width));
  case TyTag::TF64: return f64Ty;
  case TyTag::TF32: return llvm::Type::getFloatTy(ctx);
  case TyTag::TF16: return llvm::Type::getHalfTy(ctx);
  case TyTag::TBF16: return llvm::Type::getBFloatTy(ctx);
  case TyTag::TChar: return i32Ty;
  case TyTag::TBig: case TyTag::THandle: return i64Ty;
  case TyTag::TBuilder: return builderTy;
  case TyTag::TProd: {
    if (ty.elems.empty()) return i8Ty;
    llvm::SmallVector<llvm::Type *, 8> fields;
    for (const Ty &el : ty.elems) fields.push_back(lowerTy(el));
    return llvm::StructType::get(ctx, fields);
  }
  case TyTag::TStr: case TyTag::TSum: case TyTag::TArray: case TyTag::TLArray:
  case TyTag::TBuffer: case TyTag::TIORef: case TyTag::TIOArray: case TyTag::TClosure:
  case TyTag::TMemo: case TyTag::THolePtr: case TyTag::TReuseTok: case TyTag::TForeign:
    return ptrTy;
  }
  return i8Ty;
}

llvm::Value *LlvmEmitter::emitIsHeapCell(llvm::Value *cell, const SumLayoutInfo &si) {
  if (si.firstNiche == 0 && si.nicheCount == 1) return builder.CreateICmpNE(cell, nullPtr());
  return builder.CreateICmpUGE(builder.CreatePtrToInt(cell, i64Ty),
                               ci64(static_cast<uint64_t>(si.firstNiche) + si.nicheCount));
}

llvm::Value *LlvmEmitter::emitElemPtr(llvm::Value *base, llvm::Value *idx, uint32_t elemBytes, uint64_t hdrBytes) {
  return builder.CreateInBoundsGEP(
      i8Ty, base,
      builder.CreateAdd(ci64(hdrBytes), builder.CreateMul(idx, ci64(std::max<uint32_t>(elemBytes, 1u)))));
}

llvm::FunctionCallee LlvmEmitter::declRt(llvm::StringRef name, llvm::Type *retTy,
                                         llvm::ArrayRef<llvm::Type *> argTys,
                                         std::optional<llvm::MemoryEffects> memEff,
                                         bool noReturn, bool cold, bool freshAlloc) {
  llvm::FunctionCallee fc = mod.getOrInsertFunction(name, llvm::FunctionType::get(retTy, argTys, false));
  if (auto *fn = llvm::dyn_cast<llvm::Function>(fc.getCallee())) {
    if (memEff) fn->addFnAttr(llvm::Attribute::getWithMemoryEffects(ctx, *memEff));
    if (noReturn) fn->addFnAttr(llvm::Attribute::NoReturn);
    if (cold) fn->addFnAttr(llvm::Attribute::Cold);
    if (freshAlloc) { fn->addRetAttr(llvm::Attribute::NoAlias); fn->addRetAttr(llvm::Attribute::NonNull); }
    fn->addFnAttr(llvm::Attribute::NoUnwind);
  }
  return fc;
}

llvm::GlobalVariable *LlvmEmitter::internStrConstant(std::string_view s) {
  std::string key(s);
  if (auto it = strPool.find(key); it != strPool.end()) return it->second;
  llvm::Constant *bytes = llvm::ConstantDataArray::getRaw(s, s.size(), i8Ty);
  llvm::StructType *st = llvm::StructType::get(ctx, {headerTy, i64Ty, i64Ty, bytes->getType()});
  uint64_t align = (s.size() >= opts.target.cacheLineBytes && opts.target.cacheLineBytes >= 8)
                       ? static_cast<uint64_t>(opts.target.cacheLineBytes) : 8ULL;
  return strPool.emplace(std::move(key),
                         makeConstGlobal(llvm::ConstantStruct::get(
                                             st, {staticHeader(), ci64(s.size()), ci64(utf8ScalarCount(s)), bytes}),
                                         "__idris_str." + std::to_string(uniqueCounter++), align)).first->second;
}

llvm::GlobalVariable *LlvmEmitter::internTextConstant(std::string_view s) {
  std::string key(s);
  if (auto it = textPool.find(key); it != textPool.end()) return it->second;
  llvm::Constant *bytes = llvm::ConstantDataArray::getRaw(s, s.size(), i8Ty);
  llvm::StructType *st = llvm::StructType::get(ctx, {i32Ty, bytes->getType()});
  return textPool.emplace(std::move(key),
                          makeConstGlobal(llvm::ConstantStruct::get(
                                              st, {ci32(static_cast<uint32_t>(s.size())), bytes}),
                                          "__idris_txt." + std::to_string(uniqueCounter++), 4ULL)).first->second;
}

llvm::Constant *LlvmEmitter::emitBigIntConst(const BigIntVal &bi) {
  constexpr int64_t kSmallMin = -(int64_t{1} << 62), kSmallMax = (int64_t{1} << 62) - 1;
  if (bi.fitsInt64()) {
    if (int64_t v = bi.toInt64(); v >= kSmallMin && v <= kSmallMax)
      return ci64((static_cast<uint64_t>(v) << 1u) | 1ULL);
  }
  const size_t numLimbs = (bi.magLE.size() + 7) / 8;
  std::vector<uint64_t> limbs(numLimbs, 0);
  for (size_t i = 0; i < bi.magLE.size(); ++i) limbs[i / 8] |= static_cast<uint64_t>(bi.magLE[i]) << ((i % 8) * 8);
  int64_t signedCount = bi.negative ? -static_cast<int64_t>(numLimbs) : static_cast<int64_t>(numLimbs);
  llvm::Constant *limbArr = llvm::ConstantDataArray::get(ctx, limbs);
  llvm::StructType *st = llvm::StructType::get(ctx, {headerTy, i64Ty, limbArr->getType()});
  return llvm::ConstantExpr::getPtrToInt(
      makeConstGlobal(llvm::ConstantStruct::get(st, {staticHeader(), ci64(static_cast<uint64_t>(signedCount)), limbArr}),
                      "__idris_big." + std::to_string(uniqueCounter++), 8ULL), i64Ty);
}

llvm::Constant *LlvmEmitter::emitAtomConstant(uint32_t sumId, uint32_t ctorId) {
  const SumLayoutInfo *sumInfo = layouts.findSum(sumId);
  if (!sumInfo || sumInfo->kind == SumLayoutKind::ZeroWord) return nullPtr();
  if (sumInfo->kind == SumLayoutKind::Niched)
    if (auto nv = nicheValueForAtom(*sumInfo, ctorId))
      return (*nv == 0) ? nullPtr() : llvm::ConstantExpr::getIntToPtr(ci64(*nv), ptrTy);
  uint64_t key = (static_cast<uint64_t>(sumId) << 32u) | ctorId;
  if (auto it = atomPool.find(key); it != atomPool.end()) return it->second;
  return atomPool.emplace(key, makeConstGlobal(staticHeader(ctorId),
                                               "__idris_atom_s" + std::to_string(sumId) + "_c" +
                                                   std::to_string(ctorId), 8ULL)).first->second;
}

llvm::Constant *LlvmEmitter::emitStaticCellConstant(const CtorLayout &cl,
                                                    llvm::ArrayRef<llvm::Constant *> fieldVals) {
  llvm::SmallVector<llvm::Constant *, 16> parts{staticHeader(cl.ctorId)};
  llvm::SmallVector<llvm::Type *, 16> partTys{headerTy};
  uint32_t cursor = 8u;
  auto padTo = [&](uint32_t target) {
    if (target <= cursor) return;
    llvm::Type *padTy = llvm::ArrayType::get(i8Ty, target - cursor);
    parts.push_back(llvm::ConstantAggregateZero::get(padTy));
    partTys.push_back(padTy);
    cursor = target;
  };
  for (const FieldSlot &slot : cl.fields) {
    if (slot.byteSize == 0u) continue;
    padTo(slot.byteOffset);
    parts.push_back(fieldVals[slot.logicalIdx]);
    partTys.push_back(fieldVals[slot.logicalIdx]->getType());
    cursor += slot.byteSize;
  }
  padTo(cl.totalBytes);
  llvm::StructType *st = llvm::StructType::get(ctx, partTys, /*isPacked=*/true);
  return makeConstGlobal(llvm::ConstantStruct::get(st, parts),
                         "__idris_static_cell." + std::to_string(uniqueCounter++),
                         std::max<uint32_t>(cl.align, 8u));
}

void LlvmEmitter::emitRuntimeEntry(llvm::Function *entryFn, const Ty &entryRetTy) {
  llvm::Function *bodyFn = createHelperFn(voidTy, {}, "__idris_body");
  builder.SetInsertPoint(mkBB("entry", bodyFn));
  llvm::CallInst *callRes = builder.CreateCall(entryFn, {});
  callRes->setCallingConv(entryFn->getCallingConv());
  if (isManagedTy(entryRetTy)) emitDropOfTy(callRes, entryRetTy, DropKind::Full);
  builder.CreateRetVoid();

  llvm::SmallVector<llvm::Type *, 3> progTys{ptrTy, i64Ty};
  llvm::SmallVector<llvm::Constant *, 3> progVals{bodyFn, ci64(0u)};
  if (opts.checkedRuntime) {
    llvm::Function *relFn = createHelperFn(voidTy, {}, "__idris_release_cells");
    builder.SetInsertPoint(mkBB("entry", relFn));
    for (auto it = cafGlobals.rbegin(); it != cafGlobals.rend(); ++it)
      builder.CreateCall(it->second, {it->first});
    if (liveMemoHead) emitClearLiveMemos(relFn);
    builder.CreateRetVoid();
    progTys.push_back(ptrTy);
    progVals.push_back(relFn);
  }
  llvm::StructType *pt = llvm::StructType::get(ctx, progTys);
  auto *progGv = new llvm::GlobalVariable(mod, pt, true, llvm::GlobalValue::PrivateLinkage,
                                          llvm::ConstantStruct::get(pt, progVals), "__idris_program");
  progGv->setAlignment(llvm::Align(8));

  llvm::Function *mainFn = llvm::Function::Create(
      llvm::FunctionType::get(i32Ty, {i32Ty, ptrTy}, false), llvm::GlobalValue::ExternalLinkage, "main", &mod);
  applyTargetAttrs(*mainFn);
  builder.SetInsertPoint(mkBB("entry", mainFn));
  builder.CreateCall(
      declRt(opts.checkedRuntime ? "idris_rt_start_checked" : "idris_rt_start", voidTy,
             {ptrTy, i32Ty, ptrTy}, std::nullopt, true, false),
      {progGv, mainFn->getArg(0), mainFn->getArg(1)});
  builder.CreateUnreachable();
}

} // namespace idr::ll
