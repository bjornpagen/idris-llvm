// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// LLVM type lowering, runtime ABI declarations, static string/bigint/atom/cell
// pools, module-level orchestration, and runtime entry trampoline.

#include "Emit/LLVM/Emitter.h"

#include "llvm/ADT/APInt.h"
#include "llvm/IR/ConstantRange.h"
#include "llvm/Support/ModRef.h"

namespace idr::ll {

namespace {

bool fnIsNoFree(const FnGraph &fg, bool &noSync) {
  noSync = true;
  for (const UOpNode &nd : fg.nodes)
    switch (nd.op) {
    case Op::Drop: case Op::Reset: case Op::Reuse: case Op::Call: case Op::TailCall:
    case Op::MemoForce: case Op::Wait: case Op::Apply: return noSync = false;
    case Op::Barrier: noSync = false; break;
    case Op::ExtCall:
      if (const ExtSym *s = resolveExtSym(nd.arg); !s || s->mem == MemEffect::MemWrite) return noSync = false;
      else if (s->effects != EFF_NONE) noSync = false;
      break;
    default: break;
    }
  return true;
}

uint64_t utf8ScalarCount(std::string_view text) {
  uint64_t n = 0;
  for (char ch : text) n += ((static_cast<uint8_t>(ch) & 0xC0u) != 0x80u);
  return n;
}
template <class Map, class Key, class MakeFn>
llvm::GlobalVariable *internInto(Map &pool, Key key, MakeFn &&makeGv) {
  auto [it, ins] = pool.try_emplace(std::move(key), nullptr);
  return ins ? (it->second = makeGv()) : it->second;
}
std::optional<uint64_t> nicheValueForAtom(const SumLayoutInfo &si, uint32_t ctorId) {
  uint32_t rank = 0;
  for (const CtorLayout &cl : si.ctors) if (cl.isAtom) { if (cl.ctorId == ctorId) return uint64_t{si.firstNiche} + rank; ++rank; }
  return std::nullopt;
}
bool isKernelFn(const FnGraph &fg) {
  return std::any_of(fg.nodes.begin(), fg.nodes.end(), [](const UOpNode &nd) { return (nd.flags & NF_GPU_KERNEL) != 0; });
}
llvm::GlobalVariable *makeConstGlobal(llvm::Module &mod, llvm::Constant *init, const llvm::Twine &name, uint64_t align) {
  auto *gv = new llvm::GlobalVariable(mod, init->getType(), true, llvm::GlobalValue::PrivateLinkage, init, name);
  gv->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global); gv->setAlignment(llvm::Align(align)); return gv;
}

void computeTailCallConventions(LlvmEmitter &e) {
  e.usesTailCC.assign(e.uir.fns.size(), false);
  if (e.opts.emitNvptxIr) return;
  std::unordered_map<std::string_view, size_t> nameToIdx;
  for (size_t i = 0; i < e.uir.fns.size(); ++i) nameToIdx[e.uir.fns[i].fnName] = i;
  for (bool changed = true; changed;) {
    changed = false;
    for (size_t i = 0; i < e.uir.fns.size(); ++i)
      for (const UOpNode &nd : e.uir.fns[i].nodes) {
        if (nd.op != Op::TailCall || (nd.flags & NF_MUST_TAIL) == 0) continue;
        auto it = nameToIdx.find(nd.arg.name);
        if (it == nameToIdx.end() || e.uir.fns[i].retTy != e.uir.fns[it->second].retTy) continue;
        for (size_t k : {i, it->second}) if (!e.usesTailCC[k]) { e.usesTailCC[k] = true; changed = true; }
      }
  }
}

void emitRuntimeEntry(LlvmEmitter &e, llvm::Function *entryFn, const Ty &entryRetTy) {
  llvm::Function *bodyFn = e.createHelperFn(e.voidTy, {}, "__idris_body");
  e.emitHelperBody(bodyFn, [&] {
    llvm::CallInst *cr = e.builder.CreateCall(entryFn, {}); cr->setCallingConv(entryFn->getCallingConv());
    if (isManagedTy(entryRetTy)) e.emitDropOfTy(cr, entryRetTy, DropKind::Full);
    e.builder.CreateRetVoid();
  });
  llvm::SmallVector<llvm::Type *, 3> progTys{e.ptrTy, e.i64Ty};
  llvm::SmallVector<llvm::Constant *, 3> progVals{bodyFn, e.ci64(0u)};
  if (e.opts.checkedRuntime) {
    llvm::Function *relFn = e.createHelperFn(e.voidTy, {}, "__idris_release_cells");
    e.emitHelperBody(relFn, [&] {
      for (auto it = e.cafGlobals.rbegin(); it != e.cafGlobals.rend(); ++it) e.builder.CreateCall(it->second, {it->first});
      if (e.liveMemoHead) e.emitClearLiveMemos(relFn);
      e.builder.CreateRetVoid();
    });
    progTys.push_back(e.ptrTy); progVals.push_back(relFn);
  }
  llvm::StructType *pt = llvm::StructType::get(e.ctx, progTys);
  auto *progGv = new llvm::GlobalVariable(e.mod, pt, true, llvm::GlobalValue::PrivateLinkage,
                                          llvm::ConstantStruct::get(pt, progVals), "__idris_program");
  progGv->setAlignment(llvm::Align(8));
  llvm::Function *mainFn = llvm::Function::Create(
      llvm::FunctionType::get(e.i32Ty, {e.i32Ty, e.ptrTy}, false), llvm::GlobalValue::ExternalLinkage, "main", &e.mod);
  e.applyTargetAttrs(*mainFn);
  e.emitHelperBody(mainFn, [&] {
    e.builder.CreateCall(e.declRt(e.opts.checkedRuntime ? "idris_rt_start_checked" : "idris_rt_start", e.voidTy,
                                  {e.ptrTy, e.i32Ty, e.ptrTy}, std::nullopt, true, false),
                         {progGv, mainFn->getArg(0), mainFn->getArg(1)});
    e.builder.CreateUnreachable();
  });
}

} // namespace

llvm::ConstantInt *makeMaskedIntConst(llvm::IntegerType *intTy, uint64_t raw) {
  const unsigned bw = intTy->getBitWidth();
  return llvm::ConstantInt::get(intTy, (bw >= 64u) ? raw : (raw & ((uint64_t{1} << bw) - 1ULL)));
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
  computeTailCallConventions(*this);
  const FnGraph *entryFg = (!opts.emitNvptxIr && !uir.entryName.empty()) ? uir.findFn(uir.entryName) : nullptr;
  const bool hasMainEntry = (entryFg && entryFg->params.empty());
  const auto fnLink = hasMainEntry ? llvm::GlobalValue::InternalLinkage : llvm::GlobalValue::ExternalLinkage;
  fnMap.reserve(uir.fns.size());
  fnDeclByIdx.resize(uir.fns.size(), nullptr);
  for (size_t i = 0; i < uir.fns.size(); ++i) {
    const FnGraph &fg = uir.fns[i];
    llvm::SmallVector<llvm::Type *, 8> paramTys;
    paramTys.reserve(fg.params.size());
    for (const FnParam &p : fg.params) paramTys.push_back(lowerTy(p.ty));
    llvm::Function *fn = llvm::Function::Create(
        llvm::FunctionType::get(lowerTy(fg.retTy), paramTys, false), fnLink, fg.fnName, &mod);
    if (usesTailCC[i]) fn->setCallingConv(llvm::CallingConv::Tail);
    applyTargetAttrs(*fn);
    bool noSync = false;
    const bool noFree = !opts.emitNvptxIr && fnIsNoFree(fg, noSync);
    if (noFree) fn->addFnAttr(llvm::Attribute::NoFree);
    if (noFree && noSync) fn->addFnAttr(llvm::Attribute::NoSync);
    for (unsigned pi = 0; pi < static_cast<unsigned>(fg.params.size()); ++pi)
      applyTyAttrs(*fn, pi, fg.params[pi].ty, noFree && fg.params[pi].mode == OwnershipMode::Unique);
    applyTyAttrs(*fn, std::nullopt, fg.retTy);
    fnDeclByIdx[i] = fn; fnMap[fg.fnName] = fn;
  }
  if (!opts.emitNvptxIr) for (const SumLayoutInfo &s : layouts.sums) if (sumNeedsReleaseHelper(s)) ensureSumReleaseHelper(s);
  for (size_t i = 0; i < uir.fns.size(); ++i) {
    if (auto res = emitFunction(uir.fns[i], fnDeclByIdx[i]); !res) return res;
    if (opts.emitNvptxIr && isKernelFn(uir.fns[i])) {
      llvm::Metadata *ops[] = {llvm::ValueAsMetadata::get(fnDeclByIdx[i]), llvm::MDString::get(ctx, "kernel"), llvm::ConstantAsMetadata::get(ci32(1u))};
      mod.getOrInsertNamedMetadata("nvvm.annotations")->addOperand(llvm::MDNode::get(ctx, ops));
    }
  }
  if (hasMainEntry) emitRuntimeEntry(*this, fnMap[uir.entryName], entryFg->retTy);
  return {};
}

PtrFacts LlvmEmitter::ptrFactsFor(const Ty &ty) const {
  switch (ty.tag) {
  case TyTag::TStr: case TyTag::TMemo: return {true, 8u, 24u};
  case TyTag::TBuffer: return {true, 8u, 8u};
  case TyTag::TIOArray: return {true, 8u, 16u};
  case TyTag::TIORef: return {true, 8u, 8ULL + (!ty.elems.empty() ? layouts.tySize(ty.elems[0]) : 0ULL)};
  case TyTag::TArray: case TyTag::TLArray: return {true, !ty.elems.empty() ? std::max<uint32_t>(layouts.tyAlign(ty.elems[0]), 1u) : 1u, 0u};
  case TyTag::TReuseTok: return {false, 8u, 0u};
  case TyTag::TSum:
    if (const SumLayoutInfo *si = layouts.findSum(ty.meta)) {
      if (si->kind == SumLayoutKind::Single && !si->ctors.empty()) return {true, std::max<uint32_t>(si->ctors[0].align, 8u), si->ctors[0].totalBytes};
      if (si->kind == SumLayoutKind::Tagged) {
        uint64_t minB = UINT64_MAX;
        for (const CtorLayout &cl : si->ctors) minB = std::min<uint64_t>(minB, cl.totalBytes);
        return {true, 8u, minB == UINT64_MAX ? 8ULL : std::max<uint64_t>(minB, 8ULL)};
      }
    }
    return {};
  default: return {};
  }
}

std::optional<IntRange> LlvmEmitter::intRangeFor(const Ty &ty) const {
  if (ty.tag == TyTag::TChar) return IntRange{32u, 0x110000ULL};
  if (ty.tag == TyTag::TSum)
    if (const SumLayoutInfo *si = layouts.findSum(ty.meta); si && si->maxCellBytes == 0u && si->kind == SumLayoutKind::Niched && si->nicheCount > 0u)
      if (const uint32_t bw = si->nicheCount <= 256u ? 8u : 16u; si->nicheCount < (1u << bw)) return IntRange{bw, si->nicheCount};
  return std::nullopt;
}

void LlvmEmitter::applyTyAttrs(llvm::Function &fn, std::optional<unsigned> argNo, const Ty &ty, bool addNoAlias) {
  llvm::Type *lt = argNo ? fn.getFunctionType()->getParamType(*argNo) : fn.getReturnType();
  llvm::AttrBuilder ab(ctx);
  if (lt->isPointerTy()) {
    const PtrFacts pf = ptrFactsFor(ty);
    if (pf.nonNull) ab.addAttribute(llvm::Attribute::NonNull);
    if (pf.align > 1u) ab.addAlignmentAttr(llvm::Align(pf.align));
    if (pf.derefBytes > 0u) ab.addDereferenceableAttr(pf.derefBytes);
    if (addNoAlias && pf.nonNull) ab.addAttribute(llvm::Attribute::NoAlias);
  } else if (lt->isIntegerTy()) {
    if (auto rg = intRangeFor(ty); rg && rg->bits == lt->getIntegerBitWidth())
      ab.addRangeAttr(llvm::ConstantRange(llvm::APInt(rg->bits, 0u), llvm::APInt(rg->bits, rg->hi)));
  }
  if (!ab.hasAttributes()) return;
  if (argNo) fn.addParamAttrs(*argNo, ab); else fn.addRetAttrs(ab);
}

void LlvmEmitter::setCellArgAttrs(llvm::Function &fn, unsigned idx, uint64_t derefBytes) {
  llvm::AttrBuilder ab(ctx);
  ab.addAttribute(llvm::Attribute::NonNull).addAlignmentAttr(llvm::Align(8));
  if (derefBytes > 0u) ab.addDereferenceableAttr(derefBytes);
  fn.addParamAttrs(idx, ab);
}

void LlvmEmitter::setRangeMd(llvm::LoadInst *ld, uint32_t bits, uint64_t lo, uint64_t hi) {
  if (lo == hi || (bits < 64u && hi >= (uint64_t{1} << bits))) return;
  auto *ity = llvm::IntegerType::get(ctx, bits);
  ld->setMetadata(llvm::LLVMContext::MD_range, llvm::MDNode::get(ctx, {llvm::ConstantAsMetadata::get(llvm::ConstantInt::get(ity, lo)),
                                                                       llvm::ConstantAsMetadata::get(llvm::ConstantInt::get(ity, hi))}));
}

llvm::LoadInst *LlvmEmitter::decorateLoad(llvm::LoadInst *ld, const Ty &ty, bool attachPtrFacts) {
  if (ld->getType()->isPointerTy() && attachPtrFacts) {
    const PtrFacts pf = ptrFactsFor(ty);
    if (pf.nonNull) ld->setMetadata(llvm::LLVMContext::MD_nonnull, invariantGroupMd());
    if (pf.align > 1u) ld->setMetadata(llvm::LLVMContext::MD_align, llvm::MDNode::get(ctx, {llvm::ConstantAsMetadata::get(ci64(pf.align))}));
  } else if (ld->getType()->isIntegerTy())
    if (auto rg = intRangeFor(ty); rg && rg->bits == ld->getType()->getIntegerBitWidth()) setRangeMd(ld, rg->bits, 0u, rg->hi);
  return ld;
}

void LlvmEmitter::applyTargetAttrs(llvm::Function &fn) {
  std::string_view cpu = opts.emitNvptxIr ? std::string_view("sm_86") : opts.target.cpu;
  std::string_view feat = opts.emitNvptxIr ? std::string_view("+ptx80") : opts.target.features;
  if (!cpu.empty()) fn.addFnAttr("target-cpu", cpu);
  if (!feat.empty()) fn.addFnAttr("target-features", feat);
  fn.addFnAttr(llvm::Attribute::NoUnwind);
  if (!opts.emitNvptxIr) {
    fn.setDSOLocal(true); fn.addFnAttr("warn-stack-size", "0");
    if (opts.target.prefer256BitVec) fn.addFnAttr("prefer-vector-width", "256");
  }
}

llvm::Function *LlvmEmitter::createHelperFn(llvm::Type *retTy, llvm::ArrayRef<llvm::Type *> argTys,
                                            const llvm::Twine &name, bool cold, bool noInline) {
  auto *fn = llvm::Function::Create(llvm::FunctionType::get(retTy, argTys, false), llvm::GlobalValue::InternalLinkage, name, &mod);
  applyTargetAttrs(*fn);
  if (cold) fn->addFnAttr(llvm::Attribute::Cold);
  if (noInline) fn->addFnAttr(llvm::Attribute::NoInline);
  return fn;
}

llvm::Type *LlvmEmitter::lowerTy(const Ty &ty) {
  switch (ty.tag) {
  case TyTag::TUnit: return i8Ty;   case TyTag::TBool: return i1Ty;
  case TyTag::TInt: return llvm::IntegerType::get(ctx, widthBits(ty.width));
  case TyTag::TF64: return f64Ty;   case TyTag::TF32: return llvm::Type::getFloatTy(ctx);
  case TyTag::TF16: return llvm::Type::getHalfTy(ctx); case TyTag::TBF16: return llvm::Type::getBFloatTy(ctx);
  case TyTag::TChar: return i32Ty;  case TyTag::TBig: case TyTag::THandle: return i64Ty;
  case TyTag::TBuilder: return builderTy;
  case TyTag::TSum:
    if (const SumLayoutInfo *si = layouts.findSum(ty.meta); si && si->maxCellBytes == 0u)
      return (si->kind == SumLayoutKind::ZeroWord || si->nicheCount <= 256u) ? i8Ty : llvm::Type::getInt16Ty(ctx);
    return ptrTy;
  case TyTag::TProd: {
    if (ty.elems.empty()) return i8Ty;
    llvm::SmallVector<llvm::Type *, 8> fs; for (const Ty &el : ty.elems) fs.push_back(lowerTy(el));
    return llvm::StructType::get(ctx, fs);
  }
  default: return ptrTy;
  }
}

llvm::Value *LlvmEmitter::emitIsHeapCell(llvm::Value *cell, const SumLayoutInfo &si) {
  if (si.firstNiche == 0 && si.nicheCount == 1) return builder.CreateICmpNE(cell, nullPtr());
  return builder.CreateICmpUGE(builder.CreatePtrToInt(cell, i64Ty), ci64(static_cast<uint64_t>(si.firstNiche) + si.nicheCount));
}

llvm::Value *LlvmEmitter::emitElemPtr(llvm::Value *base, llvm::Value *idx, uint32_t elemBytes, uint64_t hdrBytes) {
  const uint32_t eb = std::max<uint32_t>(elemBytes, 1u);
  llvm::Type *stepTy = (eb == 1u) ? static_cast<llvm::Type *>(i8Ty) : llvm::ArrayType::get(i8Ty, eb);
  return builder.CreateInBoundsGEP(stepTy, gep8(base, hdrBytes), idx);
}

llvm::FunctionCallee LlvmEmitter::rtCell() {
  llvm::FunctionCallee fc = declRt("idris_rt_cell", ptrTy, {i64Ty}, std::nullopt, false, false, true);
  if (auto *fn = llvm::dyn_cast<llvm::Function>(fc.getCallee()); fn && !opts.checkedRuntime) {
    fn->addFnAttr(llvm::Attribute::getWithAllocSizeArgs(ctx, 0u, std::nullopt));
    fn->addFnAttr(llvm::Attribute::getWithAllocKind(ctx, llvm::AllocFnKind::Alloc | llvm::AllocFnKind::Uninitialized));
    fn->addFnAttr("alloc-family", "idris_rt_cell");
  }
  return fc;
}

llvm::FunctionCallee LlvmEmitter::declFreeRt(llvm::StringRef name, llvm::ArrayRef<llvm::Type *> argTys, bool nonNullArg0) {
  llvm::FunctionCallee fc = declRt(name, voidTy, argTys);
  if (auto *fn = llvm::dyn_cast<llvm::Function>(fc.getCallee())) {
    llvm::AttrBuilder ab(ctx); ab.addAlignmentAttr(llvm::Align(8));
    if (nonNullArg0) ab.addAttribute(llvm::Attribute::NonNull);
    if (!opts.checkedRuntime) {
      fn->addFnAttr(llvm::Attribute::getWithAllocKind(ctx, llvm::AllocFnKind::Free));
      fn->addFnAttr("alloc-family", "idris_rt_cell"); ab.addAttribute(llvm::Attribute::AllocatedPointer);
    }
    fn->addParamAttrs(0u, ab);
  }
  return fc;
}

llvm::FunctionCallee LlvmEmitter::declStrLenRt(llvm::StringRef name) {
  llvm::FunctionCallee fc = declRt(name, i64Ty, {ptrTy}, llvm::MemoryEffects::argMemOnly(llvm::ModRefInfo::Ref));
  if (auto *fn = llvm::dyn_cast<llvm::Function>(fc.getCallee())) {
    setCellArgAttrs(*fn, 0u, 24u); fn->addParamAttr(0u, llvm::Attribute::ReadOnly);
    fn->addParamAttr(0u, llvm::Attribute::getWithCaptureInfo(ctx, llvm::CaptureInfo::none()));
    fn->addRetAttr(llvm::Attribute::get(ctx, llvm::Attribute::Range, llvm::ConstantRange(llvm::APInt(64u, 0u), llvm::APInt(64u, uint64_t{1} << 63u))));
  }
  return fc;
}

llvm::FunctionCallee LlvmEmitter::declRt(llvm::StringRef name, llvm::Type *retTy, llvm::ArrayRef<llvm::Type *> argTys,
                                         std::optional<llvm::MemoryEffects> memEff, bool noReturn, bool cold, bool freshAlloc) {
  llvm::FunctionCallee fc = mod.getOrInsertFunction(name, llvm::FunctionType::get(retTy, argTys, false));
  if (auto *fn = llvm::dyn_cast<llvm::Function>(fc.getCallee())) {
    if (!opts.emitNvptxIr) fn->setDSOLocal(true);
    llvm::AttrBuilder fb(ctx); fb.addAttribute(llvm::Attribute::NoUnwind);
    if (memEff) {
      fb.addMemoryAttr(*memEff);
      if (!noReturn) fb.addAttribute(llvm::Attribute::WillReturn).addAttribute(llvm::Attribute::NoFree).addAttribute(llvm::Attribute::NoSync);
    }
    if (noReturn) fb.addAttribute(llvm::Attribute::NoReturn);
    if (cold) fb.addAttribute(llvm::Attribute::Cold);
    fn->addFnAttrs(fb);
    if (freshAlloc) {
      llvm::AttrBuilder rb(ctx);
      rb.addAttribute(llvm::Attribute::NoAlias).addAttribute(llvm::Attribute::NonNull).addAlignmentAttr(llvm::Align(8));
      fn->addRetAttrs(rb);
    }
  }
  return fc;
}

llvm::GlobalVariable *LlvmEmitter::internStrConstant(std::string_view s) {
  return internInto(strPool, std::string(s), [&] {
    llvm::Constant *b = llvm::ConstantDataArray::getRaw(s, s.size(), i8Ty);
    auto *st = llvm::StructType::get(ctx, {headerTy, i64Ty, i64Ty, b->getType()});
    uint64_t al = (s.size() >= opts.target.cacheLineBytes && opts.target.cacheLineBytes >= 8) ? uint64_t{opts.target.cacheLineBytes} : 8ULL;
    return makeConstGlobal(mod, llvm::ConstantStruct::get(st, {staticHeader(), ci64(s.size()), ci64(utf8ScalarCount(s)), b}),
                           "__idris_str." + std::to_string(uniqueCounter++), al);
  });
}

llvm::GlobalVariable *LlvmEmitter::internTextConstant(std::string_view s) {
  return internInto(textPool, std::string(s), [&] {
    llvm::Constant *b = llvm::ConstantDataArray::getRaw(s, s.size(), i8Ty);
    auto *st = llvm::StructType::get(ctx, {i32Ty, b->getType()});
    return makeConstGlobal(mod, llvm::ConstantStruct::get(st, {ci32(static_cast<uint32_t>(s.size())), b}),
                           "__idris_txt." + std::to_string(uniqueCounter++), 4ULL);
  });
}

llvm::Constant *LlvmEmitter::emitBigIntConst(const BigIntVal &bi) {
  constexpr int64_t kMin = -(int64_t{1} << 62), kMax = (int64_t{1} << 62) - 1;
  if (bi.fitsInt64()) if (int64_t v = bi.toInt64(); v >= kMin && v <= kMax) return ci64((static_cast<uint64_t>(v) << 1u) | 1ULL);
  const size_t n = (bi.magLE.size() + 7) / 8;
  std::vector<uint64_t> limbs(n, 0);
  for (size_t i = 0; i < bi.magLE.size(); ++i) limbs[i / 8] |= uint64_t{bi.magLE[i]} << ((i % 8) * 8);
  int64_t sc = bi.negative ? -static_cast<int64_t>(n) : static_cast<int64_t>(n);
  llvm::Constant *la = llvm::ConstantDataArray::get(ctx, limbs);
  auto *st = llvm::StructType::get(ctx, {headerTy, i64Ty, la->getType()});
  return llvm::ConstantExpr::getPtrToInt(
      makeConstGlobal(mod, llvm::ConstantStruct::get(st, {staticHeader(), ci64(static_cast<uint64_t>(sc)), la}),
                      "__idris_big." + std::to_string(uniqueCounter++), 8ULL), i64Ty);
}

llvm::Constant *LlvmEmitter::emitAtomConstant(uint32_t sumId, uint32_t ctorId) {
  const SumLayoutInfo *si = layouts.findSum(sumId);
  if (!si) return nullPtr();
  if (si->kind == SumLayoutKind::ZeroWord) return llvm::ConstantInt::get(i8Ty, 0u);
  if (si->kind == SumLayoutKind::Niched)
    if (auto nv = nicheValueForAtom(*si, ctorId)) {
      if (si->maxCellBytes == 0u) return llvm::ConstantInt::get(lowerTy(Ty::sum(sumId)), *nv);
      return (*nv == 0) ? nullPtr() : llvm::ConstantExpr::getIntToPtr(ci64(*nv), ptrTy);
    }
  return internInto(atomPool, (uint64_t{sumId} << 32u) | ctorId, [&] {
    return makeConstGlobal(mod, staticHeader(ctorId), "__idris_atom_s" + std::to_string(sumId) + "_c" + std::to_string(ctorId), 8ULL);
  });
}

llvm::Constant *LlvmEmitter::emitStaticCellConstant(const CtorLayout &cl, llvm::ArrayRef<llvm::Constant *> fieldVals) {
  llvm::SmallVector<llvm::Constant *, 16> parts{staticHeader(cl.ctorId)};
  llvm::SmallVector<llvm::Type *, 16> partTys{headerTy};
  uint32_t cur = 8u;
  auto padTo = [&](uint32_t t) {
    if (t <= cur) return;
    llvm::Type *pt = llvm::ArrayType::get(i8Ty, t - cur);
    parts.push_back(llvm::ConstantAggregateZero::get(pt)); partTys.push_back(pt); cur = t;
  };
  for (const FieldSlot &s : cl.fields) if (s.byteSize != 0u) {
    padTo(s.byteOffset); parts.push_back(fieldVals[s.logicalIdx]); partTys.push_back(fieldVals[s.logicalIdx]->getType()); cur += s.byteSize;
  }
  padTo(cl.totalBytes);
  return makeConstGlobal(mod, llvm::ConstantStruct::get(llvm::StructType::get(ctx, partTys, true), parts),
                         "__idris_static_cell." + std::to_string(uniqueCounter++), std::max<uint32_t>(cl.align, 8u));
}

} // namespace idr::ll
