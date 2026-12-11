// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Pure op LLVM lowering: Const, Alu, Cast, Where, Field, Tag, ArrayIndex, ArrayView.

#include "Emit/LLVM/Emitter.h"

#include "llvm/ADT/APFloat.h"
#include "llvm/ADT/APInt.h"
#include "llvm/IR/InstrTypes.h"
#include "llvm/IR/Intrinsics.h"

namespace idr::ll {

namespace {

constexpr std::pair<AluOp, llvm::Intrinsic::ID> kUnaryIntr[] = {
    {AluOp::Sqrt, llvm::Intrinsic::sqrt},   {AluOp::Sin, llvm::Intrinsic::sin},
    {AluOp::Cos, llvm::Intrinsic::cos},     {AluOp::Tan, llvm::Intrinsic::tan},
    {AluOp::ASin, llvm::Intrinsic::asin},   {AluOp::ACos, llvm::Intrinsic::acos},
    {AluOp::ATan, llvm::Intrinsic::atan},   {AluOp::Exp, llvm::Intrinsic::exp},
    {AluOp::Log, llvm::Intrinsic::log},     {AluOp::Floor, llvm::Intrinsic::floor},
    {AluOp::Ceil, llvm::Intrinsic::ceil},
};
constexpr std::pair<AluOp, llvm::Instruction::BinaryOps> kBinOps[] = {
    {AluOp::Add, llvm::Instruction::Add},   {AluOp::Sub, llvm::Instruction::Sub},
    {AluOp::Mul, llvm::Instruction::Mul},   {AluOp::UDiv, llvm::Instruction::UDiv},
    {AluOp::URem, llvm::Instruction::URem}, {AluOp::FAdd, llvm::Instruction::FAdd},
    {AluOp::FSub, llvm::Instruction::FSub}, {AluOp::FMul, llvm::Instruction::FMul},
    {AluOp::FDiv, llvm::Instruction::FDiv}, {AluOp::And, llvm::Instruction::And},
    {AluOp::Or, llvm::Instruction::Or},     {AluOp::Xor, llvm::Instruction::Xor},
};
constexpr std::pair<AluOp, llvm::CmpInst::Predicate> kICmpOps[] = {
    {AluOp::Eq, llvm::CmpInst::ICMP_EQ},   {AluOp::Ne, llvm::CmpInst::ICMP_NE},
    {AluOp::SLt, llvm::CmpInst::ICMP_SLT}, {AluOp::SLe, llvm::CmpInst::ICMP_SLE},
    {AluOp::ULt, llvm::CmpInst::ICMP_ULT}, {AluOp::ULe, llvm::CmpInst::ICMP_ULE},
};
constexpr std::pair<AluOp, llvm::CmpInst::Predicate> kFCmpOps[] = {
    {AluOp::FEq, llvm::CmpInst::FCMP_OEQ}, {AluOp::FNe, llvm::CmpInst::FCMP_UNE},
    {AluOp::FLt, llvm::CmpInst::FCMP_OLT}, {AluOp::FLe, llvm::CmpInst::FCMP_OLE},
};
constexpr std::pair<CastOp, llvm::Instruction::CastOps> kDirectCasts[] = {
    {CastOp::ZExt, llvm::Instruction::ZExt},     {CastOp::SExt, llvm::Instruction::SExt},
    {CastOp::Trunc, llvm::Instruction::Trunc},   {CastOp::SIToFP, llvm::Instruction::SIToFP},
    {CastOp::UIToFP, llvm::Instruction::UIToFP}, {CastOp::Bitcast, llvm::Instruction::BitCast},
};

llvm::Value *emitFloatConst(llvm::LLVMContext &ctx, const Ty &ty, uint64_t bits) {
  if (ty.tag == TyTag::TF64)
    return llvm::ConstantFP::get(ctx, llvm::APFloat(llvm::APFloat::IEEEdouble(), llvm::APInt(64, bits)));
  const unsigned bw = (ty.tag == TyTag::TF32) ? 32u : 16u;
  const llvm::fltSemantics &sem = (ty.tag == TyTag::TF32) ? llvm::APFloat::IEEEsingle()
                                  : (ty.tag == TyTag::TF16) ? llvm::APFloat::IEEEhalf() : llvm::APFloat::BFloat();
  if ((bits >> bw) != 0u) {
    llvm::APFloat ap(llvm::APFloat::IEEEdouble(), llvm::APInt(64, bits));
    bool loses = false; ap.convert(sem, llvm::APFloat::rmNearestTiesToEven, &loses);
    return llvm::ConstantFP::get(ctx, ap);
  }
  return llvm::ConstantFP::get(ctx, llvm::APFloat(sem, llvm::APInt(bw, bits)));
}

llvm::Value *emitTotalShift(llvm::IRBuilder<> &b, llvm::Value *a, llvm::Value *places, bool left, bool isSigned) {
  llvm::Type *ty = a->getType(); unsigned bits = ty->getIntegerBitWidth();
  llvm::Value *huge = b.CreateICmpUGE(places, llvm::ConstantInt::get(ty, bits));
  llvm::Value *masked = b.CreateAnd(places, llvm::ConstantInt::get(ty, bits - 1u));
  llvm::Value *bigVal = (!left && isSigned) ? b.CreateAShr(a, llvm::ConstantInt::get(ty, bits - 1u)) : static_cast<llvm::Value *>(llvm::ConstantInt::get(ty, 0u));
  llvm::Value *sh = left ? b.CreateShl(a, masked) : (isSigned ? b.CreateAShr(a, masked) : b.CreateLShr(a, masked));
  return b.CreateSelect(huge, bigVal, sh);
}

llvm::Value *emitEuclid(llvm::IRBuilder<> &b, llvm::Value *a, llvm::Value *bVal, bool isMod) {
  llvm::Type *ty = a->getType();
  llvm::Value *zero = llvm::ConstantInt::get(ty, 0u), *one = llvm::ConstantInt::get(ty, 1u);
  llvm::Value *intMin = llvm::ConstantInt::get(b.getContext(), llvm::APInt::getSignedMinValue(ty->getIntegerBitWidth()));
  llvm::Value *ovf = b.CreateAnd(b.CreateICmpEQ(a, intMin), b.CreateICmpEQ(bVal, llvm::ConstantInt::getSigned(ty, -1)));
  llvm::Value *safeDiv = b.CreateSelect(ovf, one, bVal), *q = b.CreateSDiv(a, safeDiv), *r = b.CreateSRem(a, safeDiv);
  llvm::Value *negRem = b.CreateICmpSLT(r, zero), *posDiv = b.CreateICmpSGT(safeDiv, zero);
  llvm::Value *base = isMod ? r : q, *step = isMod ? safeDiv : one;
  llvm::Value *adj = isMod ? b.CreateSelect(posDiv, b.CreateAdd(base, step), b.CreateSub(base, step))
                           : b.CreateSelect(posDiv, b.CreateSub(base, step), b.CreateAdd(base, step));
  return b.CreateSelect(negRem, adj, base);
}

Result<llvm::Value *> emitConst(LlvmEmitter &e, const UOpNode &nd) {
  const ConstVal &cv = nd.arg.constVal;
  switch (cv.tag) {
  case ConstTag::Unit: return e.unitVal();
  case ConstTag::Bool: return llvm::ConstantInt::get(e.i1Ty, cv.boolVal ? 1u : 0u);
  case ConstTag::Bits: return makeMaskedIntConst(llvm::cast<llvm::IntegerType>(e.lowerTy(nd.ty)), cv.intVal.toUInt64());
  case ConstTag::F64: return emitFloatConst(e.ctx, nd.ty, cv.f64Bits);
  case ConstTag::Char: return e.ci32(cv.charVal);
  case ConstTag::Big: return e.emitBigIntConst(cv.intVal);
  case ConstTag::Str: return e.internStrConstant(cv.strVal);
  case ConstTag::Atom: return e.emitAtomConstant(cv.sumId, cv.ctorId);
  case ConstTag::EmptyBuilder: return llvm::ConstantAggregateZero::get(e.builderTy);
  case ConstTag::NullToken: return e.nullPtr();
  }
  return e.unitVal();
}

Result<llvm::Value *> emitAlu(LlvmEmitter &e, LlvmEmitter::FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  auto &b = e.builder;
  const AluOp op = static_cast<AluOp>(nd.arg.sub);
  for (auto [k, id] : kUnaryIntr) if (k == op) return b.CreateIntrinsic(id, {srcs[0]->getType()}, {srcs[0]});
  for (auto [k, opc] : kBinOps) if (k == op) return b.CreateBinOp(opc, srcs[0], srcs[1]);
  for (auto [k, p] : kICmpOps) if (k == op) return b.CreateICmp(p, srcs[0], srcs[1]);
  for (auto [k, p] : kFCmpOps) if (k == op) return b.CreateFCmp(p, srcs[0], srcs[1]);
  switch (op) {
  case AluOp::Neg: return b.CreateNeg(srcs[0]);
  case AluOp::BitNot: return b.CreateNot(srcs[0]);
  case AluOp::Not: return b.CreateXor(srcs[0], llvm::ConstantInt::getTrue(e.ctx));
  case AluOp::FNeg: return b.CreateFNeg(srcs[0]);
  case AluOp::Recip: return b.CreateFDiv(llvm::ConstantFP::get(srcs[0]->getType(), 1.0), srcs[0]);
  case AluOp::ToCharS: case AluOp::ToCharU: {
    llvm::Value *w = (op == AluOp::ToCharS) ? b.CreateSExt(srcs[0], e.i64Ty) : b.CreateZExt(srcs[0], e.i64Ty);
    llvm::Value *ok = b.CreateOr(b.CreateICmpULE(w, e.ci64(0xD7FFu)),
                                 b.CreateAnd(b.CreateICmpUGE(w, e.ci64(0xE000u)), b.CreateICmpULE(w, e.ci64(0x10FFFFu))));
    return b.CreateSelect(ok, b.CreateTrunc(w, e.i32Ty), e.ci32(0u));
  }
  case AluOp::MinusLeadsS: {
    const Ty &st = fs.nodeById[nd.src[0]]->ty;
    return (st.tag == TyTag::TInt && st.sign == Signedness::Unsigned)
               ? static_cast<llvm::Value *>(llvm::ConstantInt::getFalse(e.ctx))
               : b.CreateICmpSLT(srcs[0], llvm::ConstantInt::get(srcs[0]->getType(), 0u));
  }
  case AluOp::MinusLeadsF: {
    llvm::Type *it = llvm::IntegerType::get(e.ctx, static_cast<unsigned>(srcs[0]->getType()->getPrimitiveSizeInBits()));
    return b.CreateAnd(b.CreateICmpSLT(b.CreateBitCast(srcs[0], it), llvm::ConstantInt::get(it, 0u)), b.CreateFCmpORD(srcs[0], srcs[0]));
  }
  case AluOp::EuclidDiv: return emitEuclid(b, srcs[0], srcs[1], false);
  case AluOp::EuclidMod: return emitEuclid(b, srcs[0], srcs[1], true);
  case AluOp::FPow: return b.CreateIntrinsic(llvm::Intrinsic::pow, {srcs[0]->getType()}, {srcs[0], srcs[1]});
  case AluOp::ShlU: return emitTotalShift(b, srcs[0], srcs[1], true, false);
  case AluOp::ShrU: return emitTotalShift(b, srcs[0], srcs[1], false, false);
  case AluOp::ShlS: case AluOp::ShrS: {
    llvm::Value *zero = llvm::ConstantInt::get(srcs[1]->getType(), 0u);
    llvm::Value *turned = b.CreateICmpSLT(srcs[1], zero);
    llvm::Value *places = b.CreateSelect(turned, b.CreateSub(zero, srcs[1]), srcs[1]);
    llvm::Value *l = emitTotalShift(b, srcs[0], places, true, true), *r = emitTotalShift(b, srcs[0], places, false, true);
    return b.CreateSelect(turned, (op == AluOp::ShlS) ? r : l, (op == AluOp::ShlS) ? l : r);
  }
  case AluOp::Min: return e.emitMinMax(true, nd.ty, srcs[0], srcs[1]);
  case AluOp::Max: return e.emitMinMax(false, nd.ty, srcs[0], srcs[1]);
  case AluOp::Fma: return b.CreateIntrinsic(llvm::Intrinsic::fma, {srcs[0]->getType()}, {srcs[0], srcs[1], srcs[2]});
  default: return std::unexpected("unhandled AluOp");
  }
}

Result<llvm::Value *> emitCast(LlvmEmitter &e, LlvmEmitter::FnState &fs, const UOpNode &nd, llvm::Value *srcVal) {
  auto &b = e.builder;
  const CastOp cop = static_cast<CastOp>(nd.arg.sub);
  const Ty &srcTy = fs.nodeById[nd.src[0]]->ty;
  llvm::Type *dstLlvm = e.lowerTy(nd.ty);
  for (auto [k, opc] : kDirectCasts) if (k == cop) return b.CreateCast(opc, srcVal, dstLlvm);
  auto trunc64 = [&](llvm::Value *v64) { return (dstLlvm == e.i64Ty) ? v64 : b.CreateTrunc(v64, dstLlvm); };
  switch (cop) {
  case CastOp::FPToSI: case CastOp::FPToUI:
    if (srcTy.tag == TyTag::TF64)
      return trunc64(b.CreateCall(e.declRt("idris_rt_to_int", e.i64Ty, {e.f64Ty}, llvm::MemoryEffects::none()), {srcVal}));
    return (cop == CastOp::FPToSI) ? b.CreateFPToSI(srcVal, dstLlvm) : b.CreateFPToUI(srcVal, dstLlvm);
  case CastOp::NumWiden:
    if (nd.ty.tag == TyTag::TBig) {
      bool s = (srcTy.sign == Signedness::Signed);
      llvm::Value *w64 = (srcVal->getType() == e.i64Ty) ? srcVal : (s ? b.CreateSExt(srcVal, e.i64Ty) : b.CreateZExt(srcVal, e.i64Ty));
      return b.CreateCall(e.declRt(s ? "idris_rt_big_from_int_s" : "idris_rt_big_from_int_u", e.i64Ty, {e.i64Ty}), {w64});
    }
    return b.CreateFPExt(srcVal, dstLlvm);
  case CastOp::NumNarrow:
    if (srcTy.tag == TyTag::TBig)
      return trunc64(b.CreateCall(e.declRt("idris_rt_big_to_int", e.i64Ty, {e.i64Ty}, llvm::MemoryEffects::readOnly()), {srcVal}));
    return b.CreateFPTrunc(srcVal, dstLlvm);
  default: return std::unexpected("unhandled CastOp");
  }
}

Result<llvm::Value *> emitField(LlvmEmitter &e, const UOpNode &nd, llvm::Value *cell) {
  const SumLayoutInfo *si = e.layouts.findSum(nd.arg.a);
  const CtorLayout *cl = si ? si->findCtor(nd.arg.b) : nullptr;
  const FieldSlot *slot = cl ? cl->findLogicalField(nd.arg.c) : nullptr;
  if (!slot) return std::unexpected("Op::Field unknown layout for sum " + std::to_string(nd.arg.a));
  if (slot->byteSize == 0u) return e.unitVal();
  return e.decorateLoad(e.loadInv(e.lowerTy(nd.ty), cell, slot->byteOffset, std::max<uint32_t>(slot->align, 1u)), nd.ty, true);
}

Result<llvm::Value *> emitTag(LlvmEmitter &e, LlvmEmitter::FnState &fs, const UOpNode &nd, llvm::Value *cell) {
  const Ty &srcTy = fs.nodeById[nd.src[0]]->ty;
  const SumLayoutInfo *si = (srcTy.tag == TyTag::TSum) ? e.layouts.findSum(srcTy.meta) : nullptr;
  if (!si) return std::unexpected("Op::Tag unknown sumId");
  switch (si->kind) {
  case SumLayoutKind::ZeroWord: return e.ci32(0u);
  case SumLayoutKind::Single: return e.ci32(si->untaggedCtor);
  case SumLayoutKind::Niched: {
    if (si->maxCellBytes == 0u) return e.builder.CreateZExt(cell, e.i32Ty);
    if (si->firstNiche == 0u && si->nicheCount == 1u) {
      uint32_t atomId = 0u;
      for (const CtorLayout &cl : si->ctors) if (cl.isAtom) { atomId = cl.ctorId; break; }
      return e.builder.CreateSelect(e.builder.CreateICmpEQ(cell, e.nullPtr()), e.ci32(atomId), e.ci32(si->untaggedCtor));
    }
    llvm::Value *asInt = e.builder.CreatePtrToInt(cell, e.i64Ty), *tag = e.ci32(si->untaggedCtor);
    uint32_t rank = 0;
    for (const CtorLayout &cl : si->ctors)
      if (cl.isAtom)
        tag = e.builder.CreateSelect(e.builder.CreateICmpEQ(asInt, e.ci64(static_cast<uint64_t>(si->firstNiche) + rank++)),
                                     e.ci32(cl.ctorId), tag);
    return tag;
  }
  case SumLayoutKind::Tagged: {
    llvm::LoadInst *ld = e.loadInv(e.i32Ty, cell, 4u, 4u);
    if (!si->ctors.empty()) e.setRangeMd(ld, 32u, 0u, static_cast<uint64_t>(si->ctors.size()));
    return ld;
  }
  }
  return e.ci32(0u);
}

} // namespace

llvm::Value *LlvmEmitter::emitMinMax(bool isMin, const Ty &ty, llvm::Value *lhs, llvm::Value *rhs) {
  llvm::Intrinsic::ID id = isFloatTy(ty) ? (isMin ? llvm::Intrinsic::minnum : llvm::Intrinsic::maxnum)
                                         : ((ty.tag == TyTag::TInt && ty.sign == Signedness::Signed)
                                                ? (isMin ? llvm::Intrinsic::smin : llvm::Intrinsic::smax)
                                                : (isMin ? llvm::Intrinsic::umin : llvm::Intrinsic::umax));
  return builder.CreateIntrinsic(id, {lhs->getType()}, {lhs, rhs});
}

Result<llvm::Value *> LlvmEmitter::emitPureNode(FnState &fs, const UOpNode &nd) {
  auto srcsRes = materializeSrcs(fs, nd);
  if (!srcsRes) return std::unexpected(srcsRes.error());
  const auto &srcs = *srcsRes;
  switch (nd.op) {
  case Op::Const: return emitConst(*this, nd);
  case Op::Alu: return emitAlu(*this, fs, nd, srcs);
  case Op::Cast: return emitCast(*this, fs, nd, srcs[0]);
  case Op::Where: return builder.CreateSelect(srcs[0], srcs[1], srcs[2]);
  case Op::Field: return emitField(*this, nd, srcs[0]);
  case Op::Tag: return emitTag(*this, fs, nd, srcs[0]);
  case Op::ArrayIndex: {
    const Ty &arrTy = fs.nodeById[nd.src[0]]->ty;
    llvm::LoadInst *ld = loadAt(lowerTy(nd.ty), emitElemPtr(srcs[0], (srcs.size() >= 2) ? srcs.back() : ci64(0u), layouts.tySize(nd.ty), arrayHeaderBytes(arrTy)),
                                0u, std::max<uint32_t>(layouts.tyAlign(nd.ty), 1u));
    if ((nd.flags & NF_INVARIANT_LOAD) != 0) ld->setMetadata(llvm::LLVMContext::MD_invariant_group, invariantGroupMd());
    return decorateLoad(ld, nd.ty, false);
  }
  case Op::ArrayView: {
    const uint32_t eb = !nd.ty.elems.empty() ? std::max<uint32_t>(layouts.tySize(nd.ty.elems[0]), 1u) : 1u;
    return builder.CreateInBoundsGEP(eb == 1u ? static_cast<llvm::Type *>(i8Ty) : llvm::ArrayType::get(i8Ty, eb), srcs[0], (srcs.size() >= 2) ? srcs[1] : ci64(0u));
  }
  case Op::ExtCall: return emitExtCall(nd, srcs);
  default: return std::unexpected("non-pure op " + std::string(opName(nd.op)) + " at v" + std::to_string(nd.nodeId));
  }
}

} // namespace idr::ll
