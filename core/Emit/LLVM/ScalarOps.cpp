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

} // namespace

Result<llvm::Value *> LlvmEmitter::emitPureNode(FnState &fs, const UOpNode &nd) {
  auto srcsRes = materializeSrcs(fs, nd);
  if (!srcsRes) return std::unexpected(srcsRes.error());
  const auto &srcs = *srcsRes;
  switch (nd.op) {
  case Op::Const: return emitConst(nd);
  case Op::Alu: return emitAlu(fs, nd, srcs);
  case Op::Cast: return emitCast(fs, nd, srcs[0]);
  case Op::Where: return builder.CreateSelect(srcs[0], srcs[1], srcs[2]);
  case Op::Field: return emitField(nd, srcs[0]);
  case Op::Tag: return emitTag(fs, nd, srcs[0]);
  case Op::ArrayIndex: return emitArrayIndex(fs, nd, srcs);
  case Op::ArrayView: return emitArrayView(nd, srcs);
  case Op::ExtCall: return emitExtCall(nd, srcs);
  default: return std::unexpected("non-pure op " + std::string(opName(nd.op)) + " at v" + std::to_string(nd.nodeId));
  }
}

Result<llvm::Value *> LlvmEmitter::emitConst(const UOpNode &nd) {
  const ConstVal &cv = nd.arg.constVal;
  switch (cv.tag) {
  case ConstTag::Unit: return unitVal();
  case ConstTag::Bool: return llvm::ConstantInt::get(i1Ty, cv.boolVal ? 1u : 0u);
  case ConstTag::Bits: return makeMaskedIntConst(llvm::cast<llvm::IntegerType>(lowerTy(nd.ty)), cv.intVal.toUInt64());
  case ConstTag::F64: return emitFloatConst(nd.ty, cv.f64Bits);
  case ConstTag::Char: return ci32(cv.charVal);
  case ConstTag::Big: return emitBigIntConst(cv.intVal);
  case ConstTag::Str: return internStrConstant(cv.strVal);
  case ConstTag::Atom: return emitAtomConstant(cv.sumId, cv.ctorId);
  case ConstTag::EmptyBuilder: return llvm::ConstantAggregateZero::get(builderTy);
  case ConstTag::NullToken: return nullPtr();
  }
  return unitVal();
}

llvm::Value *LlvmEmitter::emitFloatConst(const Ty &ty, uint64_t bits) {
  if (ty.tag == TyTag::TF64)
    return llvm::ConstantFP::get(ctx, llvm::APFloat(llvm::APFloat::IEEEdouble(), llvm::APInt(64, bits)));
  const unsigned bw = (ty.tag == TyTag::TF32) ? 32u : 16u;
  const llvm::fltSemantics &sem = (ty.tag == TyTag::TF32) ? llvm::APFloat::IEEEsingle()
                                  : (ty.tag == TyTag::TF16) ? llvm::APFloat::IEEEhalf()
                                                            : llvm::APFloat::BFloat();
  if ((bits >> bw) != 0u) {
    llvm::APFloat ap(llvm::APFloat::IEEEdouble(), llvm::APInt(64, bits));
    bool loses = false;
    ap.convert(sem, llvm::APFloat::rmNearestTiesToEven, &loses);
    return llvm::ConstantFP::get(ctx, ap);
  }
  return llvm::ConstantFP::get(ctx, llvm::APFloat(sem, llvm::APInt(bw, bits)));
}

llvm::Value *LlvmEmitter::emitTotalShift(llvm::Value *a, llvm::Value *places, bool left, bool isSigned) {
  llvm::Type *ty = a->getType();
  unsigned bits = ty->getIntegerBitWidth();
  llvm::Value *huge = builder.CreateICmpUGE(places, llvm::ConstantInt::get(ty, bits));
  llvm::Value *masked = builder.CreateAnd(places, llvm::ConstantInt::get(ty, bits - 1u));
  if (left) return builder.CreateSelect(huge, llvm::ConstantInt::get(ty, 0u), builder.CreateShl(a, masked));
  if (isSigned)
    return builder.CreateSelect(huge, builder.CreateAShr(a, llvm::ConstantInt::get(ty, bits - 1u)),
                                builder.CreateAShr(a, masked));
  return builder.CreateSelect(huge, llvm::ConstantInt::get(ty, 0u), builder.CreateLShr(a, masked));
}

llvm::Value *LlvmEmitter::emitEuclid(llvm::Value *a, llvm::Value *b, bool isMod) {
  llvm::Type *ty = a->getType();
  llvm::Value *zero = llvm::ConstantInt::get(ty, 0u), *one = llvm::ConstantInt::get(ty, 1u);
  llvm::Value *intMin = llvm::ConstantInt::get(ctx, llvm::APInt::getSignedMinValue(ty->getIntegerBitWidth()));
  llvm::Value *ovf = builder.CreateAnd(builder.CreateICmpEQ(a, intMin),
                                       builder.CreateICmpEQ(b, llvm::ConstantInt::getSigned(ty, -1)));
  llvm::Value *safeDiv = builder.CreateSelect(ovf, one, b);
  llvm::Value *q = builder.CreateSDiv(a, safeDiv), *r = builder.CreateSRem(a, safeDiv);
  llvm::Value *negRem = builder.CreateICmpSLT(r, zero), *posDiv = builder.CreateICmpSGT(safeDiv, zero);
  return isMod
             ? builder.CreateSelect(negRem, builder.CreateSelect(posDiv, builder.CreateAdd(r, safeDiv),
                                                                 builder.CreateSub(r, safeDiv)), r)
             : builder.CreateSelect(negRem, builder.CreateSelect(posDiv, builder.CreateSub(q, one),
                                                                 builder.CreateAdd(q, one)), q);
}

llvm::Value *LlvmEmitter::emitMinMax(bool isMin, const Ty &ty, llvm::Value *lhs, llvm::Value *rhs) {
  llvm::Intrinsic::ID id = isFloatTy(ty)
                               ? (isMin ? llvm::Intrinsic::minnum : llvm::Intrinsic::maxnum)
                               : ((ty.tag == TyTag::TInt && ty.sign == Signedness::Signed)
                                      ? (isMin ? llvm::Intrinsic::smin : llvm::Intrinsic::smax)
                                      : (isMin ? llvm::Intrinsic::umin : llvm::Intrinsic::umax));
  return builder.CreateIntrinsic(id, {lhs->getType()}, {lhs, rhs});
}

Result<llvm::Value *> LlvmEmitter::emitAlu(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const AluOp op = static_cast<AluOp>(nd.arg.sub);
  for (auto [k, id] : kUnaryIntr) if (k == op) return builder.CreateIntrinsic(id, {srcs[0]->getType()}, {srcs[0]});
  for (auto [k, opc] : kBinOps) if (k == op) return builder.CreateBinOp(opc, srcs[0], srcs[1]);
  for (auto [k, p] : kICmpOps) if (k == op) return builder.CreateICmp(p, srcs[0], srcs[1]);
  for (auto [k, p] : kFCmpOps) if (k == op) return builder.CreateFCmp(p, srcs[0], srcs[1]);
  switch (op) {
  case AluOp::Neg: return builder.CreateNeg(srcs[0]);
  case AluOp::BitNot: return builder.CreateNot(srcs[0]);
  case AluOp::Not: return builder.CreateXor(srcs[0], llvm::ConstantInt::getTrue(ctx));
  case AluOp::FNeg: return builder.CreateFNeg(srcs[0]);
  case AluOp::Recip: return builder.CreateFDiv(llvm::ConstantFP::get(srcs[0]->getType(), 1.0), srcs[0]);
  case AluOp::ToCharS:
  case AluOp::ToCharU: {
    llvm::Value *w = (op == AluOp::ToCharS) ? builder.CreateSExt(srcs[0], i64Ty) : builder.CreateZExt(srcs[0], i64Ty);
    llvm::Value *ok = builder.CreateOr(
        builder.CreateICmpULE(w, ci64(0xD7FFu)),
        builder.CreateAnd(builder.CreateICmpUGE(w, ci64(0xE000u)), builder.CreateICmpULE(w, ci64(0x10FFFFu))));
    return builder.CreateSelect(ok, builder.CreateTrunc(w, i32Ty), ci32(0u));
  }
  case AluOp::MinusLeadsS: {
    const Ty &st = fs.nodeById[nd.src[0]]->ty;
    return (st.tag == TyTag::TInt && st.sign == Signedness::Unsigned)
               ? static_cast<llvm::Value *>(llvm::ConstantInt::getFalse(ctx))
               : builder.CreateICmpSLT(srcs[0], llvm::ConstantInt::get(srcs[0]->getType(), 0u));
  }
  case AluOp::MinusLeadsF: {
    llvm::Type *it = llvm::IntegerType::get(ctx, static_cast<unsigned>(srcs[0]->getType()->getPrimitiveSizeInBits()));
    return builder.CreateAnd(builder.CreateICmpSLT(builder.CreateBitCast(srcs[0], it), llvm::ConstantInt::get(it, 0u)),
                             builder.CreateFCmpORD(srcs[0], srcs[0]));
  }
  case AluOp::EuclidDiv: return emitEuclid(srcs[0], srcs[1], false);
  case AluOp::EuclidMod: return emitEuclid(srcs[0], srcs[1], true);
  case AluOp::FPow: return builder.CreateIntrinsic(llvm::Intrinsic::pow, {srcs[0]->getType()}, {srcs[0], srcs[1]});
  case AluOp::ShlU: return emitTotalShift(srcs[0], srcs[1], true, false);
  case AluOp::ShrU: return emitTotalShift(srcs[0], srcs[1], false, false);
  case AluOp::ShlS:
  case AluOp::ShrS: {
    llvm::Value *zero = llvm::ConstantInt::get(srcs[1]->getType(), 0u);
    llvm::Value *turned = builder.CreateICmpSLT(srcs[1], zero);
    llvm::Value *places = builder.CreateSelect(turned, builder.CreateSub(zero, srcs[1]), srcs[1]);
    llvm::Value *l = emitTotalShift(srcs[0], places, true, true), *r = emitTotalShift(srcs[0], places, false, true);
    return builder.CreateSelect(turned, (op == AluOp::ShlS) ? r : l, (op == AluOp::ShlS) ? l : r);
  }
  case AluOp::Min: return emitMinMax(true, nd.ty, srcs[0], srcs[1]);
  case AluOp::Max: return emitMinMax(false, nd.ty, srcs[0], srcs[1]);
  case AluOp::Fma: return builder.CreateIntrinsic(llvm::Intrinsic::fma, {srcs[0]->getType()}, {srcs[0], srcs[1], srcs[2]});
  default: return std::unexpected("unhandled AluOp");
  }
}

Result<llvm::Value *> LlvmEmitter::emitCast(FnState &fs, const UOpNode &nd, llvm::Value *srcVal) {
  const CastOp cop = static_cast<CastOp>(nd.arg.sub);
  const Ty &srcTy = fs.nodeById[nd.src[0]]->ty;
  llvm::Type *dstLlvm = lowerTy(nd.ty);
  for (auto [k, opc] : kDirectCasts) if (k == cop) return builder.CreateCast(opc, srcVal, dstLlvm);
  auto trunc64 = [&](llvm::Value *v64) { return (dstLlvm == i64Ty) ? v64 : builder.CreateTrunc(v64, dstLlvm); };
  switch (cop) {
  case CastOp::FPToSI:
  case CastOp::FPToUI:
    if (srcTy.tag == TyTag::TF64)
      return trunc64(builder.CreateCall(declRt("idris_rt_to_int", i64Ty, {f64Ty}, llvm::MemoryEffects::none()), {srcVal}));
    return (cop == CastOp::FPToSI) ? builder.CreateFPToSI(srcVal, dstLlvm) : builder.CreateFPToUI(srcVal, dstLlvm);
  case CastOp::NumWiden:
    if (nd.ty.tag == TyTag::TBig) {
      bool s = (srcTy.sign == Signedness::Signed);
      llvm::Value *w64 = (srcVal->getType() == i64Ty) ? srcVal
                         : (s ? builder.CreateSExt(srcVal, i64Ty) : builder.CreateZExt(srcVal, i64Ty));
      return builder.CreateCall(declRt(s ? "idris_rt_big_from_int_s" : "idris_rt_big_from_int_u", i64Ty, {i64Ty}), {w64});
    }
    return builder.CreateFPExt(srcVal, dstLlvm);
  case CastOp::NumNarrow:
    if (srcTy.tag == TyTag::TBig)
      return trunc64(builder.CreateCall(declRt("idris_rt_big_to_int", i64Ty, {i64Ty}, llvm::MemoryEffects::readOnly()), {srcVal}));
    return builder.CreateFPTrunc(srcVal, dstLlvm);
  default: return std::unexpected("unhandled CastOp");
  }
}

Result<llvm::Value *> LlvmEmitter::emitField(const UOpNode &nd, llvm::Value *cell) {
  const SumLayoutInfo *si = layouts.findSum(nd.arg.a);
  const CtorLayout *cl = si ? si->findCtor(nd.arg.b) : nullptr;
  const FieldSlot *slot = cl ? cl->findLogicalField(nd.arg.c) : nullptr;
  if (!slot) return std::unexpected("Op::Field unknown layout for sum " + std::to_string(nd.arg.a));
  if (slot->byteSize == 0u) return unitVal();
  llvm::LoadInst *ld = loadAt(lowerTy(nd.ty), cell, slot->byteOffset, std::max<uint32_t>(slot->align, 1u));
  ld->setMetadata(llvm::LLVMContext::MD_invariant_group, invariantGroupMd());
  return ld;
}

Result<llvm::Value *> LlvmEmitter::emitTag(FnState &fs, const UOpNode &nd, llvm::Value *cell) {
  const Ty &srcTy = fs.nodeById[nd.src[0]]->ty;
  const SumLayoutInfo *si = (srcTy.tag == TyTag::TSum) ? layouts.findSum(srcTy.meta) : nullptr;
  if (!si) return std::unexpected("Op::Tag unknown sumId");
  switch (si->kind) {
  case SumLayoutKind::ZeroWord: return ci32(0u);
  case SumLayoutKind::Single: return ci32(si->untaggedCtor);
  case SumLayoutKind::Niched: {
    llvm::Value *asInt = builder.CreatePtrToInt(cell, i64Ty);
    if (si->maxCellBytes == 0u) return builder.CreateTrunc(asInt, i32Ty);
    llvm::Value *tag = ci32(si->untaggedCtor);
    uint32_t rank = 0;
    for (const CtorLayout &cl : si->ctors)
      if (cl.isAtom)
        tag = builder.CreateSelect(builder.CreateICmpEQ(asInt, ci64(static_cast<uint64_t>(si->firstNiche) + rank++)),
                                   ci32(cl.ctorId), tag);
    return tag;
  }
  case SumLayoutKind::Tagged: {
    llvm::LoadInst *ld = loadAt(i32Ty, cell, 4u, 4u);
    ld->setMetadata(llvm::LLVMContext::MD_invariant_group, invariantGroupMd());
    return ld;
  }
  }
  return ci32(0u);
}

Result<llvm::Value *> LlvmEmitter::emitArrayIndex(FnState &fs, const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  const Ty &arrTy = fs.nodeById[nd.src[0]]->ty;
  llvm::LoadInst *ld = builder.CreateLoad(
      lowerTy(nd.ty), emitElemPtr(srcs[0], (srcs.size() >= 2) ? srcs.back() : ci64(0u), layouts.tySize(nd.ty), arrayHeaderBytes(arrTy)));
  ld->setAlignment(llvm::Align(std::max<uint32_t>(layouts.tyAlign(nd.ty), 1u)));
  if ((nd.flags & NF_INVARIANT_LOAD) != 0) ld->setMetadata(llvm::LLVMContext::MD_invariant_group, invariantGroupMd());
  return ld;
}

Result<llvm::Value *> LlvmEmitter::emitArrayView(const UOpNode &nd, llvm::ArrayRef<llvm::Value *> srcs) {
  uint32_t eb = !nd.ty.elems.empty() ? std::max<uint32_t>(layouts.tySize(nd.ty.elems[0]), 1u) : 1u;
  return builder.CreateInBoundsGEP(i8Ty, srcs[0], builder.CreateMul((srcs.size() >= 2) ? srcs[1] : ci64(0u), ci64(eb)));
}

} // namespace idr::ll
