// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// PTX ISA 8.0 pure scalar ALU, cast, select, and array-index lowering.

#include "Emit/PTX/PtxInternal.h"

#include <algorithm>
#include <bit>

namespace idr::ptx {

bool PtxKernelEmitter::emitAlu(const UOpNode &n) {
  const auto aop = static_cast<AluOp>(n.arg.sub);
  const PtxTyInfo ri = ptxTyInfo(n.ty);
  const std::string dst = regs.alloc(ri.rc);
  auto sr = [&](size_t i) { return i < n.src.size() ? reg(n.src[i]) : std::string("%r0"); };
  const UOpNode *s0Nd = n.src.empty() ? nullptr : fg.findNode(n.src[0]);
  const PtxTyInfo s0 = s0Nd ? ptxTyInfo(s0Nd->ty) : ri;
  const std::string aty(ri.arithTy), bty = ri.is64 ? ".b64" : ".b32";

  enum K : uint8_t { UnAt, UnAt2, UnBit, UnPrd, BinAt, BinBit, BinS, BinU, CmpS0, CmpS, CmpU };
  struct AluDesc { AluOp op; K kind; const char *mn; };
  static constexpr AluDesc kTable[] = {
      {AluOp::Neg, UnAt, "neg"},      {AluOp::FNeg, UnAt, "neg"},     {AluOp::Sqrt, UnAt, "sqrt.rn"},  {AluOp::Recip, UnAt, "rcp.rn"},
      {AluOp::ASin, UnAt, "mov"},     {AluOp::ACos, UnAt, "mov"},     {AluOp::ATan, UnAt, "mov"},      {AluOp::Floor, UnAt2, "cvt.rmi"},
      {AluOp::Ceil, UnAt2, "cvt.rpi"},{AluOp::BitNot, UnBit, "not"},  {AluOp::Not, UnPrd, "not.pred"}, {AluOp::Add, BinAt, "add"},
      {AluOp::Sub, BinAt, "sub"},     {AluOp::Mul, BinAt, "mul.lo"},  {AluOp::UDiv, BinAt, "div"},     {AluOp::URem, BinAt, "rem"},
      {AluOp::FAdd, BinAt, "add.rn"}, {AluOp::FSub, BinAt, "sub.rn"}, {AluOp::FMul, BinAt, "mul.rn"},  {AluOp::FDiv, BinAt, "div.rn"},
      {AluOp::Min, BinAt, "min"},     {AluOp::Max, BinAt, "max"},     {AluOp::And, BinBit, "and"},     {AluOp::Or, BinBit, "or"},
      {AluOp::Xor, BinBit, "xor"},    {AluOp::ShlS, BinBit, "shl"},   {AluOp::ShlU, BinBit, "shl"},    {AluOp::ShrS, BinS, "shr"},
      {AluOp::ShrU, BinU, "shr"},     {AluOp::Eq, CmpS0, "setp.eq"},  {AluOp::FEq, CmpS0, "setp.eq"},  {AluOp::Ne, CmpS0, "setp.ne"},
      {AluOp::FNe, CmpS0, "setp.ne"}, {AluOp::FLt, CmpS0, "setp.lt"}, {AluOp::FLe, CmpS0, "setp.le"},  {AluOp::SLt, CmpS, "setp.lt"},
      {AluOp::SLe, CmpS, "setp.le"},  {AluOp::ULt, CmpU, "setp.lo"},  {AluOp::ULe, CmpU, "setp.ls"},
  };
  for (const auto &[op, kind, mn] : kTable) {
    if (aop != op) continue;
    const std::string sfx = kind == UnAt || kind == BinAt ? aty : kind == UnAt2 ? (aty + aty)
                            : kind == UnBit || kind == BinBit ? bty : kind == BinS ? (ri.is64 ? ".s64" : ".s32")
                            : kind == BinU ? (ri.is64 ? ".u64" : ".u32") : kind == CmpS0 ? std::string(s0.arithTy)
                            : kind == CmpS ? (s0.is64 ? ".s64" : ".s32") : kind == CmpU ? (s0.is64 ? ".u64" : ".u32") : "";
    insn(std::string(mn) + sfx + " " + dst + ", " + sr(0) + (kind <= UnPrd ? ";" : (", " + sr(1) + ";")));
    bind(n.nodeId, dst);
    return true;
  }

  switch (aop) {
  case AluOp::Fma: insn("fma.rn" + aty + " " + dst + ", " + sr(0) + ", " + sr(1) + ", " + sr(2) + ";"); break;
  case AluOp::MinusLeadsS: case AluOp::MinusLeadsF:
    insn("setp.lt" + std::string(s0.arithTy) + " " + dst + ", " + sr(0) + ", " +
         (s0.isFloat ? (s0.is64 ? hexF64(0.0) : hexF32(0.0f)) : "0") + ";");
    break;
  case AluOp::Sin: case AluOp::Cos: case AluOp::Tan: case AluOp::Exp: case AluOp::Log: case AluOp::FPow: {
    const std::string f0 = ri.is64 ? regs.rF32() : sr(0), fOut = ri.is64 ? regs.rF32() : dst;
    if (ri.is64) insn("cvt.rn.f32.f64 " + f0 + ", " + sr(0) + ";");
    if (aop == AluOp::Sin || aop == AluOp::Cos) insn(std::string(aop == AluOp::Sin ? "sin" : "cos") + ".approx.f32 " + fOut + ", " + f0 + ";");
    else if (aop == AluOp::Tan) {
      const std::string sn = regs.rF32(), cs = regs.rF32();
      insn("sin.approx.f32 " + sn + ", " + f0 + ";"); insn("cos.approx.f32 " + cs + ", " + f0 + ";");
      insn("div.rn.f32 " + fOut + ", " + sn + ", " + cs + ";");
    } else if (aop == AluOp::Exp) {
      const std::string sc = regs.rF32();
      insn("mul.rn.f32 " + sc + ", " + f0 + ", " + hexF32(1.44269504f) + ";"); insn("ex2.approx.f32 " + fOut + ", " + sc + ";");
    } else if (aop == AluOp::Log) {
      const std::string lg = regs.rF32();
      insn("lg2.approx.f32 " + lg + ", " + f0 + ";"); insn("mul.rn.f32 " + fOut + ", " + lg + ", " + hexF32(0.69314718f) + ";");
    } else {
      const std::string f1 = ri.is64 ? regs.rF32() : sr(1), lg = regs.rF32(), pr = regs.rF32();
      if (ri.is64) insn("cvt.rn.f32.f64 " + f1 + ", " + sr(1) + ";");
      insn("lg2.approx.f32 " + lg + ", " + f0 + ";"); insn("mul.rn.f32 " + pr + ", " + f1 + ", " + lg + ";");
      insn("ex2.approx.f32 " + fOut + ", " + pr + ";");
    }
    if (ri.is64) insn("cvt.f64.f32 " + dst + ", " + fOut + ";");
    break;
  }
  case AluOp::EuclidDiv: case AluOp::EuclidMod: {
    const std::string r = regs.alloc(ri.rc), nr = regs.rP(), adj = regs.alloc(ri.rc);
    insn("rem" + aty + " " + r + ", " + sr(0) + ", " + sr(1) + ";");
    insn("setp.lt" + aty + " " + nr + ", " + r + ", 0;");
    if (aop == AluOp::EuclidDiv) {
      const std::string q = regs.alloc(ri.rc), pb = regs.rP(), st = regs.alloc(ri.rc);
      insn("div" + aty + " " + q + ", " + sr(0) + ", " + sr(1) + ";");
      insn("setp.gt" + aty + " " + pb + ", " + sr(1) + ", 0;");
      insn("selp" + aty + " " + st + ", -1, 1, " + pb + ";");
      insn("add" + aty + " " + adj + ", " + q + ", " + st + ";");
      insn("selp" + aty + " " + dst + ", " + adj + ", " + q + ", " + nr + ";");
    } else {
      const std::string ab = regs.alloc(ri.rc);
      insn("abs" + aty + " " + ab + ", " + sr(1) + ";");
      insn("add" + aty + " " + adj + ", " + r + ", " + ab + ";");
      insn("selp" + aty + " " + dst + ", " + adj + ", " + r + ", " + nr + ";");
    }
    break;
  }
  default: error = "unsupported ALU op in PTX kernel"; return false;
  }
  bind(n.nodeId, dst);
  return true;
}

bool PtxKernelEmitter::emitPureNode(const UOpNode &n) {
  if (n.nodeId < emitted.size() && emitted[n.nodeId]) return true;
  switch (n.op) {
  case Op::Const: {
    const PtxTyInfo i = ptxTyInfo(n.ty);
    const std::string dst = regs.alloc(i.rc);
    const ConstVal &cv = n.arg.constVal;
    if (cv.tag == ConstTag::Bool) insn("setp.ne.u32 " + dst + ", " + std::string(cv.boolVal ? "1" : "0") + ", 0;");
    else if (cv.tag == ConstTag::F64) {
      const double d = std::bit_cast<double>(cv.f64Bits);
      mov(i.arithTy, dst, i.is64 ? hexF64(d) : hexF32(static_cast<float>(d)));
    } else if (cv.tag == ConstTag::Bits) {
      mov(i.arithTy, dst, i.isSigned ? std::to_string(cv.intVal.toInt64()) : std::to_string(cv.intVal.toUInt64()));
    } else mov(".u32", dst, "0");
    bind(n.nodeId, dst);
    return true;
  }
  case Op::Alu: return emitAlu(n);
  case Op::Cast: {
    if (n.src.empty()) { error = "cast missing operand"; return false; }
    const auto cop = static_cast<CastOp>(n.arg.sub);
    const UOpNode *sNd = fg.findNode(n.src[0]);
    const PtxTyInfo si = sNd ? ptxTyInfo(sNd->ty) : ptxTyInfo(Ty::i64()), di = ptxTyInfo(n.ty);
    const std::string dst = regs.alloc(di.rc), s = reg(n.src[0]), dt(di.arithTy), st(si.arithTy);
    if (cop == CastOp::Bitcast) mov(di.is64 ? ".b64" : ".b32", dst, s);
    else if (cop == CastOp::ZExt) insn("cvt.u64.u32 " + dst + ", " + s + ";");
    else if (cop == CastOp::SExt) insn("cvt.s64.s32 " + dst + ", " + s + ";");
    else if (cop == CastOp::SIToFP || cop == CastOp::UIToFP) insn("cvt.rn" + dt + st + " " + dst + ", " + s + ";");
    else if (cop == CastOp::FPToSI || cop == CastOp::FPToUI) insn("cvt.rzi" + dt + st + " " + dst + ", " + s + ";");
    else if (si.arithTy == di.arithTy) mov(dt, dst, s);
    else insn("cvt" + std::string((cop == CastOp::NumNarrow && di.isFloat) ? ".rn" : "") + dt + st + " " + dst + ", " + s + ";");
    bind(n.nodeId, dst);
    return true;
  }
  case Op::Where: {
    if (n.src.size() != 3u) { error = "where expects 3 operands"; return false; }
    const PtxTyInfo i = ptxTyInfo(n.ty);
    const std::string dst = regs.alloc(i.rc);
    if (i.rc == PtxRegClass::Pred) {
      const std::string t1 = regs.rP(), t2 = regs.rP(), nc = regs.rP();
      insn("and.pred " + t1 + ", " + reg(n.src[0]) + ", " + reg(n.src[1]) + ";");
      insn("not.pred " + nc + ", " + reg(n.src[0]) + ";");
      insn("and.pred " + t2 + ", " + nc + ", " + reg(n.src[2]) + ";");
      insn("or.pred " + dst + ", " + t1 + ", " + t2 + ";");
    } else insn("selp" + (i.isFloat ? std::string(i.arithTy) : (i.is64 ? ".b64" : ".b32")) + " " + dst +
                ", " + reg(n.src[1]) + ", " + reg(n.src[2]) + ", " + reg(n.src[0]) + ";");
    bind(n.nodeId, dst);
    return true;
  }
  case Op::ArrayView: {
    const uint32_t rk = n.arg.a;
    if (n.src.size() < 2u + static_cast<size_t>(rk) * 2u) { error = "array_view mismatch"; return false; }
    PtxArrayViewInfo vi{n.src[0], n.src[1], {}};
    for (uint32_t k = 0; k < rk; ++k) vi.strides.push_back(n.src[2u + rk + k]);
    if (n.nodeId < views.size()) views[n.nodeId] = std::move(vi);
    bind(n.nodeId, reg(n.src[0]));
    return true;
  }
  case Op::ArrayIndex: {
    if (n.src.size() < 2u) { error = "array_index missing operands"; return false; }
    const UOpId arrId = n.src[0];
    std::string idxR = reg(n.src[1]);
    if (arrId < views.size() && views[arrId]) {
      const PtxArrayViewInfo &vi = *views[arrId];
      idxR = regs.r64(); mov(".s64", idxR, reg(vi.offset));
      for (size_t k = 0; k + 1u < n.src.size() && k < vi.strides.size(); ++k) {
        const std::string pr = regs.r64();
        insn("mul.lo.s64 " + pr + ", " + reg(n.src[1u + k]) + ", " + reg(vi.strides[k]) + ";");
        insn("add.s64 " + idxR + ", " + idxR + ", " + pr + ";");
      }
    }
    bool sh = false;
    const std::string addr = emitElemAddr(arrId, idxR, ptxTyInfo(n.ty).elemBytes, sh);
    bind(n.nodeId, emitLoadVal(n.ty, addr, sh ? ".shared" : ".global"));
    return true;
  }
  default: error = "unsupported pure op in PTX kernel: " + std::string(opName(n.op)); return false;
  }
}

bool PtxKernelEmitter::flushReadyPures(RegionId rgnId) {
  for (bool progress = true; progress;) {
    progress = false;
    for (const UOpNode &n : fg.nodes) {
      if (n.home != rgnId || opRole(n.op) != OpRole::RolePure) continue;
      if ((n.nodeId < emitted.size() && emitted[n.nodeId]) || (n.nodeId < anchored.size() && anchored[n.nodeId])) continue;
      if (std::all_of(n.src.begin(), n.src.end(), [&](UOpId s) { return s < emitted.size() && emitted[s]; })) {
        if (!emitPureNode(n)) return false;
        progress = true;
      }
    }
  }
  return true;
}

} // namespace idr::ptx
