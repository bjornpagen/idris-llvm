// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Apple Metal (MSL) pure expression lowering: ALU ops, casts, selects,
// array views/indexing, and dependency-ordered pure node flushing.

#include "Emit/Metal/MetalInternal.h"

#include <algorithm>
#include <utility>

namespace idr::mtl {

Result<std::string> MetalKernelEmitter::emitAluExpr(const UOpNode &n) {
  const auto aop = static_cast<AluOp>(n.arg.sub);
  auto arg = [&](size_t i) { return i < n.src.size() ? nameOf(n.src[i]) : std::string("0"); };

  enum Kind : uint8_t { kUnPfx, kUnFn, kBinOp, kBinFn };
  struct AluEntry { AluOp op; Kind kind; std::string_view sym; };
  static constexpr AluEntry kTable[] = {
      {AluOp::Neg, kUnPfx, "-"},     {AluOp::FNeg, kUnPfx, "-"},    {AluOp::BitNot, kUnPfx, "~"},  {AluOp::Not, kUnPfx, "!"},
      {AluOp::Sqrt, kUnFn, "sqrt"},  {AluOp::Sin, kUnFn, "sin"},    {AluOp::Cos, kUnFn, "cos"},    {AluOp::Tan, kUnFn, "tan"},
      {AluOp::ASin, kUnFn, "asin"},  {AluOp::ACos, kUnFn, "acos"},  {AluOp::ATan, kUnFn, "atan"},  {AluOp::Exp, kUnFn, "exp"},
      {AluOp::Log, kUnFn, "log"},    {AluOp::Floor, kUnFn, "floor"},{AluOp::Ceil, kUnFn, "ceil"},  {AluOp::Add, kBinOp, "+"},
      {AluOp::FAdd, kBinOp, "+"},    {AluOp::Sub, kBinOp, "-"},     {AluOp::FSub, kBinOp, "-"},    {AluOp::Mul, kBinOp, "*"},
      {AluOp::FMul, kBinOp, "*"},    {AluOp::UDiv, kBinOp, "/"},    {AluOp::FDiv, kBinOp, "/"},    {AluOp::URem, kBinOp, "%"},
      {AluOp::And, kBinOp, "&"},     {AluOp::Or, kBinOp, "|"},      {AluOp::Xor, kBinOp, "^"},     {AluOp::ShlS, kBinOp, "<<"},
      {AluOp::ShlU, kBinOp, "<<"},   {AluOp::ShrS, kBinOp, ">>"},   {AluOp::ShrU, kBinOp, ">>"},   {AluOp::Eq, kBinOp, "=="},
      {AluOp::FEq, kBinOp, "=="},    {AluOp::Ne, kBinOp, "!="},     {AluOp::FNe, kBinOp, "!="},    {AluOp::SLt, kBinOp, "<"},
      {AluOp::ULt, kBinOp, "<"},     {AluOp::FLt, kBinOp, "<"},     {AluOp::SLe, kBinOp, "<="},    {AluOp::ULe, kBinOp, "<="},
      {AluOp::FLe, kBinOp, "<="},    {AluOp::FPow, kBinFn, "pow"},  {AluOp::Min, kBinFn, "min"},   {AluOp::Max, kBinFn, "max"},
  };
  for (const auto &[op, kind, sym] : kTable) {
    if (aop != op) continue;
    if (kind == kUnPfx) return "(" + std::string(sym) + arg(0) + ")";
    if (kind == kUnFn) return std::string(sym) + "(" + arg(0) + ")";
    if (kind == kBinOp) return "(" + arg(0) + " " + std::string(sym) + " " + arg(1) + ")";
    return std::string(sym) + "(" + arg(0) + ", " + arg(1) + ")";
  }
  switch (aop) {
  case AluOp::Recip: return "(" + std::string(mslTyInfo(n.ty).name) + "(1.0f) / " + arg(0) + ")";
  case AluOp::MinusLeadsS: case AluOp::MinusLeadsF: return "(" + arg(0) + " < 0)";
  case AluOp::Fma:
    return n.ty.tag == TyTag::TBF16
               ? ("bfloat(fma(float(" + arg(0) + "), float(" + arg(1) + "), float(" + arg(2) + ")))")
               : ("fma(" + arg(0) + ", " + arg(1) + ", " + arg(2) + ")");
  case AluOp::EuclidDiv: {
    const std::string a = arg(0), b = arg(1);
    return "((" + a + " % " + b + " < 0) ? ((" + a + " / " + b + ") - ((" + b + " > 0) ? 1 : -1)) : (" + a + " / " + b + "))";
  }
  case AluOp::EuclidMod: {
    const std::string a = arg(0), b = arg(1);
    return "(((" + a + " % " + b + ") < 0) ? ((" + a + " % " + b + ") + ((" + b + " > 0) ? " + b + " : -" + b + ")) : (" + a + " % " + b + "))";
  }
  default: return std::unexpected("unsupported ALU op in Metal emitter");
  }
}

std::string MetalKernelEmitter::indexExpr(UOpId arrId, std::span<const UOpId> idxs) const {
  if (arrId < views.size() && views[arrId]) {
    const ArrayViewInfo &vi = *views[arrId];
    std::string off = nameOf(vi.offset);
    for (size_t k = 0; k < idxs.size() && k < vi.strides.size(); ++k) off += " + (" + nameOf(idxs[k]) + " * " + nameOf(vi.strides[k]) + ")";
    return nameOf(vi.base) + "[" + off + "]";
  }
  if (idxs.empty()) return nameOf(arrId) + "[0]";
  std::string flat = nameOf(idxs[0]);
  for (size_t k = 1; k < idxs.size(); ++k) flat = "((" + flat + ") + " + nameOf(idxs[k]) + ")";
  return nameOf(arrId) + "[" + flat + "]";
}

bool MetalKernelEmitter::emitPureNode(const UOpNode &n, uint32_t indent) {
  if (n.nodeId < emitted.size() && emitted[n.nodeId]) return true;
  const MslTyInfo info = mslTyInfo(n.ty);
  const std::string vn = "v" + std::to_string(n.nodeId);
  auto bindDecl = [&](const std::string &rhs) {
    line(indent, "const " + std::string(info.name) + " " + vn + " = " + rhs + ";");
    bindVar(n.nodeId, vn);
    return true;
  };
  switch (n.op) {
  case Op::Const:
    if (n.ty.tag == TyTag::TUnit) { bindVar(n.nodeId, "0u"); return true; }
    return bindDecl(formatConstLit(n.arg.constVal, n.ty));
  case Op::Alu: {
    auto expr = emitAluExpr(n);
    if (!expr) { error = expr.error(); return false; }
    return bindDecl(*expr);
  }
  case Op::Cast: {
    if (n.src.empty()) { error = "cast missing operand"; return false; }
    const UOpNode *sNd = fg.findNode(n.src[0]);
    const bool bit = static_cast<CastOp>(n.arg.sub) == CastOp::Bitcast && sNd && mslTyInfo(sNd->ty).bitWidth == info.bitWidth;
    return bindDecl(std::string(bit ? "as_type<" : "static_cast<") + std::string(info.name) + ">(" + nameOf(n.src[0]) + ")");
  }
  case Op::Where:
    if (n.src.size() != 3u) { error = "where expects 3 operands"; return false; }
    return bindDecl("select(" + nameOf(n.src[2]) + ", " + nameOf(n.src[1]) + ", " + nameOf(n.src[0]) + ")");
  case Op::ArrayView: {
    const uint32_t rk = n.arg.a;
    if (n.src.size() < 2u + static_cast<size_t>(rk) * 2u) { error = "array_view operand mismatch"; return false; }
    ArrayViewInfo vi{n.src[0], n.src[1], {}};
    for (uint32_t k = 0; k < rk; ++k) vi.strides.push_back(n.src[2u + rk + k]);
    if (n.nodeId < views.size()) views[n.nodeId] = std::move(vi);
    bindVar(n.nodeId, nameOf(n.src[0]));
    return true;
  }
  case Op::ArrayIndex:
    if (n.src.size() < 2u) { error = "array_index missing operands"; return false; }
    return bindDecl(indexExpr(n.src[0], std::span<const UOpId>(n.src.data() + 1, n.src.size() - 1u)));
  default: error = "unsupported pure op in Metal kernel: " + std::string(opName(n.op)); return false;
  }
}

bool MetalKernelEmitter::flushReadyPures(RegionId rgnId, uint32_t indent) {
  for (bool progress = true; progress;) {
    progress = false;
    for (const UOpNode &n : fg.nodes) {
      if (n.home != rgnId || opRole(n.op) != OpRole::RolePure) continue;
      if ((n.nodeId < emitted.size() && emitted[n.nodeId]) || (n.nodeId < anchored.size() && anchored[n.nodeId])) continue;
      if (std::all_of(n.src.begin(), n.src.end(), [&](UOpId s) { return s < emitted.size() && emitted[s]; })) {
        if (!emitPureNode(n, indent)) return false;
        progress = true;
      }
    }
  }
  return true;
}

} // namespace idr::mtl
