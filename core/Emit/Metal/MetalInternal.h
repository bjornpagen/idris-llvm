// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal MSL type info and MetalKernelEmitter declarations for Emit/Metal/*.cpp.
#ifndef IDR_EMIT_METAL_INTERNAL_H
#define IDR_EMIT_METAL_INTERNAL_H

#include "Emit/GpuCommon.h"
#include "EmitMetal.h"

#include <initializer_list>

namespace idr::mtl {

struct MslTyInfo {
  std::string_view name, zeroLit;
  uint32_t bitWidth;
  bool isFloat, isInt, isSigned, supportsSimdIntrinsic;
};

MslTyInfo mslTyInfo(const Ty &t);
std::string mslIdentity(AcOp ac, const Ty &t);
std::string mslCombine(AcOp ac, std::string_view a, std::string_view b);
std::string_view mslSimdFn(AcOp ac);
std::string formatFloatLit(double d, const Ty &t);
std::string formatConstLit(const ConstVal &cv, const Ty &ty);
bool fnUsesF64(const FnGraph &fg);

struct MetalKernelEmitter : gpu::GpuKernelBase {
  std::string out;

  explicit MetalKernelEmitter(const GpuKernelSpec &s) : GpuKernelBase(s) {}

  void line(uint32_t indent, std::string_view text) {
    out.append(static_cast<size_t>(indent) * 2u, ' '); out.append(text); out.push_back('\n');
  }
  void lines(uint32_t indent, std::initializer_list<std::string_view> ls) { for (auto s : ls) line(indent, s); }
  std::string nameOf(UOpId id) const {
    return (id < varName.size() && !varName[id].empty()) ? varName[id] : ("v" + std::to_string(id));
  }

  void emitSignature(bool includeGridSize);
  void emitHoistedLocalAllocs();
  void bindRootParams();
  Result<std::string> emitAluExpr(const UOpNode &n);
  std::string indexExpr(UOpId arrId, std::span<const UOpId> idxs) const;
  bool emitPureNode(const UOpNode &n, uint32_t indent);
  bool emitStmtsSpan(RegionId rgnId, std::span<const UOpId> stmts, uint32_t indent) {
    return GpuKernelBase::emitStmtsSpan(
        rgnId, stmts, [&](const UOpNode &n) { return emitPureNode(n, indent); },
        [&](const UOpNode &n) { return emitStmt(n, indent); });
  }
  bool emitReduceBodyStep(RegionId bodyRgn, uint32_t indent, const std::string &accVar, AcOp ac);
  bool emitStmt(const UOpNode &n, uint32_t indent);
  bool emitRegion(RegionId rgnId, uint32_t indent, std::optional<RegionId> activeLoop);
  bool tryEmitTensorMmaKernel();
  bool tryEmitWarpReduceKernel();
  Result<std::string> run();
};

} // namespace idr::mtl

#endif // IDR_EMIT_METAL_INTERNAL_H
