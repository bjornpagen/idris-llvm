// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal MSL type info and MetalKernelEmitter declarations for Emit/Metal/*.cpp.
#ifndef IDR_EMIT_METAL_INTERNAL_H
#define IDR_EMIT_METAL_INTERNAL_H

#include "EmitMetal.h"

#include <cstdint>
#include <initializer_list>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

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
uint32_t maxNodeId(const FnGraph &fg);
std::optional<int64_t> constInt64(const FnGraph &fg, UOpId id);
uint32_t rangeDepth(const FnGraph &fg, RegionId cur);
bool fnUsesF64(const FnGraph &fg);

struct ArrayViewInfo { UOpId base = kNoUOp, offset = kNoUOp; std::vector<UOpId> strides; };

struct MetalKernelEmitter {
  const GpuKernelSpec &spec;
  const FnGraph &fg;
  bool hasImplicitOutBuf = false, use2DCoords = false;
  uint32_t globalAxisIdx = 0, localAxisIdx = 0;
  std::string out;
  std::vector<std::string> varName;
  std::vector<bool> emitted, anchored;
  std::vector<std::optional<ArrayViewInfo>> views;
  std::vector<RegionId> pendingJoins;
  std::optional<std::string> error;

  explicit MetalKernelEmitter(const GpuKernelSpec &s);

  void line(uint32_t indent, std::string_view text);
  void lines(uint32_t indent, std::initializer_list<std::string_view> ls) { for (auto s : ls) line(indent, s); }
  std::string nameOf(UOpId id) const { return (id < varName.size() && !varName[id].empty()) ? varName[id] : ("v" + std::to_string(id)); }
  void bindVar(UOpId id, std::string nm) { if (id < varName.size()) { varName[id] = std::move(nm); emitted[id] = true; } }
  void emitSignature(bool includeGridSize);
  void emitHoistedLocalAllocs();
  void bindRootParams();
  Result<std::string> emitAluExpr(const UOpNode &n);
  std::string indexExpr(UOpId arrId, std::span<const UOpId> idxs) const;
  bool emitPureNode(const UOpNode &n, uint32_t indent);
  bool flushReadyPures(RegionId rgnId, uint32_t indent);
  bool emitStmtsSpan(RegionId rgnId, std::span<const UOpId> stmts, uint32_t indent);
  bool emitReduceBodyStep(RegionId bodyRgn, uint32_t indent, const std::string &accVar, AcOp ac);
  bool emitStmt(const UOpNode &n, uint32_t indent);
  bool emitRegion(RegionId rgnId, uint32_t indent, std::optional<RegionId> activeLoop);
  bool tryEmitTensorMmaKernel();
  bool tryEmitWarpReduceKernel();
  Result<std::string> run();
};

} // namespace idr::mtl

#endif // IDR_EMIT_METAL_INTERNAL_H
