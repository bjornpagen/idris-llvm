// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal PTX register bank, type info, and PtxKernelEmitter declarations for Emit/PTX/*.cpp.
#ifndef IDR_EMIT_PTX_INTERNAL_H
#define IDR_EMIT_PTX_INTERNAL_H

#include "EmitPTX.h"

#include <cstdint>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace idr::ptx {

enum class PtxRegClass : uint8_t { Pred = 0, S32 = 1, S64 = 2, F32 = 3, F64 = 4, B32 = 5 };

struct PtxTyInfo {
  std::string_view memTy, arithTy;
  PtxRegClass rc;
  uint32_t elemBytes;
  bool isFloat, isSigned, is64;
};

struct PtxRegBank {
  uint32_t cnt[6] = {};
  std::string alloc(PtxRegClass c);
  std::string rP() { return alloc(PtxRegClass::Pred); }
  std::string r32() { return alloc(PtxRegClass::S32); }
  std::string r64() { return alloc(PtxRegClass::S64); }
  std::string rF32() { return alloc(PtxRegClass::F32); }
  std::string rB32() { return alloc(PtxRegClass::B32); }
  std::string decls() const;
};

PtxTyInfo ptxTyInfo(const Ty &t);
PtxTyInfo ptxElemInfo(const Ty &t);
std::string hexF32(float f);
std::string hexF64(double d);
std::string ptxIdentityLit(AcOp ac, const Ty &t);
uint32_t maxNodeId(const FnGraph &fg);
std::optional<int64_t> constInt64(const FnGraph &fg, UOpId id);
uint32_t rangeDepth(const FnGraph &fg, RegionId cur);

struct PtxArrayViewInfo { UOpId base = kNoUOp, offset = kNoUOp; std::vector<UOpId> strides; };

struct PtxKernelEmitter {
  const GpuKernelSpec &spec;
  const FnGraph &fg;
  bool hasImplicitOut = false, use2D = false;
  uint32_t globalAxisIdx = 0, localAxisIdx = 0, lblIdx = 0;
  PtxRegBank regs;
  std::string sharedDecls, body, outBufReg;
  std::vector<std::string> regOf;
  std::vector<bool> emitted, anchored, sharedBuf;
  std::vector<std::optional<PtxArrayViewInfo>> views;
  std::vector<RegionId> pendingJoins;
  std::optional<std::string> error;

  explicit PtxKernelEmitter(const GpuKernelSpec &s);

  void insn(std::string_view t) { body += "  "; body.append(t); body.push_back('\n'); }
  void label(std::string_view n) { body.append(n); body += ":\n"; }
  std::string freshLbl(std::string_view p) { return "L_" + std::string(p) + "_" + std::to_string(lblIdx++); }
  void bind(UOpId id, std::string r) { if (id < regOf.size()) { regOf[id] = std::move(r); emitted[id] = true; } }
  std::string reg(UOpId id) const { return (id < regOf.size() && !regOf[id].empty()) ? regOf[id] : "%r0"; }
  void mov(std::string_view ty, std::string_view dst, std::string_view src) {
    insn("mov" + std::string(ty) + " " + std::string(dst) + ", " + std::string(src) + ";");
  }

  template <class BodyFn>
  bool emitCountedLoop(std::string_view pfx, const std::string &iv, const std::string &limit,
                       const std::string &step, BodyFn &&emitBody) {
    const std::string hdr = freshLbl(std::string(pfx) + "_hdr"), end = freshLbl(std::string(pfx) + "_end");
    const std::string pDone = regs.rP();
    label(hdr);
    insn("setp.ge.s64 " + pDone + ", " + iv + ", " + limit + ";");
    insn("@" + pDone + " bra " + end + ";");
    if (!emitBody()) return false;
    insn("add.s64 " + iv + ", " + iv + ", " + step + ";");
    insn("bra " + hdr + ";");
    label(end);
    return true;
  }

  std::string emitOffAddr32(const std::string &base, const std::string &idx32, uint32_t shift);
  std::string wrapKernel() const;
  std::string emitLoadVal(const Ty &ty, const std::string &addr, std::string_view space);
  void emitStoreVal(const Ty &ty, const std::string &addr, const std::string &val, bool shared);
  void loadRootParams();
  void declareHoistedLocalAllocs();
  void emitCombine(AcOp ac, const Ty &t, const std::string &dst, const std::string &a, const std::string &b);
  void emitWarpButterfly(AcOp ac, const Ty &t, const std::string &acc);
  std::string emitElemAddr(UOpId bufId, const std::string &idxReg, uint32_t eb, bool &outShared);

  bool emitAlu(const UOpNode &n);
  bool emitPureNode(const UOpNode &n);
  bool flushReadyPures(RegionId rgnId);
  bool emitStmtsSpan(RegionId rgnId, std::span<const UOpId> stmts);
  bool emitReduceStep(RegionId bodyRgn, const std::string &accReg, AcOp ac, const Ty &accTy);
  bool emitStmt(const UOpNode &n);
  bool emitRegion(RegionId rgnId, std::optional<std::pair<RegionId, std::string>> activeLoop);
  Result<std::string> run();
  bool tryEmitAmpereTensorMma();
  bool tryEmitWarpButterflyReduce();
};

} // namespace idr::ptx

#endif // IDR_EMIT_PTX_INTERNAL_H
