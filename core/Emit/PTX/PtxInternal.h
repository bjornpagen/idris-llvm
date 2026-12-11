// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Internal PTX register bank, type info, and PtxKernelEmitter declarations for Emit/PTX/*.cpp.
#ifndef IDR_EMIT_PTX_INTERNAL_H
#define IDR_EMIT_PTX_INTERNAL_H

#include "Emit/GpuCommon.h"
#include "EmitPTX.h"

#include <array>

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
  template <size_t N> std::array<std::string, N> allocN(PtxRegClass c) {
    std::array<std::string, N> r; for (auto &s : r) s = alloc(c); return r;
  }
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

struct PtxKernelEmitter : gpu::GpuKernelBase {
  uint32_t lblIdx = 0;
  PtxRegBank regs;
  std::string sharedDecls, body, outBufReg;
  std::vector<bool> sharedBuf;

  explicit PtxKernelEmitter(const GpuKernelSpec &s) : GpuKernelBase(s), sharedBuf(varName.size(), false) {}

  void insn(std::string_view t) { body += "  "; body.append(t); body.push_back('\n'); }
  void label(std::string_view n) { body.append(n); body += ":\n"; }
  std::string freshLbl(std::string_view p) { return "L_" + std::string(p) + "_" + std::to_string(lblIdx++); }
  void bind(UOpId id, std::string r) { bindVar(id, std::move(r)); }
  std::string reg(UOpId id) const { return (id < varName.size() && !varName[id].empty()) ? varName[id] : "%r0"; }
  void mov(std::string_view ty, std::string_view dst, std::string_view src) {
    op("mov" + std::string(ty), dst, src);
  }
  void op(std::string_view opc, std::string_view a, std::string_view b) {
    insn(std::string(opc) + " " + std::string(a) + ", " + std::string(b) + ";");
  }
  void op(std::string_view opc, std::string_view a, std::string_view b, std::string_view c) {
    insn(std::string(opc) + " " + std::string(a) + ", " + std::string(b) + ", " + std::string(c) + ";");
  }
  std::string cvt64(std::string_view r32) {
    std::string r = regs.r64();
    insn("cvt.s64.s32 " + r + ", " + std::string(r32) + ";");
    return r;
  }
  void brUnless(std::string_view cmp, std::string_view a, std::string_view b, std::string_view lbl) {
    const std::string p = regs.rP();
    insn("setp." + std::string(cmp) + " " + p + ", " + std::string(a) + ", " + std::string(b) + ";");
    insn("@!" + p + " bra " + std::string(lbl) + ";");
  }

  template <class BodyFn>
  bool emitCountedLoop(std::string_view pfx, const std::string &iv, const std::string &limit,
                       const std::string &step, BodyFn &&emitBody) {
    const std::string hdr = freshLbl(std::string(pfx) + "_hdr"), end = freshLbl(std::string(pfx) + "_end");
    label(hdr);
    brUnless("lt.s64", iv, limit, end);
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
  bool emitStmtsSpan(RegionId rgnId, std::span<const UOpId> stmts) {
    return GpuKernelBase::emitStmtsSpan(
        rgnId, stmts, [&](const UOpNode &n) { return emitPureNode(n); },
        [&](const UOpNode &n) { return emitStmt(n); });
  }
  bool emitReduceStep(RegionId bodyRgn, const std::string &accReg, AcOp ac, const Ty &accTy);
  bool emitStmt(const UOpNode &n);
  bool emitRegion(RegionId rgnId, std::optional<std::pair<RegionId, std::string>> activeLoop);
  Result<std::string> run();
  bool tryEmitAmpereTensorMma();
  bool tryEmitWarpButterflyReduce();
};

} // namespace idr::ptx

#endif // IDR_EMIT_PTX_INTERNAL_H
