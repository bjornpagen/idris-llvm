// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// PTX ISA 8.0 scalar types, register bank, shared/global memory load/store,
// parameter setup, and warp butterfly reduction helpers.

#include "Emit/PTX/PtxInternal.h"

#include <algorithm>
#include <bit>
#include <cstdio>
#include <limits>

namespace idr::ptx {

PtxTyInfo ptxTyInfo(const Ty &t) {
  static constexpr PtxTyInfo kInt[4][2] = {
      {{".u8", ".u32", PtxRegClass::S32, 1u, false, false, false}, {".s8", ".s32", PtxRegClass::S32, 1u, false, true, false}},
      {{".u16", ".u32", PtxRegClass::S32, 2u, false, false, false}, {".s16", ".s32", PtxRegClass::S32, 2u, false, true, false}},
      {{".u32", ".u32", PtxRegClass::S32, 4u, false, false, false}, {".s32", ".s32", PtxRegClass::S32, 4u, false, true, false}},
      {{".u64", ".u64", PtxRegClass::S64, 8u, false, false, true}, {".s64", ".s64", PtxRegClass::S64, 8u, false, true, true}},
  };
  switch (t.tag) {
  case TyTag::TBool: return {".u8", ".pred", PtxRegClass::Pred, 1u, false, false, false};
  case TyTag::TF16: case TyTag::TBF16: return {".b16", ".f32", PtxRegClass::F32, 2u, true, true, false};
  case TyTag::TF32: return {".f32", ".f32", PtxRegClass::F32, 4u, true, true, false};
  case TyTag::TF64: return {".f64", ".f64", PtxRegClass::F64, 8u, true, true, true};
  case TyTag::TInt: return kInt[static_cast<size_t>(t.width) & 3u][t.sign == Signedness::Signed ? 1 : 0];
  case TyTag::TArray: case TyTag::TLArray: return {".u64", ".u64", PtxRegClass::S64, 8u, false, false, true};
  default: return {".u32", ".u32", PtxRegClass::S32, 4u, false, false, false};
  }
}

PtxTyInfo ptxElemInfo(const Ty &t) {
  return ((t.tag == TyTag::TArray || t.tag == TyTag::TLArray) && !t.elems.empty()) ? ptxTyInfo(t.elems[0]) : ptxTyInfo(t);
}
std::string hexF32(float f) { char b[16]; std::snprintf(b, sizeof(b), "0f%08X", std::bit_cast<uint32_t>(f)); return b; }
std::string hexF64(double d) {
  char b[24]; std::snprintf(b, sizeof(b), "0d%016llX", static_cast<unsigned long long>(std::bit_cast<uint64_t>(d))); return b;
}

std::string ptxIdentityLit(AcOp ac, const Ty &t) {
  const PtxTyInfo i = ptxTyInfo(t);
  if (i.isFloat) {
    const double v = ac == AcOp::Mul ? 1.0 : ac == AcOp::Min ? std::numeric_limits<double>::infinity()
                     : ac == AcOp::Max ? -std::numeric_limits<double>::infinity() : 0.0;
    return i.is64 ? hexF64(v) : hexF32(static_cast<float>(v));
  }
  if (ac == AcOp::Mul) return "1";
  if (ac == AcOp::And) return "-1";
  if (ac == AcOp::Min) return i.is64 ? (i.isSigned ? "9223372036854775807" : "18446744073709551615")
                                     : (i.isSigned ? "2147483647" : "4294967295");
  return (ac == AcOp::Max && i.isSigned) ? (i.is64 ? "-9223372036854775808" : "-2147483648") : "0";
}

std::string PtxRegBank::alloc(PtxRegClass c) {
  static constexpr const char *kPfx[6] = {"%p", "%r", "%rd", "%f", "%fd", "%b"};
  const auto idx = static_cast<size_t>(c);
  return std::string(kPfx[idx]) + std::to_string(cnt[idx]++);
}
std::string PtxRegBank::decls() const {
  static constexpr const char *kFmt[6] = {
      "  .reg .pred %p<", "  .reg .s32  %r<", "  .reg .s64  %rd<",
      "  .reg .f32  %f<", "  .reg .f64  %fd<", "  .reg .b32  %b<"};
  std::string out;
  for (size_t i = 0; i < 6u; ++i) if (cnt[i] > 0u) out += kFmt[i] + std::to_string(cnt[i]) + ">;\n";
  return out;
}

std::string PtxKernelEmitter::emitOffAddr32(const std::string &base, const std::string &idx32, uint32_t shift) {
  const std::string off = cvt64(idx32), addr = regs.r64();
  op("shl.b64", off, off, std::to_string(shift)); op("add.u64", addr, base, off);
  return addr;
}

std::string PtxKernelEmitter::wrapKernel() const {
  std::string out = ".visible .entry " + spec.name + "(\n";
  std::vector<std::string> ps;
  for (const GpuKernelParam &p : spec.params) ps.push_back("  .param " + std::string(ptxTyInfo(p.ty).memTy) + " " + p.name);
  if (hasImplicitOut) ps.push_back("  .param .u64 out_result");
  for (size_t i = 0; i < ps.size(); ++i) out += ps[i] + (i + 1u < ps.size() ? ",\n" : "\n");
  return out + ")\n.maxntid " + std::to_string(spec.blockX) + ", " + std::to_string(spec.blockY) + ", " +
         std::to_string(spec.blockZ) + "\n{\n" + regs.decls() + sharedDecls + body + "}\n";
}

std::string PtxKernelEmitter::emitLoadVal(const Ty &ty, const std::string &addr, std::string_view space) {
  const PtxTyInfo elem = ptxTyInfo(ty);
  const std::string dst = regs.alloc(elem.rc), sp(space), mem = "[" + addr + "]";
  if (ty.tag == TyTag::TBool) {
    const std::string t = regs.r32();
    op("ld" + sp + ".u8", t, mem); op("setp.ne.u32", dst, t, "0");
  } else if (ty.tag == TyTag::TF16 || ty.tag == TyTag::TBF16) {
    const std::string t = regs.rB32();
    op("ld" + sp + ".b16", t, mem); op(ty.tag == TyTag::TF16 ? "cvt.f32.f16" : "cvt.f32.bf16", dst, t);
  } else op("ld" + sp + std::string(elem.memTy), dst, mem);
  return dst;
}

void PtxKernelEmitter::emitStoreVal(const Ty &ty, const std::string &addr, const std::string &val, bool shared) {
  const std::string sp = shared ? ".shared" : ".global", mem = "[" + addr + "]";
  if (ty.tag == TyTag::TBool) {
    const std::string t = regs.r32();
    insn("selp.u32 " + t + ", 1, 0, " + val + ";"); op("st" + sp + ".u8", mem, t);
  } else if (ty.tag == TyTag::TF16 || ty.tag == TyTag::TBF16) {
    const std::string t = regs.rB32();
    op(ty.tag == TyTag::TF16 ? "cvt.rn.f16.f32" : "cvt.rn.bf16.f32", t, val); op("st" + sp + ".b16", mem, t);
  } else op("st" + sp + std::string(ptxTyInfo(ty).memTy), mem, val);
}

void PtxKernelEmitter::loadRootParams() {
  forEachRootParam([&](UOpId pid, const GpuKernelParam &p) { bind(pid, emitLoadVal(p.ty, p.name, ".param")); });
  if (hasImplicitOut) { outBufReg = regs.r64(); op("ld.param.u64", outBufReg, "[out_result]"); }
}

void PtxKernelEmitter::declareHoistedLocalAllocs() {
  forEachHoistedLocalAlloc([&](const UOpNode &n, int64_t cnt) {
    const std::string sym = "smem_n" + std::to_string(n.nodeId), ptr = regs.r64();
    sharedDecls += "  .shared .align 16 .b8 " + sym + "[" +
                   std::to_string(static_cast<uint64_t>(cnt) * ptxElemInfo(n.ty).elemBytes) + "];\n";
    mov(".u64", ptr, sym);
    if (n.nodeId < sharedBuf.size()) sharedBuf[n.nodeId] = true;
    bind(n.nodeId, ptr);
  });
}

void PtxKernelEmitter::emitCombine(AcOp ac, const Ty &t, const std::string &dst, const std::string &a, const std::string &b) {
  struct CombSpec { const char *flt, *in; bool bw; };
  static constexpr CombSpec kC[7] = {{"add.rn", "add", false}, {"mul.rn", "mul.lo", false}, {"min", "min", false},
                                     {"max", "max", false}, {"and", "and", true}, {"or", "or", true}, {"xor", "xor", true}};
  const PtxTyInfo i = ptxTyInfo(t);
  const CombSpec &cs = kC[static_cast<size_t>(ac) < 7u ? static_cast<size_t>(ac) : 0u];
  op(std::string(i.isFloat ? cs.flt : cs.in) + (cs.bw ? (i.is64 ? ".b64" : ".b32") : std::string(i.arithTy)), dst, a, b);
}

void PtxKernelEmitter::emitWarpButterfly(AcOp ac, const Ty &t, const std::string &acc) {
  const PtxTyInfo i = ptxTyInfo(t);
  auto shfl = [&](const std::string &dst, const std::string &src, const std::string &os) {
    insn("shfl.sync.bfly.b32 " + dst + ", " + src + ", " + os + ", 0x1f, 0xffffffff;");
  };
  for (uint32_t off : {16u, 8u, 4u, 2u, 1u}) {
    const std::string peer = regs.alloc(i.rc), os = std::to_string(off);
    if (i.is64) {
      auto [l0, h0, l1, h1] = regs.allocN<4>(PtxRegClass::B32);
      op("mov.b64", "{" + l0 + ", " + h0 + "}", acc);
      shfl(l1, l0, os); shfl(h1, h0, os);
      op("mov.b64", peer, "{" + l1 + ", " + h1 + "}");
    } else {
      auto [bs, bp] = regs.allocN<2>(PtxRegClass::B32);
      mov(".b32", bs, acc); shfl(bp, bs, os); mov(".b32", peer, bp);
    }
    emitCombine(ac, t, acc, acc, peer);
  }
}

std::string PtxKernelEmitter::emitElemAddr(UOpId bufId, const std::string &idxReg, uint32_t eb, bool &outShared) {
  const UOpId base = (bufId < views.size() && views[bufId]) ? views[bufId]->base : bufId;
  outShared = (base < sharedBuf.size() && sharedBuf[base]);
  const std::string addr = regs.r64();
  if (eb == 1u) { op("add.u64", addr, reg(base), idxReg); return addr; }
  const std::string off = regs.r64();
  const uint32_t sh = (eb == 2u ? 1u : (eb == 4u ? 2u : (eb == 8u ? 3u : 0u)));
  op(sh > 0u ? "shl.b64" : "mul.lo.s64", off, idxReg, std::to_string(sh > 0u ? sh : eb));
  op("add.u64", addr, reg(base), off);
  return addr;
}

} // namespace idr::ptx
