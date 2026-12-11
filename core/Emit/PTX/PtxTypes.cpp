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

uint32_t maxNodeId(const FnGraph &fg) { uint32_t m = 0; for (const UOpNode &n : fg.nodes) m = std::max(m, n.nodeId); return m; }
std::optional<int64_t> constInt64(const FnGraph &fg, UOpId id) {
  const UOpNode *n = fg.findNode(id);
  return (n && n->op == Op::Const && n->arg.tag == ArgTag::Const && n->arg.constVal.tag == ConstTag::Bits && n->arg.constVal.intVal.fitsInt64())
             ? std::optional<int64_t>(n->arg.constVal.intVal.toInt64()) : std::nullopt;
}
uint32_t rangeDepth(const FnGraph &fg, RegionId cur) {
  uint32_t d = 0;
  for (size_t s = 0; s <= fg.regions.size(); ++s) {
    const RegionNode *rn = fg.findRegion(cur); if (!rn) break;
    if (rn->kind == RegionKind::RangeBody) ++d;
    if (!rn->parent) break;
    cur = *rn->parent;
  }
  return d;
}

PtxKernelEmitter::PtxKernelEmitter(const GpuKernelSpec &s) : spec(s), fg(s.body) {
  const size_t cap = fg.nodes.empty() ? 1u : (static_cast<size_t>(maxNodeId(fg)) + 1u);
  regOf.resize(cap); emitted.assign(cap, false); anchored.assign(cap, false); sharedBuf.assign(cap, false); views.resize(cap);
  for (const RegionNode &r : fg.regions) for (UOpId sid : r.stmts) if (sid < anchored.size()) anchored[sid] = true;
  hasImplicitOut = (fg.retTy.tag != TyTag::TUnit) &&
                   std::none_of(spec.params.begin(), spec.params.end(), [](const GpuKernelParam &p) { return p.isOutput; });
  uint32_t maxD = 0;
  for (const UOpNode &n : fg.nodes) if (n.op == Op::Range) maxD = std::max(maxD, rangeDepth(fg, n.home) + 1u);
  use2D = spec.usesTensorMma || (maxD >= 2u && !spec.usesWarpReduce);
}

std::string PtxKernelEmitter::emitOffAddr32(const std::string &base, const std::string &idx32, uint32_t shift) {
  const std::string off = regs.r64(), addr = regs.r64();
  insn("cvt.s64.s32 " + off + ", " + idx32 + ";");
  insn("shl.b64 " + off + ", " + off + ", " + std::to_string(shift) + ";");
  insn("add.u64 " + addr + ", " + base + ", " + off + ";");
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
  const std::string dst = regs.alloc(elem.rc), sp(space);
  if (ty.tag == TyTag::TBool) {
    const std::string t = regs.r32();
    insn("ld" + sp + ".u8 " + t + ", [" + addr + "];"); insn("setp.ne.u32 " + dst + ", " + t + ", 0;");
  } else if (ty.tag == TyTag::TF16 || ty.tag == TyTag::TBF16) {
    const std::string t = regs.rB32();
    insn("ld" + sp + ".b16 " + t + ", [" + addr + "];");
    insn("cvt.f32." + std::string(ty.tag == TyTag::TF16 ? "f16" : "bf16") + " " + dst + ", " + t + ";");
  } else insn("ld" + sp + std::string(elem.memTy) + " " + dst + ", [" + addr + "];");
  return dst;
}

void PtxKernelEmitter::emitStoreVal(const Ty &ty, const std::string &addr, const std::string &val, bool shared) {
  const std::string sp = shared ? ".shared" : ".global";
  if (ty.tag == TyTag::TBool) {
    const std::string t = regs.r32();
    insn("selp.u32 " + t + ", 1, 0, " + val + ";"); insn("st" + sp + ".u8 [" + addr + "], " + t + ";");
  } else if (ty.tag == TyTag::TF16 || ty.tag == TyTag::TBF16) {
    const std::string t = regs.rB32();
    insn("cvt.rn." + std::string(ty.tag == TyTag::TF16 ? "f16" : "bf16") + ".f32 " + t + ", " + val + ";");
    insn("st" + sp + ".b16 [" + addr + "], " + t + ";");
  } else insn("st" + sp + std::string(ptxTyInfo(ty).memTy) + " [" + addr + "], " + val + ";");
}

void PtxKernelEmitter::loadRootParams() {
  if (const RegionNode *rootR = fg.findRegion(fg.root))
    for (UOpId pid : rootR->params)
      if (const UOpNode *pn = fg.findNode(pid); pn && pn->arg.tag == ArgTag::ParamSlot && pn->arg.a < spec.params.size())
        bind(pid, emitLoadVal(spec.params[pn->arg.a].ty, spec.params[pn->arg.a].name, ".param"));
  if (hasImplicitOut) { outBufReg = regs.r64(); insn("ld.param.u64 " + outBufReg + ", [out_result];"); }
}

void PtxKernelEmitter::declareHoistedLocalAllocs() {
  for (const UOpNode &n : fg.nodes) {
    if (n.op != Op::Alloc || static_cast<AllocKind>(n.arg.sub) != AllocKind::Local) continue;
    int64_t cnt = 256;
    if (!n.src.empty()) if (auto c = constInt64(fg, n.src[0]); c && *c > 0) cnt = *c;
    const std::string sym = "smem_n" + std::to_string(n.nodeId), ptr = regs.r64();
    sharedDecls += "  .shared .align 16 .b8 " + sym + "[" + std::to_string(static_cast<uint64_t>(cnt) * ptxElemInfo(n.ty).elemBytes) + "];\n";
    mov(".u64", ptr, sym);
    if (n.nodeId < sharedBuf.size()) sharedBuf[n.nodeId] = true;
    bind(n.nodeId, ptr);
  }
}

void PtxKernelEmitter::emitCombine(AcOp ac, const Ty &t, const std::string &dst, const std::string &a, const std::string &b) {
  struct CombSpec { const char *flt, *in; bool bw; };
  static constexpr CombSpec kC[7] = {{"add.rn", "add", false}, {"mul.rn", "mul.lo", false}, {"min", "min", false},
                                     {"max", "max", false}, {"and", "and", true}, {"or", "or", true}, {"xor", "xor", true}};
  const PtxTyInfo i = ptxTyInfo(t);
  const CombSpec &cs = kC[static_cast<size_t>(ac) < 7u ? static_cast<size_t>(ac) : 0u];
  insn(std::string(i.isFloat ? cs.flt : cs.in) + (cs.bw ? (i.is64 ? ".b64" : ".b32") : std::string(i.arithTy)) + " " + dst + ", " + a + ", " + b + ";");
}

void PtxKernelEmitter::emitWarpButterfly(AcOp ac, const Ty &t, const std::string &acc) {
  const PtxTyInfo i = ptxTyInfo(t);
  for (uint32_t off : {16u, 8u, 4u, 2u, 1u}) {
    const std::string peer = regs.alloc(i.rc), os = std::to_string(off);
    if (i.is64) {
      const std::string l0 = regs.rB32(), h0 = regs.rB32(), l1 = regs.rB32(), h1 = regs.rB32();
      insn("mov.b64 {" + l0 + ", " + h0 + "}, " + acc + ";");
      insn("shfl.sync.bfly.b32 " + l1 + ", " + l0 + ", " + os + ", 0x1f, 0xffffffff;");
      insn("shfl.sync.bfly.b32 " + h1 + ", " + h0 + ", " + os + ", 0x1f, 0xffffffff;");
      insn("mov.b64 " + peer + ", {" + l1 + ", " + h1 + "};");
    } else {
      const std::string bs = regs.rB32(), bp = regs.rB32();
      mov(".b32", bs, acc); insn("shfl.sync.bfly.b32 " + bp + ", " + bs + ", " + os + ", 0x1f, 0xffffffff;"); mov(".b32", peer, bp);
    }
    emitCombine(ac, t, acc, acc, peer);
  }
}

std::string PtxKernelEmitter::emitElemAddr(UOpId bufId, const std::string &idxReg, uint32_t eb, bool &outShared) {
  const UOpId base = (bufId < views.size() && views[bufId]) ? views[bufId]->base : bufId;
  outShared = (base < sharedBuf.size() && sharedBuf[base]);
  const std::string addr = regs.r64();
  if (eb == 1u) { insn("add.u64 " + addr + ", " + reg(base) + ", " + idxReg + ";"); return addr; }
  const std::string off = regs.r64();
  const uint32_t sh = (eb == 2u ? 1u : (eb == 4u ? 2u : (eb == 8u ? 3u : 0u)));
  insn(sh > 0u ? ("shl.b64 " + off + ", " + idxReg + ", " + std::to_string(sh) + ";")
               : ("mul.lo.s64 " + off + ", " + idxReg + ", " + std::to_string(eb) + ";"));
  insn("add.u64 " + addr + ", " + reg(base) + ", " + off + ";");
  return addr;
}

} // namespace idr::ptx
