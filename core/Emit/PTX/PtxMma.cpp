// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Specialized NVIDIA Ampere sm_86 Tensor Core m16n8k16 GEMM (cp.async +
// ldmatrix + mma.sync) and warp butterfly shfl.sync reduction kernels.

#include "Emit/PTX/PtxInternal.h"

namespace idr::ptx {

bool PtxKernelEmitter::tryEmitAmpereTensorMma() {
  std::vector<size_t> roBufs, scalars;
  std::optional<size_t> outBuf;
  for (size_t i = 0; i < spec.params.size(); ++i) {
    const Ty &pt = spec.params[i].ty;
    if (pt.tag == TyTag::TArray || pt.tag == TyTag::TLArray) {
      if (spec.params[i].isOutput && !outBuf) outBuf = i; else roBufs.push_back(i);
    } else if (pt.tag == TyTag::TInt) scalars.push_back(i);
  }
  if (roBufs.size() < 2u || !outBuf) return false;

  const GpuKernelParam &pA = spec.params[roBufs[0]], &pB = spec.params[roBufs[1]], &pC = spec.params[*outBuf];
  const bool bf16 = (!pA.ty.elems.empty() && pA.ty.elems[0].tag == TyTag::TBF16) ||
                    (!pB.ty.elems.empty() && pB.ty.elems[0].tag == TyTag::TBF16);
  const std::string mElem = bf16 ? "bf16" : "f16";
  sharedDecls += "  .shared .align 16 .b8 smem_a[512];\n  .shared .align 16 .b8 smem_b[256];\n";

  const std::string rdA = regs.r64(), rdB = regs.r64(), rdC = regs.r64(),
                    rdM = regs.r64(), rdN = regs.r64(), rdK = regs.r64();
  insn("ld.param.u64 " + rdA + ", [" + pA.name + "];");
  insn("ld.param.u64 " + rdB + ", [" + pB.name + "];");
  insn("ld.param.u64 " + rdC + ", [" + pC.name + "];");

  std::optional<int64_t> cM, cN, cK;
  for (const UOpNode &n : fg.nodes) {
    if (n.op == Op::Range && !n.src.empty()) {
      const uint32_t d = rangeDepth(fg, n.home);
      if (d == 0u && !cM) cM = constInt64(fg, n.src[0]);
      else if (d == 1u && !cN) cN = constInt64(fg, n.src[0]);
    } else if (n.op == Op::Reduce && !n.src.empty() && !cK) cK = constInt64(fg, n.src[0]);
  }
  auto loadDim = [&](std::optional<int64_t> cVal, size_t idx, const std::string &dst, int64_t fb) {
    if (cVal && *cVal > 0) { mov(".s64", dst, std::to_string(*cVal)); return; }
    if (idx < scalars.size()) {
      const GpuKernelParam &sp = spec.params[scalars[idx]];
      const PtxTyInfo si = ptxTyInfo(sp.ty);
      if (si.is64) insn("ld.param.s64 " + dst + ", [" + sp.name + "];");
      else { const std::string t = regs.r32(); insn("ld.param" + std::string(si.memTy) + " " + t + ", [" + sp.name + "];"); insn("cvt.s64.s32 " + dst + ", " + t + ";"); }
    } else mov(".s64", dst, std::to_string(fb));
  };
  loadDim(cM, 0u, rdM, 16); loadDim(cN, scalars.size() >= 2u ? 1u : 0u, rdN, 8); loadDim(cK, scalars.size() >= 3u ? 2u : 0u, rdK, 16);

  const std::string rCx = regs.r32(), rCy = regs.r32(), rLane = regs.r32(), rRowB = regs.r32(), rColB = regs.r32(),
                    rSmA = regs.r32(), rSmB = regs.r32(), rDstA = regs.r32(), rDstB = regs.r32(),
                    rLA = regs.r32(), rHA = regs.r32(), rCB = regs.r32();
  mov(".u32", rCx, "%ctaid.x"); mov(".u32", rCy, "%ctaid.y"); mov(".u32", rLane, "%tid.x");
  insn("shl.b32 " + rRowB + ", " + rCy + ", 4;"); insn("shl.b32 " + rColB + ", " + rCx + ", 3;");
  mov(".u32", rSmA, "smem_a"); mov(".u32", rSmB, "smem_b");
  insn("shl.b32 " + rDstA + ", " + rLane + ", 4;"); insn("add.u32 " + rDstA + ", " + rSmA + ", " + rDstA + ";");
  insn("shl.b32 " + rDstB + ", " + rLane + ", 3;"); insn("add.u32 " + rDstB + ", " + rSmB + ", " + rDstB + ";");
  insn("shr.u32 " + rLA + ", " + rLane + ", 1;");
  insn("and.b32 " + rHA + ", " + rLane + ", 1;"); insn("shl.b32 " + rHA + ", " + rHA + ", 3;");
  insn("and.b32 " + rCB + ", " + rLane + ", 1;"); insn("shl.b32 " + rCB + ", " + rCB + ", 2;");

  const std::string c0 = regs.rF32(), c1 = regs.rF32(), c2 = regs.rF32(), c3 = regs.rF32(),
                    a0 = regs.rB32(), a1 = regs.rB32(), a2 = regs.rB32(), a3 = regs.rB32(),
                    b0 = regs.rB32(), b1 = regs.rB32();
  for (const auto &cr : {c0, c1, c2, c3}) mov(".f32", cr, "0f00000000");

  auto cvt64 = [&](const std::string &r32) { const std::string r = regs.r64(); insn("cvt.s64.s32 " + r + ", " + r32 + ";"); return r; };
  const std::string rdRowB = cvt64(rRowB), rdColB = cvt64(rColB), rdLA = cvt64(rLA), rdHA = cvt64(rHA), rdCB = cvt64(rCB);
  const std::string rdKb = regs.r64(), rdRow = regs.r64(), rdT1 = regs.r64(),
                    rdSrcA = regs.r64(), rdSrcB = regs.r64(), pVA = regs.rP(), pVB = regs.rP();
  auto emitTileAddr = [&](const std::string &base, const std::string &rBase, const std::string &dimR,
                          const std::string &stride, const std::string &cBase, const std::string &cOff,
                          const std::string &pV, const std::string &dst) {
    insn("add.s64 " + rdRow + ", " + rBase + ", " + rdLA + ";");
    insn("setp.lt.s64 " + pV + ", " + rdRow + ", " + dimR + ";");
    insn("mul.lo.s64 " + rdT1 + ", " + rdRow + ", " + stride + ";");
    insn("add.s64 " + rdT1 + ", " + rdT1 + ", " + cBase + ";");
    insn("add.s64 " + rdT1 + ", " + rdT1 + ", " + cOff + ";");
    insn("shl.b64 " + rdT1 + ", " + rdT1 + ", 1;"); insn("add.u64 " + dst + ", " + base + ", " + rdT1 + ";");
  };

  mov(".s64", rdKb, "0");
  emitCountedLoop("mma_k", rdKb, rdK, "16", [&] {
    emitTileAddr(rdA, rdRowB, rdM, rdK, rdKb, rdHA, pVA, rdSrcA);
    emitTileAddr(rdB, rdKb, rdK, rdN, rdColB, rdCB, pVB, rdSrcB);
    insn("@" + pVA + " cp.async.ca.shared.global [" + rDstA + "], [" + rdSrcA + "], 16;");
    insn("@" + pVB + " cp.async.ca.shared.global [" + rDstB + "], [" + rdSrcB + "], 8;");
    insn("cp.async.commit_group;"); insn("cp.async.wait_group 0;"); insn("bar.sync 0;");
    insn("ldmatrix.sync.aligned.m8n8.x4.shared.b16 {" + a0 + ", " + a1 + ", " + a2 + ", " + a3 + "}, [" + rDstA + "];");
    insn("ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16 {" + b0 + ", " + b1 + "}, [" + rDstB + "];");
    const std::string cs = "{" + c0 + ", " + c1 + ", " + c2 + ", " + c3 + "}";
    insn("mma.sync.aligned.m16n8k16.row.col.f32." + mElem + "." + mElem + ".f32 " + cs + ", {" +
         a0 + ", " + a1 + ", " + a2 + ", " + a3 + "}, {" + b0 + ", " + b1 + "}, " + cs + ";");
    insn("bar.sync 0;");
    return true;
  });

  const std::string rGrp = regs.r32(), rTg = regs.r32(), rR0 = regs.r32(), rR1 = regs.r32(), rC0 = regs.r32(), rC1 = regs.r32();
  insn("shr.u32 " + rGrp + ", " + rLane + ", 2;"); insn("and.b32 " + rTg + ", " + rLane + ", 3;");
  insn("add.s32 " + rR0 + ", " + rRowB + ", " + rGrp + ";"); insn("add.s32 " + rR1 + ", " + rR0 + ", 8;");
  insn("shl.b32 " + rTg + ", " + rTg + ", 1;");
  insn("add.s32 " + rC0 + ", " + rColB + ", " + rTg + ";"); insn("add.s32 " + rC1 + ", " + rC0 + ", 1;");

  auto stAcc = [&](const std::string &rr, const std::string &rc, const std::string &fv) {
    const std::string dR = cvt64(rr), dC = cvt64(rc), dI = regs.r64(), dDst = regs.r64();
    const std::string pR = regs.rP(), pCok = regs.rP(), pOk = regs.rP();
    insn("setp.lt.s64 " + pR + ", " + dR + ", " + rdM + ";"); insn("setp.lt.s64 " + pCok + ", " + dC + ", " + rdN + ";");
    insn("and.pred " + pOk + ", " + pR + ", " + pCok + ";");
    insn("mul.lo.s64 " + dI + ", " + dR + ", " + rdN + ";"); insn("add.s64 " + dI + ", " + dI + ", " + dC + ";");
    insn("shl.b64 " + dI + ", " + dI + ", 2;"); insn("add.u64 " + dDst + ", " + rdC + ", " + dI + ";");
    insn("@" + pOk + " st.global.f32 [" + dDst + "], " + fv + ";");
  };
  stAcc(rR0, rC0, c0); stAcc(rR0, rC1, c1); stAcc(rR1, rC0, c2); stAcc(rR1, rC1, c3);
  insn("ret;");
  return true;
}

bool PtxKernelEmitter::tryEmitWarpButterflyReduce() {
  const RegionNode *rootR = fg.findRegion(fg.root);
  if (!rootR) return false;
  size_t redPos = rootR->stmts.size();
  const UOpNode *redNd = nullptr;
  for (size_t i = 0; i < rootR->stmts.size(); ++i) {
    if (const UOpNode *c = fg.findNode(rootR->stmts[i]); c && c->op == Op::Reduce) { redPos = i; redNd = c; break; }
  }
  if (!redNd || redNd->src.size() < 2u) return false;
  const RegionNode *rb = fg.findRegion(redNd->arg.b);
  if (!rb || rb->params.empty()) return false;

  const auto ac = static_cast<AcOp>(redNd->arg.sub);
  const PtxTyInfo info = ptxTyInfo(redNd->ty);
  const uint32_t shift = info.is64 ? 3u : 2u;
  sharedDecls += "  .shared .align 16 .b8 smem[" + std::to_string(info.is64 ? 256u : 128u) + "];\n";

  loadRootParams(); declareHoistedLocalAllocs();
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(rootR->stmts).first(redPos))) return true;

  const std::string rCta = regs.r32(), rNt = regs.r32(), rNc = regs.r32(), rTid = regs.r32(),
                    rGid = regs.r32(), rGrid = regs.r32(), rLane = regs.r32(), rWarp = regs.r32(),
                    rNw = regs.r32(), rdIdx = regs.r64(), rdStr = regs.r64();
  mov(".u32", rCta, "%ctaid.x"); mov(".u32", rNt, "%ntid.x");
  mov(".u32", rNc, "%nctaid.x"); mov(".u32", rTid, "%tid.x");
  insn("mad.lo.s32 " + rGid + ", " + rCta + ", " + rNt + ", " + rTid + ";");
  insn("mul.lo.s32 " + rGrid + ", " + rNc + ", " + rNt + ";");
  insn("and.b32 " + rLane + ", " + rTid + ", 31;"); insn("shr.u32 " + rWarp + ", " + rTid + ", 5;");
  insn("add.s32 " + rNw + ", " + rNt + ", 31;"); insn("shr.u32 " + rNw + ", " + rNw + ", 5;");
  insn("cvt.s64.s32 " + rdIdx + ", " + rGid + ";"); insn("cvt.s64.s32 " + rdStr + ", " + rGrid + ";");

  const std::string acc = regs.alloc(info.rc), ident = ptxIdentityLit(ac, redNd->ty);
  mov(info.arithTy, acc, ident);
  bind(rb->params[0], rdIdx);
  if (!emitCountedLoop("red", rdIdx, reg(redNd->src[0]), rdStr,
                       [&] { return emitReduceStep(rb->rgnId, acc, ac, redNd->ty); })) return true;
  emitWarpButterfly(ac, redNd->ty, acc);

  const std::string rdSm = regs.r64(), pL0 = regs.rP(), pW0 = regs.rP(), pHw = regs.rP(), pT0 = regs.rP(), pC0 = regs.rP();
  const std::string skipSt = freshLbl("sk_st"), skipLd = freshLbl("sk_ld"), skipIn = freshLbl("sk_in"), doneL = freshLbl("red_done");

  mov(".u64", rdSm, "smem");
  const std::string rdWa = emitOffAddr32(rdSm, rWarp, shift);
  insn("setp.eq.u32 " + pL0 + ", " + rLane + ", 0;"); insn("@!" + pL0 + " bra " + skipSt + ";");
  emitStoreVal(redNd->ty, rdWa, acc, true);
  label(skipSt); insn("bar.sync 0;");

  insn("setp.eq.u32 " + pW0 + ", " + rWarp + ", 0;"); insn("@!" + pW0 + " bra " + doneL + ";");
  insn("setp.lt.u32 " + pHw + ", " + rLane + ", " + rNw + ";");
  const std::string rdLa = emitOffAddr32(rdSm, rLane, shift);
  mov(info.arithTy, acc, ident);
  insn("@!" + pHw + " bra " + skipLd + ";");
  insn("ld.shared" + std::string(info.memTy) + " " + acc + ", [" + rdLa + "];");
  label(skipLd);
  emitWarpButterfly(ac, redNd->ty, acc);

  insn("setp.eq.u32 " + pT0 + ", " + rTid + ", 0;"); insn("@!" + pT0 + " bra " + doneL + ";");
  insn("setp.eq.u32 " + pC0 + ", " + rCta + ", 0;"); insn("@!" + pC0 + " bra " + skipIn + ";");
  emitCombine(ac, redNd->ty, acc, reg(redNd->src[1]), acc);
  label(skipIn);

  bind(redNd->nodeId, acc);
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(rootR->stmts).subspan(redPos + 1u))) return true;
  if (const UOpNode *term = fg.findNode(rootR->term); term && term->op == Op::Return && hasImplicitOut && !term->src.empty()) {
    emitStoreVal(fg.retTy, emitOffAddr32(outBufReg, rCta, shift), reg(term->src[0]), false);
  }
  label(doneL); insn("ret;");
  return true;
}

} // namespace idr::ptx
