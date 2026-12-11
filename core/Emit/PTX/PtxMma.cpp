// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Specialized NVIDIA Ampere sm_86 Tensor Core m16n8k16 GEMM (cp.async +
// ldmatrix + mma.sync) and warp butterfly shfl.sync reduction kernels.

#include "Emit/PTX/PtxInternal.h"

namespace idr::ptx {

bool PtxKernelEmitter::tryEmitAmpereTensorMma() {
  auto m = matchMmaKernel();
  if (!m) return false;
  const GpuKernelParam &pA = spec.params[m->aIdx], &pB = spec.params[m->bIdx], &pC = spec.params[m->cIdx];
  const bool bf16 = (!pA.ty.elems.empty() && pA.ty.elems[0].tag == TyTag::TBF16) ||
                    (!pB.ty.elems.empty() && pB.ty.elems[0].tag == TyTag::TBF16);
  const std::string mElem = bf16 ? "bf16" : "f16";
  sharedDecls += "  .shared .align 16 .b8 smem_a[512];\n  .shared .align 16 .b8 smem_b[256];\n";

  auto [rdA, rdB, rdC, rdM, rdN, rdK] = regs.allocN<6>(PtxRegClass::S64);
  op("ld.param.u64", rdA, "[" + pA.name + "]");
  op("ld.param.u64", rdB, "[" + pB.name + "]");
  op("ld.param.u64", rdC, "[" + pC.name + "]");

  auto loadDim = [&](UOpId node, size_t idx, const std::string &dst, int64_t fb) {
    if (node != kNoUOp)
      if (auto c = gpu::constInt64(fg, node); c && *c > 0) { mov(".s64", dst, std::to_string(*c)); return; }
    if (idx < m->scalars.size()) {
      const GpuKernelParam &sp = spec.params[m->scalars[idx]];
      const PtxTyInfo si = ptxTyInfo(sp.ty);
      if (si.is64) op("ld.param.s64", dst, "[" + sp.name + "]");
      else { const std::string t = regs.r32(); op("ld.param" + std::string(si.memTy), t, "[" + sp.name + "]"); op("cvt.s64.s32", dst, t); }
    } else mov(".s64", dst, std::to_string(fb));
  };
  loadDim(m->mNode, 0u, rdM, 16);
  loadDim(m->nNode, m->scalars.size() >= 2u ? 1u : 0u, rdN, 8);
  loadDim(m->kNode, m->scalars.size() >= 3u ? 2u : 0u, rdK, 16);

  auto [rCx, rCy, rLane, rRowB, rColB, rSmA, rSmB, rDstA, rDstB, rLA, rHA, rCB] = regs.allocN<12>(PtxRegClass::S32);
  mov(".u32", rCx, "%ctaid.x"); mov(".u32", rCy, "%ctaid.y"); mov(".u32", rLane, "%tid.x");
  op("shl.b32", rRowB, rCy, "4"); op("shl.b32", rColB, rCx, "3");
  mov(".u32", rSmA, "smem_a"); mov(".u32", rSmB, "smem_b");
  op("shl.b32", rDstA, rLane, "4"); op("add.u32", rDstA, rSmA, rDstA);
  op("shl.b32", rDstB, rLane, "3"); op("add.u32", rDstB, rSmB, rDstB);
  op("shr.u32", rLA, rLane, "1");
  op("and.b32", rHA, rLane, "1"); op("shl.b32", rHA, rHA, "3");
  op("and.b32", rCB, rLane, "1"); op("shl.b32", rCB, rCB, "2");

  auto c = regs.allocN<4>(PtxRegClass::F32);
  auto a = regs.allocN<4>(PtxRegClass::B32);
  auto b = regs.allocN<2>(PtxRegClass::B32);
  for (const auto &cr : c) mov(".f32", cr, "0f00000000");

  const std::string rdRowB = cvt64(rRowB), rdColB = cvt64(rColB), rdLA = cvt64(rLA), rdHA = cvt64(rHA), rdCB = cvt64(rCB);
  auto [rdKb, rdRow, rdT1, rdSrcA, rdSrcB] = regs.allocN<5>(PtxRegClass::S64);
  auto [pVA, pVB] = regs.allocN<2>(PtxRegClass::Pred);
  auto emitMatAddr = [&](const std::string &base, const std::string &row, const std::string &stride,
                         const std::string &col, std::string_view shift, const std::string &dst) {
    op("mul.lo.s64", rdT1, row, stride); op("add.s64", rdT1, rdT1, col);
    op("shl.b64", rdT1, rdT1, shift); op("add.u64", dst, base, rdT1);
  };
  auto emitTileAddr = [&](const std::string &base, const std::string &rBase, const std::string &dimR,
                          const std::string &stride, const std::string &cBase, const std::string &cOff,
                          const std::string &pV, const std::string &dst) {
    op("add.s64", rdRow, rBase, rdLA); op("setp.lt.s64", pV, rdRow, dimR);
    op("add.s64", dst, cBase, cOff); emitMatAddr(base, rdRow, stride, dst, "1", dst);
  };

  mov(".s64", rdKb, "0");
  const std::string cs = "{" + c[0] + ", " + c[1] + ", " + c[2] + ", " + c[3] + "}";
  const std::string as = "{" + a[0] + ", " + a[1] + ", " + a[2] + ", " + a[3] + "}";
  const std::string bs = "{" + b[0] + ", " + b[1] + "}";
  emitCountedLoop("mma_k", rdKb, rdK, "16", [&] {
    emitTileAddr(rdA, rdRowB, rdM, rdK, rdKb, rdHA, pVA, rdSrcA);
    emitTileAddr(rdB, rdKb, rdK, rdN, rdColB, rdCB, pVB, rdSrcB);
    insn("@" + pVA + " cp.async.ca.shared.global [" + rDstA + "], [" + rdSrcA + "], 16;");
    insn("@" + pVB + " cp.async.ca.shared.global [" + rDstB + "], [" + rdSrcB + "], 8;");
    insn("cp.async.commit_group;"); insn("cp.async.wait_group 0;"); insn("bar.sync 0;");
    op("ldmatrix.sync.aligned.m8n8.x4.shared.b16", as, "[" + rDstA + "]");
    op("ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16", bs, "[" + rDstB + "]");
    insn("mma.sync.aligned.m16n8k16.row.col.f32." + mElem + "." + mElem + ".f32 " + cs + ", " + as + ", " + bs + ", " + cs + ";");
    insn("bar.sync 0;");
    return true;
  });

  auto [rGrp, rTg, rR0, rR1, rC0, rC1] = regs.allocN<6>(PtxRegClass::S32);
  op("shr.u32", rGrp, rLane, "2"); op("and.b32", rTg, rLane, "3");
  op("add.s32", rR0, rRowB, rGrp); op("add.s32", rR1, rR0, "8");
  op("shl.b32", rTg, rTg, "1"); op("add.s32", rC0, rColB, rTg); op("add.s32", rC1, rC0, "1");

  auto stAcc = [&](const std::string &rr, const std::string &rc, const std::string &fv) {
    const std::string dR = cvt64(rr), dC = cvt64(rc), dDst = regs.r64();
    auto [pR, pCok, pOk] = regs.allocN<3>(PtxRegClass::Pred);
    op("setp.lt.s64", pR, dR, rdM); op("setp.lt.s64", pCok, dC, rdN); op("and.pred", pOk, pR, pCok);
    emitMatAddr(rdC, dR, rdN, dC, "2", dDst);
    insn("@" + pOk + " st.global.f32 [" + dDst + "], " + fv + ";");
  };
  stAcc(rR0, rC0, c[0]); stAcc(rR0, rC1, c[1]); stAcc(rR1, rC0, c[2]); stAcc(rR1, rC1, c[3]);
  insn("ret;");
  return true;
}

bool PtxKernelEmitter::tryEmitWarpButterflyReduce() {
  auto m = matchWarpReduceKernel();
  if (!m) return false;
  const auto [rootR, rb, redNd, redPos] = *m;
  const auto ac = static_cast<AcOp>(redNd->arg.sub);
  const PtxTyInfo info = ptxTyInfo(redNd->ty);
  const uint32_t shift = info.is64 ? 3u : 2u;
  sharedDecls += "  .shared .align 16 .b8 smem[" + std::to_string(info.is64 ? 256u : 128u) + "];\n";

  loadRootParams(); declareHoistedLocalAllocs();
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(rootR->stmts).first(redPos))) return true;

  auto [rCta, rNt, rNc, rTid, rGid, rGrid, rLane, rWarp, rNw] = regs.allocN<9>(PtxRegClass::S32);
  mov(".u32", rCta, "%ctaid.x"); mov(".u32", rNt, "%ntid.x"); mov(".u32", rNc, "%nctaid.x"); mov(".u32", rTid, "%tid.x");
  insn("mad.lo.s32 " + rGid + ", " + rCta + ", " + rNt + ", " + rTid + ";");
  op("mul.lo.s32", rGrid, rNc, rNt);
  op("and.b32", rLane, rTid, "31"); op("shr.u32", rWarp, rTid, "5");
  op("add.s32", rNw, rNt, "31"); op("shr.u32", rNw, rNw, "5");
  const std::string rdIdx = cvt64(rGid), rdStr = cvt64(rGrid);

  const std::string acc = regs.alloc(info.rc), ident = ptxIdentityLit(ac, redNd->ty);
  mov(info.arithTy, acc, ident);
  bind(rb->params[0], rdIdx);
  if (!emitCountedLoop("red", rdIdx, reg(redNd->src[0]), rdStr,
                       [&] { return emitReduceStep(rb->rgnId, acc, ac, redNd->ty); })) return true;
  emitWarpButterfly(ac, redNd->ty, acc);

  const std::string rdSm = regs.r64();
  const std::string skipSt = freshLbl("sk_st"), skipLd = freshLbl("sk_ld"), skipIn = freshLbl("sk_in"), doneL = freshLbl("red_done");
  mov(".u64", rdSm, "smem");
  const std::string rdWa = emitOffAddr32(rdSm, rWarp, shift);
  brUnless("eq.u32", rLane, "0", skipSt);
  emitStoreVal(redNd->ty, rdWa, acc, true);
  label(skipSt); insn("bar.sync 0;");

  brUnless("eq.u32", rWarp, "0", doneL);
  const std::string rdLa = emitOffAddr32(rdSm, rLane, shift);
  mov(info.arithTy, acc, ident);
  brUnless("lt.u32", rLane, rNw, skipLd);
  op("ld.shared" + std::string(info.memTy), acc, "[" + rdLa + "]");
  label(skipLd);
  emitWarpButterfly(ac, redNd->ty, acc);

  brUnless("eq.u32", rTid, "0", doneL);
  brUnless("eq.u32", rCta, "0", skipIn);
  emitCombine(ac, redNd->ty, acc, reg(redNd->src[1]), acc);
  label(skipIn);

  bind(redNd->nodeId, acc);
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(rootR->stmts).subspan(redPos + 1u))) return true;
  if (const UOpNode *term = fg.findNode(rootR->term); term && term->op == Op::Return && hasImplicitOut && !term->src.empty())
    emitStoreVal(fg.retTy, emitOffAddr32(outBufReg, rCta, shift), reg(term->src[0]), false);
  label(doneL); insn("ret;");
  return true;
}

} // namespace idr::ptx
