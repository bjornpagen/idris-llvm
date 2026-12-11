// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Specialized NVIDIA Ampere sm_86 Tensor Core m16n8k16 GEMM (double-buffered
// cp.async + 48B padded bank-conflict-free shared + ldmatrix + fused epilogue),
// 1-pass online Softmax/LayerNorm, and warp butterfly reductions.

#include "Emit/PTX/PtxInternal.h"

namespace idr::ptx {

bool PtxKernelEmitter::tryEmitAmpereTensorMma() {
  auto m = matchMmaKernel(); if (!m) return false;
  const GpuKernelParam &pA = spec.params[m->aIdx], &pB = spec.params[m->bIdx], &pC = spec.params[m->cIdx];
  const Ty cElemTy = pC.ty.elems.empty() ? Ty::f32() : pC.ty.elems[0];
  const bool bf16 = (!pA.ty.elems.empty() && pA.ty.elems[0].tag == TyTag::TBF16) || (!pB.ty.elems.empty() && pB.ty.elems[0].tag == TyTag::TBF16);
  const std::string mElem = bf16 ? "bf16" : "f16";
  // 2 stages x 16 rows x 48B padded stride (+8/+16 halfs pad): 16B-aligned, 0 bank conflicts on ldmatrix.
  sharedDecls += "  .shared .align 16 .b8 smem_a[1536];\n  .shared .align 16 .b8 smem_b[1536];\n";
  loadRootParams();
  auto slotReg = [&](size_t sl) { const UOpId pid = rootParamId(sl); return pid != kNoUOp ? reg(pid) : std::string("%rd0"); };
  auto dimReg = [&](UOpId node, size_t scIdx, int64_t fb) -> std::string {
    if (node != kNoUOp) {
      if (auto c = gpu::constInt64(fg, node); c && *c > 0) { std::string d = regs.r64(); mov(".s64", d, std::to_string(*c)); return d; }
      const UOpNode *nd = fg.findNode(node);
      return (nd && !ptxTyInfo(nd->ty).is64) ? cvt64(reg(node)) : reg(node);
    }
    if (scIdx < m->scalars.size()) {
      std::string r = slotReg(m->scalars[scIdx]);
      return ptxTyInfo(spec.params[m->scalars[scIdx]].ty).is64 ? r : cvt64(r);
    }
    std::string d = regs.r64(); mov(".s64", d, std::to_string(fb)); return d;
  };
  const std::string rdA = slotReg(m->aIdx), rdB = slotReg(m->bIdx), rdC = slotReg(m->cIdx),
                    rdM = dimReg(m->mNode, 0u, 16), rdN = dimReg(m->nNode, m->scalars.size() >= 2u ? 1u : 0u, 8),
                    rdK = dimReg(m->kNode, m->scalars.size() >= 3u ? 2u : 0u, 16);

  auto [rCx, rCy, rLane, rRowB, rColB, rSmA, rSmB, rLA, rHA, rCB, rR48, rLdR] = regs.allocN<12>(PtxRegClass::S32);
  auto [rLdC, rLdA0, rLdB0, rCur, rNxt, rDstA, rDstB, rSzA, rSzB] = regs.allocN<9>(PtxRegClass::S32);
  mov(".u32", rCx, "%ctaid.x"); mov(".u32", rCy, "%ctaid.y"); mov(".u32", rLane, "%tid.x");
  op("shl.b32", rRowB, rCy, "4"); op("shl.b32", rColB, rCx, "3");
  op("shr.u32", rLA, rLane, "1"); op("and.b32", rHA, rLane, "1"); op("mul.lo.s32", rR48, rLA, "48");
  mov(".u32", rSmA, "smem_a"); mov(".u32", rSmB, "smem_b");
  op("add.u32", rSmA, rSmA, rR48); op("add.u32", rSmB, rSmB, rR48);
  op("shl.b32", rCB, rHA, "4"); op("add.u32", rSmA, rSmA, rCB);
  op("shl.b32", rCB, rHA, "3"); op("add.u32", rSmB, rSmB, rCB);
  op("shl.b32", rCB, rHA, "2"); op("shl.b32", rHA, rHA, "3");
  op("and.b32", rLdR, rLane, "15"); op("mul.lo.s32", rLdR, rLdR, "48");
  op("shr.u32", rLdC, rLane, "4"); op("shl.b32", rLdC, rLdC, "4");
  mov(".u32", rLdA0, "smem_a"); op("add.u32", rLdA0, rLdA0, rLdR); op("add.u32", rLdA0, rLdA0, rLdC);
  mov(".u32", rLdB0, "smem_b"); op("add.u32", rLdB0, rLdB0, rLdR);
  mov(".u32", rCur, "0"); mov(".u32", rNxt, "768");

  auto c = regs.allocN<4>(PtxRegClass::F32); auto a = regs.allocN<4>(PtxRegClass::B32); auto b = regs.allocN<2>(PtxRegClass::B32);
  for (const auto &cr : c) mov(".f32", cr, "0f00000000");
  const std::string rdRowB = cvt64(rRowB), rdColB = cvt64(rColB), rdLA = cvt64(rLA), rdHA = cvt64(rHA), rdCB = cvt64(rCB);
  auto [rdKb, rdNxtKb, rdRow, rdT1, rdSrcA, rdSrcB] = regs.allocN<6>(PtxRegClass::S64);
  auto [pVA, pVB, pCok, pHasN] = regs.allocN<4>(PtxRegClass::Pred);
  auto emitMatAddr = [&](const std::string &base, const std::string &row, const std::string &stride,
                         const std::string &col, std::string_view shift, const std::string &dst) {
    op("mul.lo.s64", rdT1, row, stride); op("add.s64", rdT1, rdT1, col); op("shl.b64", rdT1, rdT1, shift); op("add.u64", dst, base, rdT1);
  };
  auto emitAsyncStage = [&](const std::string &kbR, const std::string &stOff, const std::string &pGate) {
    auto prep = [&](const std::string &base, const std::string &rB, const std::string &dR, const std::string &str,
                    const std::string &cB, const std::string &cO, const std::string &dC, const std::string &pV, const std::string &dst) {
      op("add.s64", rdRow, rB, rdLA); op("setp.lt.s64", pV, rdRow, dR);
      op("add.s64", dst, cB, cO); op("setp.lt.s64", pCok, dst, dC); op("and.pred", pV, pV, pCok);
      if (!pGate.empty()) op("and.pred", pV, pV, pGate);
      emitMatAddr(base, rdRow, str, dst, "1", dst);
    };
    prep(rdA, rdRowB, rdM, rdK, kbR, rdHA, rdK, pVA, rdSrcA);
    prep(rdB, kbR, rdK, rdN, rdColB, rdCB, rdN, pVB, rdSrcB);
    op("add.u32", rDstA, rSmA, stOff); op("add.u32", rDstB, rSmB, stOff);
    insn("selp.u32 " + rSzA + ", 16, 0, " + pVA + ";"); insn("selp.u32 " + rSzB + ", 8, 0, " + pVB + ";");
    insn("cp.async.ca.shared.global [" + rDstA + "], [" + rdSrcA + "], 16, " + rSzA + ";");
    insn("cp.async.ca.shared.global [" + rDstB + "], [" + rdSrcB + "], 8, " + rSzB + ";");
    insn("cp.async.commit_group;");
  };

  mov(".s64", rdKb, "0");
  const std::string hdrL = freshLbl("mma_k_hdr"), endL = freshLbl("mma_k_end");
  brUnless("lt.s64", rdKb, rdK, endL); emitAsyncStage(rdKb, rCur, "");
  const std::string cs = "{" + c[0] + ", " + c[1] + ", " + c[2] + ", " + c[3] + "}",
                    as = "{" + a[0] + ", " + a[1] + ", " + a[2] + ", " + a[3] + "}", bs = "{" + b[0] + ", " + b[1] + "}";
  label(hdrL);
  op("add.s64", rdNxtKb, rdKb, "16"); op("setp.lt.s64", pHasN, rdNxtKb, rdK);
  emitAsyncStage(rdNxtKb, rNxt, pHasN);
  insn("cp.async.wait_group 1;"); insn("bar.sync 0;");
  op("add.u32", rDstA, rLdA0, rCur); op("add.u32", rDstB, rLdB0, rCur);
  op("ldmatrix.sync.aligned.m8n8.x4.shared.b16", as, "[" + rDstA + "]");
  op("ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16", bs, "[" + rDstB + "]");
  insn("mma.sync.aligned.m16n8k16.row.col.f32." + mElem + "." + mElem + ".f32 " + cs + ", " + as + ", " + bs + ", " + cs + ";");
  op("xor.b32", rCur, rCur, "768"); op("xor.b32", rNxt, rNxt, "768"); insn("bar.sync 0;");
  mov(".s64", rdKb, rdNxtKb); insn("@" + pHasN + " bra " + hdrL + ";"); insn("cp.async.wait_group 0;");
  label(endL);

  auto [rGrp, rTg, rR0, rR1, rC0, rC1] = regs.allocN<6>(PtxRegClass::S32);
  op("shr.u32", rGrp, rLane, "2"); op("and.b32", rTg, rLane, "3");
  op("add.s32", rR0, rRowB, rGrp); op("add.s32", rR1, rR0, "8");
  op("shl.b32", rTg, rTg, "1"); op("add.s32", rC0, rColB, rTg); op("add.s32", rC1, rC0, "1");
  const std::string cSh = (cElemTy.tag == TyTag::TF16 || cElemTy.tag == TyTag::TBF16) ? "1" : "2";
  auto stAcc = [&](const std::string &rr, const std::string &rc, const std::string &fv) {
    const std::string dR = cvt64(rr), dC = cvt64(rc), dDst = regs.r64(), sk = freshLbl("epi_sk");
    auto [pR, pC2, pOk] = regs.allocN<3>(PtxRegClass::Pred);
    op("setp.lt.s64", pR, dR, rdM); op("setp.lt.s64", pC2, dC, rdN); op("and.pred", pOk, pR, pC2);
    insn("@!" + pOk + " bra " + sk + ";");
    std::string outV = fv;
    if (!m->epiNodes.empty()) {
      for (UOpId u : m->epiNodes) if (u < emitted.size()) emitted[u] = false;
      if (m->rowParam != kNoUOp) bind(m->rowParam, dR);
      if (m->colParam != kNoUOp) bind(m->colParam, dC);
      bind(m->redNode, fv);
      for (UOpId u : m->epiNodes) if (const UOpNode *un = fg.findNode(u); un && !emitStmt(*un)) return false;
      outV = reg(m->storeVal);
    }
    emitMatAddr(rdC, dR, rdN, dC, cSh, dDst); emitStoreVal(cElemTy, dDst, outV, false); label(sk); return true;
  };
  if (!stAcc(rR0, rC0, c[0]) || !stAcc(rR0, rC1, c[1]) || !stAcc(rR1, rC0, c[2]) || !stAcc(rR1, rC1, c[3])) return true;
  insn("ret;"); return true;
}

bool PtxKernelEmitter::tryEmitWarpButterflyReduce() {
  auto nm = matchOnlineNormKernel();
  auto wm = nm ? std::nullopt : matchWarpReduceKernel();
  if (!nm && !wm) return false;
  loadRootParams(); declareHoistedLocalAllocs();
  auto slotReg = [&](size_t sl) { const UOpId pid = rootParamId(sl); return pid != kNoUOp ? reg(pid) : std::string("%rd0"); };
  auto dim64 = [&](UOpId node) {
    if (auto c = gpu::constInt64(fg, node); c && *c > 0) { std::string r = regs.r64(); mov(".s64", r, std::to_string(*c)); return r; }
    return reg(node);
  };
  auto [rCta, rNt, rTid, rLane, rWarp, rNw] = regs.allocN<6>(PtxRegClass::S32);
  mov(".u32", rCta, "%ctaid.x"); mov(".u32", rNt, "%ntid.x"); mov(".u32", rTid, "%tid.x");
  op("and.b32", rLane, rTid, "31"); op("shr.u32", rWarp, rTid, "5");
  op("add.s32", rNw, rNt, "31"); op("shr.u32", rNw, rNw, "5");
  const std::string doneL = freshLbl("red_done");

  auto emitTgRed = [&](AcOp ac, const Ty &ty, const std::string &val, const std::string &rdSm, bool broadcast) -> std::string {
    const PtxTyInfo ti = ptxTyInfo(ty); const uint32_t sh = ti.is64 ? 3u : 2u;
    const std::string tmp = regs.alloc(ti.rc), skS = freshLbl("tgs"), skW = freshLbl("tgw"), skL = freshLbl("tgl"), sk0 = freshLbl("tg0");
    mov(ti.arithTy, tmp, val); emitWarpButterfly(ac, ty, tmp);
    brUnless("eq.u32", rLane, "0", skS); emitStoreVal(ty, emitOffAddr32(rdSm, rWarp, sh), tmp, true); label(skS); insn("bar.sync 0;");
    brUnless("eq.u32", rWarp, "0", skW); mov(ti.arithTy, tmp, ptxIdentityLit(ac, ty));
    brUnless("lt.u32", rLane, rNw, skL); op("ld.shared" + std::string(ti.memTy), tmp, "[" + emitOffAddr32(rdSm, rLane, sh) + "]");
    label(skL); emitWarpButterfly(ac, ty, tmp);
    if (!broadcast) { label(skW); return tmp; }
    brUnless("eq.u32", rLane, "0", sk0); emitStoreVal(ty, rdSm, tmp, true); label(sk0); label(skW); insn("bar.sync 0;");
    const std::string outR = regs.alloc(ti.rc); op("ld.shared" + std::string(ti.memTy), outR, "[" + rdSm + "]"); return outR;
  };

  if (nm) {
    sharedDecls += "  .shared .align 16 .b8 smem[128];\n";
    const std::string rdIn = slotReg(nm->inIdx), rdOut = slotReg(nm->outIdx), rdCols = dim64(nm->colsNode),
                      rdBase = regs.r64(), rdSm = regs.r64(), rdStr = cvt64(rNt), rdC = regs.r64();
    mov(".u64", rdSm, "smem");
    if (nm->hasRows) { const std::string rdRow = cvt64(rCta); brUnless("lt.s64", rdRow, dim64(nm->rowsNode), doneL); op("mul.lo.s64", rdBase, rdRow, rdCols); }
    else mov(".s64", rdBase, "0");
    auto emitExp = [&](const std::string &x) { auto [sc, r] = regs.allocN<2>(PtxRegClass::F32); op("mul.rn.f32", sc, x, hexF32(1.44269504f)); op("ex2.approx.f32", r, sc); return r; };
    auto gAddr = [&](const std::string &bp, const std::string &idx) { std::string o = regs.r64(), a = regs.r64(); op("shl.b64", o, idx, "2"); op("add.u64", a, bp, o); return a; };
    auto ldG = [&](const std::string &bp, const std::string &idx) { return emitLoadVal(Ty::f32(), gAddr(bp, idx), ".global"); };
    if (nm->kind == gpu::NormKind::Softmax) {
      auto [fM, fD, fMn, fDx, fDm, fEd, fSc] = regs.allocN<7>(PtxRegClass::F32); const std::string pPos = regs.rP();
      mov(".f32", fM, ptxIdentityLit(AcOp::Max, Ty::f32())); mov(".f32", fD, "0f00000000"); op("cvt.s64.s32", rdC, rTid);
      emitCountedLoop("sm1", rdC, rdCols, rdStr, [&] {
        std::string idx = regs.r64(); op("add.s64", idx, rdBase, rdC); std::string fX = ldG(rdIn, idx);
        op("max.f32", fMn, fM, fX); op("sub.rn.f32", fDm, fM, fMn); op("sub.rn.f32", fDx, fX, fMn);
        op("setp.gt.f32", pPos, fD, "0f00000000"); op("mul.rn.f32", fSc, fD, emitExp(fDm));
        insn("selp.f32 " + fEd + ", " + fSc + ", 0f00000000, " + pPos + ";");
        op("add.rn.f32", fD, fEd, emitExp(fDx)); mov(".f32", fM, fMn); return true;
      });
      const std::string fGm = emitTgRed(AcOp::Max, Ty::f32(), fM, rdSm, true);
      op("sub.rn.f32", fDm, fM, fGm); op("setp.gt.f32", pPos, fD, "0f00000000");
      op("mul.rn.f32", fSc, fD, emitExp(fDm)); insn("selp.f32 " + fD + ", " + fSc + ", 0f00000000, " + pPos + ";");
      const std::string fInvD = regs.rF32(); op("rcp.rn.f32", fInvD, emitTgRed(AcOp::Add, Ty::f32(), fD, rdSm, true));
      op("cvt.s64.s32", rdC, rTid);
      emitCountedLoop("sm2", rdC, rdCols, rdStr, [&] {
        std::string idx = regs.r64(), fY = regs.rF32(); op("add.s64", idx, rdBase, rdC);
        op("sub.rn.f32", fDx, ldG(rdIn, idx), fGm); op("mul.rn.f32", fY, emitExp(fDx), fInvD);
        emitStoreVal(Ty::f32(), gAddr(rdOut, idx), fY, false); return true;
      });
    } else {
      auto [fMu, fM2, fCnt, fDel, fDx, fCols, fSum, fGm, fM2T, fVar, fInvS] = regs.allocN<11>(PtxRegClass::F32);
      mov(".f32", fMu, "0f00000000"); mov(".f32", fM2, "0f00000000"); mov(".f32", fCnt, "0f00000000"); op("cvt.s64.s32", rdC, rTid);
      emitCountedLoop("ln1", rdC, rdCols, rdStr, [&] {
        std::string idx = regs.r64(), fQ = regs.rF32(); op("add.s64", idx, rdBase, rdC); std::string fX = ldG(rdIn, idx);
        op("add.rn.f32", fCnt, fCnt, hexF32(1.0f)); op("sub.rn.f32", fDel, fX, fMu); op("div.rn.f32", fQ, fDel, fCnt);
        op("add.rn.f32", fMu, fMu, fQ); op("sub.rn.f32", fDx, fX, fMu); insn("fma.rn.f32 " + fM2 + ", " + fDel + ", " + fDx + ", " + fM2 + ";"); return true;
      });
      op("cvt.rn.f32.s64", fCols, rdCols); op("mul.rn.f32", fSum, fCnt, fMu);
      op("div.rn.f32", fGm, emitTgRed(AcOp::Add, Ty::f32(), fSum, rdSm, true), fCols);
      op("sub.rn.f32", fDel, fMu, fGm); op("mul.rn.f32", fDx, fDel, fDel);
      insn("fma.rn.f32 " + fM2T + ", " + fCnt + ", " + fDx + ", " + fM2 + ";");
      op("div.rn.f32", fVar, emitTgRed(AcOp::Add, Ty::f32(), fM2T, rdSm, true), fCols);
      op("add.rn.f32", fVar, fVar, nm->epsIdx ? slotReg(*nm->epsIdx) : hexF32(nm->epsLit)); op("rsqrt.approx.f32", fInvS, fVar);
      op("cvt.s64.s32", rdC, rTid);
      emitCountedLoop("ln2", rdC, rdCols, rdStr, [&] {
        std::string idx = regs.r64(), fY = regs.rF32(); op("add.s64", idx, rdBase, rdC);
        op("sub.rn.f32", fDx, ldG(rdIn, idx), fGm); op("mul.rn.f32", fY, fDx, fInvS);
        if (nm->gammaIdx && nm->betaIdx) insn("fma.rn.f32 " + fY + ", " + fY + ", " + ldG(slotReg(*nm->gammaIdx), rdC) + ", " + ldG(slotReg(*nm->betaIdx), rdC) + ";");
        emitStoreVal(Ty::f32(), gAddr(rdOut, idx), fY, false); return true;
      });
    }
    label(doneL); insn("ret;"); return true;
  }

  const auto [workR, rb, redNd, redPos, rowParam, rowsNode] = *wm;
  const auto ac = static_cast<AcOp>(redNd->arg.sub);
  const PtxTyInfo info = ptxTyInfo(redNd->ty); const uint32_t shift = info.is64 ? 3u : 2u;
  const std::string acc = regs.alloc(info.rc), ident = ptxIdentityLit(ac, redNd->ty);
  if (rowParam != kNoUOp) {
    auto [rWpb, rRow] = regs.allocN<2>(PtxRegClass::S32);
    op("shr.u32", rWpb, rNt, "5"); op("max.u32", rWpb, rWpb, "1"); insn("mad.lo.s32 " + rRow + ", " + rCta + ", " + rWpb + ", " + rWarp + ";");
    const std::string rdRow = cvt64(rRow); bind(rowParam, rdRow); brUnless("lt.s64", rdRow, dim64(rowsNode), doneL);
    if (!emitStmtsSpan(workR->rgnId, std::span<const UOpId>(workR->stmts).first(redPos))) return true;
    const std::string rdIv = cvt64(rLane); mov(info.arithTy, acc, ident); bind(rb->params[0], rdIv);
    if (!emitCountedLoop("rred", rdIv, reg(redNd->src[0]), "32", [&] { return emitReduceStep(rb->rgnId, acc, ac, redNd->ty); })) return true;
    emitWarpButterfly(ac, redNd->ty, acc); brUnless("eq.u32", rLane, "0", doneL);
    emitCombine(ac, redNd->ty, acc, reg(redNd->src[1]), acc); bind(redNd->nodeId, acc);
    if (!emitStmtsSpan(workR->rgnId, std::span<const UOpId>(workR->stmts).subspan(redPos + 1u))) return true;
    label(doneL); insn("ret;"); return true;
  }
  sharedDecls += "  .shared .align 16 .b8 smem[" + std::to_string(info.is64 ? 256u : 128u) + "];\n";
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(workR->stmts).first(redPos))) return true;
  auto [rNc, rGid, rGrid] = regs.allocN<3>(PtxRegClass::S32);
  mov(".u32", rNc, "%nctaid.x"); insn("mad.lo.s32 " + rGid + ", " + rCta + ", " + rNt + ", " + rTid + ";");
  op("mul.lo.s32", rGrid, rNc, rNt);
  const std::string rdIdx = cvt64(rGid), rdStr = cvt64(rGrid), rdSm = regs.r64(), skipIn = freshLbl("sk_in");
  mov(info.arithTy, acc, ident); bind(rb->params[0], rdIdx);
  if (!emitCountedLoop("red", rdIdx, reg(redNd->src[0]), rdStr, [&] { return emitReduceStep(rb->rgnId, acc, ac, redNd->ty); })) return true;
  mov(".u64", rdSm, "smem");
  const std::string resAcc = emitTgRed(ac, redNd->ty, acc, rdSm, false);
  brUnless("eq.u32", rTid, "0", doneL); brUnless("eq.u32", rCta, "0", skipIn);
  emitCombine(ac, redNd->ty, resAcc, reg(redNd->src[1]), resAcc); label(skipIn);
  bind(redNd->nodeId, resAcc);
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(workR->stmts).subspan(redPos + 1u))) return true;
  if (const UOpNode *term = fg.findNode(workR->term); term && term->op == Op::Return && hasImplicitOut && !term->src.empty())
    emitStoreVal(fg.retTy, emitOffAddr32(outBufReg, rCta, shift), reg(term->src[0]), false);
  label(doneL); insn("ret;"); return true;
}

} // namespace idr::ptx
