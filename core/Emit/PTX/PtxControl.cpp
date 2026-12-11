// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// PTX ISA 8.0 structured statements, Range/Reduce/Loop/Switch lowering, and
// emitPTX module entrypoint.

#include "Emit/PTX/PtxInternal.h"

namespace idr {

namespace ptx {

bool PtxKernelEmitter::emitReduceStep(RegionId bodyRgn, const std::string &accReg, AcOp ac, const Ty &accTy) {
  return emitReduceReturn(
      bodyRgn, [&](RegionId r, std::span<const UOpId> s) { return emitStmtsSpan(r, s); },
      [&](UOpId retId) { emitCombine(ac, accTy, accReg, accReg, reg(retId)); });
}

bool PtxKernelEmitter::emitStmt(const UOpNode &n) {
  if (opRole(n.op) == OpRole::RolePure) return emitPureNode(n);
  switch (n.op) {
  case Op::Alloc: return true;
  case Op::Barrier: insn("bar.sync 0;"); return true;
  case Op::Load: {
    if (n.src.size() < 2u) return fail("load expects (buf, idx)");
    bool sh = false;
    bind(n.nodeId, emitLoadVal(n.ty, emitElemAddr(n.src[0], reg(n.src[1]), ptxTyInfo(n.ty).elemBytes, sh), sh ? ".shared" : ".global"));
    return true;
  }
  case Op::Store: {
    if (n.src.size() < 3u) return fail("store expects (buf, idx, val)");
    const UOpNode *vNd = fg.findNode(n.src[2]);
    const Ty vTy = vNd ? vNd->ty : Ty::f32();
    bool sh = false;
    emitStoreVal(vTy, emitElemAddr(n.src[0], reg(n.src[1]), ptxTyInfo(vTy).elemBytes, sh), reg(n.src[2]), sh);
    return true;
  }
  case Op::Range: {
    const RegionNode *rb = fg.findRegion(n.arg.b);
    if (n.src.empty() || !rb || rb->params.empty()) return fail("malformed range");
    const std::string extR = reg(n.src[0]);
    const auto ax = static_cast<AxisKind>(n.arg.sub);
    if (ax == AxisKind::Global || ax == AxisKind::Local || ax == AxisKind::Warp) {
      const std::string rCoord = regs.r32(), endL = freshLbl("rng_end");
      if (ax == AxisKind::Global) {
        const std::string dim = (use2D && globalAxisIdx++ == 0u) ? ".y" : ".x", rC = regs.r32(), rN = regs.r32(), rT = regs.r32();
        mov(".u32", rC, "%ctaid" + dim); mov(".u32", rN, "%ntid" + dim); mov(".u32", rT, "%tid" + dim);
        insn("mad.lo.s32 " + rCoord + ", " + rC + ", " + rN + ", " + rT + ";");
      } else mov(".u32", rCoord, ax == AxisKind::Local ? ("%tid" + std::string((use2D && localAxisIdx++ == 0u) ? ".y" : ".x")) : "%laneid");
      const std::string idxR = cvt64(rCoord);
      bind(rb->params[0], idxR);
      brUnless("lt.s64", idxR, extR, endL);
      if (!emitRegion(rb->rgnId, std::nullopt)) return false;
      label(endL); return true;
    }
    const std::string idxR = regs.r64();
    bind(rb->params[0], idxR);
    mov(".s64", idxR, "0");
    return emitCountedLoop("lp", idxR, extR, "1", [&] { return emitRegion(rb->rgnId, std::nullopt); });
  }
  case Op::Reduce: {
    const RegionNode *rb = fg.findRegion(n.arg.b);
    if (n.src.size() < 2u || !rb || rb->params.empty()) return fail("malformed reduce");
    const PtxTyInfo i = ptxTyInfo(n.ty);
    const std::string acc = regs.alloc(i.rc), iv = regs.r64();
    bind(rb->params[0], iv); mov(i.arithTy, acc, reg(n.src[1])); mov(".s64", iv, "0");
    if (!emitCountedLoop("red", iv, reg(n.src[0]), "1", [&] { return emitReduceStep(rb->rgnId, acc, static_cast<AcOp>(n.arg.sub), n.ty); })) return false;
    bind(n.nodeId, acc); return true;
  }
  case Op::Join: case Op::Loop: {
    const RegionNode *sr = fg.findRegion(n.arg.b);
    if (!sr) return fail("join/loop missing region");
    for (size_t i = 0; i < sr->params.size(); ++i) {
      const UOpNode *pn = fg.findNode(sr->params[i]);
      const PtxTyInfo pi = pn ? ptxTyInfo(pn->ty) : ptxTyInfo(Ty::i64());
      const std::string r = regs.alloc(pi.rc);
      if (n.op == Op::Loop && i < n.src.size()) mov(pi.arithTy, r, reg(n.src[i]));
      bind(sr->params[i], r);
    }
    if (n.op == Op::Join) pendingJoins.push_back(sr->rgnId);
    return true;
  }
  default: return fail("unsupported statement op in PTX kernel: " + std::string(opName(n.op)));
  }
}

bool PtxKernelEmitter::emitRegion(RegionId rgnId, std::optional<std::pair<RegionId, std::string>> activeLoop) {
  const RegionNode *rn = fg.findRegion(rgnId);
  if (!rn) return fail("missing region");
  const size_t joinMark = pendingJoins.size();
  if (!emitStmtsSpan(rgnId, rn->stmts)) return false;
  const UOpNode *term = fg.findNode(rn->term);
  if (!term) return fail("missing terminator");
  switch (term->op) {
  case Op::Return:
    if (rn->kind == RegionKind::FnBody) {
      if (hasImplicitOut && !term->src.empty()) emitStoreVal(fg.retTy, outBufReg, reg(term->src[0]), false);
      insn("ret;");
    }
    break;
  case Op::Unreachable: insn("ret;"); break;
  case Op::Switch: {
    if (term->src.empty()) return fail("switch missing scrutinee");
    const UOpNode *sNd = fg.findNode(term->src[0]);
    const PtxTyInfo si = sNd ? ptxTyInfo(sNd->ty) : ptxTyInfo(Ty::i64());
    const std::string endL = freshLbl("sw_end");
    std::vector<std::string> armL;
    for (const SwitchArm &arm : term->arg.switchArms) {
      armL.push_back(freshLbl("sw_arm"));
      if (si.rc == PtxRegClass::Pred) insn((arm.key.isZero() ? "@!" : "@") + reg(term->src[0]) + " bra " + armL.back() + ";");
      else {
        const std::string pm = regs.rP();
        op("setp.eq" + std::string(si.arithTy), pm, reg(term->src[0]), arm.key.toDecimal());
        insn("@" + pm + " bra " + armL.back() + ";");
      }
    }
    if (!emitRegion(term->arg.b, activeLoop)) return false;
    insn("bra " + endL + ";");
    for (size_t i = 0; i < term->arg.switchArms.size(); ++i) {
      label(armL[i]); if (!emitRegion(term->arg.switchArms[i].target, activeLoop)) return false; insn("bra " + endL + ";");
    }
    label(endL); break;
  }
  case Op::Jump: {
    const RegionId targetR = term->arg.b;
    const RegionNode *tr = fg.findRegion(targetR);
    if (!tr) return fail("jump missing target");
    if (tr->kind == RegionKind::Loop) {
      if (activeLoop && activeLoop->first == targetR) {
        std::vector<std::string> tmps;
        for (size_t i = 0; i < tr->params.size() && i < term->src.size(); ++i) {
          const PtxTyInfo pi = ptxTyInfo(fg.findNode(tr->params[i])->ty);
          tmps.push_back(regs.alloc(pi.rc)); mov(pi.arithTy, tmps.back(), reg(term->src[i]));
        }
        for (size_t i = 0; i < tmps.size(); ++i) mov(ptxTyInfo(fg.findNode(tr->params[i])->ty).arithTy, reg(tr->params[i]), tmps[i]);
        insn("bra " + activeLoop->second + ";");
      } else {
        const std::string lp = freshLbl("loop_r" + std::to_string(targetR));
        label(lp); if (!emitRegion(targetR, std::make_pair(targetR, lp))) return false;
      }
    } else if (tr->kind == RegionKind::Join) {
      for (size_t i = 0; i < tr->params.size() && i < term->src.size(); ++i)
        mov(ptxTyInfo(fg.findNode(tr->params[i])->ty).arithTy, reg(tr->params[i]), reg(term->src[i]));
      insn("bra L_join_r" + std::to_string(targetR) + ";");
    } else return fail("invalid jump target region kind");
    break;
  }
  default: return fail("unsupported terminator in PTX kernel: " + std::string(opName(term->op)));
  }
  while (pendingJoins.size() > joinMark) {
    const RegionId jid = pendingJoins.back(); pendingJoins.pop_back();
    label("L_join_r" + std::to_string(jid)); if (!emitRegion(jid, activeLoop)) return false;
  }
  return true;
}

Result<std::string> PtxKernelEmitter::run() {
  return runKernel(
      "PTX", [&] { return tryEmitAmpereTensorMma(); }, [&] { return tryEmitWarpButterflyReduce(); },
      [&] { loadRootParams(); declareHoistedLocalAllocs(); return emitRegion(fg.root, std::nullopt); },
      [&] { return wrapKernel(); });
}

} // namespace ptx

Result<PtxEmitResult> emitPTX(const UIRModule &, const std::vector<GpuKernelSpec> &kernels, const HwTarget &target) {
  std::string hdr = "// Generated by idris-llvm PTX backend (" + std::string(target.name) +
                    ", warp=" + std::to_string(target.warpWidth) + ")\n.version 8.0\n.target sm_86\n.address_size 64\n\n";
  auto res = gpu::emitGpuKernels(kernels, std::move(hdr), [](const GpuKernelSpec &k) { return ptx::PtxKernelEmitter(k).run(); });
  if (!res) return std::unexpected(res.error());
  return PtxEmitResult{std::move(res->first), std::move(res->second)};
}

} // namespace idr
