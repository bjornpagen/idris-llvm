// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Specialized Apple Metal simdgroup_matrix 8x8 MMA GEMM and 32-wide SIMDgroup
// parallel reduction kernels.

#include "Emit/Metal/MetalInternal.h"

namespace idr::mtl {

bool MetalKernelEmitter::tryEmitTensorMmaKernel() {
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
  const Ty elemTy = pC.ty.elems.empty() ? Ty::f32() : pC.ty.elems[0];
  const bool useHalf = elemTy.tag == TyTag::TF16 && !pA.ty.elems.empty() && pA.ty.elems[0].tag == TyTag::TF16 &&
                       !pB.ty.elems.empty() && pB.ty.elems[0].tag == TyTag::TF16;
  const std::string mt = useHalf ? "half" : "float", mty = useHalf ? "simdgroup_half8x8" : "simdgroup_float8x8",
                    zl = useHalf ? "half(0.0h)" : "0.0f";

  bindRootParams();
  auto extExpr = [&](UOpId id) {
    if (auto c = constInt64(fg, id); c && *c > 0) return std::to_string(*c) + "ul";
    return "ulong(" + nameOf(id) + ")";
  };
  std::string eM, eN, eK;
  for (const UOpNode &n : fg.nodes) {
    if (n.op == Op::Range && !n.src.empty()) {
      const uint32_t d = rangeDepth(fg, n.home);
      if (d == 0u && eM.empty()) eM = extExpr(n.src[0]);
      else if (d == 1u && eN.empty()) eN = extExpr(n.src[0]);
    } else if (n.op == Op::Reduce && !n.src.empty() && eK.empty()) eK = extExpr(n.src[0]);
  }
  if (eM.empty()) eM = !scalars.empty() ? ("ulong(" + spec.params[scalars[0]].name + ")") : "8ul";
  if (eN.empty()) eN = scalars.size() >= 2u ? ("ulong(" + spec.params[scalars[1]].name + ")") : eM;
  if (eK.empty()) eK = scalars.size() >= 3u ? ("ulong(" + spec.params[scalars[2]].name + ")") : eN;

  emitSignature(false);
  line(1, "const ulong dim_m = " + eM + ", dim_n = " + eN + ", dim_k = " + eK + ";");
  lines(1, {"const ulong row_base = ulong(tgid2.y) * 8ul, col_base = ulong(tgid2.x) * 8ul;",
            "if (row_base >= dim_m || col_base >= dim_n) { return; }"});
  line(1, "threadgroup " + mt + " tileA[64], tileB[64], tileC[64];");
  line(1, mty + " acc = make_filled_simdgroup_matrix<" + mt + ", 8, 8>(" + zl + "), matA, matB;");
  lines(1, {"for (ulong kb = 0ul; kb < dim_k; kb += 8ul) {",
            "  for (uint e = simd_lane; e < 64u; e += 32u) {",
            "    const ulong r = ulong(e >> 3u), c = ulong(e & 7u);"});
  line(3, "tileA[e] = (row_base + r < dim_m && kb + c < dim_k) ? " + mt + "(" + pA.name + "[(row_base + r) * dim_k + (kb + c)]) : " + zl + ";");
  line(3, "tileB[e] = (kb + r < dim_k && col_base + c < dim_n) ? " + mt + "(" + pB.name + "[(kb + r) * dim_n + (col_base + c)]) : " + zl + ";");
  lines(2, {"}", "threadgroup_barrier(mem_flags::mem_threadgroup);",
            "simdgroup_load(matA, tileA, 8ul);", "simdgroup_load(matB, tileB, 8ul);",
            "simdgroup_multiply_accumulate(acc, matA, matB, acc);",
            "threadgroup_barrier(mem_flags::mem_threadgroup);"});
  lines(1, {"}", "simdgroup_store(acc, tileC, 8ul);", "threadgroup_barrier(mem_flags::mem_threadgroup);",
            "for (uint e = simd_lane; e < 64u; e += 32u) {",
            "  const ulong gr = row_base + ulong(e >> 3u), gc = col_base + ulong(e & 7u);"});
  line(2, "if (gr < dim_m && gc < dim_n) { " + pC.name + "[gr * dim_n + gc] = " + std::string(mslTyInfo(elemTy).name) + "(tileC[e]); }");
  lines(0, {"  }", "}"});
  return true;
}

bool MetalKernelEmitter::tryEmitWarpReduceKernel() {
  const RegionNode *rootR = fg.findRegion(fg.root);
  if (!rootR) return false;
  size_t redPos = rootR->stmts.size();
  const UOpNode *redNd = nullptr;
  for (size_t i = 0; i < rootR->stmts.size(); ++i) {
    if (const UOpNode *c = fg.findNode(rootR->stmts[i]); c && c->op == Op::Reduce) { redPos = i; redNd = c; break; }
  }
  if (!redNd || redNd->src.size() < 2u) return false;
  const RegionNode *redBody = fg.findRegion(redNd->arg.b);
  if (!redBody || redBody->params.empty()) return false;

  const auto ac = static_cast<AcOp>(redNd->arg.sub);
  const MslTyInfo info = mslTyInfo(redNd->ty);
  const std::string tnm(info.name), ident = mslIdentity(ac, redNd->ty);

  emitSignature(true); emitHoistedLocalAllocs(); bindRootParams();
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(rootR->stmts).first(redPos), 1u)) return true;

  const std::string iv = "v" + std::to_string(redBody->params[0]), rv = "v" + std::to_string(redNd->nodeId);
  bindVar(redBody->params[0], iv);
  line(1, tnm + " _acc = " + ident + ";");
  line(1, "for (long " + iv + " = long(gid); " + iv + " < " + nameOf(redNd->src[0]) + "; " + iv + " += long(grid_size)) {");
  if (!emitReduceBodyStep(redBody->rgnId, 2u, "_acc", ac)) return true;
  line(1, "}");

  if (info.supportsSimdIntrinsic) {
    const std::string sfn(mslSimdFn(ac));
    line(1, "_acc = " + sfn + "(_acc);");
    line(1, "threadgroup " + tnm + " _smem[32];");
    lines(1, {"if (simd_lane == 0u) { _smem[simd_id] = _acc; }", "threadgroup_barrier(mem_flags::mem_threadgroup);"});
    line(1, tnm + " " + rv + " = " + ident + ";");
    line(1, "if (simd_id == 0u) {");
    line(2, tnm + " _v = (simd_lane < ((tg_size + 31u) / 32u)) ? _smem[simd_lane] : " + ident + ";");
    line(2, rv + " = " + sfn + "(_v);");
    line(2, "if (simd_lane == 0u && tgid == 0u) { " + rv + " = " + mslCombine(ac, nameOf(redNd->src[1]), rv) + "; }");
    line(1, "}");
  } else {
    line(1, "threadgroup " + tnm + " _smem[1024];");
    lines(1, {"_smem[lid] = _acc;", "threadgroup_barrier(mem_flags::mem_threadgroup);",
              "for (uint _s = tg_size >> 1u; _s > 0u; _s >>= 1u) {"});
    line(2, "if (lid < _s) { _smem[lid] = " + mslCombine(ac, "_smem[lid]", "_smem[lid + _s]") + "; }");
    lines(1, {"  threadgroup_barrier(mem_flags::mem_threadgroup);", "}"});
    line(1, tnm + " " + rv + " = _smem[0];");
    line(1, "if (lid == 0u && tgid == 0u) { " + rv + " = " + mslCombine(ac, nameOf(redNd->src[1]), rv) + "; }");
  }
  bindVar(redNd->nodeId, rv);

  line(1, "if (lid == 0u) {");
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(rootR->stmts).subspan(redPos + 1u), 2u)) return true;
  if (const UOpNode *term = fg.findNode(rootR->term); term && term->op == Op::Return && hasImplicitOutBuf && !term->src.empty())
    line(2, "out_result[tgid] = " + nameOf(term->src[0]) + ";");
  lines(0, {"  }", "}"});
  return true;
}

} // namespace idr::mtl
