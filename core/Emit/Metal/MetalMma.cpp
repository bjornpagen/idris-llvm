// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Specialized Apple Metal simdgroup_matrix 8x8 MMA GEMM and 32-wide SIMDgroup
// parallel reduction kernels.

#include "Emit/Metal/MetalInternal.h"

namespace idr::mtl {

bool MetalKernelEmitter::tryEmitTensorMmaKernel() {
  auto m = matchMmaKernel();
  if (!m) return false;
  const GpuKernelParam &pA = spec.params[m->aIdx], &pB = spec.params[m->bIdx], &pC = spec.params[m->cIdx];
  const Ty elemTy = pC.ty.elems.empty() ? Ty::f32() : pC.ty.elems[0];
  const bool useHalf = elemTy.tag == TyTag::TF16 && !pA.ty.elems.empty() && pA.ty.elems[0].tag == TyTag::TF16 &&
                       !pB.ty.elems.empty() && pB.ty.elems[0].tag == TyTag::TF16;
  const std::string mt = useHalf ? "half" : "float", mty = useHalf ? "simdgroup_half8x8" : "simdgroup_float8x8",
                    zl = useHalf ? "half(0.0h)" : "0.0f";

  bindRootParams();
  auto dimExpr = [&](UOpId node, size_t scIdx, std::string fb) {
    if (node != kNoUOp) {
      if (auto c = gpu::constInt64(fg, node); c && *c > 0) return std::to_string(*c) + "ul";
      return "ulong(" + nameOf(node) + ")";
    }
    return scIdx < m->scalars.size() ? ("ulong(" + spec.params[m->scalars[scIdx]].name + ")") : fb;
  };
  const std::string eM = dimExpr(m->mNode, 0u, "8ul"),
                    eN = dimExpr(m->nNode, 1u, eM),
                    eK = dimExpr(m->kNode, 2u, eN);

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
  auto m = matchWarpReduceKernel();
  if (!m) return false;
  const auto [rootR, redBody, redNd, redPos] = *m;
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
    line(1, "}");
  } else {
    line(1, "threadgroup " + tnm + " _smem[1024];");
    lines(1, {"_smem[lid] = _acc;", "threadgroup_barrier(mem_flags::mem_threadgroup);",
              "for (uint _s = tg_size >> 1u; _s > 0u; _s >>= 1u) {"});
    line(2, "if (lid < _s) { _smem[lid] = " + mslCombine(ac, "_smem[lid]", "_smem[lid + _s]") + "; }");
    lines(1, {"  threadgroup_barrier(mem_flags::mem_threadgroup);", "}"});
    line(1, tnm + " " + rv + " = _smem[0];");
  }
  bindVar(redNd->nodeId, rv);

  line(1, "if (lid == 0u) {");
  line(2, "if (tgid == 0u) { " + rv + " = " + mslCombine(ac, nameOf(redNd->src[1]), rv) + "; }");
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(rootR->stmts).subspan(redPos + 1u), 2u)) return true;
  if (const UOpNode *term = fg.findNode(rootR->term); term && term->op == Op::Return && hasImplicitOut && !term->src.empty())
    line(2, "out_result[tgid] = " + nameOf(term->src[0]) + ";");
  lines(0, {"  }", "}"});
  return true;
}

} // namespace idr::mtl
