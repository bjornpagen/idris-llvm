// SPDX-License-Identifier: 0BSD
// Copyright (c) 2026 Bjorn Pagen
// Specialized Apple Metal simdgroup_matrix MMA GEMM (L2 CTA swizzle, vec4
// padded SRAM / direct simdgroup_load, F16->F32, fused epilogue), 1-pass vec4
// online Softmax/LayerNorm, and SIMDgroup reductions.

#include "Emit/Metal/MetalInternal.h"

namespace idr::mtl {

bool MetalKernelEmitter::tryEmitTensorMmaKernel() {
  auto m = matchMmaKernel(); if (!m) return false;
  const GpuKernelParam &pA = spec.params[m->aIdx], &pB = spec.params[m->bIdx], &pC = spec.params[m->cIdx];
  const Ty elemTy = pC.ty.elems.empty() ? Ty::f32() : pC.ty.elems[0];
  const bool inHalf = !pA.ty.elems.empty() && pA.ty.elems[0].tag == TyTag::TF16 && !pB.ty.elems.empty() && pB.ty.elems[0].tag == TyTag::TF16;
  const bool accHalf = inHalf && elemTy.tag == TyTag::TF16;
  const std::string it = inHalf ? "half" : "float", at = accHalf ? "half" : "float", v4 = inHalf ? "half4" : "float4",
                    mIn = inHalf ? "simdgroup_half8x8" : "simdgroup_float8x8", mAcc = accHalf ? "simdgroup_half8x8" : "simdgroup_float8x8",
                    zl = inHalf ? "half(0.0h)" : "0.0f", azl = accHalf ? "half(0.0h)" : "0.0f", outTy(mslTyInfo(elemTy).name);
  const UOpNode *redNd = m->redNode != kNoUOp ? fg.findNode(m->redNode) : nullptr;
  const std::string redTy = redNd ? std::string(mslTyInfo(redNd->ty).name) : std::string("float");
  const bool vec4Ok = (mslTyInfo(pA.ty).name == it && mslTyInfo(pB.ty).name == it);
  const bool directOut = m->epiNodes.empty() && (outTy == at);

  bindRootParams();
  auto dimExpr = [&](UOpId node, size_t scIdx, std::string fb) {
    if (node != kNoUOp) { if (auto c = gpu::constInt64(fg, node); c && *c > 0) return std::to_string(*c) + "u"; return "uint(" + nameOf(node) + ")"; }
    return scIdx < m->scalars.size() ? ("uint(" + spec.params[m->scalars[scIdx]].name + ")") : fb;
  };
  const std::string eM = dimExpr(m->mNode, 0u, "8u"), eN = dimExpr(m->nNode, 1u, eM), eK = dimExpr(m->kNode, 2u, eN);
  auto emitStoreEpi = [&](uint32_t ind, std::string_view accExpr) {
    if (m->epiNodes.empty()) { line(ind, pC.name + "[ulong(gr) * dim_n + gc] = " + outTy + "(" + std::string(accExpr) + ");"); return true; }
    for (UOpId u : m->epiNodes) if (u < emitted.size()) emitted[u] = false;
    if (m->rowParam != kNoUOp) bindVar(m->rowParam, "long(gr)");
    if (m->colParam != kNoUOp) bindVar(m->colParam, "long(gc)");
    const std::string rv = "v" + std::to_string(m->redNode);
    line(ind, "const " + redTy + " " + rv + " = " + redTy + "(" + std::string(accExpr) + ");"); bindVar(m->redNode, rv);
    for (UOpId u : m->epiNodes) if (const UOpNode *un = fg.findNode(u); un && !emitStmt(*un, ind)) return false;
    line(ind, pC.name + "[ulong(gr) * dim_n + gc] = " + outTy + "(" + nameOf(m->storeVal) + ");"); return true;
  };
  auto emitTileLoad = [&](const char *tNm, const std::string &buf, const char *R, const char *C, const char *ld,
                          const char *rBase, const char *rLim, const char *cBase, const char *cLim, const char *stride) {
    const std::string dst = std::string(tNm) + "[r * " + ld + " + (IDR_SWIZZLE ? (c ^ ((r & kSwzM) << 2u)) : c)]";
    const std::string src = it + "(" + buf + "[(" + rBase + " + r) * " + stride + " + (" + cBase + " + c)])";
    if (vec4Ok) {
      line(2, std::string("if (!IDR_SWIZZLE && ") + rBase + " + " + R + " <= " + rLim + " && " + cBase + " + " + C + " <= " + cLim + " && ((" + stride + " | " + ld + ") & 3u) == 0u) {");
      line(3, std::string("for (uint e = tid; e < (") + R + " * " + C + ") >> 2u; e += ntid) { const uint r = (e << 2u) / " + C + ", c = (e << 2u) % " + C + "; *((threadgroup " + v4 + "*)(" + tNm + " + r * " + ld + " + c)) = *((device const " + v4 + "*)(" + buf + " + (" + rBase + " + r) * " + stride + " + " + cBase + " + c)); }");
      line(2, std::string("} else { for (uint e = tid; e < ") + R + " * " + C + "; e += ntid) { const uint r = e / " + C + ", c = e % " + C + "; " + dst + " = (" + rBase + " + r < " + rLim + " && " + cBase + " + c < " + cLim + ") ? " + src + " : " + zl + "; } }");
    } else {
      line(2, std::string("for (uint e = tid; e < ") + R + " * " + C + "; e += ntid) { const uint r = e / " + C + ", c = e % " + C + "; " + dst + " = (" + rBase + " + r < " + rLim + " && " + cBase + " + c < " + cLim + ") ? " + src + " : " + zl + "; }");
    }
  };

  for (auto [nm, dv] : std::initializer_list<std::pair<const char *, const char *>>{
           {"IDR_BM", "8u"}, {"IDR_BN", "8u"}, {"IDR_BK", "16u"}, {"IDR_SG_M", "1u"}, {"IDR_SG_N", "1u"},
           {"IDR_SWIZZLE", "0u"}, {"IDR_SCALAR", "0u"}, {"IDR_UNROLL", "1u"}, {"IDR_DIRECT", "0u"}, {"IDR_PAD", inHalf ? "8u" : "4u"}})
    line(0, std::string("#ifndef ") + nm + "\n#define " + nm + " " + dv + "\n#endif");
  emitSignature(false);
  lines(1, {"constexpr uint BM = IDR_BM, BN = IDR_BN, BK = IDR_BK, SGM = IDR_SG_M, SGN = IDR_SG_N, ntid = SGM * SGN * 32u;",
            "constexpr uint ldA = BK + IDR_PAD, ldB = (BN == 8u && IDR_PAD == 8u) ? 12u : (BN + IDR_PAD), kSwzM = (BK >= 16u && BN >= 16u) ? 3u : 0u;",
            "const uint dim_m = " + eM + ", dim_n = " + eN + ", dim_k = " + eK + ";",
            "const uint row_base = tgid2.y * BM, col_base = tgid2.x * BN;",
            "if (row_base >= dim_m || col_base >= dim_n) { return; }",
            "const uint tid = simd_id * 32u + simd_lane;",
            "#if !IDR_SCALAR", "constexpr uint TM = (BM / SGM) / 8u, TN = (BN / SGN) / 8u;",
            "const uint sg_r = (simd_id / SGN) * (TM * 8u), sg_c = (simd_id % SGN) * (TN * 8u);",
            mAcc + " acc[TM][TN]; " + mIn + " mA[TM], mB[TN];",
            "for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) acc[mi][ni] = make_filled_simdgroup_matrix<" + at + ", 8, 8>(" + azl + ");",
            "#if IDR_DIRECT",
            "device const " + it + "* gA = " + pA.name + " + (row_base + sg_r) * dim_k; device const " + it + "* gB = " + pB.name + " + col_base + sg_c;",
            "for (uint kb = 0u; kb < dim_k; kb += BK) {", "#if IDR_UNROLL > 1\n#pragma unroll\n#endif",
            "  for (uint kk = 0u; kk < BK; kk += 8u) {",
            "    for (uint mi = 0u; mi < TM; ++mi) simdgroup_load(mA[mi], gA + mi * 8u * dim_k + kb + kk, dim_k);",
            "    for (uint ni = 0u; ni < TN; ++ni) simdgroup_load(mB[ni], gB + (kb + kk) * dim_n + ni * 8u, dim_n);",
            "    for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) simdgroup_multiply_accumulate(acc[mi][ni], mA[mi], mB[ni], acc[mi][ni]);",
            "  } }", "#else",
            "threadgroup " + it + " tileA[BM * ldA], tileB[BK * ldB];", "#endif",
            "#else", "threadgroup " + it + " tileA[BM * ldA], tileB[BK * ldB];",
            "constexpr uint RT = (BM * BN + SGM * SGN * 32u - 1u) / (SGM * SGN * 32u);",
            at + " sAcc[RT]; for (uint i = 0u; i < RT; ++i) sAcc[i] = " + azl + ";", "#endif",
            "#if IDR_SCALAR || !IDR_DIRECT", "for (uint kb = 0u; kb < dim_k; kb += BK) {"});
  emitTileLoad("tileA", pA.name, "BM", "BK", "ldA", "row_base", "dim_m", "kb", "dim_k", "dim_k");
  emitTileLoad("tileB", pB.name, "BK", "BN", "ldB", "kb", "dim_k", "col_base", "dim_n", "dim_n");
  lines(2, {"threadgroup_barrier(mem_flags::mem_threadgroup);", "#if !IDR_SCALAR", "#if IDR_UNROLL > 1\n#pragma unroll\n#endif",
            "for (uint kk = 0u; kk < BK; kk += 8u) {",
            "  for (uint mi = 0u; mi < TM; ++mi) simdgroup_load(mA[mi], tileA + (sg_r + mi * 8u) * ldA + kk, ldA);",
            "  for (uint ni = 0u; ni < TN; ++ni) simdgroup_load(mB[ni], tileB + kk * ldB + (sg_c + ni * 8u), ldB);",
            "  for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) simdgroup_multiply_accumulate(acc[mi][ni], mA[mi], mB[ni], acc[mi][ni]); }",
            "#else", "for (uint i = 0u, e = tid; e < BM * BN; ++i, e += ntid) { const uint r = e / BN, c = e % BN; " + at + " v = sAcc[i];",
            "#if IDR_UNROLL > 1\n#pragma unroll\n#endif",
            "  for (uint k = 0u; k < BK; ++k) v = fma(" + at + "(tileA[r * ldA + (IDR_SWIZZLE ? (k ^ ((r & kSwzM) << 2u)) : k)]), " + at + "(tileB[k * ldB + (IDR_SWIZZLE ? (c ^ ((k & kSwzM) << 2u)) : c)]), v);",
            "  sAcc[i] = v; }", "#endif", "threadgroup_barrier(mem_flags::mem_threadgroup); }", "#endif",
            "#if !IDR_SCALAR"});
  if (directOut) {
    lines(1, {"if (row_base + BM <= dim_m && col_base + BN <= dim_n) {",
              "  for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) simdgroup_store(acc[mi][ni], " + pC.name + " + ulong(row_base + sg_r + mi * 8u) * dim_n + col_base + sg_c + ni * 8u, dim_n);",
              "  return; }\n#if !IDR_DIRECT"});
  }
  lines(1, {"threadgroup " + at + " tileC[SGM * SGN * 96u]; threadgroup " + at + "* sC = tileC + simd_id * 96u;",
            "for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) {",
            "  simdgroup_store(acc[mi][ni], sC, 12ul); simdgroup_barrier(mem_flags::mem_threadgroup);",
            "  for (uint e = simd_lane; e < 64u; e += 32u) { const uint gr = row_base + sg_r + mi * 8u + (e >> 3u), gc = col_base + sg_c + ni * 8u + (e & 7u); if (gr < dim_m && gc < dim_n) {"});
  if (!emitStoreEpi(4u, "sC[(e >> 3u) * 12u + (e & 7u)]")) return true;
  lines(1, {std::string("  } } simdgroup_barrier(mem_flags::mem_threadgroup); }") + (directOut ? "\n#endif" : ""), "#else",
            "for (uint i = 0u, e = tid; e < BM * BN; ++i, e += ntid) { const uint gr = row_base + (e / BN), gc = col_base + (e % BN); if (gr < dim_m && gc < dim_n) {"});
  if (!emitStoreEpi(3u, "sAcc[i]")) return true;
  lines(0, {"  } }", "#endif", "}"}); return true;
}

bool MetalKernelEmitter::tryEmitWarpReduceKernel() {
  auto ulExpr = [&](UOpId node) { if (auto c = gpu::constInt64(fg, node); c && *c > 0) return std::to_string(*c) + "ul"; return "ulong(" + nameOf(node) + ")"; };
  if (auto nm = matchOnlineNormKernel()) {
    bindRootParams(); emitSignature(true);
    const std::string &inN = spec.params[nm->inIdx].name, &outN = spec.params[nm->outIdx].name;
    const std::string outTy(mslTyInfo(spec.params[nm->outIdx].ty).name);
    const bool f32IO = (mslTyInfo(spec.params[nm->inIdx].ty).name == "float" && outTy == "float");
    line(1, "const ulong cols = " + ulExpr(nm->colsNode) + ";");
    line(1, nm->hasRows ? ("const ulong rows = " + ulExpr(nm->rowsNode) + ", row = ulong(tgid); if (row >= rows) return; const ulong base = row * cols;") : "const ulong base = 0ul;");
    line(1, "threadgroup float _sm[32], _sd[32], _sc[32]; const uint nw = (tg_size + 31u) >> 5u;");
    if (nm->kind == gpu::NormKind::Softmax) {
      if (f32IO) {
        lines(1, {"if ((cols & 3ul) == 0ul && cols <= ulong(tg_size) * 32ul) { const ulong vcols = cols >> 2u; float4 reg[8]; uint nr = 0u; float m = -INFINITY, d = 0.0f;",
                  "  for (ulong vc = ulong(lid); vc < vcols; vc += ulong(tg_size), ++nr) { const float4 v = ((device const float4*)(" + inN + " + base))[vc]; reg[nr] = v;",
                  "    const float mv = max(max(v.x, v.y), max(v.z, v.w)), mn = max(m, mv); const float4 ev = exp(v - mn);",
                  "    d = (d > 0.0f ? d * exp(m - mn) : 0.0f) + (ev.x + ev.y + ev.z + ev.w); m = mn; }",
                  "  float gm = simd_max(m), gd = simd_sum(d > 0.0f ? d * exp(m - gm) : 0.0f);",
                  "  if (nw > 1u) { if (simd_lane == 0u) { _sm[simd_id] = gm; _sd[simd_id] = gd; } threadgroup_barrier(mem_flags::mem_threadgroup);",
                  "    if (simd_id == 0u) { const float vm = (simd_lane < nw) ? _sm[simd_lane] : -INFINITY, vd = (simd_lane < nw) ? _sd[simd_lane] : 0.0f;",
                  "      const float g2 = simd_max(vm), d2 = simd_sum(vd > 0.0f ? vd * exp(vm - g2) : 0.0f); if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = d2; } }",
                  "    threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; gd = _sd[0]; }",
                  "  const float inv_d = 1.0f / gd; for (uint r = 0u; r < nr; ++r) ((device float4*)(" + outN + " + base))[ulong(lid) + ulong(r) * ulong(tg_size)] = exp(reg[r] - gm) * inv_d; return; }"});
      }
      lines(1, {"float m = -INFINITY, d = 0.0f; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) {",
                "  const float x = float(" + inN + "[base + c]), mn = max(m, x); d = (d > 0.0f ? d * exp(m - mn) : 0.0f) + exp(x - mn); m = mn; }",
                "float gm = simd_max(m), gd = simd_sum(d > 0.0f ? d * exp(m - gm) : 0.0f);",
                "if (nw > 1u) { if (simd_lane == 0u) { _sm[simd_id] = gm; _sd[simd_id] = gd; } threadgroup_barrier(mem_flags::mem_threadgroup);",
                "  if (simd_id == 0u) { const float vm = (simd_lane < nw) ? _sm[simd_lane] : -INFINITY, vd = (simd_lane < nw) ? _sd[simd_lane] : 0.0f;",
                "    const float g2 = simd_max(vm), d2 = simd_sum(vd > 0.0f ? vd * exp(vm - g2) : 0.0f); if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = d2; } }",
                "  threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; gd = _sd[0]; }",
                "const float inv_d = 1.0f / gd; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) " + outN + "[base + c] = " + outTy + "(exp(float(" + inN + "[base + c]) - gm) * inv_d);"});
    } else {
      const std::string eps = nm->epsIdx ? ("float(" + spec.params[*nm->epsIdx].name + ")") : formatFloatLit(static_cast<double>(nm->epsLit), Ty::f32());
      if (f32IO) {
        const std::string aff = (nm->gammaIdx && nm->betaIdx) ? ("y = fma(y, ((device const float4*)(" + spec.params[*nm->gammaIdx].name + "))[vc], ((device const float4*)(" + spec.params[*nm->betaIdx].name + "))[vc]); ") : "";
        lines(1, {"if ((cols & 3ul) == 0ul && cols <= ulong(tg_size) * 32ul) { const uint vcols = uint(cols >> 2u); float4 reg[8]; uint nr = 0u; float s1 = 0.0f;",
                  "  for (uint vc = lid; vc < vcols; vc += tg_size, ++nr) { const float4 v = ((device const float4*)(" + inN + " + base))[vc]; reg[nr] = v; s1 += (v.x + v.y) + (v.z + v.w); }",
                  "  float gm = simd_sum(s1); if (nw > 1u) { if (simd_lane == 0u) _sm[simd_id] = gm; threadgroup_barrier(mem_flags::mem_threadgroup);",
                  "    if (simd_id == 0u) { const float g2 = simd_sum((simd_lane < nw) ? _sm[simd_lane] : 0.0f); if (simd_lane == 0u) _sm[0] = g2; } threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; }",
                  "  gm /= float(cols); float s2 = 0.0f; for (uint r = 0u; r < nr; ++r) { const float4 dv = reg[r] - gm; s2 += dot(dv, dv); }",
                  "  float gv = simd_sum(s2); if (nw > 1u) { if (simd_lane == 0u) _sd[simd_id] = gv; threadgroup_barrier(mem_flags::mem_threadgroup);",
                  "    if (simd_id == 0u) { const float g2 = simd_sum((simd_lane < nw) ? _sd[simd_lane] : 0.0f); if (simd_lane == 0u) _sd[0] = g2; } threadgroup_barrier(mem_flags::mem_threadgroup); gv = _sd[0]; }",
                  "  const float inv_s = rsqrt(gv / float(cols) + " + eps + ");",
                  "  for (uint r = 0u; r < nr; ++r) { const uint vc = lid + r * tg_size; float4 y = (reg[r] - gm) * inv_s; " + aff + "((device float4*)(" + outN + " + base))[vc] = y; } return; }"});
      }
      lines(1, {"float mean = 0.0f, m2 = 0.0f, cnt = 0.0f; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) {",
                "  const float x = float(" + inN + "[base + c]); cnt += 1.0f; const float d = x - mean; mean += d / cnt; m2 = fma(d, x - mean, m2); }",
                "const float sc = simd_sum(cnt), sm = (sc > 0.0f) ? (simd_sum(cnt * mean) / sc) : 0.0f, dm = mean - sm, sm2 = simd_sum(fma(cnt, dm * dm, m2));",
                "float gm = sm, inv_s = rsqrt(sm2 / float(cols) + " + eps + ");",
                "if (nw > 1u) { if (simd_lane == 0u) { _sm[simd_id] = sm; _sd[simd_id] = sm2; _sc[simd_id] = sc; } threadgroup_barrier(mem_flags::mem_threadgroup);",
                "  if (simd_id == 0u) { const float vm = (simd_lane < nw) ? _sm[simd_lane] : 0.0f, v2 = (simd_lane < nw) ? _sd[simd_lane] : 0.0f, vc = (simd_lane < nw) ? _sc[simd_lane] : 0.0f;",
                "    const float g2 = simd_sum(vc * vm) / float(cols), d2 = vm - g2, gv = simd_sum(fma(vc, d2 * d2, v2)) / float(cols);",
                "    if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = rsqrt(gv + " + eps + "); } } threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; inv_s = _sd[0]; }",
                "for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) { float y = (float(" + inN + "[base + c]) - gm) * inv_s;"});
      if (nm->gammaIdx && nm->betaIdx) line(2, "y = fma(y, float(" + spec.params[*nm->gammaIdx].name + "[c]), float(" + spec.params[*nm->betaIdx].name + "[c]));");
      line(2, outN + "[base + c] = " + outTy + "(y); }");
    }
    line(0, "}"); return true;
  }

  auto m = matchWarpReduceKernel(); if (!m) return false;
  const auto [workR, redBody, redNd, redPos, rowParam, rowsNode] = *m;
  const auto ac = static_cast<AcOp>(redNd->arg.sub); const MslTyInfo info = mslTyInfo(redNd->ty);
  const std::string tnm(info.name), ident = mslIdentity(ac, redNd->ty), iv = "v" + std::to_string(redBody->params[0]), rv = "v" + std::to_string(redNd->nodeId);
  emitSignature(true); emitHoistedLocalAllocs(); bindRootParams();
  if (rowParam != kNoUOp) {
    const std::string rowV = "v" + std::to_string(rowParam); bindVar(rowParam, rowV);
    line(1, "const long " + rowV + " = long(tgid * max(1u, tg_size >> 5u) + simd_id); if (" + rowV + " >= long(" + ulExpr(rowsNode) + ")) return;");
    if (!emitStmtsSpan(workR->rgnId, std::span<const UOpId>(workR->stmts).first(redPos), 1u)) return true;
    bindVar(redBody->params[0], iv);
    line(1, tnm + " _acc = " + ident + ";\n  #pragma unroll 4\n  for (long " + iv + " = long(simd_lane); " + iv + " < " + nameOf(redNd->src[0]) + "; " + iv + " += 32l) {");
    if (!emitReduceBodyStep(redBody->rgnId, 2u, "_acc", ac)) return true;
    line(1, "} " + tnm + " " + rv + " = " + (info.supportsSimdIntrinsic ? (std::string(mslSimdFn(ac)) + "(_acc)") : std::string("_acc")) + ";");
    bindVar(redNd->nodeId, rv);
    line(1, "if (simd_lane == 0u) { " + rv + " = " + mslCombine(ac, nameOf(redNd->src[1]), rv) + ";");
    if (!emitStmtsSpan(workR->rgnId, std::span<const UOpId>(workR->stmts).subspan(redPos + 1u), 2u)) return true;
    lines(0, {"  }", "}"}); return true;
  }
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(workR->stmts).first(redPos), 1u)) return true;
  bindVar(redBody->params[0], iv);
  line(1, tnm + " _acc = " + ident + "; for (long " + iv + " = long(gid); " + iv + " < " + nameOf(redNd->src[0]) + "; " + iv + " += long(grid_size)) {");
  if (!emitReduceBodyStep(redBody->rgnId, 2u, "_acc", ac)) return true;
  line(1, "}");
  if (info.supportsSimdIntrinsic) {
    const std::string sfn(mslSimdFn(ac));
    lines(1, {"_acc = " + sfn + "(_acc); threadgroup " + tnm + " _smem[32]; if (simd_lane == 0u) _smem[simd_id] = _acc; threadgroup_barrier(mem_flags::mem_threadgroup);",
              tnm + " " + rv + " = " + ident + "; if (simd_id == 0u) { " + rv + " = " + sfn + "((simd_lane < ((tg_size + 31u) >> 5u)) ? _smem[simd_lane] : " + ident + "); }"});
  } else {
    lines(1, {"threadgroup " + tnm + " _smem[1024]; _smem[lid] = _acc; threadgroup_barrier(mem_flags::mem_threadgroup);",
              "for (uint _s = tg_size >> 1u; _s > 0u; _s >>= 1u) { if (lid < _s) _smem[lid] = " + mslCombine(ac, "_smem[lid]", "_smem[lid + _s]") + "; threadgroup_barrier(mem_flags::mem_threadgroup); }",
              tnm + " " + rv + " = _smem[0];"});
  }
  bindVar(redNd->nodeId, rv);
  line(1, "if (lid == 0u) { if (tgid == 0u) { " + rv + " = " + mslCombine(ac, nameOf(redNd->src[1]), rv) + "; }");
  if (!emitStmtsSpan(fg.root, std::span<const UOpId>(workR->stmts).subspan(redPos + 1u), 2u)) return true;
  if (const UOpNode *term = fg.findNode(workR->term); term && term->op == Op::Return && hasImplicitOut && !term->src.empty())
    line(2, "out_result[tgid] = " + nameOf(term->src[0]) + ";");
  lines(0, {"  }", "}"}); return true;
}

} // namespace idr::mtl
