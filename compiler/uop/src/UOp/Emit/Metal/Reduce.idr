-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Specialized Apple Metal vec4 Online Softmax,
||| Welford Online LayerNorm, and SIMDgroup warp-reduction emitters.
module UOp.Emit.Metal.Reduce

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Expr
import UOp.Emit.Metal.Mma
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.Types

%default total

ulExprM : IndexedGraph -> MetalState -> UOpId -> String
ulExprM ig st u =
  case constInt64M ig u of
    Just c  => if c > 0 then show c ++ "ul" else "ulong(" ++ nameOf st u ++ ")"
    Nothing => "ulong(" ++ nameOf st u ++ ")"

emitOnlineNormKernel : GpuKernelSpec -> IndexedGraph -> OnlineNormMatch -> MetalState -> Either String MetalState
emitOnlineNormKernel spec ig nm st0 = do
  pIn <- paramAt spec nm.inIdx
  pOut <- paramAt spec nm.outIdx
  pEps <- traverse (paramAt spec) nm.epsIdx
  gamma <- traverse (paramAt spec) nm.gammaIdx
  beta <- traverse (paramAt spec) nm.betaIdx
  let outTy = (mslTyInfo pOut.ty).name
      f32IO = (mslTyInfo pIn.ty).name == "float" && outTy == "float"
      st1   = emitSignature spec ig True (bindRootParams spec ig st0)
      rowLn = case (nm.hasRows, nm.rowsNode) of
                (True, Just rn) => "const ulong rows = " ++ ulExprM ig st1 rn ++ ", row = ulong(tgid); if (row >= rows) return; const ulong base = row * cols;"
                _               => "const ulong base = 0ul;"
      st2   = emitLines 1
                [ "const ulong cols = " ++ ulExprM ig st1 nm.colsNode ++ ";"
                , rowLn
                , "threadgroup float _sm[32], _sd[32], _sc[32]; const uint nw = (tg_size + 31u) >> 5u;"
                ] st1
      st3   = case nm.kind of
                NormSoftmax =>
                  let stV = if f32IO then
                              emitLines 1
                                [ "if ((cols & 3ul) == 0ul && cols <= ulong(tg_size) * 32ul) { const ulong vcols = cols >> 2u; float4 reg[8]; uint nr = 0u; float m = -INFINITY, d = 0.0f;"
                                , "  for (ulong vc = ulong(lid); vc < vcols; vc += ulong(tg_size), ++nr) { const float4 v = ((device const float4*)(" ++ pIn.name ++ " + base))[vc]; reg[nr] = v;"
                                , "    const float mv = max(max(v.x, v.y), max(v.z, v.w)), mn = max(m, mv); const float4 ev = exp(v - mn);"
                                , "    d = (d > 0.0f ? d * exp(m - mn) : 0.0f) + (ev.x + ev.y + ev.z + ev.w); m = mn; }"
                                , "  float gm = simd_max(m), gd = simd_sum(d > 0.0f ? d * exp(m - gm) : 0.0f);"
                                , "  if (nw > 1u) { if (simd_lane == 0u) { _sm[simd_id] = gm; _sd[simd_id] = gd; } threadgroup_barrier(mem_flags::mem_threadgroup);"
                                , "    if (simd_id == 0u) { const float vm = (simd_lane < nw) ? _sm[simd_lane] : -INFINITY, vd = (simd_lane < nw) ? _sd[simd_lane] : 0.0f;"
                                , "      const float g2 = simd_max(vm), d2 = simd_sum(vd > 0.0f ? vd * exp(vm - g2) : 0.0f); if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = d2; } }"
                                , "    threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; gd = _sd[0]; }"
                                , "  const float inv_d = 1.0f / gd; for (uint r = 0u; r < nr; ++r) ((device float4*)(" ++ pOut.name ++ " + base))[ulong(lid) + ulong(r) * ulong(tg_size)] = exp(reg[r] - gm) * inv_d; return; }"
                                ] st2
                            else st2
                  in emitLines 1
                       [ "float m = -INFINITY, d = 0.0f; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) {"
                       , "  const float x = float(" ++ pIn.name ++ "[base + c]), mn = max(m, x); d = (d > 0.0f ? d * exp(m - mn) : 0.0f) + exp(x - mn); m = mn; }"
                       , "float gm = simd_max(m), gd = simd_sum(d > 0.0f ? d * exp(m - gm) : 0.0f);"
                       , "if (nw > 1u) { if (simd_lane == 0u) { _sm[simd_id] = gm; _sd[simd_id] = gd; } threadgroup_barrier(mem_flags::mem_threadgroup);"
                       , "  if (simd_id == 0u) { const float vm = (simd_lane < nw) ? _sm[simd_lane] : -INFINITY, vd = (simd_lane < nw) ? _sd[simd_lane] : 0.0f;"
                       , "    const float g2 = simd_max(vm), d2 = simd_sum(vd > 0.0f ? vd * exp(vm - g2) : 0.0f); if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = d2; } }"
                       , "  threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; gd = _sd[0]; }"
                       , "const float inv_d = 1.0f / gd; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) " ++ pOut.name ++ "[base + c] = " ++ outTy ++ "(exp(float(" ++ pIn.name ++ "[base + c]) - gm) * inv_d);"
                       ] stV
                NormLayerNorm =>
                  let eps = maybe (formatMslFloatBits nm.epsBits "float" TF32) (\p => "float(" ++ p.name ++ ")") pEps
                      aff = case (gamma, beta) of
                              (Just g, Just b) => "y = fma(y, ((device const float4*)(" ++ g.name ++ "))[vc], ((device const float4*)(" ++ b.name ++ "))[vc]); "
                              _                  => ""
                      stV = if f32IO then
                              emitLines 1
                                [ "if ((cols & 3ul) == 0ul && cols <= ulong(tg_size) * 32ul) { const uint vcols = uint(cols >> 2u); float4 reg[8]; uint nr = 0u; float s1 = 0.0f;"
                                , "  for (uint vc = lid; vc < vcols; vc += tg_size, ++nr) { const float4 v = ((device const float4*)(" ++ pIn.name ++ " + base))[vc]; reg[nr] = v; s1 += (v.x + v.y) + (v.z + v.w); }"
                                , "  float gm = simd_sum(s1); if (nw > 1u) { if (simd_lane == 0u) _sm[simd_id] = gm; threadgroup_barrier(mem_flags::mem_threadgroup);"
                                , "    if (simd_id == 0u) { const float g2 = simd_sum((simd_lane < nw) ? _sm[simd_lane] : 0.0f); if (simd_lane == 0u) _sm[0] = g2; } threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; }"
                                , "  gm /= float(cols); float s2 = 0.0f; for (uint r = 0u; r < nr; ++r) { const float4 dv = reg[r] - gm; s2 += dot(dv, dv); }"
                                , "  float gv = simd_sum(s2); if (nw > 1u) { if (simd_lane == 0u) _sd[simd_id] = gv; threadgroup_barrier(mem_flags::mem_threadgroup);"
                                , "    if (simd_id == 0u) { const float g2 = simd_sum((simd_lane < nw) ? _sd[simd_lane] : 0.0f); if (simd_lane == 0u) _sd[0] = g2; } threadgroup_barrier(mem_flags::mem_threadgroup); gv = _sd[0]; }"
                                , "  const float inv_s = rsqrt(gv / float(cols) + " ++ eps ++ ");"
                                , "  for (uint r = 0u; r < nr; ++r) { const uint vc = lid + r * tg_size; float4 y = (reg[r] - gm) * inv_s; " ++ aff ++ "((device float4*)(" ++ pOut.name ++ " + base))[vc] = y; } return; }"
                                ] st2
                            else st2
                      stW = emitLines 1
                              [ "float mean = 0.0f, m2 = 0.0f, cnt = 0.0f; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) {"
                              , "  const float x = float(" ++ pIn.name ++ "[base + c]); cnt += 1.0f; const float d = x - mean; mean += d / cnt; m2 = fma(d, x - mean, m2); }"
                              , "const float sc = simd_sum(cnt), sm = (sc > 0.0f) ? (simd_sum(cnt * mean) / sc) : 0.0f, dm = mean - sm, sm2 = simd_sum(fma(cnt, dm * dm, m2));"
                              , "float gm = sm, inv_s = rsqrt(sm2 / float(cols) + " ++ eps ++ ");"
                              , "if (nw > 1u) { if (simd_lane == 0u) { _sm[simd_id] = sm; _sd[simd_id] = sm2; _sc[simd_id] = sc; } threadgroup_barrier(mem_flags::mem_threadgroup);"
                              , "  if (simd_id == 0u) { const float vm = (simd_lane < nw) ? _sm[simd_lane] : 0.0f, v2 = (simd_lane < nw) ? _sd[simd_lane] : 0.0f, vc = (simd_lane < nw) ? _sc[simd_lane] : 0.0f;"
                              , "    const float g2 = simd_sum(vc * vm) / float(cols), d2 = vm - g2, gv = simd_sum(fma(vc, d2 * d2, v2)) / float(cols);"
                              , "    if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = rsqrt(gv + " ++ eps ++ "); } } threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; inv_s = _sd[0]; }"
                              , "for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) { float y = (float(" ++ pIn.name ++ "[base + c]) - gm) * inv_s;"
                              ] stV
                      stA = case (gamma, beta) of
                              (Just g, Just b) => emitLine 2 ("y = fma(y, float(" ++ g.name ++ "[c]), float(" ++ b.name ++ "[c]));") stW
                              _                  => stW
                  in emitLine 2 (pOut.name ++ "[base + c] = " ++ outTy ++ "(y); }") stA
  Right (emitLine 0 "}" st3)

public export
tryEmitWarpReduceKernel : GpuKernelSpec -> IndexedGraph ->
                          (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                          (RegionId -> Nat -> String -> AcOp -> MetalState -> Either String MetalState) ->
                          MetalState -> Maybe (Either String MetalState)
tryEmitWarpReduceKernel spec ig emitStmtFn emitReduceStepFn st0 =
  case matchOnlineNormKernel spec ig of
    Just nm => Just (emitOnlineNormKernel spec ig nm st0)
    Nothing =>
      case matchWarpReduceKernel spec ig of
        Nothing => Nothing
        Just wm =>
          let fg    = spec.body
              ac    = case wm.redNd.arg of ArgReduce a _ => a; _ => AcAdd
              info  = mslTyInfo wm.redNd.ty
              tnm   = info.name
              ident = mslIdentity ac wm.redNd.ty
              ivId  = fromMaybe 0 (head' wm.bodyR.params)
              iv    = "v" ++ show ivId
              rv    = "v" ++ show wm.redNd.nodeId
              st1   = bindRootParams spec ig (emitHoistedLocalAllocs fg ig (emitSignature spec ig True st0))
              preS  = take wm.redPos wm.workR.stmts
              postS = drop (S wm.redPos) wm.workR.stmts
          in Just $ case (wm.rowParam, wm.rowsNode) of
               (Just rp, Just rNd) => do
                 let rowV = "v" ++ show rp
                     st2  = emitLine 1 ("const long " ++ rowV ++ " = long(tgid * max(1u, tg_size >> 5u) + simd_id); if (" ++ rowV ++ " >= long(" ++ ulExprM ig st1 rNd ++ ")) return;") (bindVar rp rowV st1)
                 st3 <- emitStmtsSpanM fg ig wm.workR.rgnId preS 1 emitStmtFn st2
                 let extS  = maybe "0l" (nameOf st3) (listNth 0 wm.redNd.src)
                     initS = maybe ident (nameOf st3) (listNth 1 wm.redNd.src)
                     st4   = emitLines 1
                               [ tnm ++ " _acc = " ++ ident ++ ";"
                               , "#pragma unroll 4"
                               , "for (long " ++ iv ++ " = long(simd_lane); " ++ iv ++ " < " ++ extS ++ "; " ++ iv ++ " += 32l) {"
                               ] (bindVar ivId iv st3)
                 st5 <- emitReduceStepFn wm.bodyR.rgnId 2 "_acc" ac st4
                 let simdRes = if info.supportsSimdIntrinsic then mslSimdFn ac ++ "(_acc)" else "_acc"
                     st6 = emitLines 1
                             [ "} " ++ tnm ++ " " ++ rv ++ " = " ++ simdRes ++ ";"
                             , "if (simd_lane == 0u) { " ++ rv ++ " = " ++ mslCombine ac initS rv ++ ";"
                             ] (bindVar wm.redNd.nodeId rv st5)
                 st7 <- emitStmtsSpanM fg ig wm.workR.rgnId postS 2 emitStmtFn st6
                 Right (emitLines 0 ["  }", "}"] st7)
               _ => do
                 st2 <- emitStmtsSpanM fg ig fg.root preS 1 emitStmtFn st1
                 let extS  = maybe "0l" (nameOf st2) (listNth 0 wm.redNd.src)
                     initS = maybe ident (nameOf st2) (listNth 1 wm.redNd.src)
                     st3   = emitLine 1 (tnm ++ " _acc = " ++ ident ++ "; for (long " ++ iv ++ " = long(gid); " ++ iv ++ " < " ++ extS ++ "; " ++ iv ++ " += long(grid_size)) {") (bindVar ivId iv st2)
                 st4 <- emitReduceStepFn wm.bodyR.rgnId 2 "_acc" ac st3
                 let st5 = emitLine 1 "}" st4
                     st6 = if info.supportsSimdIntrinsic then
                             let sfn = mslSimdFn ac
                             in emitLines 1
                                  [ "_acc = " ++ sfn ++ "(_acc); threadgroup " ++ tnm ++ " _smem[32]; if (simd_lane == 0u) _smem[simd_id] = _acc; threadgroup_barrier(mem_flags::mem_threadgroup);"
                                  , tnm ++ " " ++ rv ++ " = " ++ ident ++ "; if (simd_id == 0u) { " ++ rv ++ " = " ++ sfn ++ "((simd_lane < ((tg_size + 31u) >> 5u)) ? _smem[simd_lane] : " ++ ident ++ "); }"
                                  ] st5
                           else
                             emitLines 1
                               [ "threadgroup " ++ tnm ++ " _smem[1024]; _smem[lid] = _acc; threadgroup_barrier(mem_flags::mem_threadgroup);"
                               , "for (uint _s = tg_size >> 1u; _s > 0u; _s >>= 1u) { if (lid < _s) _smem[lid] = " ++ mslCombine ac "_smem[lid]" "_smem[lid + _s]" ++ "; threadgroup_barrier(mem_flags::mem_threadgroup); }"
                               , tnm ++ " " ++ rv ++ " = _smem[0];"
                               ] st5
                     st7 = emitLine 1 ("if (lid == 0u) { if (tgid == 0u) { " ++ rv ++ " = " ++ mslCombine ac initS rv ++ "; }") (bindVar wm.redNd.nodeId rv st6)
                 st8 <- emitStmtsSpanM fg ig fg.root postS 2 emitStmtFn st7
                 let st9 = case findNodeM ig wm.workR.term of
                             Just term =>
                               if term.op == OpReturn && ig.hasImplicitOut then
                                 case term.src of
                                   (retV :: _) => emitLine 2 ("out_result[tgid] = " ++ nameOf st8 retV ++ ";") st8
                                   []          => st8
                               else st8
                             Nothing => st8
                 Right (emitLines 0 ["  }", "}"] st9)
