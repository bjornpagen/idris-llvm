-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Cooperative Metal reductions and online normalization.
module UOp.Emit.Metal.Reduce

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Expr
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

ulExprM : IndexedGraph -> MetalState -> UOpId -> String
ulExprM ig st u =
  case constInt64M ig u of
    Just c  => if c >= 0 then show c ++ "ul" else "ulong(" ++ nameOf st u ++ ")"
    Nothing => "ulong(" ++ nameOf st u ++ ")"

data FmaMode = FmaAllowed | FmaForbidden

fmaModeOf : Bool -> FmaMode
fmaModeOf True  = FmaAllowed
fmaModeOf False = FmaForbidden

emitMulAdd : FmaMode -> String -> String -> String -> String
emitMulAdd FmaAllowed   a b c = "fma(" ++ a ++ ", " ++ b ++ ", " ++ c ++ ")"
emitMulAdd FmaForbidden a b c = "((" ++ a ++ ") * (" ++ b ++ ") + (" ++ c ++ "))"

emitDot4 : FmaMode -> String -> String -> String
emitDot4 FmaAllowed   a b = "dot(" ++ a ++ ", " ++ b ++ ")"
emitDot4 FmaForbidden a b =
  "(((" ++ a ++ ".x * " ++ b ++ ".x) + (" ++ a ++ ".y * " ++ b ++ ".y)) + (("
  ++ a ++ ".z * " ++ b ++ ".z) + (" ++ a ++ ".w * " ++ b ++ ".w)))"

emitOnlineNormKernel : GpuKernelSpec -> IndexedGraph -> OnlineNormMatch -> MetalState -> Either String MetalState
emitOnlineNormKernel spec ig nm st0 = do
  pIn <- paramAt spec nm.inIdx; pOut <- paramAt spec nm.outIdx
  pEps <- traverse (paramAt spec) nm.epsIdx
  gamma <- traverse (paramAt spec) nm.gammaIdx; beta <- traverse (paramAt spec) nm.betaIdx
  let outTy = (mslTyInfo pOut.ty).name
      f32IO = (mslTyInfo pIn.ty).name == "float" && outTy == "float"
      fma   = fmaModeOf nm.allowFma
      st1   = emitSignature spec ig True (bindRootParams spec ig st0)
      rowHdr = case nm.rowsNode of
                 Just rn =>
                   [ "const ulong rows = " ++ ulExprM ig st1 rn ++ ", num_tgs = max(1ul, ulong(grid_size) / max(1ul, ulong(tg_size)));"
                   , "for (ulong row = ulong(tgid); row < rows; row += num_tgs) { const ulong base = row * cols;" ]
                 Nothing => ["{ const ulong base = 0ul;"]
      st2 = emitLines 1 (["const ulong cols = " ++ ulExprM ig st1 nm.colsNode ++ ";", "threadgroup float _sm[32], _sd[32], _sc[32]; const uint nw = (tg_size + 31u) >> 5u;"] ++ rowHdr) st1
      tgMD = [ "float gm = simd_max(m), gd = simd_sum(d > 0.0f ? d * exp(m - gm) : 0.0f);"
             , "if (nw > 1u) { if (simd_lane == 0u) { _sm[simd_id] = gm; _sd[simd_id] = gd; } threadgroup_barrier(mem_flags::mem_threadgroup);"
             , "  if (simd_id == 0u) { const float vm = (simd_lane < nw) ? _sm[simd_lane] : -INFINITY, vd = (simd_lane < nw) ? _sd[simd_lane] : 0.0f;"
             , "    const float g2 = simd_max(vm), d2 = simd_sum(vd > 0.0f ? vd * exp(vm - g2) : 0.0f); if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = d2; } }"
             , "  threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; gd = _sd[0]; threadgroup_barrier(mem_flags::mem_threadgroup); }" ]
      st3 = case nm.kind of
              NormSoftmax =>
                let scalarBody =
                      [ "float m = -INFINITY, d = 0.0f; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) { const float x = float(" ++ pIn.name ++ "[base + c]), mn = max(m, x); d = (d > 0.0f ? d * exp(m - mn) : 0.0f) + exp(x - mn); m = mn; }" ]
                      ++ tgMD ++
                      [ "const float inv_d = 1.0f / gd; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) " ++ pOut.name ++ "[base + c] = " ++ outTy ++ "(exp(float(" ++ pIn.name ++ "[base + c]) - gm) * inv_d);" ]
                in if f32IO then
                     emitLines 2
                       ([ "if ((cols & 3ul) == 0ul && cols <= ulong(tg_size) * 32ul) {"
                        , "  const ulong vcols = cols >> 2u; float4 reg[8]; uint nr = 0u; float m = -INFINITY, d = 0.0f;"
                        , "  for (ulong vc = ulong(lid); vc < vcols; vc += ulong(tg_size), ++nr) { const float4 v = ((device const float4*)(" ++ pIn.name ++ " + base))[vc]; reg[nr] = v;"
                        , "    const float mv = max(max(v.x, v.y), max(v.z, v.w)), mn = max(m, mv); const float4 ev = exp(v - mn); d = (d > 0.0f ? d * exp(m - mn) : 0.0f) + ((ev.x + ev.y) + (ev.z + ev.w)); m = mn; }"
                        ] ++ map ("  " ++) tgMD ++
                        [ "  const float inv_d = 1.0f / gd; for (uint r = 0u; r < nr; ++r) ((device float4*)(" ++ pOut.name ++ " + base))[ulong(lid) + ulong(r) * ulong(tg_size)] = exp(reg[r] - gm) * inv_d;"
                        , "} else if ((cols & 3ul) == 0ul) {"
                        , "  const ulong vcols = cols >> 2u; device const float4* in4 = (device const float4*)(" ++ pIn.name ++ " + base); device float4* out4 = (device float4*)(" ++ pOut.name ++ " + base); float m = -INFINITY, d = 0.0f;"
                        , "  for (ulong vc = ulong(lid); vc < vcols; vc += ulong(tg_size)) { const float4 v = in4[vc]; const float mv = max(max(v.x, v.y), max(v.z, v.w));"
                        , "    if (mv > m) { const float sc = (d > 0.0f) ? exp(m - mv) : 0.0f; const float4 ev = exp(v - mv); d = "
                          ++ emitMulAdd fma "d" "sc" "((ev.x + ev.y) + (ev.z + ev.w))" ++ "; m = mv; }"
                        , "    else { const float4 ev = exp(v - m); d += (ev.x + ev.y) + (ev.z + ev.w); } }"
                        ] ++ map ("  " ++) tgMD ++
                        [ "  const float inv_d = 1.0f / gd; for (ulong vc = ulong(lid); vc < vcols; vc += ulong(tg_size)) out4[vc] = exp(in4[vc] - gm) * inv_d;"
                        , "} else {" ] ++ map ("  " ++) scalarBody ++ ["}"]) st2
                   else emitLines 2 scalarBody st2
              NormLayerNorm =>
                let eps  = maybe (formatMslFloatBits nm.epsBits "float" TF32) (\p => "float(" ++ p.name ++ ")") pEps
                    aff  = case (gamma, beta) of (Just g, Just b) => "y = " ++ emitMulAdd fma "y" ("((device const float4*)(" ++ g.name ++ "))[vc]") ("((device const float4*)(" ++ b.name ++ "))[vc]") ++ "; "; _ => ""
                    affS = case (gamma, beta) of (Just g, Just b) => " y = " ++ emitMulAdd fma "y" ("float(" ++ g.name ++ "[c])") ("float(" ++ b.name ++ "[c])") ++ ";"; _ => ""
                    welf = [ "float mean = 0.0f, m2 = 0.0f, cnt = 0.0f; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) { const float x = float(" ++ pIn.name ++ "[base + c]); cnt += 1.0f; const float d = x - mean; mean += d / cnt; m2 = " ++ emitMulAdd fma "d" "(x - mean)" "m2" ++ "; }"
                           , "const float sc = simd_sum(cnt), sm = (sc > 0.0f) ? (simd_sum(cnt * mean) / sc) : 0.0f, dm = mean - sm, sm2 = simd_sum(" ++ emitMulAdd fma "cnt" "(dm * dm)" "m2" ++ ");"
                           , "float gm = sm, inv_s = rsqrt(sm2 / float(cols) + " ++ eps ++ ");"
                           , "if (nw > 1u) { if (simd_lane == 0u) { _sm[simd_id] = sm; _sd[simd_id] = sm2; _sc[simd_id] = sc; } threadgroup_barrier(mem_flags::mem_threadgroup);"
                           , "  if (simd_id == 0u) { const float vm = (simd_lane < nw) ? _sm[simd_lane] : 0.0f, v2 = (simd_lane < nw) ? _sd[simd_lane] : 0.0f, vc = (simd_lane < nw) ? _sc[simd_lane] : 0.0f;"
                           , "    const float g2 = simd_sum(vc * vm) / float(cols), d2 = vm - g2, gv = simd_sum(" ++ emitMulAdd fma "vc" "(d2 * d2)" "v2" ++ ") / float(cols); if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = rsqrt(gv + " ++ eps ++ "); } }"
                           , "  threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; inv_s = _sd[0]; threadgroup_barrier(mem_flags::mem_threadgroup); }"
                           , "for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) { float y = (float(" ++ pIn.name ++ "[base + c]) - gm) * inv_s;" ++ affS ++ " " ++ pOut.name ++ "[base + c] = " ++ outTy ++ "(y); }" ]
                in if f32IO then
                     emitLines 2
                       ([ "if ((cols & 3ul) == 0ul && cols <= ulong(tg_size) * 32ul) {"
                        , "  const uint vcols = uint(cols >> 2u); float4 reg[8]; uint nr = 0u; float s1 = 0.0f;"
                        , "  for (uint vc = lid; vc < vcols; vc += tg_size, ++nr) { const float4 v = ((device const float4*)(" ++ pIn.name ++ " + base))[vc]; reg[nr] = v; s1 += (v.x + v.y) + (v.z + v.w); }"
                        , "  float gm = simd_sum(s1); if (nw > 1u) { if (simd_lane == 0u) _sm[simd_id] = gm; threadgroup_barrier(mem_flags::mem_threadgroup); if (simd_id == 0u) { const float g2 = simd_sum((simd_lane < nw) ? _sm[simd_lane] : 0.0f); if (simd_lane == 0u) _sm[0] = g2; } threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; threadgroup_barrier(mem_flags::mem_threadgroup); }"
                        , "  gm /= float(cols); float s2 = 0.0f; for (uint r = 0u; r < nr; ++r) { const float4 dv = reg[r] - gm; s2 += " ++ emitDot4 fma "dv" "dv" ++ "; }"
                        , "  float gv = simd_sum(s2); if (nw > 1u) { if (simd_lane == 0u) _sd[simd_id] = gv; threadgroup_barrier(mem_flags::mem_threadgroup); if (simd_id == 0u) { const float g2 = simd_sum((simd_lane < nw) ? _sd[simd_lane] : 0.0f); if (simd_lane == 0u) _sd[0] = g2; } threadgroup_barrier(mem_flags::mem_threadgroup); gv = _sd[0]; threadgroup_barrier(mem_flags::mem_threadgroup); }"
                        , "  const float inv_s = rsqrt(gv / float(cols) + " ++ eps ++ "); for (uint r = 0u; r < nr; ++r) { const uint vc = lid + r * tg_size; float4 y = (reg[r] - gm) * inv_s; " ++ aff ++ "((device float4*)(" ++ pOut.name ++ " + base))[vc] = y; }"
                        , "} else {" ] ++ map ("  " ++) welf ++ ["}"]) st2
                   else emitLines 2 welf st2
  Right (emitLines 0 ["  }", "}"] st3)

-- Cooperative loops use the original body, including data-dependent masks.

||| Closed threadgroup reduction combine strategy for `MapGlobalReduce`:
||| - `GlobalSimd sfn`: 2-stage SIMDgroup intrinsic + 32-slot scratch combine.
||| - `GlobalSmem cap`: general tree reduction over `threadgroup T _smem[cap]`
|||   with power-of-2 ceiling stride so every `tg_size` (including non-pow2)
|||   combines all active threads within the shared-memory budget.
data GlobalCombinePlan
  = GlobalSimd String
  | GlobalSmem Nat

globalCombinePlanFor : AcOp -> Ty -> Nat -> GlobalCombinePlan
globalCombinePlanFor ac ty blockX =
  if tySupportsWarpSimdCombine BackendMetal ty
    then GlobalSimd (mslSimdFn ac)
    else GlobalSmem (max 1 blockX)

emitGlobalCombine : AcOp -> String -> String -> String -> String -> GlobalCombinePlan -> MetalState -> MetalState
emitGlobalCombine _ tnm ident rv acc (GlobalSimd sfn) st =
  emitLines 1
    [ acc ++ " = " ++ sfn ++ "(" ++ acc ++ "); threadgroup " ++ tnm ++ " _smem[32]; if (simd_lane == 0u) _smem[simd_id] = " ++ acc ++ "; threadgroup_barrier(mem_flags::mem_threadgroup);"
    , tnm ++ " " ++ rv ++ " = " ++ ident ++ "; if (simd_id == 0u) { " ++ rv ++ " = " ++ sfn ++ "((simd_lane < ((tg_size + 31u) >> 5u)) ? _smem[simd_lane] : " ++ ident ++ "); }" ] st
emitGlobalCombine ac tnm _ rv acc (GlobalSmem smemCap) st =
  emitLines 1
    [ "threadgroup " ++ tnm ++ " _smem[" ++ show smemCap ++ "]; _smem[lid] = " ++ acc ++ "; threadgroup_barrier(mem_flags::mem_threadgroup);"
    , "uint _s = 1u; while ((_s << 1u) < tg_size) _s <<= 1u;"
    , "for (; _s > 0u; _s >>= 1u) { if (lid < _s && lid + _s < tg_size) _smem[lid] = " ++ mslCombine ac "_smem[lid]" "_smem[lid + _s]" ++ "; threadgroup_barrier(mem_flags::mem_threadgroup); }"
    , tnm ++ " " ++ rv ++ " = _smem[0];" ] st

-- SIMD lanes stripe the original loop. The seed belongs to the combined
-- result exactly once, and survives an empty iteration domain bit for bit.
stripedLoop : CooperativeFold -> Nat -> String -> String ->
              (RegionId -> Nat -> String -> AcOp -> MetalState -> Either String MetalState) ->
              MetalState -> Either String MetalState
stripedLoop f ind lane stride step st = do
  let iv = "v" ++ show f.ivId
      acc = "acc" ++ show f.redId
      hdr = (mslTyInfo f.ty).name ++ " " ++ acc ++ " = " ++ mslIdentity f.ac f.ty
            ++ "; for (long " ++ iv ++ " = long(" ++ lane ++ "); " ++ iv ++ " < "
            ++ nameOf st f.extId ++ "; " ++ iv ++ " += " ++ stride ++ ") {"
  body <- step f.bodyR.rgnId (S ind) acc f.ac (emitLine ind hdr (bindVar f.ivId iv st))
  Right (emitLine ind "}" body)

seeded : CooperativeFold -> MetalState -> String -> String
seeded f st value =
  let seed = nameOf st f.iniId
  in nameOf st f.extId ++ " > 0l ? " ++ mslCombine f.ac seed value ++ " : " ++ seed

export
emitMetalGroup : GpuKernelSpec -> IndexedGraph -> GroupReduction ->
                 (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                 (RegionId -> Nat -> String -> AcOp -> MetalState -> Either String MetalState) ->
                 MetalState -> Either String MetalState
emitMetalGroup spec ig (Normalize nm) _ _ = emitOnlineNormKernel spec ig nm
emitMetalGroup spec ig (RowFolds plan) stmt step = \st => do
  let fg = spec.body
      row = "v" ++ show plan.rowParam
      parts = show (rowPartialCount spec.blockX)
      st1 = bindRootParams spec ig (emitSignature spec ig False st)
  root <- emitStmtsSpanM fg ig fg.root [] 1 stmt st1
  let start = emitLines 1
        [ "threadgroup uint partials[" ++ parts ++ "];"
        , "const long " ++ row ++ " = long(tgid);"
        , "if (" ++ row ++ " < " ++ nameOf root plan.rowsNode ++ ") {" ] (bindVar plan.rowParam row root)
  results <- loops plan.folds start
  done <- emitStmtsSpanM fg ig plan.workR.rgnId plan.postS 3 stmt (emitLine 2 "if (lid == 0u) {" results)
  Right (emitLines 0 ["    }", "  }", "}"] done)
  where
    loops : List CooperativeFold -> MetalState -> Either String MetalState
    loops [] s = Right s
    loops (f :: rest) s = do
      ready <- emitStmtsSpanM spec.body ig plan.workR.rgnId [] 2 stmt s
      local <- stripedLoop f 2 "lid" "long(tg_size)" step ready
      let ty = (mslTyInfo f.ty).name
          rv = "v" ++ show f.redId
          acc = "acc" ++ show f.redId
          simd = mslSimdFn f.ac
          -- All SIMD groups read the same partials. No writer can reuse
          -- the array until every group has finished its read.
          reduced = emitLines 2
            [ acc ++ " = " ++ simd ++ "(" ++ acc ++ ");"
            , "if (simd_lane == 0u) partials[simd_id] = as_type<uint>(" ++ acc ++ ");"
            , "threadgroup_barrier(mem_flags::mem_threadgroup);"
            , acc ++ " = " ++ simd ++ "(simd_lane < ((tg_size + 31u) >> 5u) ? as_type<" ++ ty
              ++ ">(partials[simd_lane]) : " ++ mslIdentity f.ac f.ty ++ ");"
            , "const " ++ ty ++ " " ++ rv ++ " = " ++ seeded f local acc ++ ";" ] local
          next = if isNil rest then reduced else emitLine 2 "threadgroup_barrier(mem_flags::mem_threadgroup);" reduced
      loops rest (bindVar f.redId rv next)

export
emitMetalWarp : GpuKernelSpec -> IndexedGraph -> WarpReduceMatch ->
                Either (Maybe UOpId) (UOpId, UOpId) ->
                (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                (RegionId -> Nat -> String -> AcOp -> MetalState -> Either String MetalState) ->
                MetalState -> Either String MetalState
emitMetalWarp spec ig plan dest stmt step st0 = do
  let wm = plan.reduction
  let fg = spec.body
      tnm = (mslTyInfo wm.ty).name
      ident = mslIdentity wm.ac wm.ty
      rv = "v" ++ show wm.redId
      st1 = bindRootParams spec ig (emitSignature spec ig True st0)
  (ind, lane, stride, st2) <- case dest of
    Left _ => Right (1, "lid", "long(tg_size)", st1)
    Right (rp, rows) => do
      root <- emitStmtsSpanM fg ig fg.root [] 1 stmt st1
      let row = "v" ++ show rp
          header = "const long " ++ row ++ " = long(tgid) * long(tg_size >> 5u) + long(simd_id); if ("
                   ++ row ++ " < " ++ nameOf root rows ++ ") {"
      Right (2, "simd_lane", "32l", emitLine 1 header (bindVar rp row root))
  st3 <- emitStmtsSpanM fg ig plan.workR.rgnId plan.preS ind stmt st2
  st4 <- stripedLoop wm ind lane stride step st3
  let acc = "acc" ++ show wm.redId
      st6 = case dest of
        Left _ => emitGlobalCombine wm.ac tnm ident rv acc (globalCombinePlanFor wm.ac wm.ty spec.blockX) st4
        Right _ => emitLine ind (tnm ++ " " ++ rv ++ " = " ++ mslSimdFn wm.ac ++ "(" ++ acc ++ ");") st4
      finish = "if (" ++ lane ++ " == 0u) { " ++ rv ++ " = " ++ seeded wm st6 rv ++ ";"
  st7 <- emitStmtsSpanM fg ig plan.workR.rgnId plan.postS (S ind) stmt
                            (emitLine ind finish (bindVar wm.redId rv st6))
  Right $ case dest of
    Left out =>
      let st8 = maybe st7 (\v => emitLine 2 ("out_result[0] = " ++ nameOf st7 v ++ ";") st7) out
      in emitLines 0 ["  }", "}"] st8
    Right _ => emitLines 0 ["    }", "  }", "}"] st7
