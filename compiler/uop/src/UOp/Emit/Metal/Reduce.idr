-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Specialized Apple Metal vec4 Online Softmax, Welford Online LayerNorm,
||| 1-pass Form-B Online Vocabulary Reduction, and SIMDgroup warp-reduction emitters.
module UOp.Emit.Metal.Reduce

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Expr
import UOp.Emit.Metal.Types
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Search
import UOp.Typed
import UOp.Types

%default total

ulExprM : IndexedGraph -> MetalState -> UOpId -> String
ulExprM ig st u =
  case constInt64M ig u of
    Just c  => if c > 0 then show c ++ "ul" else "ulong(" ++ nameOf st u ++ ")"
    Nothing => "ulong(" ++ nameOf st u ++ ")"

-- 1. Pure Dataflow Matcher for 1-Pass Form-B Online Vocabulary Reduction
--    Verifies by backward SSA inspection (zero name matching, zero hardcoded output slots):
--      OpRange(rows) -> [rMax: AcMax(x), rSum: AcAdd(exp(x - rMax)),
--                        rW: AcAdd(exp(x - rMax) * (rMax - x)), postS...]

record OnlineVocabMatch where
  constructor MkOnlineVocabMatch
  workR    : RegionNode
  rowParam : UOpId
  rowsNode : UOpId
  colsNode : UOpId
  inIdx    : Nat
  rMaxNd   : UOpNode
  rSumNd   : UOpNode
  rWNd     : UOpNode
  postS    : List UOpId

-- The fused loop uses the original root bindings, with no view or stride.
rootSlot : IndexedGraph -> RegionNode -> OwnershipMode -> UOpId -> Maybe Nat
rootSlot ig root mode u = do
  n <- findNodeM ig u
  (InstParam slot m, []) <- pure (n.instr, n.src) | _ => Nothing
  guard (n.home == root.rgnId && m == mode && listNth slot root.params == Just u)
  pure slot

matchExtent : IndexedGraph -> RegionNode -> UOpId -> Maybe ()
matchExtent ig root u = do
  n <- findNodeM ig u
  guard (n.ty == TInt W64 Signed)
  case constInt64M ig u of
    Just c => guard (c > 0)
    Nothing => map (const ()) (rootSlot ig root Borrow u)

loopIndex : IndexedGraph -> RegionNode -> Maybe UOpId
loopIndex ig body = do
  [u] <- pure body.params | _ => Nothing
  n <- findNodeM ig u
  InstParam 0 Borrow <- pure n.instr | _ => Nothing
  guard (n.ty == TInt W64 Signed && n.home == body.rgnId)
  pure u

matchRowLoad : IndexedGraph -> RegionNode -> UOpId -> UOpId -> RegionNode -> UOpId -> Maybe Nat
matchRowLoad ig root rowP colsNd body ldId = do
  colP <- loopIndex ig body
  guard (body.stmts == [ldId])
  ld <- findNodeM ig ldId
  guard (ld.home == body.rgnId && ld.ty == TF32)
  (InstLoad LoadBorrow, [buf, ix]) <- pure (ld.instr, ld.src) | _ => Nothing
  addN <- findNodeM ig ix
  (InstAlu AluAdd, [a, b]) <- pure (addN.instr, addN.src) | _ => Nothing
  mulId <- if a == colP then Just b else if b == colP then Just a else Nothing
  mulN <- findNodeM ig mulId
  (InstAlu AluMul, [x, y]) <- pure (mulN.instr, mulN.src) | _ => Nothing
  guard (addN.ty == TInt W64 Signed && mulN.ty == addN.ty)
  guard ((x == rowP && y == colsNd) || (y == rowP && x == colsNd))
  rootSlot ig root Borrow buf

matchSub : IndexedGraph -> UOpId -> Maybe (UOpId, UOpId)
matchSub ig u = do
  nd <- findNodeM ig u
  guard (nd.ty == TF32 && nd.arg == ArgAlu AluFSub)
  [a, b] <- pure nd.src | _ => Nothing
  pure (a, b)

matchExpSub : IndexedGraph -> UOpId -> UOpId -> Maybe UOpId
matchExpSub ig rMaxId u = do
  nd <- findNodeM ig u
  guard (nd.ty == TF32 && nd.arg == ArgAlu AluExp)
  [arg] <- pure nd.src | _ => Nothing
  (x, m) <- matchSub ig arg
  guard (m == rMaxId)
  pure x

-- Each reduction independently licenses regrouping and starts at the
-- identity hardwired into the SIMD loop.
matchVocabReduce : IndexedGraph -> RegionId -> AcOp -> Bits64 -> UOpId ->
                   Maybe (UOpNode, RegionNode, UOpId)
matchVocabReduce ig work op bits u = do
  n <- findNodeM ig u
  (InstReduce ac rid, [cols, seed]) <- pure (n.instr, n.src) | _ => Nothing
  guard (n.home == work && n.ty == TF32 && ac == op && (n.flags .&. nfFpContract) /= 0)
  s <- findNodeM ig seed
  (InstCast CastNumNarrow, [v]) <- pure (s.instr, s.src) | _ => Nothing
  c <- findNodeM ig v
  guard (s.ty == TF32 && c.ty == TF64 && c.arg == ArgConst (CF64 bits) && isNil c.src)
  body <- findRgnM ig rid
  guard (body.kind == RgnReduceBody && body.parent == Just work)
  pure (n, body, cols)

matchRowStore : GpuKernelSpec -> IndexedGraph -> RegionNode -> UOpId -> UOpId -> Maybe ()
matchRowStore spec ig root rowP u = do
  n <- findNodeM ig u
  (InstStore StoreRaw, [buf, ix, val]) <- pure (n.instr, n.src) | _ => Nothing
  slot <- rootSlot ig root Unique buf
  out <- listNth slot spec.params
  v <- findNodeM ig val
  guard (ix == rowP && v.ty == TF32 && out.ty == TLArray 1 TF32 && out.access == ParamReadWrite)

retValOf : IndexedGraph -> RegionNode -> Maybe UOpId
retValOf ig rn = do
  t <- findNodeM ig rn.term
  guard (t.home == rn.rgnId && t.op == OpReturn)
  [v] <- pure t.src | _ => Nothing
  pure v

matchUnitReturn : IndexedGraph -> RegionNode -> Maybe ()
matchUnitReturn ig rn = do
  n <- retValOf ig rn >>= findNodeM ig
  guard (n.ty == TUnit && n.arg == ArgConst CUnit && isNil n.src)

matchOnlineVocabKernel : GpuKernelSpec -> IndexedGraph -> Maybe OnlineVocabMatch
matchOnlineVocabKernel spec ig = do
  let fg = spec.body
  rootR <- findRgnM ig fg.root
  guard (fg.retTy == TUnit && rootR.kind == RgnFnBody)
  matchUnitReturn ig rootR
  [rngId] <- pure rootR.stmts | _ => Nothing
  rngNd <- findNodeM ig rngId
  (InstRange AxisGlobal workId, [rowsNd]) <- pure (rngNd.instr, rngNd.src) | _ => Nothing
  matchExtent ig rootR rowsNd
  workR <- findRgnM ig workId
  guard (workR.kind == RgnRangeBody && workR.parent == Just fg.root)
  matchUnitReturn ig workR
  rowP <- loopIndex ig workR
  (s0 :: s1 :: s2 :: postS) <- pure workR.stmts | _ => Nothing
  guard (not (isNil postS))
  _ <- traverse (matchRowStore spec ig rootR rowP) postS
  (rMax, b0, cols0) <- matchVocabReduce ig workId AcMax f64NegInfBits s0
  (rSum, b1, cols1) <- matchVocabReduce ig workId AcAdd f64PosZeroBits s1
  (rW, b2, cols2) <- matchVocabReduce ig workId AcAdd f64PosZeroBits s2
  guard (cols0 == cols1 && cols0 == cols2)
  matchExtent ig rootR cols0
  in0 <- retValOf ig b0 >>= matchRowLoad ig rootR rowP cols0 b0
  in1 <- retValOf ig b1 >>= matchExpSub ig rMax.nodeId >>= matchRowLoad ig rootR rowP cols0 b1
  guard (in0 == in1)
  v2 <- retValOf ig b2
  mulNd <- findNodeM ig v2
  guard (mulNd.ty == TF32 && mulNd.arg == ArgAlu AluFMul)
  [ma, mb] <- pure mulNd.src | _ => Nothing
  (x2a, x2b) <- case (matchExpSub ig rMax.nodeId ma, matchSub ig mb) of
                  (Just xa, Just (m, xb)) => if m == rMax.nodeId then Just (xa, xb) else Nothing
                  _ => case (matchExpSub ig rMax.nodeId mb, matchSub ig ma) of
                         (Just xa, Just (m, xb)) => if m == rMax.nodeId then Just (xa, xb) else Nothing
                         _ => Nothing
  guard (x2a == x2b)
  in2 <- matchRowLoad ig rootR rowP cols0 b2 x2a
  guard (in0 == in2)
  pIn <- listNth in0 spec.params
  guard ((pIn.ty == TLArray 1 TF32 || pIn.ty == TArray 1 TF32) && pIn.access == ParamReadOnly)
  pure (MkOnlineVocabMatch workR rowP rowsNd cols0 in0 rMax rSum rW postS)

emitOnlineVocabKernel : GpuKernelSpec -> IndexedGraph -> OnlineVocabMatch ->
                        (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                        MetalState -> Either String MetalState
emitOnlineVocabKernel spec ig vm emitStmtFn st0 = do
  pIn <- paramAt spec vm.inIdx
  let fg  = spec.body
      st1 = emitSignature spec ig True (bindRootParams spec ig st0)
      st2 = emitLines 1
              [ "const ulong cols = " ++ ulExprM ig st1 vm.colsNode ++ ", rows = " ++ ulExprM ig st1 vm.rowsNode
                ++ ", num_tgs = max(1ul, ulong(grid_size) / max(1ul, ulong(tg_size)));"
              , "threadgroup float _sm[32], _sd[32], _sw[32]; const uint nw = (tg_size + 31u) >> 5u;"
              , "for (ulong row = ulong(tgid); row < rows; row += num_tgs) {"
              , "  const ulong base = row * cols; float m = -INFINITY, d = 0.0f, w = 0.0f;"
              , "  if ((cols & 3ul) == 0ul) {"
              , "    const ulong vcols = cols >> 2u; device const float4* in4 = (device const float4*)(" ++ pIn.name ++ " + base);"
              , "    for (ulong vc = ulong(lid); vc < vcols; vc += ulong(tg_size)) {"
              , "      const float4 v = in4[vc]; const float mv = max(max(v.x, v.y), max(v.z, v.w));"
              , "      if (mv > m) {"
              , "        const float dm = (d > 0.0f) ? (mv - m) : 0.0f, sc = (d > 0.0f) ? exp(-dm) : 0.0f;"
              , "        const float4 dz = mv - v, ev = exp(-dz);"
              , "        w = fma(fma(d, dm, w), sc, dot(ev, dz)); d = fma(d, sc, (ev.x + ev.y) + (ev.z + ev.w)); m = mv;"
              , "      } else { const float4 dz = m - v, ev = exp(-dz); w += dot(ev, dz); d += (ev.x + ev.y) + (ev.z + ev.w); }"
              , "    }"
              , "  } else {"
              , "    for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) {"
              , "      const float x = " ++ pIn.name ++ "[base + c];"
              , "      if (x > m) { const float dm = (d > 0.0f) ? (x - m) : 0.0f, sc = (d > 0.0f) ? exp(-dm) : 0.0f; w = fma(d, dm, w) * sc; d = fma(d, sc, 1.0f); m = x; }"
              , "      else { const float dz = m - x, ex = exp(-dz); w = fma(ex, dz, w); d += ex; }"
              , "    }"
              , "  }"
              , "  float gm = simd_max(m); const float dml = (d > 0.0f) ? (gm - m) : 0.0f, scl = (d > 0.0f) ? exp(-dml) : 0.0f;"
              , "  float gd = simd_sum(d * scl), gw = simd_sum(fma(d, dml, w) * scl);"
              , "  if (nw > 1u) {"
              , "    if (simd_lane == 0u) { _sm[simd_id] = gm; _sd[simd_id] = gd; _sw[simd_id] = gw; } threadgroup_barrier(mem_flags::mem_threadgroup);"
              , "    if (simd_id == 0u) {"
              , "      const float vm = (simd_lane < nw) ? _sm[simd_lane] : -INFINITY, vd = (simd_lane < nw) ? _sd[simd_lane] : 0.0f, vw = (simd_lane < nw) ? _sw[simd_lane] : 0.0f;"
              , "      const float g2 = simd_max(vm), d2m = (vd > 0.0f) ? (g2 - vm) : 0.0f, sc2 = (vd > 0.0f) ? exp(-d2m) : 0.0f;"
              , "      const float gd2 = simd_sum(vd * sc2), gw2 = simd_sum(fma(vd, d2m, vw) * sc2);"
              , "      if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = gd2; _sw[0] = gw2; }"
              , "    }"
              , "    threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; gd = _sd[0]; gw = _sw[0]; threadgroup_barrier(mem_flags::mem_threadgroup);"
              , "  }"
              , "  if (lid == 0u) {" ] st1
      st3 = bindVar vm.rowParam "long(row)"
              (bindVar vm.rMaxNd.nodeId "gm" (bindVar vm.rSumNd.nodeId "gd" (bindVar vm.rWNd.nodeId "gw" st2)))
  st4 <- emitStmtsSpanM fg ig vm.workR.rgnId vm.postS 3 emitStmtFn st3
  Right (emitLines 0 ["    }", "  }", "}"] st4)

-- 2. Online Softmax (Streaming `float4` for Arbitrary `cols`) & Welford LayerNorm

emitOnlineNormKernel : GpuKernelSpec -> IndexedGraph -> OnlineNormMatch -> MetalState -> Either String MetalState
emitOnlineNormKernel spec ig nm st0 = do
  pIn <- paramAt spec nm.inIdx; pOut <- paramAt spec nm.outIdx
  pEps <- traverse (paramAt spec) nm.epsIdx
  gamma <- traverse (paramAt spec) nm.gammaIdx; beta <- traverse (paramAt spec) nm.betaIdx
  let outTy = (mslTyInfo pOut.ty).name
      f32IO = (mslTyInfo pIn.ty).name == "float" && outTy == "float"
      st1   = emitSignature spec ig True (bindRootParams spec ig st0)
      rowHdr = case (nm.hasRows, nm.rowsNode) of
                 (True, Just rn) =>
                   [ "const ulong rows = " ++ ulExprM ig st1 rn ++ ", num_tgs = max(1ul, ulong(grid_size) / max(1ul, ulong(tg_size)));"
                   , "for (ulong row = ulong(tgid); row < rows; row += num_tgs) { const ulong base = row * cols;" ]
                 _ => ["{ const ulong base = 0ul;"]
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
                        , "    if (mv > m) { const float sc = (d > 0.0f) ? exp(m - mv) : 0.0f; const float4 ev = exp(v - mv); d = fma(d, sc, (ev.x + ev.y) + (ev.z + ev.w)); m = mv; }"
                        , "    else { const float4 ev = exp(v - m); d += (ev.x + ev.y) + (ev.z + ev.w); } }"
                        ] ++ map ("  " ++) tgMD ++
                        [ "  const float inv_d = 1.0f / gd; for (ulong vc = ulong(lid); vc < vcols; vc += ulong(tg_size)) out4[vc] = exp(in4[vc] - gm) * inv_d;"
                        , "} else {" ] ++ map ("  " ++) scalarBody ++ ["}"]) st2
                   else emitLines 2 scalarBody st2
              NormLayerNorm =>
                let eps  = maybe (formatMslFloatBits nm.epsBits "float" TF32) (\p => "float(" ++ p.name ++ ")") pEps
                    aff  = case (gamma, beta) of (Just g, Just b) => "y = fma(y, ((device const float4*)(" ++ g.name ++ "))[vc], ((device const float4*)(" ++ b.name ++ "))[vc]); "; _ => ""
                    affS = case (gamma, beta) of (Just g, Just b) => " y = fma(y, float(" ++ g.name ++ "[c]), float(" ++ b.name ++ "[c]));"; _ => ""
                    welf = [ "float mean = 0.0f, m2 = 0.0f, cnt = 0.0f; for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) { const float x = float(" ++ pIn.name ++ "[base + c]); cnt += 1.0f; const float d = x - mean; mean += d / cnt; m2 = fma(d, x - mean, m2); }"
                           , "const float sc = simd_sum(cnt), sm = (sc > 0.0f) ? (simd_sum(cnt * mean) / sc) : 0.0f, dm = mean - sm, sm2 = simd_sum(fma(cnt, dm * dm, m2));"
                           , "float gm = sm, inv_s = rsqrt(sm2 / float(cols) + " ++ eps ++ ");"
                           , "if (nw > 1u) { if (simd_lane == 0u) { _sm[simd_id] = sm; _sd[simd_id] = sm2; _sc[simd_id] = sc; } threadgroup_barrier(mem_flags::mem_threadgroup);"
                           , "  if (simd_id == 0u) { const float vm = (simd_lane < nw) ? _sm[simd_lane] : 0.0f, v2 = (simd_lane < nw) ? _sd[simd_lane] : 0.0f, vc = (simd_lane < nw) ? _sc[simd_lane] : 0.0f;"
                           , "    const float g2 = simd_sum(vc * vm) / float(cols), d2 = vm - g2, gv = simd_sum(fma(vc, d2 * d2, v2)) / float(cols); if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = rsqrt(gv + " ++ eps ++ "); } }"
                           , "  threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; inv_s = _sd[0]; threadgroup_barrier(mem_flags::mem_threadgroup); }"
                           , "for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) { float y = (float(" ++ pIn.name ++ "[base + c]) - gm) * inv_s;" ++ affS ++ " " ++ pOut.name ++ "[base + c] = " ++ outTy ++ "(y); }" ]
                in if f32IO then
                     emitLines 2
                       ([ "if ((cols & 3ul) == 0ul && cols <= ulong(tg_size) * 32ul) {"
                        , "  const uint vcols = uint(cols >> 2u); float4 reg[8]; uint nr = 0u; float s1 = 0.0f;"
                        , "  for (uint vc = lid; vc < vcols; vc += tg_size, ++nr) { const float4 v = ((device const float4*)(" ++ pIn.name ++ " + base))[vc]; reg[nr] = v; s1 += (v.x + v.y) + (v.z + v.w); }"
                        , "  float gm = simd_sum(s1); if (nw > 1u) { if (simd_lane == 0u) _sm[simd_id] = gm; threadgroup_barrier(mem_flags::mem_threadgroup); if (simd_id == 0u) { const float g2 = simd_sum((simd_lane < nw) ? _sm[simd_lane] : 0.0f); if (simd_lane == 0u) _sm[0] = g2; } threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; threadgroup_barrier(mem_flags::mem_threadgroup); }"
                        , "  gm /= float(cols); float s2 = 0.0f; for (uint r = 0u; r < nr; ++r) { const float4 dv = reg[r] - gm; s2 += dot(dv, dv); }"
                        , "  float gv = simd_sum(s2); if (nw > 1u) { if (simd_lane == 0u) _sd[simd_id] = gv; threadgroup_barrier(mem_flags::mem_threadgroup); if (simd_id == 0u) { const float g2 = simd_sum((simd_lane < nw) ? _sd[simd_lane] : 0.0f); if (simd_lane == 0u) _sd[0] = g2; } threadgroup_barrier(mem_flags::mem_threadgroup); gv = _sd[0]; threadgroup_barrier(mem_flags::mem_threadgroup); }"
                        , "  const float inv_s = rsqrt(gv / float(cols) + " ++ eps ++ "); for (uint r = 0u; r < nr; ++r) { const uint vc = lid + r * tg_size; float4 y = (reg[r] - gm) * inv_s; " ++ aff ++ "((device float4*)(" ++ pOut.name ++ " + base))[vc] = y; }"
                        , "} else {" ] ++ map ("  " ++) welf ++ ["}"]) st2
                   else emitLines 2 welf st2
  Right (emitLines 0 ["  }", "}"] st3)

-- 3. Unified Warp / Online Reduction Dispatcher

public export
tryEmitWarpReduceKernel : GpuKernelSpec -> IndexedGraph ->
                          (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                          (RegionId -> Nat -> String -> AcOp -> MetalState -> Either String MetalState) ->
                          MetalState -> Maybe (Either String MetalState)
tryEmitWarpReduceKernel spec ig emitStmtFn emitReduceStepFn st0 =
  case matchOnlineNormKernel spec ig of
    Just nm => Just (emitOnlineNormKernel spec ig nm st0)
    Nothing => case matchOnlineVocabKernel spec ig of
      Just vm => Just (emitOnlineVocabKernel spec ig vm emitStmtFn st0)
      Nothing => case matchWarpReduceKernel spec ig of
        Nothing => Nothing
        Just wm =>
          let fg = spec.body; ac = case wm.redNd.arg of ArgReduce a _ => a; _ => AcAdd
              info = mslTyInfo wm.redNd.ty; tnm = info.name; ident = mslIdentity ac wm.redNd.ty
              ivId = fromMaybe 0 (head' wm.bodyR.params); iv = "v" ++ show ivId; rv = "v" ++ show wm.redNd.nodeId
              st1 = bindRootParams spec ig (emitHoistedLocalAllocs fg ig (emitSignature spec ig True st0))
              preS = take wm.redPos wm.workR.stmts; postS = drop (S wm.redPos) wm.workR.stmts
          in Just $ case (wm.rowParam, wm.rowsNode) of
               (Just rp, Just rNd) => do
                 let rowV = "v" ++ show rp
                     st2 = emitLines 1
                             [ "const long _rows = long(" ++ ulExprM ig st1 rNd ++ "), _sg_stride = max(1l, long((ulong(grid_size) + 31ul) >> 5u));"
                             , "for (long " ++ rowV ++ " = long(tgid * max(1u, tg_size >> 5u) + simd_id); " ++ rowV ++ " < _rows; " ++ rowV ++ " += _sg_stride) {" ] (bindVar rp rowV st1)
                 st3 <- emitStmtsSpanM fg ig wm.workR.rgnId preS 2 emitStmtFn st2
                 let extS = maybe "0l" (nameOf st3) (listNth 0 wm.redNd.src); initS = maybe ident (nameOf st3) (listNth 1 wm.redNd.src)
                     st4 = emitLines 2 [tnm ++ " _acc = " ++ ident ++ ";", "#pragma unroll 4", "for (long " ++ iv ++ " = long(simd_lane); " ++ iv ++ " < " ++ extS ++ "; " ++ iv ++ " += 32l) {"] (bindVar ivId iv st3)
                 st5 <- emitReduceStepFn wm.bodyR.rgnId 3 "_acc" ac st4
                 let simdRes = if info.supportsSimdIntrinsic then mslSimdFn ac ++ "(_acc)" else "_acc"
                     st6 = emitLines 2 ["} " ++ tnm ++ " " ++ rv ++ " = " ++ simdRes ++ ";", "if (simd_lane == 0u) { " ++ rv ++ " = " ++ mslCombine ac initS rv ++ ";"] (bindVar wm.redNd.nodeId rv st5)
                 st7 <- emitStmtsSpanM fg ig wm.workR.rgnId postS 3 emitStmtFn st6
                 Right (emitLines 0 ["    }", "  }", "}"] st7)
               _ => do
                 st2 <- emitStmtsSpanM fg ig fg.root preS 1 emitStmtFn st1
                 let extS = maybe "0l" (nameOf st2) (listNth 0 wm.redNd.src); initS = maybe ident (nameOf st2) (listNth 1 wm.redNd.src)
                     st3 = emitLine 1 (tnm ++ " _acc = " ++ ident ++ "; for (long " ++ iv ++ " = long(gid); " ++ iv ++ " < " ++ extS ++ "; " ++ iv ++ " += long(grid_size)) {") (bindVar ivId iv st2)
                 st4 <- emitReduceStepFn wm.bodyR.rgnId 2 "_acc" ac st3
                 let st5 = emitLine 1 "}" st4
                     st6 = if info.supportsSimdIntrinsic then
                             let sfn = mslSimdFn ac
                             in emitLines 1
                                  [ "_acc = " ++ sfn ++ "(_acc); threadgroup " ++ tnm ++ " _smem[32]; if (simd_lane == 0u) _smem[simd_id] = _acc; threadgroup_barrier(mem_flags::mem_threadgroup);"
                                  , tnm ++ " " ++ rv ++ " = " ++ ident ++ "; if (simd_id == 0u) { " ++ rv ++ " = " ++ sfn ++ "((simd_lane < ((tg_size + 31u) >> 5u)) ? _smem[simd_lane] : " ++ ident ++ "); }" ] st5
                           else
                             emitLines 1
                               [ "threadgroup " ++ tnm ++ " _smem[1024]; _smem[lid] = _acc; threadgroup_barrier(mem_flags::mem_threadgroup);"
                               , "for (uint _s = tg_size >> 1u; _s > 0u; _s >>= 1u) { if (lid < _s) _smem[lid] = " ++ mslCombine ac "_smem[lid]" "_smem[lid + _s]" ++ "; threadgroup_barrier(mem_flags::mem_threadgroup); }"
                               , tnm ++ " " ++ rv ++ " = _smem[0];" ] st5
                     st7 = emitLine 1 ("if (lid == 0u) { if (tgid == 0u) { " ++ rv ++ " = " ++ mslCombine ac initS rv ++ "; }") (bindVar wm.redNd.nodeId rv st6)
                 st8 <- emitStmtsSpanM fg ig fg.root postS 2 emitStmtFn st7
                 let st9 = case findNodeM ig wm.workR.term of
                             Just term => if term.op == OpReturn && ig.hasImplicitOut then case term.src of (retV :: _) => emitLine 2 ("out_result[tgid] = " ++ nameOf st8 retV ++ ";") st8; [] => st8 else st8
                             Nothing => st8
                 Right (emitLines 0 ["  }", "}"] st9)
