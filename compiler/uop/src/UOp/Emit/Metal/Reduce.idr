-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Specialized Apple Metal vec4 Online Softmax, Welford Online LayerNorm,
||| 1-pass Form-B Online Vocabulary Reduction, Stage-2 Deterministic Online
||| Vocabulary Merge, and SIMDgroup warp-reduction emitters.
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

||| Closed FMA contraction mode for specialized online reductions.
||| Parsed once from `allowFma`:
||| - `FmaAllowed`: emits hardware `fma(a, b, c)` and `dot(a, b)`.
||| - `FmaForbidden`: emits separate IEEE-754 `((a) * (b) + (c))` and pairwise
|||   products with zero unlicensed FMA contraction, plus distinct helper
|||   symbols so FMA and non-FMA merge kernels in one module never collide.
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

combineTag : FmaMode -> String
combineTag FmaAllowed   = "fma"
combineTag FmaForbidden = "plain"

combineGuardMacro : FmaMode -> String
combineGuardMacro FmaAllowed   = "IDRIS_ONLINE_VOCAB_COMBINE_FMA_DEFINED"
combineGuardMacro FmaForbidden = "IDRIS_ONLINE_VOCAB_COMBINE_PLAIN_DEFINED"

-- 1. 1-Pass Form-B Online Vocabulary Reduction Emitter
--    Uses `UOp.Emit.GpuCommon.matchOnlineVocabKernel` (single source of truth
--    shared with launch planning; zero duplicated matchers).

emitOnlineVocabKernel : GpuKernelSpec -> IndexedGraph -> OnlineVocabMatch ->
                        (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                        MetalState -> Either String MetalState
emitOnlineVocabKernel spec ig vm emitStmtFn st0 = do
  pIn <- paramAt spec vm.inIdx
  let fg  = spec.body
      fma = fmaModeOf vm.allowFma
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
              , "        w = " ++ emitMulAdd fma (emitMulAdd fma "d" "dm" "w") "sc" (emitDot4 fma "ev" "dz")
                ++ "; d = " ++ emitMulAdd fma "d" "sc" "((ev.x + ev.y) + (ev.z + ev.w))" ++ "; m = mv;"
              , "      } else { const float4 dz = m - v, ev = exp(-dz); w += " ++ emitDot4 fma "ev" "dz" ++ "; d += (ev.x + ev.y) + (ev.z + ev.w); }"
              , "    }"
              , "  } else {"
              , "    for (ulong c = ulong(lid); c < cols; c += ulong(tg_size)) {"
              , "      const float x = " ++ pIn.name ++ "[base + c];"
              , "      if (x > m) { const float dm = (d > 0.0f) ? (x - m) : 0.0f, sc = (d > 0.0f) ? exp(-dm) : 0.0f; w = "
                ++ emitMulAdd fma "d" "dm" "w" ++ " * sc; d = " ++ emitMulAdd fma "d" "sc" "1.0f" ++ "; m = x; }"
              , "      else { const float dz = m - x, ex = exp(-dz); w = " ++ emitMulAdd fma "ex" "dz" "w" ++ "; d += ex; }"
              , "    }"
              , "  }"
              , "  float gm = simd_max(m); const float dml = (d > 0.0f) ? (gm - m) : 0.0f, scl = (d > 0.0f) ? exp(-dml) : 0.0f;"
              , "  float gd = simd_sum(d * scl), gw = simd_sum(" ++ emitMulAdd fma "d" "dml" "w" ++ " * scl);"
              , "  if (nw > 1u) {"
              , "    if (simd_lane == 0u) { _sm[simd_id] = gm; _sd[simd_id] = gd; _sw[simd_id] = gw; } threadgroup_barrier(mem_flags::mem_threadgroup);"
              , "    if (simd_id == 0u) {"
              , "      const float vm = (simd_lane < nw) ? _sm[simd_lane] : -INFINITY, vd = (simd_lane < nw) ? _sd[simd_lane] : 0.0f, vw = (simd_lane < nw) ? _sw[simd_lane] : 0.0f;"
              , "      const float g2 = simd_max(vm), d2m = (vd > 0.0f) ? (g2 - vm) : 0.0f, sc2 = (vd > 0.0f) ? exp(-d2m) : 0.0f;"
              , "      const float gd2 = simd_sum(vd * sc2), gw2 = simd_sum(" ++ emitMulAdd fma "vd" "d2m" "vw" ++ " * sc2);"
              , "      if (simd_lane == 0u) { _sm[0] = g2; _sd[0] = gd2; _sw[0] = gw2; }"
              , "    }"
              , "    threadgroup_barrier(mem_flags::mem_threadgroup); gm = _sm[0]; gd = _sd[0]; gw = _sw[0]; threadgroup_barrier(mem_flags::mem_threadgroup);"
              , "  }"
              , "  if (lid == 0u) {" ] st1
      st3 = bindVar vm.rowParam "long(row)"
              (bindVar vm.rMaxNd.nodeId "gm" (bindVar vm.rSumNd.nodeId "gd" (bindVar vm.rWNd.nodeId "gw" st2)))
  st4 <- emitStmtsSpanM fg ig vm.workR.rgnId vm.postS 3 emitStmtFn st3
  Right (emitLines 0 ["    }", "  }", "}"] st4)

-- 2. Stage-2 Deterministic Cross-Group Online Vocabulary Merge Emitter
--    Uses `UOp.Emit.GpuCommon.matchOnlineVocabMergeKernel` (single source of
--    truth shared with launch planning). All 8 buffers, element types, access
--    modes, and row/chunk extents are parsed once at the boundary into
--    `OnlineVocabMergePlan`, making invalid MSL stores/loads unrepresentable.

data MergeFloatBufFmt = MFloatF32 | MFloatF16 | MFloatBF16

data MergeIdxBufFmt = MIdxI32 | MIdxI64

record OnlineVocabMergePlan where
  constructor MkOnlineVocabMergePlan
  rowsExpr   : String
  chunksExpr : String
  fmaMode    : FmaMode
  partMax    : (GpuKernelParam, MergeFloatBufFmt)
  partSum    : (GpuKernelParam, MergeFloatBufFmt)
  partW      : (GpuKernelParam, MergeFloatBufFmt)
  partArgmax : (GpuKernelParam, MergeIdxBufFmt)
  outLse     : (GpuKernelParam, MergeFloatBufFmt)
  outEnt     : (GpuKernelParam, MergeFloatBufFmt)
  outMax     : (GpuKernelParam, MergeFloatBufFmt)
  outArgmax  : (GpuKernelParam, MergeIdxBufFmt)

requireM : Bool -> String -> Either String ()
requireM True  _   = Right ()
requireM False msg = Left msg

requireMergeAccess : ParamAccess -> GpuKernelParam -> String -> Either String ()
requireMergeAccess ParamReadOnly  _ _     = Right ()
requireMergeAccess ParamReadWrite p label =
  requireM (p.access == ParamReadWrite) ("online vocab merge " ++ label ++ " must be read_write")

parseMergeFloatBuf : GpuKernelSpec -> Nat -> ParamAccess -> String -> Either String (GpuKernelParam, MergeFloatBufFmt)
parseMergeFloatBuf spec idx reqAcc label = do
  p <- paramAt spec idx
  requireM (isArrayTy p.ty) ("online vocab merge " ++ label ++ " must be a device array")
  requireMergeAccess reqAcc p label
  fmt <- case arrayElemTy p.ty of
           TF32  => Right MFloatF32
           TF16  => Right MFloatF16
           TBF16 => Right MFloatBF16
           t     => Left ("unsupported online vocab merge float type for " ++ label ++ ": " ++ show t)
  Right (p, fmt)

parseMergeIdxBuf : GpuKernelSpec -> Nat -> ParamAccess -> String -> Either String (GpuKernelParam, MergeIdxBufFmt)
parseMergeIdxBuf spec idx reqAcc label = do
  p <- paramAt spec idx
  requireM (isArrayTy p.ty) ("online vocab merge " ++ label ++ " must be a device array")
  requireMergeAccess reqAcc p label
  fmt <- case arrayElemTy p.ty of
           TInt W32 Signed => Right MIdxI32
           TInt W64 Signed => Right MIdxI64
           t               => Left ("unsupported online vocab merge index type for " ++ label ++ ": " ++ show t)
  Right (p, fmt)

resolveExtentUlong : GpuKernelSpec -> IndexedGraph -> String -> UOpId -> Either String String
resolveExtentUlong spec ig label u =
  case resolveGridExtent ig spec.body.root (S (length spec.body.nodes)) u of
    ExtentConst n    => Right (show n ++ "ul")
    ExtentParam slot => do
      p <- paramAt spec slot
      Right ("ulong(" ++ p.name ++ ")")
    ExtentUnresolved =>
      Left ("online vocab merge requires constant or root-parameter " ++ label ++ " extent")

parseOnlineVocabMergePlan : GpuKernelSpec -> IndexedGraph -> OnlineVocabMergeMatch ->
                            Either String OnlineVocabMergePlan
parseOnlineVocabMergePlan spec ig mm = do
  requireM (not ig.use2D) "Metal online vocab merge requires 1D threadgroup launch"
  requireM (not ig.hasImplicitOut) "Metal online vocab merge expects explicit output buffers"
  rowsExpr   <- resolveExtentUlong spec ig "rows" mm.rowsNode
  chunksExpr <- resolveExtentUlong spec ig "chunks" mm.chunksNode
  partMax    <- parseMergeFloatBuf spec mm.partMaxIdx ParamReadOnly "partMax"
  partSum    <- parseMergeFloatBuf spec mm.partSumIdx ParamReadOnly "partSum"
  partW      <- parseMergeFloatBuf spec mm.partWIdx ParamReadOnly "partW"
  partArgmax <- parseMergeIdxBuf spec mm.partArgmaxIdx ParamReadOnly "partArgmax"
  outLse     <- parseMergeFloatBuf spec mm.outLseIdx ParamReadWrite "outLse"
  outEnt     <- parseMergeFloatBuf spec mm.outEntIdx ParamReadWrite "outEnt"
  outMax     <- parseMergeFloatBuf spec mm.outMaxIdx ParamReadWrite "outMax"
  outArgmax  <- parseMergeIdxBuf spec mm.outArgmaxIdx ParamReadWrite "outArgmax"
  Right (MkOnlineVocabMergePlan rowsExpr chunksExpr (fmaModeOf mm.allowFma) partMax partSum partW partArgmax outLse outEnt outMax outArgmax)

readMergeFloat : (GpuKernelParam, MergeFloatBufFmt) -> String -> String
readMergeFloat (p, MFloatF32)  ix = p.name ++ "[" ++ ix ++ "]"
readMergeFloat (p, MFloatF16)  ix = "float(" ++ p.name ++ "[" ++ ix ++ "])"
readMergeFloat (p, MFloatBF16) ix = "float(" ++ p.name ++ "[" ++ ix ++ "])"

writeMergeFloat : (GpuKernelParam, MergeFloatBufFmt) -> String -> String -> String
writeMergeFloat (p, MFloatF32)  ix rhs = p.name ++ "[" ++ ix ++ "] = " ++ rhs ++ ";"
writeMergeFloat (p, MFloatF16)  ix rhs = p.name ++ "[" ++ ix ++ "] = half(" ++ rhs ++ ");"
writeMergeFloat (p, MFloatBF16) ix rhs = p.name ++ "[" ++ ix ++ "] = bfloat(" ++ rhs ++ ");"

readMergeIdx : (GpuKernelParam, MergeIdxBufFmt) -> String -> String
readMergeIdx (p, MIdxI32) ix = p.name ++ "[" ++ ix ++ "]"
readMergeIdx (p, MIdxI64) ix = "int(" ++ p.name ++ "[" ++ ix ++ "])"

writeMergeIdx : (GpuKernelParam, MergeIdxBufFmt) -> String -> String -> String
writeMergeIdx (p, MIdxI32) ix rhs = p.name ++ "[" ++ ix ++ "] = " ++ rhs ++ ";"
writeMergeIdx (p, MIdxI64) ix rhs = p.name ++ "[" ++ ix ++ "] = long(" ++ rhs ++ ");"

||| Single shared online-vocab state combine & 5-step `simd_shuffle_down` helper
||| parameterized by `FmaMode` (`fma` vs `plain` helper names and include guards
||| so FMA and non-FMA merge kernels in the same Metal module never cross-contaminate).
emitOnlineVocabCombineHelper : FmaMode -> MetalState -> MetalState
emitOnlineVocabCombineHelper fma =
  let tag   = combineTag fma
      guard = combineGuardMacro fma
      comb  = "idris_online_vocab_combine_" ++ tag
      step  = "idris_online_vocab_simd_step_" ++ tag
      red   = "idris_online_vocab_simd_reduce_" ++ tag
  in emitLines 0
       [ "#ifndef IDRIS_ONLINE_VOCAB_STATE_DEFINED"
       , "#define IDRIS_ONLINE_VOCAB_STATE_DEFINED"
       , "struct IdrisOnlineVocabState { float m; float d; float w; int idx; };"
       , "#endif"
       , "#ifndef " ++ guard
       , "#define " ++ guard
       , "static inline IdrisOnlineVocabState " ++ comb ++ "(IdrisOnlineVocabState a, IdrisOnlineVocabState b) {"
       , "  if (a.d <= 0.0f) return b;"
       , "  if (b.d <= 0.0f) return a;"
       , "  const float gm = max(a.m, b.m);"
       , "  const float dm_a = gm - a.m, dm_b = gm - b.m;"
       , "  const float sc_a = exp(-dm_a), sc_b = exp(-dm_b);"
       , "  const float nd = a.d * sc_a + b.d * sc_b;"
       , "  const float wa = (sc_a > 0.0f) ? (" ++ emitMulAdd fma "a.d" "dm_a" "a.w" ++ " * sc_a) : 0.0f;"
       , "  const float wb = (sc_b > 0.0f) ? (" ++ emitMulAdd fma "b.d" "dm_b" "b.w" ++ " * sc_b) : 0.0f;"
       , "  const float nw = wa + wb;"
       , "  const int ni = (a.m > b.m) ? a.idx : ((b.m > a.m) ? b.idx : min(a.idx, b.idx));"
       , "  return IdrisOnlineVocabState{ gm, nd, nw, ni };"
       , "}"
       , "static inline IdrisOnlineVocabState " ++ step ++ "("
       , "    IdrisOnlineVocabState acc, uint simd_lane, uint active_lanes, ushort off) {"
       , "  const IdrisOnlineVocabState other = IdrisOnlineVocabState{"
       , "    simd_shuffle_down(acc.m, off),"
       , "    simd_shuffle_down(acc.d, off),"
       , "    simd_shuffle_down(acc.w, off),"
       , "    simd_shuffle_down(acc.idx, off)"
       , "  };"
       , "  return (simd_lane + uint(off) < active_lanes) ? " ++ comb ++ "(acc, other) : acc;"
       , "}"
       , "static inline IdrisOnlineVocabState " ++ red ++ "("
       , "    IdrisOnlineVocabState acc, uint simd_lane, uint active_lanes) {"
       , "  acc = " ++ step ++ "(acc, simd_lane, active_lanes, ushort(16));"
       , "  acc = " ++ step ++ "(acc, simd_lane, active_lanes, ushort(8));"
       , "  acc = " ++ step ++ "(acc, simd_lane, active_lanes, ushort(4));"
       , "  acc = " ++ step ++ "(acc, simd_lane, active_lanes, ushort(2));"
       , "  acc = " ++ step ++ "(acc, simd_lane, active_lanes, ushort(1));"
       , "  return acc;"
       , "}"
       , "#endif"
       ]

emitOnlineVocabMergeKernel : GpuKernelSpec -> IndexedGraph -> OnlineVocabMergeMatch ->
                             MetalState -> Either String MetalState
emitOnlineVocabMergeKernel spec ig mm st0 = do
  plan <- parseOnlineVocabMergePlan spec ig mm
  let tag  = combineTag plan.fmaMode
      comb = "idris_online_vocab_combine_" ++ tag
      red  = "idris_online_vocab_simd_reduce_" ++ tag
      st1  = emitSignature spec ig True (emitOnlineVocabCombineHelper plan.fmaMode st0)
      st2  = emitLines 1
               [ "const ulong chunks = " ++ plan.chunksExpr ++ ", rows = " ++ plan.rowsExpr
                 ++ ", num_tgs = max(1ul, ulong(grid_size) / max(1ul, ulong(tg_size)));"
               , "threadgroup float _sm[32], _sd[32], _sw[32]; threadgroup int _si[32];"
               , "const uint nw = (tg_size + 31u) >> 5u, sg_lanes = min(32u, tg_size - (simd_id << 5u));"
               , "for (ulong row = ulong(tgid); row < rows; row += num_tgs) {"
               , "  const ulong base = row * chunks;"
               , "  IdrisOnlineVocabState acc = IdrisOnlineVocabState{ -INFINITY, 0.0f, 0.0f, 2147483647 };"
               , "  for (ulong c = ulong(lid); c < chunks; c += ulong(tg_size)) {"
               , "    const IdrisOnlineVocabState cur = IdrisOnlineVocabState{ "
                 ++ readMergeFloat plan.partMax "base + c" ++ ", "
                 ++ readMergeFloat plan.partSum "base + c" ++ ", "
                 ++ readMergeFloat plan.partW "base + c" ++ ", "
                 ++ readMergeIdx plan.partArgmax "base + c" ++ " };"
               , "    acc = " ++ comb ++ "(acc, cur);"
               , "  }"
               , "  acc = " ++ red ++ "(acc, simd_lane, sg_lanes);"
               , "  if (nw > 1u) {"
               , "    if (simd_lane == 0u) { _sm[simd_id] = acc.m; _sd[simd_id] = acc.d; _sw[simd_id] = acc.w; _si[simd_id] = acc.idx; }"
               , "    threadgroup_barrier(mem_flags::mem_threadgroup);"
               , "    if (simd_id == 0u) {"
               , "      acc = (simd_lane < nw) ? IdrisOnlineVocabState{ _sm[simd_lane], _sd[simd_lane], _sw[simd_lane], _si[simd_lane] } : IdrisOnlineVocabState{ -INFINITY, 0.0f, 0.0f, 2147483647 };"
               , "      acc = " ++ red ++ "(acc, simd_lane, min(nw, 32u));"
               , "    }"
               , "    threadgroup_barrier(mem_flags::mem_threadgroup);"
               , "  }"
               , "  if (lid == 0u) {"
               , "    if (acc.d > 0.0f) {"
               , "      const float log_d = log(acc.d);"
               , "      " ++ writeMergeFloat plan.outLse "row" "acc.m + log_d"
               , "      " ++ writeMergeFloat plan.outEnt "row" "log_d + (acc.w / acc.d)"
               , "      " ++ writeMergeFloat plan.outMax "row" "acc.m"
               , "      " ++ writeMergeIdx plan.outArgmax "row" "acc.idx"
               , "    } else {"
               , "      " ++ writeMergeFloat plan.outLse "row" "-INFINITY"
               , "      " ++ writeMergeFloat plan.outEnt "row" "0.0f"
               , "      " ++ writeMergeFloat plan.outMax "row" "-INFINITY"
               , "      " ++ writeMergeIdx plan.outArgmax "row" "-1"
               , "    }"
               , "  }"
               , "}"
               ] st1
  Right (emitLine 0 "}" st2)

-- 3. Online Softmax (Streaming `float4` for Arbitrary `cols`) & Welford LayerNorm

emitOnlineNormKernel : GpuKernelSpec -> IndexedGraph -> OnlineNormMatch -> MetalState -> Either String MetalState
emitOnlineNormKernel spec ig nm st0 = do
  pIn <- paramAt spec nm.inIdx; pOut <- paramAt spec nm.outIdx
  pEps <- traverse (paramAt spec) nm.epsIdx
  gamma <- traverse (paramAt spec) nm.gammaIdx; beta <- traverse (paramAt spec) nm.betaIdx
  let outTy = (mslTyInfo pOut.ty).name
      f32IO = (mslTyInfo pIn.ty).name == "float" && outTy == "float"
      fma   = fmaModeOf nm.allowFma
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

-- 4. Unified Warp / Online Reduction Dispatcher

||| Boundary parser for `MapWarpPerRow`: enforces SIMD intrinsic support once
||| at entry via `tySupportsWarpSimdCombine BackendMetal` so an uncombined
||| lane-0 partial result is unrepresentable.
parseWarpSimdFn : AcOp -> Ty -> Either String String
parseWarpSimdFn ac ty =
  if tySupportsWarpSimdCombine BackendMetal ty
    then Right (mslSimdFn ac)
    else Left ("Metal MapWarpPerRow requires SIMD intrinsic support for " ++ show ty)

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

emitGlobalCombine : AcOp -> String -> String -> String -> GlobalCombinePlan -> MetalState -> MetalState
emitGlobalCombine _ tnm ident rv (GlobalSimd sfn) st =
  emitLines 1
    [ "_acc = " ++ sfn ++ "(_acc); threadgroup " ++ tnm ++ " _smem[32]; if (simd_lane == 0u) _smem[simd_id] = _acc; threadgroup_barrier(mem_flags::mem_threadgroup);"
    , tnm ++ " " ++ rv ++ " = " ++ ident ++ "; if (simd_id == 0u) { " ++ rv ++ " = " ++ sfn ++ "((simd_lane < ((tg_size + 31u) >> 5u)) ? _smem[simd_lane] : " ++ ident ++ "); }" ] st
emitGlobalCombine ac tnm _ rv (GlobalSmem smemCap) st =
  emitLines 1
    [ "threadgroup " ++ tnm ++ " _smem[" ++ show smemCap ++ "]; _smem[lid] = _acc; threadgroup_barrier(mem_flags::mem_threadgroup);"
    , "uint _s = 1u; while ((_s << 1u) < tg_size) _s <<= 1u;"
    , "for (; _s > 0u; _s >>= 1u) { if (lid < _s && lid + _s < tg_size) _smem[lid] = " ++ mslCombine ac "_smem[lid]" "_smem[lid + _s]" ++ "; threadgroup_barrier(mem_flags::mem_threadgroup); }"
    , tnm ++ " " ++ rv ++ " = _smem[0];" ] st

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
      Nothing => case matchOnlineVocabMergeKernel spec ig of
        Just mm => Just (emitOnlineVocabMergeKernel spec ig mm st0)
        Nothing => case matchWarpReduceKernel spec ig of
          Nothing => Nothing
          Just wm =>
            let fg = spec.body; ac = case wm.redNd.arg of ArgReduce a _ => a; _ => AcAdd
                tnm = (mslTyInfo wm.redNd.ty).name; ident = mslIdentity ac wm.redNd.ty
                ivId = fromMaybe 0 (head' wm.bodyR.params); iv = "v" ++ show ivId; rv = "v" ++ show wm.redNd.nodeId
                st1 = bindRootParams spec ig (emitHoistedLocalAllocs fg ig (emitSignature spec ig True st0))
                preS = take wm.redPos wm.workR.stmts; postS = drop (S wm.redPos) wm.workR.stmts
            in Just $ case (wm.rowParam, wm.rowsNode) of
                 (Just rp, Just rNd) => do
                   simdFn <- parseWarpSimdFn ac wm.redNd.ty
                   let rowV = "v" ++ show rp
                       st2 = emitLines 1
                               [ "const long _rows = long(" ++ ulExprM ig st1 rNd ++ "), _sg_stride = max(1l, long((ulong(grid_size) + 31ul) >> 5u));"
                               , "for (long " ++ rowV ++ " = long(tgid * max(1u, tg_size >> 5u) + simd_id); " ++ rowV ++ " < _rows; " ++ rowV ++ " += _sg_stride) {" ] (bindVar rp rowV st1)
                   st3 <- emitStmtsSpanM fg ig wm.workR.rgnId preS 2 emitStmtFn st2
                   let extS = maybe "0l" (nameOf st3) (listNth 0 wm.redNd.src); initS = maybe ident (nameOf st3) (listNth 1 wm.redNd.src)
                       st4 = emitLines 2 [tnm ++ " _acc = " ++ ident ++ ";", "#pragma unroll 4", "for (long " ++ iv ++ " = long(simd_lane); " ++ iv ++ " < " ++ extS ++ "; " ++ iv ++ " += 32l) {"] (bindVar ivId iv st3)
                   st5 <- emitReduceStepFn wm.bodyR.rgnId 3 "_acc" ac st4
                   let st6 = emitLines 2 ["} " ++ tnm ++ " " ++ rv ++ " = " ++ simdFn ++ "(_acc);", "if (simd_lane == 0u) { " ++ rv ++ " = " ++ mslCombine ac initS rv ++ ";"] (bindVar wm.redNd.nodeId rv st5)
                   st7 <- emitStmtsSpanM fg ig wm.workR.rgnId postS 3 emitStmtFn st6
                   Right (emitLines 0 ["    }", "  }", "}"] st7)
                 _ => do
                   st2 <- emitStmtsSpanM fg ig fg.root preS 1 emitStmtFn st1
                   let extS = maybe "0l" (nameOf st2) (listNth 0 wm.redNd.src); initS = maybe ident (nameOf st2) (listNth 1 wm.redNd.src)
                       st3 = emitLine 1 (tnm ++ " _acc = " ++ ident ++ "; for (long " ++ iv ++ " = long(gid); " ++ iv ++ " < " ++ extS ++ "; " ++ iv ++ " += long(grid_size)) {") (bindVar ivId iv st2)
                   st4 <- emitReduceStepFn wm.bodyR.rgnId 2 "_acc" ac st3
                   let st5 = emitLine 1 "}" st4
                       st6 = emitGlobalCombine ac tnm ident rv (globalCombinePlanFor ac wm.redNd.ty spec.blockX) st5
                       st7 = emitLine 1 ("if (lid == 0u) { if (tgid == 0u) { " ++ rv ++ " = " ++ mslCombine ac initS rv ++ "; }") (bindVar wm.redNd.nodeId rv st6)
                   st8 <- emitStmtsSpanM fg ig fg.root postS 2 emitStmtFn st7
                   let st9 = case findNodeM ig wm.workR.term of
                               Just term => if term.op == OpReturn && ig.hasImplicitOut then case term.src of (retV :: _) => emitLine 2 ("out_result[tgid] = " ++ nameOf st8 retV ++ ";") st8; [] => st8 else st8
                               Nothing => st8
                   Right (emitLines 0 ["  }", "}"] st9)
