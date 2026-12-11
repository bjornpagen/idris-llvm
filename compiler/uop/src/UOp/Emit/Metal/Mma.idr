-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Specialized Apple Metal matrix/tensor GEMM emitters:
||| - `GpuMetalM2`: MSL 3.2 `simdgroup_float8x8`/`simdgroup_half8x8` GEMM
|||   (16B `uint4`/`vec4` staging, bank-free stride, direct load, fused epilogue)
||| - `GpuMetalM6`: native `bfloat`/`simdgroup_bfloat8x8`, register-first
|||   `32x64`/`64x64`/`64x128` 4x4 WMMA tiles, alignment-preserving CuTe XOR
|||   `Swizzle<3,4,3>`/`Swizzle<2,4,3>` (16B `vec4` active with 0 padding!),
|||   ping-pong 2-stage threadgroup staging, and Metal 4 `mpp::tensor_ops::matmul2d`
|||   (`execution_simdgroups<N>` + register `cooperative_tensor` postfix fusion).
module UOp.Emit.Metal.Mma

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Expr
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.Schedule.Legality
import UOp.Types

%default total

public export
paramAt : GpuKernelSpec -> Nat -> GpuKernelParam
paramAt spec idx =
  fromMaybe (MkGpuKernelParam ("p" ++ show idx) (TArray 1 TF32) ParamReadOnly)
            (listNth idx spec.params)

dimExprM : IndexedGraph -> GpuKernelSpec -> MetalState -> Maybe UOpId -> List Nat -> Nat -> String -> String
dimExprM ig spec st mNode scalars scIdx fb =
  case mNode of
    Just u =>
      case constInt64M ig u of
        Just c  => if c > 0 then show c ++ "u" else "uint(" ++ nameOf st u ++ ")"
        Nothing => "uint(" ++ nameOf st u ++ ")"
    Nothing =>
      case listNth scIdx scalars of
        Just sl => "uint(" ++ (paramAt spec sl).name ++ ")"
        Nothing => fb

resolveTileCfg : MetalEmitConfig -> GpuKernelSpec -> Ty -> GpuTileConfig
resolveTileCfg cfg spec elemTy =
  case cfg.tileOverride of
    Just tc => tc
    Nothing => fromMaybe (tileConfigForMetal cfg.tier elemTy Nothing) spec.tileCfg

public export
record MmaTypeSpec where
  constructor MkMmaTypeSpec
  inTy    : String
  accTy   : String
  vec4Ty  : String
  matIn   : String
  matAcc  : String
  zeroIn  : String
  zeroAcc : String
  outTy   : String
  vec4Ok  : Bool

public export
mmaTypeSpecFor : MetalTier -> Ty -> Ty -> Ty -> MmaTypeSpec
mmaTypeSpecFor tier aTy bTy cTy =
  let aEl    = arrayElemTy aTy
      bEl    = arrayElemTy bTy
      cEl    = arrayElemTy cTy
      isBf16 = tier == GpuMetalM6 && (aEl == TBF16 || bEl == TBF16)
      isF16  = not isBf16 && aEl == TF16 && bEl == TF16
      accF16 = isF16 && cEl == TF16
      it     = if isBf16 then "bfloat" else if isF16 then "half" else "float"
      at     = if accF16 then "half" else "float"
      v4     = if isBf16 then "bfloat4" else if isF16 then "half4" else "float4"
      mIn    = if isBf16 then "simdgroup_bfloat8x8"
               else if isF16 then "simdgroup_half8x8"
               else "simdgroup_float8x8"
      mAcc   = if accF16 then "simdgroup_half8x8" else "simdgroup_float8x8"
      zl     = if isBf16 then "bfloat(0.0f)" else if isF16 then "half(0.0h)" else "0.0f"
      azl    = if accF16 then "half(0.0h)" else "0.0f"
      outT   = (mslTyInfo cEl).name
      v4Ok   = (mslTyInfo aTy).name == it && (mslTyInfo bTy).name == it
  in MkMmaTypeSpec it at v4 mIn mAcc zl azl outT v4Ok

emitEpilogueNodes : IndexedGraph -> Nat ->
                    (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                    List UOpId -> MetalState -> Either String MetalState
emitEpilogueNodes _ _ _ [] st = Right st
emitEpilogueNodes ig ind emitStmtFn (u :: us) st =
  case findNodeM ig u of
    Nothing => emitEpilogueNodes ig ind emitStmtFn us st
    Just un => do
      st1 <- emitStmtFn un ind st
      emitEpilogueNodes ig ind emitStmtFn us st1

emitStoreEpi : IndexedGraph -> MmaMatch -> GpuKernelParam -> String -> String -> Nat ->
               String -> (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
               MetalState -> Either String MetalState
emitStoreEpi ig m pC outTy redTy ind accExpr emitStmtFn st0 =
  if isNil m.epiNodes then
    Right (emitLine ind (pC.name ++ "[ulong(gr) * dim_n + gc] = " ++ outTy ++ "(" ++ accExpr ++ ");") st0)
  else
    let st1 = unmarkEmitted m.epiNodes st0
        st2 = maybe st1 (\rp => bindVar rp "long(gr)" st1) m.rowParam
        st3 = maybe st2 (\cp => bindVar cp "long(gc)" st2) m.colParam
        redId = fromMaybe 0 m.redNode
        rv    = "v" ++ show redId
        st4   = bindVar redId rv (emitLine ind ("const " ++ redTy ++ " " ++ rv ++ " = " ++ redTy ++ "(" ++ accExpr ++ ");") st3)
    in do
      st5 <- emitEpilogueNodes ig ind emitStmtFn m.epiNodes st4
      let sv = maybe rv (nameOf st5) m.storeVal
      Right (emitLine ind (pC.name ++ "[ulong(gr) * dim_n + gc] = " ++ outTy ++ "(" ++ sv ++ ");") st5)

-- 1. Metal 4.0 Cooperative Tensor (`mpp::tensor_ops::matmul2d`) Emitter

emitMetal4CoopTensorMma : MetalEmitConfig -> GpuKernelSpec -> IndexedGraph -> MmaMatch ->
                          (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                          MetalState -> Either String MetalState
emitMetal4CoopTensorMma cfg spec ig m emitStmtFn st0 =
  let pA    = paramAt spec m.aIdx
      pB    = paramAt spec m.bIdx
      pC    = paramAt spec m.cIdx
      ts    = mmaTypeSpecFor cfg.tier pA.ty pB.ty pC.ty
      tc    = resolveTileCfg cfg spec (arrayElemTy pA.ty)
      nsg   = max 1 (tc.sgM * tc.sgN)
      redTy = maybe "float" (\nd => (mslTyInfo nd.ty).name) (m.redNode >>= findNodeM ig)
      st1   = bindRootParams spec ig st0
      eM    = dimExprM ig spec st1 m.mNode m.scalars 0 "64u"
      eN    = dimExprM ig spec st1 m.nNode m.scalars 1 eM
      eK    = dimExprM ig spec st1 m.kNode m.scalars 2 eN
      st2   = emitSignature spec ig False st1
      st3   = emitLines 1
                [ "constexpr int32_t BM = " ++ show tc.tileM ++ ", BN = " ++ show tc.tileN ++ ";"
                , "const uint dim_m = " ++ eM ++ ", dim_n = " ++ eN ++ ", dim_k = " ++ eK ++ ";"
                , "const uint row_base = tgid2.y * uint(BM), col_base = tgid2.x * uint(BN);"
                , "if (row_base >= dim_m || col_base >= dim_n) { return; }"
                , "auto tA = tensor<device " ++ ts.inTy ++ ", dextents<int32_t, 2>, tensor_inline>("
                  ++ "const_cast<device " ++ ts.inTy ++ "*>(" ++ pA.name ++ "), dextents<int32_t, 2>(int32_t(dim_k), int32_t(dim_m)));"
                , "auto tB = tensor<device " ++ ts.inTy ++ ", dextents<int32_t, 2>, tensor_inline>("
                  ++ "const_cast<device " ++ ts.inTy ++ "*>(" ++ pB.name ++ "), dextents<int32_t, 2>(int32_t(dim_n), int32_t(dim_k)));"
                , "auto tC = tensor<device " ++ ts.outTy ++ ", dextents<int32_t, 2>, tensor_inline>("
                  ++ pC.name ++ ", dextents<int32_t, 2>(int32_t(dim_n), int32_t(dim_m)));"
                , "constexpr auto desc = matmul2d_descriptor(BM, BN, dynamic_length_v<int>, false, false, false, matmul2d_descriptor::mode::multiply);"
                , "matmul2d<desc, execution_simdgroups<" ++ show nsg ++ ">> matmulOp;"
                , "auto sA = tA.slice(0, int32_t(row_base));"
                , "auto sB = tB.slice(int32_t(col_base), 0);"
                , "auto sC = tC.slice(int32_t(col_base), int32_t(row_base));"
                , "auto coopC = matmulOp.get_destination_cooperative_tensor<decltype(sA), decltype(sB), " ++ ts.accTy ++ ">();"
                , "matmulOp.run(sA, sB, coopC);"
                ] st2
  in if isNil m.epiNodes then
       Right (emitLines 0 ["  coopC.store(sC);", "}"] st3)
     else
       let st4 = emitLines 1
                   [ "#pragma clang loop unroll(full)"
                   , "for (unsigned short _ci = 0; _ci < coopC.get_capacity(); ++_ci) {"
                   , "  if (coopC.is_valid_element(_ci)) {"
                   , "    auto _idx = coopC.get_multidimensional_index(_ci);"
                   , "    const uint gc = col_base + uint(_idx[0]), gr = row_base + uint(_idx[1]);"
                   , "    if (gr < dim_m && gc < dim_n) {"
                   ] st3
           st5 = unmarkEmitted m.epiNodes st4
           st6 = maybe st5 (\rp => bindVar rp "long(gr)" st5) m.rowParam
           st7 = maybe st6 (\cp => bindVar cp "long(gc)" st6) m.colParam
           redId = fromMaybe 0 m.redNode
           rv  = "v" ++ show redId
           st8 = bindVar redId rv (emitLine 4 ("const " ++ redTy ++ " " ++ rv ++ " = " ++ redTy ++ "(coopC[_ci]);") st7)
       in do
         st9 <- emitEpilogueNodes ig 4 emitStmtFn m.epiNodes st8
         let sv = maybe rv (nameOf st9) m.storeVal
         Right (emitLines 0
                  [ "        coopC[_ci] = " ++ ts.accTy ++ "(" ++ sv ++ ");"
                  , "      }"
                  , "    }"
                  , "  }"
                  , "  coopC.store(sC);"
                  , "}"
                  ] st9)

-- 2. MSL 3.2 `simdgroup_matrix` WMMA GEMM Emitter
--    Alignment-preserving CuTe XOR Swizzle<3,4,3> / Swizzle<2,4,3> keeps 16-byte
--    vec4/uint4 loads 100% enabled alongside swizzle with 0 smem padding!
--    On `GpuMetalM6`: ping-pong 2-stage threadgroup staging + 32x64/64x64/64x128 4x4 tiles.

emitCuteSwizzleHelpers : MetalState -> MetalState
emitCuteSwizzleHelpers = emitLines 0
  [ "// Alignment-preserving CuTe XOR Swizzle<3,4,3> (128B blocks) & Swizzle<2,4,3> (64B rows):"
  , "// M=4 keeps bits [3:0] invariant -> 16-byte vec4/uint4 loads stay 100% enabled with 0 padding."
  , "// For 32-byte float8x8 simdgroup_load strips, clearing bit 0 of rKey preserves 32-byte pairs."
  , "static inline uint cute_swizzle_343(uint bOff) { return bOff ^ ((bOff & 0x380u) >> 3u); }"
  , "static inline uint cute_swizzle_243(uint bOff) { return bOff ^ ((bOff & 0x180u) >> 3u); }"
  , "static inline uint cute_swizzle_col(uint row, uint colByte, uint rowBytes, bool strip8, uint elemBytes) {"
  , "  uint rKey = strip8 ? (row >> 3u) : row;"
  , "  if (strip8 && elemBytes >= 4u) rKey &= ~1u;"
  , "  if (rowBytes >= 128u) return (colByte & ~127u) | (cute_swizzle_343((rKey << 7u) | (colByte & 127u)) & 127u);"
  , "  if (rowBytes >= 64u)  return (colByte & ~63u)  | (cute_swizzle_243((rKey << 7u) | (colByte & 63u)) & 63u);"
  , "  return colByte;"
  , "}"
  ]

emitTileLoad : Nat -> MmaTypeSpec -> String -> String -> String -> String -> String ->
               String -> String -> String -> String -> String -> MetalState -> MetalState
emitTileLoad ind ts tPtr buf rDim cDim ld rBase rLim cBase cLim stride st =
  let elemB = "uint(sizeof(" ++ ts.inTy ++ "))"
      epv   = "(16u / " ++ elemB ++ ")"
      rowB  = "(" ++ ld ++ " * " ++ elemB ++ ")"
      swCol = "cute_swizzle_col(r, c * " ++ elemB ++ ", " ++ rowB ++ ", !IDR_SCALAR, " ++ elemB ++ ")"
      dstB  = "((IDR_SWIZZLE && " ++ rowB ++ " >= 64u) ? (r * " ++ rowB ++ " + " ++ swCol ++ ") : ((r * " ++ ld ++ " + c) * " ++ elemB ++ "))"
      src   = ts.inTy ++ "(" ++ buf ++ "[(" ++ rBase ++ " + r) * " ++ stride ++ " + (" ++ cBase ++ " + c)])"
      sLoop = "for (uint e = tid; e < " ++ rDim ++ " * " ++ cDim ++ "; e += ntid) { "
              ++ "const uint r = e / " ++ cDim ++ ", c = e % " ++ cDim ++ "; "
              ++ "*((threadgroup " ++ ts.inTy ++ "*)((threadgroup uchar*)(" ++ tPtr ++ ") + " ++ dstB ++ ")) = "
              ++ "(" ++ rBase ++ " + r < " ++ rLim ++ " && " ++ cBase ++ " + c < " ++ cLim ++ ") ? "
              ++ src ++ " : " ++ ts.zeroIn ++ "; }"
  in if ts.vec4Ok then
       -- 16-byte uint4/vec4 load stays 100% ENABLED even when IDR_SWIZZLE=1!
       emitLines ind
         [ "if (" ++ rBase ++ " + " ++ rDim ++ " <= " ++ rLim
           ++ " && " ++ cBase ++ " + " ++ cDim ++ " <= " ++ cLim
           ++ " && ((" ++ stride ++ " | " ++ ld ++ ") & (" ++ epv ++ " - 1u)) == 0u) {"
         , "  for (uint e = tid; e < (" ++ rDim ++ " * " ++ cDim ++ ") / " ++ epv ++ "; e += ntid) {"
         , "    const uint eo = e * " ++ epv ++ ", r = eo / " ++ cDim ++ ", c = eo % " ++ cDim ++ ";"
         , "    *((threadgroup uint4*)((threadgroup uchar*)(" ++ tPtr ++ ") + " ++ dstB ++ ")) = "
           ++ "*((device const uint4*)(" ++ buf ++ " + (" ++ rBase ++ " + r) * " ++ stride ++ " + " ++ cBase ++ " + c));"
         , "  }"
         , "} else { " ++ sLoop ++ " }"
         ] st
     else emitLine ind sLoop st

emitSimdgroupMma : MetalEmitConfig -> GpuKernelSpec -> IndexedGraph -> MmaMatch ->
                   (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                   MetalState -> Either String MetalState
emitSimdgroupMma cfg spec ig m emitStmtFn st0 =
  let pA        = paramAt spec m.aIdx
      pB        = paramAt spec m.bIdx
      pC        = paramAt spec m.cIdx
      ts        = mmaTypeSpecFor cfg.tier pA.ty pB.ty pC.ty
      tc        = resolveTileCfg cfg spec (arrayElemTy pA.ty)
      redTy     = maybe "float" (\nd => (mslTyInfo nd.ty).name) (m.redNode >>= findNodeM ig)
      directOut = isNil m.epiNodes && ts.outTy == ts.accTy
      st1       = emitCuteSwizzleHelpers (bindRootParams spec ig st0)
      eM        = dimExprM ig spec st1 m.mNode m.scalars 0 "8u"
      eN        = dimExprM ig spec st1 m.nNode m.scalars 1 eM
      eK        = dimExprM ig spec st1 m.kNode m.scalars 2 eN
      macros : List (String, String) =
        [ ("IDR_BM",       show tc.tileM ++ "u")
        , ("IDR_BN",       show tc.tileN ++ "u")
        , ("IDR_BK",       show tc.tileK ++ "u")
        , ("IDR_SG_M",     show tc.sgM ++ "u")
        , ("IDR_SG_N",     show tc.sgN ++ "u")
        , ("IDR_SWIZZLE",  if tc.useXorSwizzle then "1u" else "0u")
        , ("IDR_PINGPONG", if tc.pingPong then "1u" else "0u")
        , ("IDR_SCALAR",   "0u")
        , ("IDR_UNROLL",   show tc.unrollK ++ "u")
        , ("IDR_DIRECT",   if tc.useDirectLoad then "1u" else "0u")
        , ("IDR_PAD",      show tc.padElems ++ "u")
        ]
      st2 = foldl (\s, (nm, dv) => emitLines 0 ["#ifndef " ++ nm, "#define " ++ nm ++ " " ++ dv, "#endif"] s) st1 macros
      st3 = emitSignature spec ig False st2
      st4 = emitLines 1
              [ "constexpr uint BM = IDR_BM, BN = IDR_BN, BK = IDR_BK, SGM = IDR_SG_M, SGN = IDR_SG_N, ntid = SGM * SGN * 32u;"
              , "constexpr uint kPad = IDR_SWIZZLE ? 0u : IDR_PAD;"
              , "constexpr uint ldA = BK + kPad, ldB = (BN == 8u && kPad == 8u) ? 12u : (BN + kPad);"
              , "constexpr uint rowBA = ldA * uint(sizeof(" ++ ts.inTy ++ ")), rowBB = ldB * uint(sizeof(" ++ ts.inTy ++ "));"
              , "constexpr uint kStages = IDR_PINGPONG ? 2u : 1u;"
              , "const uint dim_m = " ++ eM ++ ", dim_n = " ++ eN ++ ", dim_k = " ++ eK ++ ";"
              , "const uint row_base = tgid2.y * BM, col_base = tgid2.x * BN;"
              , "if (row_base >= dim_m || col_base >= dim_n) { return; }"
              , "const uint tid = simd_id * 32u + simd_lane;"
              , "#if !IDR_SCALAR"
              , "constexpr uint TM = (BM / SGM) / 8u, TN = (BN / SGN) / 8u;"
              , "const uint sg_r = (simd_id / SGN) * (TM * 8u), sg_c = (simd_id % SGN) * (TN * 8u);"
              , ts.matAcc ++ " acc[TM][TN]; " ++ ts.matIn ++ " mA[TM], mB[TN];"
              , "for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) acc[mi][ni] = make_filled_simdgroup_matrix<" ++ ts.accTy ++ ", 8, 8>(" ++ ts.zeroAcc ++ ");"
              , "#if IDR_DIRECT"
              , "device const " ++ ts.inTy ++ "* gA = " ++ pA.name ++ " + (row_base + sg_r) * dim_k; device const " ++ ts.inTy ++ "* gB = " ++ pB.name ++ " + col_base + sg_c;"
              , "for (uint kb = 0u; kb < dim_k; kb += BK) {"
              , "#if IDR_UNROLL > 1"
              , "#pragma unroll"
              , "#endif"
              , "  for (uint kk = 0u; kk < BK; kk += 8u) {"
              , "    for (uint mi = 0u; mi < TM; ++mi) simdgroup_load(mA[mi], gA + mi * 8u * dim_k + kb + kk, dim_k);"
              , "    for (uint ni = 0u; ni < TN; ++ni) simdgroup_load(mB[ni], gB + (kb + kk) * dim_n + ni * 8u, dim_n);"
              , "    for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) simdgroup_multiply_accumulate(acc[mi][ni], mA[mi], mB[ni], acc[mi][ni]);"
              , "  } }"
              , "#else"
              , "threadgroup union { struct { " ++ ts.inTy ++ " a[kStages][BM * ldA]; " ++ ts.inTy ++ " b[kStages][BK * ldB]; } ab; " ++ ts.accTy ++ " c[SGM * SGN * 96u]; } smem;"
              , "#endif"
              , "#else"
              , "threadgroup union { struct { " ++ ts.inTy ++ " a[kStages][BM * ldA]; " ++ ts.inTy ++ " b[kStages][BK * ldB]; } ab; " ++ ts.accTy ++ " c[SGM * SGN * 96u]; } smem;"
              , "constexpr uint RT = (BM * BN + SGM * SGN * 32u - 1u) / (SGM * SGN * 32u);"
              , ts.accTy ++ " sAcc[RT]; for (uint i = 0u; i < RT; ++i) sAcc[i] = " ++ ts.zeroAcc ++ ";"
              , "#endif"
              , "#if IDR_SCALAR || !IDR_DIRECT"
              , "#if IDR_PINGPONG"
              , "uint cur = 0u;"
              , "if (0u < dim_k) {"
              ] st3
      -- Ping-pong prologue: prefetch kb = 0 into stage 0
      st5 = emitTileLoad 2 ts "smem.ab.a[0]" pA.name "BM" "BK" "ldA" "row_base" "dim_m" "0u" "dim_k" "dim_k" st4
      st6 = emitTileLoad 2 ts "smem.ab.b[0]" pB.name "BK" "BN" "ldB" "0u" "dim_k" "col_base" "dim_n" "dim_n" st5
      st7 = emitLines 1
              [ "} threadgroup_barrier(mem_flags::mem_threadgroup);"
              , "for (uint kb = 0u; kb < dim_k; kb += BK) {"
              , "  const uint nxt = cur ^ 1u, nxt_kb = kb + BK;"
              , "  if (nxt_kb < dim_k) {"
              ] st6
      st8 = emitTileLoad 2 ts "smem.ab.a[nxt]" pA.name "BM" "BK" "ldA" "row_base" "dim_m" "nxt_kb" "dim_k" "dim_k" st7
      st9 = emitTileLoad 2 ts "smem.ab.b[nxt]" pB.name "BK" "BN" "ldB" "nxt_kb" "dim_k" "col_base" "dim_n" "dim_n" st8
      st10 = emitLines 1
               [ "  }"
               , "  threadgroup " ++ ts.inTy ++ "* curA = smem.ab.a[cur]; threadgroup " ++ ts.inTy ++ "* curB = smem.ab.b[cur];"
               , "#else"
               , "for (uint kb = 0u; kb < dim_k; kb += BK) {"
               ] st9
      st11 = emitTileLoad 2 ts "smem.ab.a[0]" pA.name "BM" "BK" "ldA" "row_base" "dim_m" "kb" "dim_k" "dim_k" st10
      st12 = emitTileLoad 2 ts "smem.ab.b[0]" pB.name "BK" "BN" "ldB" "kb" "dim_k" "col_base" "dim_n" "dim_n" st11
      st13 = emitLines 2
               [ "threadgroup_barrier(mem_flags::mem_threadgroup);"
               , "threadgroup " ++ ts.inTy ++ "* curA = smem.ab.a[0]; threadgroup " ++ ts.inTy ++ "* curB = smem.ab.b[0];"
               , "#endif"
               , "#if !IDR_SCALAR"
               , "#if IDR_UNROLL > 1"
               , "#pragma unroll"
               , "#endif"
               , "for (uint kk = 0u; kk < BK; kk += 8u) {"
               , "  for (uint mi = 0u; mi < TM; ++mi) {"
               , "    const uint rA = sg_r + mi * 8u, cBA = (IDR_SWIZZLE && rowBA >= 64u) ? cute_swizzle_col(rA, kk * uint(sizeof(" ++ ts.inTy ++ ")), rowBA, true, uint(sizeof(" ++ ts.inTy ++ "))) : (kk * uint(sizeof(" ++ ts.inTy ++ ")));"
               , "    simdgroup_load(mA[mi], (threadgroup " ++ ts.inTy ++ "*)((threadgroup uchar*)curA + rA * rowBA + cBA), ldA);"
               , "  }"
               , "  for (uint ni = 0u; ni < TN; ++ni) {"
               , "    const uint cB = sg_c + ni * 8u, cBB = (IDR_SWIZZLE && rowBB >= 64u) ? cute_swizzle_col(kk, cB * uint(sizeof(" ++ ts.inTy ++ ")), rowBB, true, uint(sizeof(" ++ ts.inTy ++ "))) : (cB * uint(sizeof(" ++ ts.inTy ++ ")));"
               , "    simdgroup_load(mB[ni], (threadgroup " ++ ts.inTy ++ "*)((threadgroup uchar*)curB + kk * rowBB + cBB), ldB);"
               , "  }"
               , "  for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) simdgroup_multiply_accumulate(acc[mi][ni], mA[mi], mB[ni], acc[mi][ni]); }"
               , "#else"
               , "for (uint i = 0u, e = tid; e < BM * BN; ++i, e += ntid) { const uint r = e / BN, c = e % BN; " ++ ts.accTy ++ " v = sAcc[i];"
               , "#if IDR_UNROLL > 1"
               , "#pragma unroll"
               , "#endif"
               , "  for (uint k = 0u; k < BK; ++k) {"
               , "    const uint cBA = (IDR_SWIZZLE && rowBA >= 64u) ? cute_swizzle_col(r, k * uint(sizeof(" ++ ts.inTy ++ ")), rowBA, false, uint(sizeof(" ++ ts.inTy ++ "))) : (k * uint(sizeof(" ++ ts.inTy ++ ")));"
               , "    const uint cBB = (IDR_SWIZZLE && rowBB >= 64u) ? cute_swizzle_col(k, c * uint(sizeof(" ++ ts.inTy ++ ")), rowBB, false, uint(sizeof(" ++ ts.inTy ++ "))) : (c * uint(sizeof(" ++ ts.inTy ++ ")));"
               , "    const " ++ ts.accTy ++ " av = " ++ ts.accTy ++ "(*((threadgroup " ++ ts.inTy ++ "*)((threadgroup uchar*)curA + r * rowBA + cBA)));"
               , "    const " ++ ts.accTy ++ " bv = " ++ ts.accTy ++ "(*((threadgroup " ++ ts.inTy ++ "*)((threadgroup uchar*)curB + k * rowBB + cBB)));"
               , "    v = fma(av, bv, v); }"
               , "  sAcc[i] = v; }"
               , "#endif"
               , "#if IDR_PINGPONG"
               , "cur ^= 1u;"
               , "#endif"
               , "threadgroup_barrier(mem_flags::mem_threadgroup); }"
               , "#endif"
               , "#if !IDR_SCALAR"
               ] st12
      st14 = if directOut then
               emitLines 1
                 [ "if (row_base + BM <= dim_m && col_base + BN <= dim_n) {"
                 , "  for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) simdgroup_store(acc[mi][ni], "
                   ++ pC.name ++ " + ulong(row_base + sg_r + mi * 8u) * dim_n + col_base + sg_c + ni * 8u, dim_n);"
                 , "  return; }"
                 , "#if !IDR_DIRECT"
                 ] st13
             else st13
      st15 = emitLines 1
               [ "#if IDR_DIRECT"
               , "threadgroup " ++ ts.accTy ++ " tileC[SGM * SGN * 96u]; threadgroup " ++ ts.accTy ++ "* sC = tileC + simd_id * 96u;"
               , "#else"
               , "threadgroup " ++ ts.accTy ++ "* sC = smem.c + simd_id * 96u;"
               , "#endif"
               , "for (uint mi = 0u; mi < TM; ++mi) for (uint ni = 0u; ni < TN; ++ni) {"
               , "  simdgroup_store(acc[mi][ni], sC, 12ul); simdgroup_barrier(mem_flags::mem_threadgroup);"
               , "  for (uint e = simd_lane; e < 64u; e += 32u) { const uint gr = row_base + sg_r + mi * 8u + (e >> 3u), gc = col_base + sg_c + ni * 8u + (e & 7u); if (gr < dim_m && gc < dim_n) {"
               ] st14
  in do
    st16 <- emitStoreEpi ig m pC ts.outTy redTy 4 "sC[(e >> 3u) * 12u + (e & 7u)]" emitStmtFn st15
    let st17 = emitLines 1
                 ([ "  } } simdgroup_barrier(mem_flags::mem_threadgroup); }" ]
                  ++ (if directOut then ["#endif"] else [])
                  ++ [ "#else"
                     , "for (uint i = 0u, e = tid; e < BM * BN; ++i, e += ntid) { const uint gr = row_base + (e / BN), gc = col_base + (e % BN); if (gr < dim_m && gc < dim_n) {" ]) st16
    st18 <- emitStoreEpi ig m pC ts.outTy redTy 3 "sAcc[i]" emitStmtFn st17
    Right (emitLines 0 ["  } }", "#endif", "}"] st18)

public export
tryEmitTensorMmaKernel : MetalEmitConfig -> GpuKernelSpec -> IndexedGraph ->
                         (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                         MetalState -> Maybe (Either String MetalState)
tryEmitTensorMmaKernel cfg spec ig emitStmtFn st0 =
  case matchMmaKernel spec ig of
    Nothing => Nothing
    Just m  =>
      Just $ case cfg.mmaMode of
        ModeMetal4CoopTensor => emitMetal4CoopTensorMma cfg spec ig m emitStmtFn st0
        ModeSimdgroupMatrix  => emitSimdgroupMma cfg spec ig m emitStmtFn st0
