-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Dense row-major GEMM on Metal simdgroup matrices or cooperative tensors.
||| Emit only the selected staging path, with all tile constants local to the kernel.
module UOp.Emit.Metal.Mma

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Expr
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.Types

%default total

public export
paramAt : GpuKernelSpec -> Nat -> Either String GpuKernelParam
paramAt spec idx = case listNth idx spec.params of
  Just param => Right param
  Nothing => Left ("missing parameter " ++ show idx ++ " in Metal kernel " ++ spec.name)

matrixDims : MmaMatch -> String
matrixDims m = "constexpr uint dim_m = " ++ show m.rows ++ "u, dim_n = " ++ show m.cols
               ++ "u, dim_k = " ++ show m.inner ++ "u;"

public export
record MmaTypeSpec where
  constructor MkMmaTypeSpec
  inTy    : String
  accTy   : String
  inVec2  : String
  accVec2 : String
  outVec2 : Maybe String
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
      iv2    = if isBf16 then "bfloat2" else if isF16 then "half2" else "float2"
      av2    = if accF16 then "half2" else "float2"
      mIn    = if isBf16 then "simdgroup_bfloat8x8"
               else if isF16 then "simdgroup_half8x8"
               else "simdgroup_float8x8"
      mAcc   = if accF16 then "simdgroup_half8x8" else "simdgroup_float8x8"
      zl     = if isBf16 then "bfloat(0.0f)" else if isF16 then "half(0.0h)" else "0.0f"
      azl    = if accF16 then "half(0.0h)" else "0.0f"
      outT   = (mslTyInfo cEl).name
      ov2    = if outT == "bfloat" then Just "bfloat2"
               else if outT == "half" then Just "half2"
               else if outT == "float" then Just "float2"
               else Nothing
      v4Ok   = (mslTyInfo aTy).name == it && (mslTyInfo bTy).name == it
  in MkMmaTypeSpec it at iv2 av2 ov2 mIn mAcc zl azl outT v4Ok

emitTileCoords : Nat -> TileRasterOrder -> String -> String -> MetalState -> MetalState
emitTileCoords ind RasterLinear bmE bnE st =
  emitLine ind ("const uint row_base = tgid2.y * " ++ bmE ++ ", col_base = tgid2.x * " ++ bnE ++ ";") st
emitTileCoords ind (RasterSerpentineM bandM1) bmE bnE st =
  let gS = show (S bandM1) ++ "u"
  in emitLines ind
       [ "const uint num_m = (dim_m + " ++ bmE ++ " - 1u) / " ++ bmE
         ++ ", num_n = (dim_n + " ++ bnE ++ " - 1u) / " ++ bnE ++ ";"
       , "uint tile_m = tgid2.y, tile_n = tgid2.x;"
       , "if (num_m > " ++ gS ++ ") {"
       , "  const uint lin = tgid2.y * num_n + tgid2.x;"
       , "  const uint grp = lin / (" ++ gS ++ " * num_n), fm = grp * " ++ gS
         ++ ", gm = min(num_m - fm, " ++ gS ++ "), ig = lin % (" ++ gS ++ " * num_n);"
       , "  tile_m = fm + (ig % gm);"
       , "  tile_n = ig / gm;"
       , "  if (grp & 1u) tile_n = (num_n - 1u) - tile_n;"
       , "}"
       , "const uint row_base = tile_m * " ++ bmE ++ ", col_base = tile_n * " ++ bnE ++ ";"
       ] st

-- 1. Metal 4.0 Cooperative Tensor (`mpp::tensor_ops::matmul2d`) Emitter

emitMetal4CoopTensorMma : TileRasterOrder -> MmaMatch -> MmaTypeSpec ->
                          GpuKernelParam -> GpuKernelParam -> GpuKernelParam ->
                          MetalState -> MetalState
emitMetal4CoopTensorMma raster m ts pA pB pC st2 =
  let tc    = m.tile
      nsg   = tc.sgM * tc.sgN
      st2b  = emitLines 1
                [ "constexpr int32_t BM = " ++ show tc.tileM ++ ", BN = " ++ show tc.tileN ++ ";"
                , matrixDims m
                ] st2
      st2c  = emitTileCoords 1 raster "uint(BM)" "uint(BN)" st2b
      st3   = emitLines 1
                [ "if (row_base >= dim_m || col_base >= dim_n) { return; }"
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
                ] st2c
  in emitLines 0 ["  coopC.store(sC);", "}"] st3

-- 2. MSL 3.2 `simdgroup_matrix` WMMA GEMM Emitter
--    Alignment-preserving CuTe XOR Swizzle<3,4,3> / Swizzle<2,4,3> keeps 16-byte
--    vec4/uint4 loads 100% enabled alongside swizzle with 0 smem padding!
--    On `GpuMetalM6`: ping-pong 2-stage threadgroup staging + 32x64/64x64/64x128 4x4 tiles.

-- The row key is constant across the eight rows of a simdgroup load.
-- XOR only the 16-byte block index, preserving 32-byte pairs for floats.
swizzleMask : Bool -> MmaTypeSpec -> String -> String
swizzleMask False _ _ = "0u"
swizzleMask True ts rowBytes =
  let (wide, narrow) = if ts.inTy == "float" then ("6u", "2u") else ("7u", "3u")
  in rowBytes ++ " >= 128u ? " ++ wide ++ " : " ++ rowBytes ++ " >= 64u ? " ++ narrow ++ " : 0u"

tileByteOffset : String -> String -> String -> String -> String
tileByteOffset row col elemB mask =
  "((" ++ col ++ " * " ++ elemB ++ ") ^ (((" ++ row ++ " >> 3u) & " ++ mask ++ ") << 4u))"

emitTileLoad : Nat -> MmaTypeSpec -> String -> String -> String -> String -> String -> String ->
               String -> String -> String -> String -> String -> MetalState -> MetalState
emitTileLoad ind ts tPtr buf rDim cDim ld mask rBase rLim cBase cLim stride st =
  let elemB = "uint(sizeof(" ++ ts.inTy ++ "))"
      epv   = "(16u / " ++ elemB ++ ")"
      rowB  = "(" ++ ld ++ " * " ++ elemB ++ ")"
      dstB  = "(r * " ++ rowB ++ " + " ++ tileByteOffset "r" "c" elemB mask ++ ")"
      offset = "ulong(" ++ rBase ++ " + r) * " ++ stride ++ " + " ++ cBase ++ " + c"
      src   = ts.inTy ++ "(" ++ buf ++ "[" ++ offset ++ "])"
      sLoop = "for (uint e = tid; e < " ++ rDim ++ " * " ++ cDim ++ "; e += ntid) { "
              ++ "const uint r = e / " ++ cDim ++ ", c = e % " ++ cDim ++ "; "
              ++ "*((threadgroup " ++ ts.inTy ++ "*)((threadgroup uchar*)(" ++ tPtr ++ ") + " ++ dstB ++ ")) = "
              ++ "(" ++ rBase ++ " + r < " ++ rLim ++ " && " ++ cBase ++ " + c < " ++ cLim ++ ") ? "
              ++ src ++ " : " ++ ts.zeroIn ++ "; }"
  in if ts.vec4Ok then
       emitLines ind
         [ "if (" ++ rBase ++ " + " ++ rDim ++ " <= " ++ rLim
           ++ " && " ++ cBase ++ " + " ++ cDim ++ " <= " ++ cLim
           ++ " && ((" ++ stride ++ " | " ++ ld ++ ") & (" ++ epv ++ " - 1u)) == 0u) {"
         , "  for (uint e = tid; e < (" ++ rDim ++ " * " ++ cDim ++ ") / " ++ epv ++ "; e += ntid) {"
         , "    const uint eo = e * " ++ epv ++ ", r = eo / " ++ cDim ++ ", c = eo % " ++ cDim ++ ";"
         , "    *((threadgroup uint4*)((threadgroup uchar*)(" ++ tPtr ++ ") + " ++ dstB ++ ")) = "
           ++ "*((device const uint4*)(" ++ buf ++ " + " ++ offset ++ "));"
         , "  }"
         , "} else { " ++ sLoop ++ " }"
         ] st
     else emitLine ind sLoop st

emitDirectWmmaStep : Nat -> MmaTypeSpec -> String -> String -> MetalState -> MetalState
emitDirectWmmaStep ind ts loadA loadB = emitLines ind
  [ ts.inVec2 ++ " aV[TM], bV[TN];"
  , "#pragma clang loop unroll(full)"
  , "for (uint mi = 0u; mi < TM; ++mi) aV[mi] = " ++ loadA ++ ";"
  , "#pragma clang loop unroll(full)"
  , "for (uint ni = 0u; ni < TN; ++ni) bV[ni] = " ++ loadB ++ ";"
  , "#pragma clang loop unroll(full)"
  , "for (uint ni = 0u; ni < TN; ++ni) {"
  , "  #pragma clang loop unroll(full)"
  , "  for (uint mi = 0u; mi < TM; ++mi) {"
  , "    " ++ ts.matIn ++ " ma, mb; " ++ ts.matAcc ++ " mc;"
  , "    ma.thread_elements()[0] = aV[mi][0]; ma.thread_elements()[1] = aV[mi][1];"
  , "    mb.thread_elements()[0] = bV[ni][0]; mb.thread_elements()[1] = bV[ni][1];"
  , "    mc.thread_elements()[0] = accV[mi][ni][0]; mc.thread_elements()[1] = accV[mi][ni][1];"
  , "    simdgroup_multiply_accumulate(mc, ma, mb, mc);"
  , "    accV[mi][ni] = " ++ ts.accVec2 ++ "(mc.thread_elements()[0], mc.thread_elements()[1]);"
  , "  }"
  , "}"
  ]

emitDirectWmmaBody : MmaTypeSpec -> GpuKernelParam -> GpuKernelParam -> GpuKernelParam ->
                     MetalState -> MetalState
emitDirectWmmaBody ts pA pB pC st0 =
  let aBufTy  = (mslTyInfo pA.ty).name
      bBufTy  = (mslTyInfo pB.ty).name
      loadPair : String -> String
      loadPair ptr = if ts.vec4Ok
                   then "*(device const " ++ ts.inVec2 ++ "*)" ++ ptr
                   else ts.inVec2 ++ "(" ++ ts.inTy ++ "(" ++ ptr ++ "[0]), " ++ ts.inTy ++ "(" ++ ptr ++ "[1]))"
      loadA   = loadPair "(gA + mi * 8ul * dim_k + k)"
      loadB   = loadPair "(gB + k * dim_n + ni * 8u)"
      fastOutLines : List String
      fastOutLines =
        case ts.outVec2 of
          Nothing  => []
          Just ov2 =>
            let outPair = if ts.outTy == ts.accTy
                            then "accV[mi][ni]"
                            else ov2 ++ "(" ++ ts.outTy ++ "(accV[mi][ni][0]), " ++ ts.outTy ++ "(accV[mi][ni][1]))"
            in [ "device " ++ ts.outTy ++ "* gC = " ++ pC.name ++ " + ulong(row_base + sg_r + l_row) * dim_n + col_base + sg_c + l_col;"
               , "#pragma clang loop unroll(full)"
               , "for (uint ni = 0u; ni < TN; ++ni) {"
               , "  #pragma clang loop unroll(full)"
               , "  for (uint mi = 0u; mi < TM; ++mi) *((device " ++ ov2 ++ "*)(gC + ulong(mi * 8u) * dim_n + ni * 8u)) = " ++ outPair ++ ";"
               , "}"
               , "return;"
               ]
      st1 = emitLines 1
              [ "constexpr uint TM = (BM / SGM) / 8u, TN = (BN / SGN) / 8u;"
              , "const uint sg_r = (simd_id / SGN) * (TM * 8u), sg_c = (simd_id % SGN) * (TN * 8u);"
              , "// Apple 8x8 simdgroup_matrix lane bijection (`UOp.Proof.TensorCore.metalFragA`):"
              , "const uint l_row = ((simd_lane >> 1u) & 3u) + ((simd_lane >> 4u) << 2u);"
              , "const uint l_col = ((simd_lane & 1u) << 1u) + (((simd_lane >> 3u) & 1u) << 2u);"
              , ts.accVec2 ++ " accV[TM][TN];"
              , "#pragma clang loop unroll(full)"
              , "for (uint mi = 0u; mi < TM; ++mi) {"
              , "  #pragma clang loop unroll(full)"
              , "  for (uint ni = 0u; ni < TN; ++ni) accV[mi][ni] = " ++ ts.accVec2 ++ "(" ++ ts.zeroAcc ++ ");"
              , "}"
              , "if (row_base + BM <= dim_m && col_base + BN <= dim_n && ((dim_n | dim_k) & 1u) == 0u && (dim_k & 7u) == 0u) {"
              , "  device const " ++ aBufTy ++ "* gA = " ++ pA.name ++ " + ulong(row_base + sg_r + l_row) * dim_k + l_col;"
              , "  device const " ++ bBufTy ++ "* gB = " ++ pB.name ++ " + ulong(l_row) * dim_n + col_base + sg_c + l_col;"
              , "  ulong kb = 0ul;"
              , "  for (; kb + BK <= dim_k; kb += BK) {"
              , "    #pragma clang loop unroll(full)"
              , "    for (uint kk = 0u; kk < BK; kk += 8u) {"
              , "      const ulong k = kb + kk;"
              ] st0
      st2 = emitDirectWmmaStep 4 ts loadA loadB st1
      st3 = emitLines 2
              [ "  }"
              , "}"
              , "for (; kb < dim_k; kb += 8u) {"
              , "  const ulong k = kb;"
              ] st2
      st4 = emitDirectWmmaStep 3 ts loadA loadB st3
      st5 = emitLines 2 ("}" :: fastOutLines) st4
      st6 = emitLines 1
              [ "} else {"
              , "  #pragma clang loop unroll(full)"
              , "  for (uint ni = 0u; ni < TN; ++ni) {"
              , "    #pragma clang loop unroll(full)"
              , "    for (uint mi = 0u; mi < TM; ++mi) {"
              , "      const uint gr = row_base + sg_r + mi * 8u + l_row;"
              , "      const uint gc0 = col_base + sg_c + ni * 8u + l_col;"
              , "      if (gr < dim_m) {"
              , "        #pragma clang loop unroll(full)"
              , "        for (uint e = 0u; e < 2u; ++e) {"
              , "          const uint gc = gc0 + e;"
              , "          if (gc < dim_n) {"
              , "            " ++ ts.accTy ++ " sum = " ++ ts.zeroAcc ++ ";"
              , "            for (uint k = 0u; k < dim_k; ++k) {"
              , "              sum = fma(" ++ ts.accTy ++ "(" ++ pA.name ++ "[ulong(gr) * dim_k + k]), "
                ++ ts.accTy ++ "(" ++ pB.name ++ "[ulong(k) * dim_n + gc]), sum);"
              , "            }"
              , "            accV[mi][ni][e] = sum;"
              , "          }"
              , "        }"
              , "      }"
              , "    }"
              , "  }"
              , "}"
              , "#pragma clang loop unroll(full)"
              , "for (uint ni = 0u; ni < TN; ++ni) {"
              , "  #pragma clang loop unroll(full)"
              , "  for (uint mi = 0u; mi < TM; ++mi) {"
              , "    const uint gr = row_base + sg_r + mi * 8u + l_row;"
              , "    const uint gc0 = col_base + sg_c + ni * 8u + l_col;"
              , "    if (gr < dim_m) {"
              , "      if (gc0 < dim_n) " ++ pC.name ++ "[ulong(gr) * dim_n + gc0] = " ++ ts.outTy ++ "(accV[mi][ni][0]);"
              , "      if (gc0 + 1u < dim_n) " ++ pC.name ++ "[ulong(gr) * dim_n + gc0 + 1u] = " ++ ts.outTy ++ "(accV[mi][ni][1]);"
              , "    }"
              , "  }"
              , "}"
              ] st5
  in emitLine 0 "}" st6

emitSimdgroupMma : SimdgroupStaging -> TileRasterOrder -> MmaMatch -> MmaTypeSpec ->
                   GpuKernelParam -> GpuKernelParam -> GpuKernelParam ->
                   MetalState -> MetalState
emitSimdgroupMma staging raster m ts pA pB pC st1 =
  let tc        = m.tile
      directOut = ts.outTy == ts.accTy
      st2 = emitLines 1
              [ "constexpr uint BM = " ++ show tc.tileM ++ "u, BN = " ++ show tc.tileN ++ "u, BK = " ++ show tc.tileK ++ "u;"
              , "constexpr uint SGM = " ++ show tc.sgM ++ "u, SGN = " ++ show tc.sgN ++ "u;"
              , matrixDims m
              ] st1
      st3 = emitLine 1 "if (row_base >= dim_m || col_base >= dim_n) { return; }"
              (emitTileCoords 1 raster "BM" "BN" st2)
  in if staging == StageDirectRegister
    then emitDirectWmmaBody ts pA pB pC st3
    else
    let pingPong = tc.pipelineStages > 1
        pad = if tc.useXorSwizzle then 0 else tc.smemPadElems
        st4 = emitLines 1
                [ "const uint tid = simd_id * 32u + simd_lane;"
                , "constexpr uint ntid = SGM * SGN * 32u, kPad = " ++ show pad ++ "u;"
                , "constexpr uint ldA = BK + kPad, ldB = (BN == 8u && kPad == 8u) ? 12u : (BN + kPad);"
                , "constexpr uint elemB = uint(sizeof(" ++ ts.inTy ++ ")), rowBA = ldA * elemB, rowBB = ldB * elemB;"
                , "constexpr uint maskA = " ++ swizzleMask tc.useXorSwizzle ts "rowBA" ++ ";"
                , "constexpr uint maskB = " ++ swizzleMask tc.useXorSwizzle ts "rowBB" ++ ";"
                , "constexpr uint kStages = " ++ (if pingPong then "2u" else "1u") ++ ";"
                , "threadgroup union { struct { " ++ ts.inTy ++ " a[kStages][BM * ldA]; " ++ ts.inTy ++ " b[kStages][BK * ldB]; } ab; " ++ ts.accTy ++ " c[SGM * SGN * 96u]; } smem;"
                , "constexpr uint TM = (BM / SGM) / 8u, TN = (BN / SGN) / 8u;"
                , "const uint sg_r = (simd_id / SGN) * (TM * 8u), sg_c = (simd_id % SGN) * (TN * 8u);"
                , ts.matAcc ++ " acc[TM][TN]; " ++ ts.matIn ++ " mA[TM], mB[TN];"
                , "#pragma clang loop unroll(full)"
                , "for (uint mi = 0u; mi < TM; ++mi) {"
                , "  #pragma clang loop unroll(full)"
                , "  for (uint ni = 0u; ni < TN; ++ni) acc[mi][ni] = make_filled_simdgroup_matrix<" ++ ts.accTy ++ ", 8, 8>(" ++ ts.zeroAcc ++ ");"
                , "}"
                ] st3
        loadPair : String -> String -> MetalState -> MetalState
        loadPair stage kb s =
          let a = emitTileLoad 2 ts ("smem.ab.a[" ++ stage ++ "]") pA.name "BM" "BK" "ldA" "maskA"
                    "row_base" "dim_m" kb "dim_k" "dim_k" s
          in emitTileLoad 2 ts ("smem.ab.b[" ++ stage ++ "]") pB.name "BK" "BN" "ldB" "maskB"
               kb "dim_k" "col_base" "dim_n" "dim_n" a
        barrier = "threadgroup_barrier(mem_flags::mem_threadgroup);"
        prefetch = if pingPong then emitLine 1 barrier (loadPair "0" "0u" (emitLine 1 "uint cur = 0u;" st4)) else st4
        start = emitLine 1 "for (uint kb = 0u; kb < dim_k; kb += BK) {" prefetch
        loaded = if pingPong then
                   let nxt = emitLines 2 ["const uint nxt = cur ^ 1u, nxt_kb = kb + BK;", "if (nxt_kb < dim_k) {"] start
                   in emitLine 2 "}" (loadPair "nxt" "nxt_kb" nxt)
                 else emitLine 2 barrier (loadPair "0" "kb" start)
        stage = if pingPong then "cur" else "0"
        computed = emitLines 2
                 [ "threadgroup " ++ ts.inTy ++ "* curA = smem.ab.a[" ++ stage ++ "];"
                 , "threadgroup " ++ ts.inTy ++ "* curB = smem.ab.b[" ++ stage ++ "];"
                 , "for (uint kk = 0u; kk < BK; kk += 8u) {"
                 , "  #pragma clang loop unroll(full)"
                 , "  for (uint mi = 0u; mi < TM; ++mi) {"
                 , "    const uint rA = sg_r + mi * 8u, cBA = " ++ tileByteOffset "rA" "kk" "elemB" "maskA" ++ ";"
                 , "    simdgroup_load(mA[mi], (threadgroup " ++ ts.inTy ++ "*)((threadgroup uchar*)curA + rA * rowBA + cBA), ldA);"
                 , "  }"
                 , "  #pragma clang loop unroll(full)"
                 , "  for (uint ni = 0u; ni < TN; ++ni) {"
                 , "    const uint cB = sg_c + ni * 8u, cBB = " ++ tileByteOffset "kk" "cB" "elemB" "maskB" ++ ";"
                 , "    simdgroup_load(mB[ni], (threadgroup " ++ ts.inTy ++ "*)((threadgroup uchar*)curB + kk * rowBB + cBB), ldB);"
                 , "  }"
                 , "  #pragma clang loop unroll(full)"
                 , "  for (uint ni = 0u; ni < TN; ++ni) {"
                 , "    #pragma clang loop unroll(full)"
                 , "    for (uint mi = 0u; mi < TM; ++mi) simdgroup_multiply_accumulate(acc[mi][ni], mA[mi], mB[ni], acc[mi][ni]);"
                 , "  }"
                 , "}"
                 ] loaded
        st13 = emitLines 1 [barrier, "}"] (if pingPong then emitLine 2 "cur ^= 1u;" computed else computed)
        st14 = if directOut then
                 emitLines 1
                   [ "if (row_base + BM <= dim_m && col_base + BN <= dim_n) {"
                   , "  #pragma clang loop unroll(full)"
                   , "  for (uint mi = 0u; mi < TM; ++mi) {"
                   , "    #pragma clang loop unroll(full)"
                   , "    for (uint ni = 0u; ni < TN; ++ni) simdgroup_store(acc[mi][ni], "
                     ++ pC.name ++ " + ulong(row_base + sg_r + mi * 8u) * dim_n + col_base + sg_c + ni * 8u, dim_n);"
                   , "  }"
                   , "  return; }"
                   ] st13
               else st13
        st15 = emitLines 1
                 [ "threadgroup " ++ ts.accTy ++ "* sC = smem.c + simd_id * 96u;"
                 , "#pragma clang loop unroll(full)"
                 , "for (uint mi = 0u; mi < TM; ++mi) {"
                 , "  #pragma clang loop unroll(full)"
                 , "  for (uint ni = 0u; ni < TN; ++ni) {"
                 , "    simdgroup_store(acc[mi][ni], sC, 12ul); simdgroup_barrier(mem_flags::mem_threadgroup);"
                 , "    for (uint e = simd_lane; e < 64u; e += 32u) { const uint gr = row_base + sg_r + mi * 8u + (e >> 3u), gc = col_base + sg_c + ni * 8u + (e & 7u); if (gr < dim_m && gc < dim_n) {"
                 ] st14
    in emitLines 0
         [ "      " ++ pC.name ++ "[ulong(gr) * dim_n + gc] = " ++ ts.outTy ++ "(sC[(e >> 3u) * 12u + (e & 7u)]);"
         , "    } } simdgroup_barrier(mem_flags::mem_threadgroup); } }"
         , "}"
         ] st15

public export
emitTensorMmaKernel : MetalEmitConfig -> GpuKernelSpec -> IndexedGraph -> MmaMatch ->
                      MetalState -> Either String MetalState
emitTensorMmaKernel cfg spec ig m st0 = do
  pA <- paramAt spec m.aIdx
  pB <- paramAt spec m.bIdx
  pC <- paramAt spec m.cIdx
  let ts = mmaTypeSpecFor cfg.tier pA.ty pB.ty pC.ty
      st = emitSignature spec ig False (bindRootParams spec ig st0)
  Right $ case cfg.mmaPlan of
    PlanMetal4Coop raster    => emitMetal4CoopTensorMma raster m ts pA pB pC st
    PlanSimdgroup stg raster => emitSimdgroupMma stg raster m ts pA pB pC st
