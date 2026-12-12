-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Dense row-major GEMM on Apple Metal `simdgroup_matrix` (zero-SRAM, zero-barrier
||| register-direct WMMA with FP32 accumulation and full-MMA odd-tail support) and
||| Metal 4.0 cooperative tensors (`mpp::tensor_ops::matmul2d`).
module UOp.Emit.Metal.Mma

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.Schedule.Spec
import UOp.Types

%default total

||| Closed input loading & matrix fragment format. Every format accumulates
||| strictly in FP32 (`simdgroup_float8x8` / `float`), making FP16 accumulation
||| and M2 native `bfloat` emulation unrepresentable by type.
public export
data MmaInputFmt = FmtF32 | FmtF16 | FmtBf16Widen | FmtBf16Native

public export
Eq MmaInputFmt where
  FmtF32        == FmtF32        = True
  FmtF16        == FmtF16        = True
  FmtBf16Widen  == FmtBf16Widen  = True
  FmtBf16Native == FmtBf16Native = True
  _             == _             = False

public export
mmaInputFmtFor : MetalTier -> Ty -> Ty -> MmaInputFmt
mmaInputFmtFor tier aTy bTy =
  let aEl = arrayElemTy aTy
      bEl = arrayElemTy bTy
  in if aEl == TBF16 || bEl == TBF16 then
       case tier of GpuMetalM2 => FmtBf16Widen; GpuMetalM6 => FmtBf16Native
     else if aEl == TF16 && bEl == TF16 then FmtF16
     else FmtF32

fmtFragTy : MmaInputFmt -> String
fmtFragTy FmtF16        = "half"
fmtFragTy FmtBf16Native = "bfloat"
fmtFragTy _             = "float"

fmtMatIn : MmaInputFmt -> String
fmtMatIn FmtF16        = "simdgroup_half8x8"
fmtMatIn FmtBf16Native = "simdgroup_bfloat8x8"
fmtMatIn _             = "simdgroup_float8x8"

fmtZeroLit : MmaInputFmt -> String
fmtZeroLit FmtF16        = "half(0.0h)"
fmtZeroLit FmtBf16Native = "bfloat(0.0f)"
fmtZeroLit _             = "0.0f"

matrixDims : MmaMatch -> String
matrixDims m = "constexpr uint dim_m = " ++ show m.rows ++ "u, dim_n = " ++ show m.cols
               ++ "u, dim_k = " ++ show m.inner ++ "u;"

emitTileCoords : Nat -> TileRasterOrder -> String -> String -> MetalState -> MetalState
emitTileCoords ind RasterLinear bmE bnE =
  emitLine ind ("const uint row_base = tgid2.y * " ++ bmE ++ ", col_base = tgid2.x * " ++ bnE ++ ";")
emitTileCoords ind (RasterSerpentineM bandM1) bmE bnE =
  let gS = show (S bandM1) ++ "u"
  in emitLines ind
       [ "const uint num_m = (dim_m + " ++ bmE ++ " - 1u) / " ++ bmE ++ ", num_n = (dim_n + " ++ bnE ++ " - 1u) / " ++ bnE ++ ";"
       , "uint tile_m = tgid2.y, tile_n = tgid2.x;"
       , "if (num_m > 1u && num_n > 1u) {"
       , "  const uint lin = tgid2.y * num_n + tgid2.x, grp = lin / (" ++ gS ++ " * num_n);"
       , "  const uint fm = grp * " ++ gS ++ ", gm = min(num_m - fm, " ++ gS ++ "), ig = lin - fm * num_n;"
       , "  tile_m = fm + (ig % gm); tile_n = ig / gm;"
       , "  if (grp & 1u) tile_n = (num_n - 1u) - tile_n;"
       , "}"
       , "const uint row_base = tile_m * " ++ bmE ++ ", col_base = tile_n * " ++ bnE ++ ";"
       ]

-- 1. Metal 4.0 Cooperative Tensor (`mpp::tensor_ops::matmul2d`) Emitter

emitMetal4CoopTensorMma : TileRasterOrder -> MmaMatch -> MmaInputFmt -> Ty ->
                          GpuKernelParam -> GpuKernelParam -> GpuKernelParam -> MetalState -> MetalState
emitMetal4CoopTensorMma raster m fmt cEl pA pB pC st2 =
  let tc    = m.tile
      inTy  = fmtFragTy fmt
      outTy = (mslTyInfo cEl).name
      st2b  = emitTileCoords 1 raster "uint(BM)" "uint(BN)"
                (emitLines 1 ["constexpr int32_t BM = " ++ show tc.tileM ++ ", BN = " ++ show tc.tileN ++ ";", matrixDims m] st2)
  in emitLines 1
       [ "if (row_base >= dim_m || col_base >= dim_n) { return; }"
       , "auto tA = tensor<device " ++ inTy ++ ", dextents<int32_t, 2>, tensor_inline>(const_cast<device " ++ inTy ++ "*>(" ++ pA.name ++ "), dextents<int32_t, 2>(int32_t(dim_k), int32_t(dim_m)));"
       , "auto tB = tensor<device " ++ inTy ++ ", dextents<int32_t, 2>, tensor_inline>(const_cast<device " ++ inTy ++ "*>(" ++ pB.name ++ "), dextents<int32_t, 2>(int32_t(dim_n), int32_t(dim_k)));"
       , "auto tC = tensor<device " ++ outTy ++ ", dextents<int32_t, 2>, tensor_inline>(" ++ pC.name ++ ", dextents<int32_t, 2>(int32_t(dim_n), int32_t(dim_m)));"
       , "constexpr auto desc = matmul2d_descriptor(BM, BN, dynamic_length_v<int>, false, false, false, matmul2d_descriptor::mode::multiply);"
       , "matmul2d<desc, execution_simdgroups<" ++ show (tc.sgM * tc.sgN) ++ ">> matmulOp;"
       , "auto sA = tA.slice(0, int32_t(row_base)); auto sB = tB.slice(int32_t(col_base), 0); auto sC = tC.slice(int32_t(col_base), int32_t(row_base));"
       , "auto coopC = matmulOp.get_destination_cooperative_tensor<decltype(sA), decltype(sB), float>();"
       , "matmulOp.run(sA, sB, coopC); coopC.store(sC);"
       ] st2b |> emitLine 0 "}"

-- 2. Unified Zero-SRAM Direct-Register `simdgroup_matrix` Emitter

loadPairAssign : MmaInputFmt -> Bool -> String -> String -> List String
loadPairAssign fmt aligned dst ptr =
  let p = if aligned then "" else "packed_"
  in case fmt of
       FmtBf16Widen =>
         [ "const " ++ p ++ "ushort2 _u = *(device const " ++ p ++ "ushort2*)(" ++ ptr ++ ");"
         , "const float2 _v = as_type<float2>(uint2(uint(_u.x) << 16u, uint(_u.y) << 16u));"
         , dst ++ ".thread_elements()[0] = _v.x; " ++ dst ++ ".thread_elements()[1] = _v.y;" ]
       _ =>
         let vt = p ++ fmtFragTy fmt ++ "2"
         in [ "const " ++ vt ++ " _v = *(device const " ++ vt ++ "*)(" ++ ptr ++ ");"
            , dst ++ ".thread_elements()[0] = _v.x; " ++ dst ++ ".thread_elements()[1] = _v.y;" ]

loadScalarExpr : MmaInputFmt -> String -> String
loadScalarExpr FmtBf16Widen e = "as_type<float>(uint(as_type<ushort>(" ++ e ++ ")) << 16u)"
loadScalarExpr fmt          e = fmtFragTy fmt ++ "(" ++ e ++ ")"

emitStreamWmmaStep : Nat -> MmaInputFmt -> Bool -> MetalState -> MetalState
emitStreamWmmaStep ind fmt aligned st0 =
  let matIn = fmtMatIn fmt
      st1   = emitLines ind [matIn ++ " mA[TM];", "#pragma clang loop unroll(full)", "for (uint mi = 0u; mi < TM; ++mi) {"] st0
      st2   = emitLines (S ind) (loadPairAssign fmt aligned "mA[mi]" "gA + ulong(mi * 8u) * dim_k + k") st1
      st3   = emitLines ind ["}", "#pragma clang loop unroll(full)", "for (uint ni = 0u; ni < TN; ++ni) {", "  " ++ matIn ++ " mB;"] st2
      st4   = emitLines (S ind) (loadPairAssign fmt aligned "mB" "gB + k * dim_n + ni * 8u") st3
  in emitLines ind ["  #pragma clang loop unroll(full)", "  for (uint mi = 0u; mi < TM; ++mi) simdgroup_multiply_accumulate(acc[mi][ni], mA[mi], mB, acc[mi][ni]);", "}"] st4

emitInteriorKLoop : Nat -> MmaInputFmt -> Bool -> Bool -> String -> String -> String -> String -> MetalState -> MetalState
emitInteriorKLoop ind fmt aligned hasKRem aBufTy bBufTy aName bName st0 =
  let st1 = emitLines ind
              [ "device const " ++ aBufTy ++ "* gA = " ++ aName ++ " + ulong(row_base + sg_r + l_row) * dim_k + l_col;"
              , "device const " ++ bBufTy ++ "* gB = " ++ bName ++ " + ulong(l_row) * dim_n + col_base + sg_c + l_col;"
              , "for (; kb + BK <= dim_k; kb += BK) {"
              , "  #pragma clang loop unroll(full)"
              , "  for (uint kk = 0u; kk < BK; kk += 8u) { const ulong k = ulong(kb + kk);" ] st0
      st2 = emitLines ind ["  }", "}"] (emitStreamWmmaStep (ind + 2) fmt aligned st1)
  in if hasKRem
       then emitLine ind "}" (emitStreamWmmaStep (S ind) fmt aligned (emitLine ind "for (; kb + 8u <= dim_k; kb += 8u) { const ulong k = ulong(kb);" st2))
       else st2

emitBoundaryKLoop : Nat -> MmaInputFmt -> String -> String -> String -> MetalState -> MetalState
emitBoundaryKLoop ind fmt bBufTy aName bName st0 =
  let matIn = fmtMatIn fmt; zIn = fmtZeroLit fmt; inTy = fmtFragTy fmt
      st1 = emitLines ind
              [ "bool okM[TM]; ulong offA[TM]; bool okN0[TN], okN1[TN]; uint cB0[TN], cB1[TN];"
              , "#pragma clang loop unroll(full)"
              , "for (uint mi = 0u; mi < TM; ++mi) { const uint gr = row_base + sg_r + mi * 8u + l_row; okM[mi] = (gr < dim_m); offA[mi] = ulong(min(gr, dim_m - 1u)) * dim_k + l_col; }"
              , "#pragma clang loop unroll(full)"
              , "for (uint ni = 0u; ni < TN; ++ni) { const uint gc0 = col_base + sg_c + ni * 8u + l_col; okN0[ni] = (gc0 < dim_n); okN1[ni] = (gc0 + 1u < dim_n); cB0[ni] = min(gc0, dim_n - 1u); cB1[ni] = min(gc0 + 1u, dim_n - 1u); }"
              , "device const " ++ bBufTy ++ "* gBbase = " ++ bName ++ " + ulong(l_row) * dim_n;"
              , "for (; kb + 8u <= dim_k; kb += 8u) {"
              , "  const ulong k = ulong(kb); " ++ matIn ++ " mA[TM];"
              , "  #pragma clang loop unroll(full)"
              , "  for (uint mi = 0u; mi < TM; ++mi) { if (okM[mi]) {" ] st0
      st2 = emitLines (ind + 2) (loadPairAssign fmt False "mA[mi]" (aName ++ " + offA[mi] + k")) st1
  in emitLines ind
       [ "  } else { mA[mi].thread_elements()[0] = " ++ zIn ++ "; mA[mi].thread_elements()[1] = " ++ zIn ++ "; } }"
       , "  device const " ++ bBufTy ++ "* gBk = gBbase + k * dim_n;"
       , "  #pragma clang loop unroll(full)"
       , "  for (uint ni = 0u; ni < TN; ++ni) {"
       , "    " ++ matIn ++ " mB;"
       , "    mB.thread_elements()[0] = okN0[ni] ? " ++ loadScalarExpr fmt "gBk[cB0[ni]]" ++ " : " ++ zIn ++ ";"
       , "    mB.thread_elements()[1] = okN1[ni] ? " ++ loadScalarExpr fmt "gBk[cB1[ni]]" ++ " : " ++ zIn ++ ";"
       , "    #pragma clang loop unroll(full)"
       , "    for (uint mi = 0u; mi < TM; ++mi) simdgroup_multiply_accumulate(acc[mi][ni], mA[mi], mB, acc[mi][ni]);"
       , "  }"
       , "}" ] st2

emitKTailStep : Nat -> MmaInputFmt -> String -> String -> MetalState -> MetalState
emitKTailStep ind fmt aName bName =
  let matIn = fmtMatIn fmt; inTy = fmtFragTy fmt; zIn = fmtZeroLit fmt
  in emitLines ind
       [ "{ " ++ matIn ++ " mA[TM]; const uint k0 = kb + l_col, kr = kb + l_row;"
       , "  #pragma clang loop unroll(full)"
       , "  for (uint mi = 0u; mi < TM; ++mi) {"
       , "    const uint gr = row_base + sg_r + mi * 8u + l_row; " ++ inTy ++ " a0 = " ++ zIn ++ ", a1 = " ++ zIn ++ ";"
       , "    if (gr < dim_m) { if (k0 < dim_k) a0 = " ++ loadScalarExpr fmt (aName ++ "[ulong(gr) * dim_k + k0]") ++ "; if (k0 + 1u < dim_k) a1 = " ++ loadScalarExpr fmt (aName ++ "[ulong(gr) * dim_k + k0 + 1u]") ++ "; }"
       , "    mA[mi].thread_elements()[0] = a0; mA[mi].thread_elements()[1] = a1; }"
       , "  #pragma clang loop unroll(full)"
       , "  for (uint ni = 0u; ni < TN; ++ni) {"
       , "    const uint gc0 = col_base + sg_c + ni * 8u + l_col; " ++ inTy ++ " b0 = " ++ zIn ++ ", b1 = " ++ zIn ++ ";"
       , "    if (kr < dim_k) { if (gc0 < dim_n) b0 = " ++ loadScalarExpr fmt (bName ++ "[ulong(kr) * dim_n + gc0]") ++ "; if (gc0 + 1u < dim_n) b1 = " ++ loadScalarExpr fmt (bName ++ "[ulong(kr) * dim_n + gc0 + 1u]") ++ "; }"
       , "    " ++ matIn ++ " mB; mB.thread_elements()[0] = b0; mB.thread_elements()[1] = b1;"
       , "    #pragma clang loop unroll(full)"
       , "    for (uint mi = 0u; mi < TM; ++mi) simdgroup_multiply_accumulate(acc[mi][ni], mA[mi], mB, acc[mi][ni]); }"
       , "}" ]

emitDirectStore : Nat -> Bool -> Bool -> Ty -> String -> MetalState -> MetalState
emitDirectStore ind fullGrid evenN cEl cName st0 =
  let outTy = (mslTyInfo cEl).name
      emitFast : Nat -> MetalState -> MetalState
      emitFast i s =
        if outTy == "float" then
          emitLines i
            [ "#pragma clang loop unroll(full)"
            , "for (uint mi = 0u; mi < TM; ++mi) {"
            , "  #pragma clang loop unroll(full)"
            , "  for (uint ni = 0u; ni < TN; ++ni) simdgroup_store(acc[mi][ni], " ++ cName ++ " + ulong(row_base + sg_r + mi * 8u) * dim_n + col_base + sg_c + ni * 8u, dim_n);"
            , "}" ] s
        else
          let ov2 = outTy ++ "2"
          in emitLines i
               [ "device " ++ outTy ++ "* gC = " ++ cName ++ " + ulong(row_base + sg_r + l_row) * dim_n + col_base + sg_c + l_col;"
               , "#pragma clang loop unroll(full)"
               , "for (uint mi = 0u; mi < TM; ++mi) {"
               , "  #pragma clang loop unroll(full)"
               , "  for (uint ni = 0u; ni < TN; ++ni) *(device " ++ ov2 ++ "*)(gC + ulong(mi * 8u) * dim_n + ni * 8u) = " ++ ov2 ++ "(" ++ outTy ++ "(acc[mi][ni].thread_elements()[0]), " ++ outTy ++ "(acc[mi][ni].thread_elements()[1]));"
               , "}" ] s
      canFast = outTy == "float" || ((outTy == "half" || outTy == "bfloat") && evenN)
      emitScalar : Nat -> MetalState -> MetalState
      emitScalar i = emitLines i
        [ "#pragma clang loop unroll(full)"
        , "for (uint mi = 0u; mi < TM; ++mi) {"
        , "  const uint gr = row_base + sg_r + mi * 8u + l_row;"
        , "  if (gr < dim_m) {"
        , "    #pragma clang loop unroll(full)"
        , "    for (uint ni = 0u; ni < TN; ++ni) {"
        , "      const uint gc0 = col_base + sg_c + ni * 8u + l_col;"
        , "      if (gc0 < dim_n) " ++ cName ++ "[ulong(gr) * dim_n + gc0] = " ++ outTy ++ "(acc[mi][ni].thread_elements()[0]);"
        , "      if (gc0 + 1u < dim_n) " ++ cName ++ "[ulong(gr) * dim_n + gc0 + 1u] = " ++ outTy ++ "(acc[mi][ni].thread_elements()[1]);"
        , "    }"
        , "  }"
        , "}" ]
  in if fullGrid && canFast then emitFast ind st0
     else if canFast then
       emitScalar ind (emitLine ind "}" (emitLine (S ind) "return;" (emitFast (S ind) (emitLine ind "if (interiorSG) {" st0))))
     else emitScalar ind st0

emitSimdgroupMma : TileRasterOrder -> MmaMatch -> MmaInputFmt -> Ty ->
                   GpuKernelParam -> GpuKernelParam -> GpuKernelParam -> MetalState -> MetalState
emitSimdgroupMma raster m fmt cEl pA pB pC st1 =
  let tc       = m.tile
      aBufTy   = (mslTyInfo pA.ty).name
      bBufTy   = (mslTyInfo pB.ty).name
      fullGrid = natMod m.rows tc.tileM == 0 && natMod m.cols tc.tileN == 0
      aligned2 = natMod m.inner 2 == 0 && natMod m.cols 2 == 0
      evenN    = natMod m.cols 2 == 0
      hasKRem  = natMod m.inner tc.tileK >= 8
      hasKTail = natMod m.inner 8 /= 0
      st2 = emitLines 1
              [ "constexpr uint BM = " ++ show tc.tileM ++ "u, BN = " ++ show tc.tileN ++ "u, BK = " ++ show tc.tileK ++ "u;"
              , "constexpr uint SGM = " ++ show tc.sgM ++ "u, SGN = " ++ show tc.sgN ++ "u;"
              , matrixDims m ] st1
      st3 = emitLines 1
              [ "if (row_base >= dim_m || col_base >= dim_n) { return; }"
              , "constexpr uint TM = (BM / SGM) / 8u, TN = (BN / SGN) / 8u;"
              , "const uint sg_r = (simd_id / SGN) * (TM * 8u), sg_c = (simd_id % SGN) * (TN * 8u);"
              , "const uint l_row = ((simd_lane >> 1u) & 3u) + ((simd_lane >> 4u) << 2u), l_col = ((simd_lane & 1u) << 1u) + (((simd_lane >> 3u) & 1u) << 2u);"
              , "simdgroup_float8x8 acc[TM][TN];"
              , "#pragma clang loop unroll(full)"
              , "for (uint mi = 0u; mi < TM; ++mi) {"
              , "  #pragma clang loop unroll(full)"
              , "  for (uint ni = 0u; ni < TN; ++ni) acc[mi][ni] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);"
              , "}"
              , "uint kb = 0u;" ] (emitTileCoords 1 raster "BM" "BN" st2)
      stK = if fullGrid then
              emitInteriorKLoop 1 fmt aligned2 hasKRem aBufTy bBufTy pA.name pB.name st3
            else
              let sA = emitLines 1 ["const bool interiorSG = (row_base + sg_r + TM * 8u <= dim_m) && (col_base + sg_c + TN * 8u <= dim_n);", "if (interiorSG) {"] st3
                  sB = emitInteriorKLoop 2 fmt aligned2 hasKRem aBufTy bBufTy pA.name pB.name sA
              in emitLine 1 "}" (emitBoundaryKLoop 2 fmt bBufTy pA.name pB.name (emitLine 1 "} else {" sB))
      stT = if hasKTail then emitKTailStep 1 fmt pA.name pB.name stK else stK
  in emitLine 0 "}" (emitDirectStore 1 fullGrid evenN cEl pC.name stT)

public export
emitTensorMmaKernel : MetalEmitConfig -> GpuKernelSpec -> IndexedGraph -> MmaMatch ->
                      MetalState -> Either String MetalState
emitTensorMmaKernel cfg spec ig m st0 = do
  pA <- paramAt spec m.aIdx
  pB <- paramAt spec m.bIdx
  pC <- paramAt spec m.cIdx
  let fmt = mmaInputFmtFor cfg.tier pA.ty pB.ty
      cEl = arrayElemTy pC.ty
      st  = emitSignature spec ig False (bindRootParams spec ig st0)
  Right $ case cfg.mmaPlan of
    PlanMetal4Coop raster => emitMetal4CoopTensorMma raster m fmt cEl pA pB pC st
    PlanSimdgroup raster  => emitSimdgroupMma raster m fmt cEl pA pB pC st
