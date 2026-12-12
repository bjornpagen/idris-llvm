-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Dense row-major GEMM (normal & transposed RHS, arbitrary strides, FP32/FP16/BF16
||| output casts, and fused paired GateUp + GeGLU) on Apple Metal `simdgroup_matrix`
||| (zero-SRAM, zero-barrier register-direct WMMA with FP32 accumulation and full-MMA
||| odd-tail support) and Metal 4.0 cooperative tensors (`mpp::tensor_ops::matmul2d`).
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

-- 1. Closed Format, Layout, and Boundary-Validated Plan Representations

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

||| Closed output element format for Metal MMA epilogue stores (eliminates
||| string comparisons downstream and makes invalid vector store types unrepresentable).
data MmaOutFmt = OutF32 | OutF16 | OutBF16

outScalarTy : MmaOutFmt -> String
outScalarTy OutF32  = "float"
outScalarTy OutF16  = "half"
outScalarTy OutBF16 = "bfloat"

outVec2Ty : MmaOutFmt -> String
outVec2Ty OutF32  = "float2"
outVec2Ty OutF16  = "half2"
outVec2Ty OutBF16 = "bfloat2"

castOutExpr : MmaOutFmt -> String -> String
castOutExpr OutF32  e = e
castOutExpr OutF16  e = "half(" ++ e ++ ")"
castOutExpr OutBF16 e = "bfloat(" ++ e ++ ")"

||| Closed RHS storage layout parsed once from `CheckedContraction.rhsTrans`.
data RhsLayout = RhsNormal | RhsTransposed

||| One RHS slice paired with its FP32 accumulator array name and N-axis element offset.
||| Single GEMM carries `[("acc", 0)]`; fused GateUp+GeGLU carries `[("accG", 0), ("accU", upOff)]`,
||| sharing the single `mA[TM]` load across every K-step path with zero duplicated loops.
record RhsSlice where
  constructor MkRhsSlice
  accName  : String
  sliceOff : Nat

rhsSlicesOf : CheckedContractionKind -> List RhsSlice
rhsSlicesOf CkDenseSingle         = [MkRhsSlice "acc" 0]
rhsSlicesOf (CkGateUpGeGlu upOff) = [MkRhsSlice "accG" 0, MkRhsSlice "accU" upOff]

||| Boundary-validated Metal MMA plan parsed once from `CheckedContraction`.
||| All buffer slots, element formats, layout, strides, and alignment predicates
||| are verified here so downstream emitters never re-check or compare type strings.
record MetalMmaPlanInfo where
  constructor MkMetalMmaPlanInfo
  contr    : CheckedContraction
  pA       : GpuKernelParam
  pB       : GpuKernelParam
  pC       : GpuKernelParam
  inFmt    : MmaInputFmt
  outFmt   : MmaOutFmt
  rhsLay   : RhsLayout
  alignedA : Bool
  alignedB : Bool
  evenOut  : Bool

require : Bool -> String -> Either String ()
require True  _   = Right ()
require False msg = Left msg

parseInputFmt : MetalTier -> Ty -> Ty -> Either String MmaInputFmt
parseInputFmt _          TF32  TF32  = Right FmtF32
parseInputFmt _          TF16  TF16  = Right FmtF16
parseInputFmt GpuMetalM2 TBF16 TBF16 = Right FmtBf16Widen
parseInputFmt GpuMetalM6 TBF16 TBF16 = Right FmtBf16Native
parseInputFmt _          aEl   bEl   =
  Left ("unsupported Metal MMA input element types: " ++ show aEl ++ " x " ++ show bEl)

parseOutFmt : Ty -> Either String MmaOutFmt
parseOutFmt TF32  = Right OutF32
parseOutFmt TF16  = Right OutF16
parseOutFmt TBF16 = Right OutBF16
parseOutFmt ty    = Left ("unsupported Metal MMA output element type: " ++ show ty)

epilogueMatchesKind : CheckedContractionKind -> ContractionEpilogue -> Bool
epilogueMatchesKind CkDenseSingle     CEpiNone      = True
epilogueMatchesKind (CkGateUpGeGlu _) CEpiGeGluHalf = True
epilogueMatchesKind _                 _             = False

rhsRequiredStride : CheckedContraction -> Nat
rhsRequiredStride m =
  if m.rhsTrans then m.inner
  else case m.kind of
         CkDenseSingle      => m.cols
         CkGateUpGeGlu upOf => upOf + m.cols

isAlignedB : CheckedContraction -> Bool
isAlignedB m =
  not m.rhsTrans
  && natMod m.rhsStride 2 == 0
  && (case m.kind of
        CkDenseSingle      => True
        CkGateUpGeGlu upOf => natMod upOf 2 == 0)

parseMetalMmaPlan : MetalEmitConfig -> GpuKernelSpec -> IndexedGraph -> CheckedContraction ->
                    Either String MetalMmaPlanInfo
parseMetalMmaPlan cfg spec ig m = do
  let tc   = m.sched
      aIdx = m.desc.lhs.bufSlot
      bIdx = m.desc.rhs.bufSlot
      cIdx = m.desc.outBufSlot
  require (tc.tileKind == TileSimdgroupMma) "Metal MMA requires TileSimdgroupMma"
  require (m.desc.fpMode == FpAllowFmaReassoc) "Metal MMA requires FpAllowFmaReassoc"
  require (epilogueMatchesKind m.kind m.desc.epilogue) "Metal MMA contraction kind does not match epilogue"
  require (m.desc.lhs.addr == AddrDirect && m.desc.rhs.addr == AddrDirect) "Metal MMA requires AddrDirect operands"
  require (not (reprIsTransposed m.desc.lhs.repr)) "Metal MMA does not support transposed LHS operand"
  require (m.desc.accTy == TF32 || m.desc.accTy == TF16) "Metal MMA requires TF32 or TF16 accumulation"
  require (tc.tileM > 0 && tc.tileN > 0 && tc.tileK > 0 && tc.sgM > 0 && tc.sgN > 0)
    "Metal MMA requires positive tile and simdgroup dimensions"
  require (tc.tileM >= tc.sgM * 8 && natMod tc.tileM (tc.sgM * 8) == 0
           && tc.tileN >= tc.sgN * 8 && natMod tc.tileN (tc.sgN * 8) == 0
           && natMod tc.tileK 8 == 0)
    "Metal MMA tile dimensions must be positive multiples of 8x8 simdgroup tiles"
  require (m.rows > 0 && m.cols > 0 && m.inner > 0) "Metal MMA requires positive matrix extents"
  require (m.lhsStride >= m.inner && m.rhsStride >= rhsRequiredStride m && m.outStride >= m.cols)
    "Metal MMA strides must cover matrix extents"
  require (not ig.hasImplicitOut) "Metal MMA expects an explicit read-write output buffer"
  require (cIdx /= aIdx && cIdx /= bIdx) "Metal MMA output buffer cannot alias input buffer"
  pA <- paramAt spec aIdx
  pB <- paramAt spec bIdx
  pC <- paramAt spec cIdx
  require (isArrayTy pA.ty && isArrayTy pB.ty && isArrayTy pC.ty) "Metal MMA operands must be device arrays"
  require (pC.access == ParamReadWrite) "Metal MMA output parameter must be read_write"
  let aEl = arrayElemTy pA.ty
      bEl = arrayElemTy pB.ty
      cEl = arrayElemTy pC.ty
  require (aEl == reprElemTy m.desc.lhs.repr && bEl == reprElemTy m.desc.rhs.repr && cEl == m.desc.outTy)
    "Metal MMA parameter element types do not match contraction descriptor"
  inFmt  <- parseInputFmt cfg.tier aEl bEl
  outFmt <- parseOutFmt cEl
  let rhsLay   = if m.rhsTrans then RhsTransposed else RhsNormal
      alignedA = natMod m.lhsStride 2 == 0
      alignedB = isAlignedB m
      evenOut  = natMod m.outStride 2 == 0
  Right (MkMetalMmaPlanInfo m pA pB pC inFmt outFmt rhsLay alignedA alignedB evenOut)

-- 2. Format Helpers, Coordinates, and Inline GeGLU Helper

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

matrixDims : CheckedContraction -> String
matrixDims m =
  "constexpr uint dim_m = " ++ show m.rows
  ++ "u, dim_n = " ++ show m.cols
  ++ "u, dim_k = " ++ show m.inner
  ++ "u, ld_a = " ++ show m.lhsStride
  ++ "u, ld_b = " ++ show m.rhsStride
  ++ "u, ld_c = " ++ show m.outStride ++ "u;"

f64GeluCoeffBits : Bits64
f64GeluCoeffBits = 0x3FA6E4E26D4801F7 -- 0.044715

f64Sqrt2OverPiBits : Bits64
f64Sqrt2OverPiBits = 0x3FE9884533D43651 -- sqrt(2 / pi)

||| Overflow-safe FP32 GeGLU activation with exact hex-float bit parity
||| against the UOp GELU-tanh DAG (`exp(-2|z|)` avoids overflow for large `|z|`).
emitGeGluHelper : MetalState -> MetalState
emitGeGluHelper =
  let cScale = formatMslFloatBits f64Sqrt2OverPiBits "float" TF32
      cCoeff = formatMslFloatBits f64GeluCoeffBits "float" TF32
  in emitLines 0
       [ "#ifndef IDRIS_GEGLU_F32_DEFINED"
       , "#define IDRIS_GEGLU_F32_DEFINED"
       , "static inline float idris_geglu_f32(float g, float u) {"
       , "  const float z = " ++ cScale ++ " * (g + " ++ cCoeff ++ " * (g * g * g));"
       , "  const bool pos = (0.0f <= z);"
       , "  const float two_z = 2.0f * z;"
       , "  const float e = exp(pos ? -two_z : two_z);"
       , "  const float t = (1.0f - e) / (1.0f + e);"
       , "  return (0.5f * g) * (1.0f + (pos ? t : -t)) * u;"
       , "}"
       , "#endif"
       ]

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

-- 3. Metal 4.0 Cooperative Tensor (`mpp::tensor_ops::matmul2d`) Emitter

metal4RhsSpec : RhsLayout -> CheckedContraction -> (Nat, String, String, String)
metal4RhsSpec RhsNormal m =
  (m.cols, "dextents<int32_t, 2>(int32_t(dim_n), int32_t(dim_k))", "tB.slice(int32_t(col_base), 0)", "false")
metal4RhsSpec RhsTransposed m =
  (m.inner, "dextents<int32_t, 2>(int32_t(dim_k), int32_t(dim_n))", "tB.slice(0, int32_t(col_base))", "true")

emitMetal4CoopTensorMma : TileRasterOrder -> MetalMmaPlanInfo -> MetalState -> Either String MetalState
emitMetal4CoopTensorMma raster plan st2 = do
  let m  = plan.contr
      tc = m.sched
  let (expLdB, tBExt, sBSlice, trRight) = metal4RhsSpec plan.rhsLay m
  require (m.kind == CkDenseSingle)
    "Metal 4 cooperative tensor matmul2d does not support fused GateUp+GeGLU"
  require (m.lhsStride == m.inner && m.rhsStride == expLdB && m.outStride == m.cols)
    "Metal 4 cooperative tensor matmul2d requires tight row strides"
  require (plan.inFmt /= FmtBf16Widen)
    "Metal 4 cooperative tensor matmul2d requires native bfloat tier (metal-m6)"
  let inTy  = fmtFragTy plan.inFmt
      outTy = outScalarTy plan.outFmt
      st2b  = emitTileCoords 1 raster "uint(BM)" "uint(BN)"
                (emitLines 1 ["constexpr int32_t BM = " ++ show tc.tileM ++ ", BN = " ++ show tc.tileN ++ ";", matrixDims m] st2)
  Right $ emitLine 0 "}" $ emitLines 1
    [ "if (row_base >= dim_m || col_base >= dim_n) { return; }"
    , "auto tA = tensor<device " ++ inTy ++ ", dextents<int32_t, 2>, tensor_inline>(const_cast<device " ++ inTy ++ "*>(" ++ plan.pA.name ++ "), dextents<int32_t, 2>(int32_t(dim_k), int32_t(dim_m)));"
    , "auto tB = tensor<device " ++ inTy ++ ", dextents<int32_t, 2>, tensor_inline>(const_cast<device " ++ inTy ++ "*>(" ++ plan.pB.name ++ "), " ++ tBExt ++ ");"
    , "auto tC = tensor<device " ++ outTy ++ ", dextents<int32_t, 2>, tensor_inline>(" ++ plan.pC.name ++ ", dextents<int32_t, 2>(int32_t(dim_n), int32_t(dim_m)));"
    , "constexpr auto desc = matmul2d_descriptor(BM, BN, dynamic_length_v<int>, false, " ++ trRight ++ ", false, matmul2d_descriptor::mode::multiply);"
    , "matmul2d<desc, execution_simdgroups<" ++ show (tc.sgM * tc.sgN) ++ ">> matmulOp;"
    , "auto sA = tA.slice(0, int32_t(row_base)); auto sB = " ++ sBSlice ++ "; auto sC = tC.slice(int32_t(col_base), int32_t(row_base));"
    , "auto coopC = matmulOp.get_destination_cooperative_tensor<decltype(sA), decltype(sB), float>();"
    , "matmulOp.run(sA, sB, coopC); coopC.store(sC);"
    ] st2b

-- 4. Unified Zero-SRAM Direct-Register `simdgroup_matrix` Emitter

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

emitMacLoop : Nat -> String -> MetalState -> MetalState
emitMacLoop ind accName =
  emitLines ind
    [ "#pragma clang loop unroll(full)"
    , "for (uint mi = 0u; mi < TM; ++mi) simdgroup_multiply_accumulate(" ++ accName ++ "[mi][ni], mA[mi], mB, " ++ accName ++ "[mi][ni]);"
    ]

streamRhsLoadLines : MetalMmaPlanInfo -> RhsSlice -> List String
streamRhsLoadLines plan sl =
  case plan.rhsLay of
    RhsNormal =>
      let ptr = if sl.sliceOff == 0
                  then "gB + k * ld_b + ni * 8u"
                  else "gB + k * ld_b + ulong(ni * 8u) + " ++ show sl.sliceOff ++ "ul"
      in loadPairAssign plan.inFmt plan.alignedB "mB" ptr
    RhsTransposed =>
      case plan.inFmt of
        FmtBf16Widen =>
          let off = if sl.sliceOff == 0
                      then "ulong(ni * 8u) * ld_b + k"
                      else "(ulong(ni * 8u) + " ++ show sl.sliceOff ++ "ul) * ld_b + k"
          in [ "mB.thread_elements()[0] = as_type<float>(uint(gB0[" ++ off ++ "]) << 16u);"
             , "mB.thread_elements()[1] = as_type<float>(uint(gB1[" ++ off ++ "]) << 16u);" ]
        _ =>
          let row = if sl.sliceOff == 0
                      then "ulong(col_base + sg_c + ni * 8u)"
                      else "(ulong(col_base + sg_c + ni * 8u) + " ++ show sl.sliceOff ++ "ul)"
          in [ "simdgroup_load(mB, " ++ plan.pB.name ++ " + " ++ row ++ " * ld_b + k, ld_b, ulong2(0), true);" ]

emitStreamRhsSlice : Nat -> MetalMmaPlanInfo -> RhsSlice -> MetalState -> MetalState
emitStreamRhsSlice ind plan sl st0 =
  let st1 = emitLine ind "{" st0
      st2 = emitLines (S ind) (streamRhsLoadLines plan sl) st1
      st3 = emitMacLoop (S ind) sl.accName st2
  in emitLine ind "}" st3

emitStreamWmmaStep : Nat -> MetalMmaPlanInfo -> MetalState -> MetalState
emitStreamWmmaStep ind plan st0 =
  let matIn = fmtMatIn plan.inFmt
      st1   = emitLines ind [matIn ++ " mA[TM];", "#pragma clang loop unroll(full)", "for (uint mi = 0u; mi < TM; ++mi) {"] st0
      st2   = emitLines (S ind) (loadPairAssign plan.inFmt plan.alignedA "mA[mi]" "gA + ulong(mi * 8u) * ld_a + k") st1
      st3   = emitLines ind ["}", "#pragma clang loop unroll(full)", "for (uint ni = 0u; ni < TN; ++ni) {", "  " ++ matIn ++ " mB;"] st2
      st4   = foldl (\s, sl => emitStreamRhsSlice (S ind) plan sl s) st3 (rhsSlicesOf plan.contr.kind)
  in emitLine ind "}" st4

interiorRhsPtrLines : MetalMmaPlanInfo -> String -> List String
interiorRhsPtrLines plan bBufTy =
  case plan.rhsLay of
    RhsNormal =>
      [ "device const " ++ bBufTy ++ "* gB = " ++ plan.pB.name ++ " + ulong(l_row) * ld_b + col_base + sg_c + l_col;" ]
    RhsTransposed =>
      case plan.inFmt of
        FmtBf16Widen =>
          [ "device const ushort* gB0 = (device const ushort*)" ++ plan.pB.name ++ " + ulong(col_base + sg_c + l_col) * ld_b + l_row;"
          , "device const ushort* gB1 = gB0 + ld_b;" ]
        _ => []

emitInteriorKLoop : Nat -> MetalMmaPlanInfo -> Bool -> MetalState -> MetalState
emitInteriorKLoop ind plan hasKRem st0 =
  let aBufTy = (mslTyInfo plan.pA.ty).name
      bBufTy = (mslTyInfo plan.pB.ty).name
      st1 = emitLines ind
              ([ "device const " ++ aBufTy ++ "* gA = " ++ plan.pA.name ++ " + ulong(row_base + sg_r + l_row) * ld_a + l_col;" ]
               ++ interiorRhsPtrLines plan bBufTy
               ++ [ "for (; kb + BK <= dim_k; kb += BK) {"
                  , "  #pragma clang loop unroll(full)"
                  , "  for (uint kk = 0u; kk < BK; kk += 8u) { const ulong k = ulong(kb + kk);" ]) st0
      st2 = emitLines ind ["  }", "}"] (emitStreamWmmaStep (ind + 2) plan st1)
  in if hasKRem
       then emitLine ind "}" (emitStreamWmmaStep (S ind) plan (emitLine ind "for (; kb + 8u <= dim_k; kb += 8u) { const ulong k = ulong(kb);" st2))
       else st2

boundaryRhsExprs : MetalMmaPlanInfo -> RhsSlice -> (String, String)
boundaryRhsExprs plan sl =
  case plan.rhsLay of
    RhsNormal =>
      if sl.sliceOff == 0
        then ("gBk[cB0[ni]]", "gBk[cB1[ni]]")
        else ("gBk[ulong(cB0[ni]) + " ++ show sl.sliceOff ++ "ul]", "gBk[ulong(cB1[ni]) + " ++ show sl.sliceOff ++ "ul]")
    RhsTransposed =>
      if sl.sliceOff == 0
        then (plan.pB.name ++ "[ulong(cB0[ni]) * ld_b + kr]", plan.pB.name ++ "[ulong(cB1[ni]) * ld_b + kr]")
        else (plan.pB.name ++ "[(ulong(cB0[ni]) + " ++ show sl.sliceOff ++ "ul) * ld_b + kr]",
              plan.pB.name ++ "[(ulong(cB1[ni]) + " ++ show sl.sliceOff ++ "ul) * ld_b + kr]")

emitBoundaryRhsSlice : Nat -> MetalMmaPlanInfo -> RhsSlice -> MetalState -> MetalState
emitBoundaryRhsSlice ind plan sl st0 =
  let zIn      = fmtZeroLit plan.inFmt
      (e0, e1) = boundaryRhsExprs plan sl
      st1      = emitLines ind
                   [ "{"
                   , "  mB.thread_elements()[0] = okN0[ni] ? " ++ loadScalarExpr plan.inFmt e0 ++ " : " ++ zIn ++ ";"
                   , "  mB.thread_elements()[1] = okN1[ni] ? " ++ loadScalarExpr plan.inFmt e1 ++ " : " ++ zIn ++ ";" ] st0
      st2      = emitMacLoop (S ind) sl.accName st1
  in emitLine ind "}" st2

boundaryRhsSetup : RhsLayout -> String -> String -> (List String, String)
boundaryRhsSetup RhsNormal bBufTy bName =
  ( ["device const " ++ bBufTy ++ "* gBbase = " ++ bName ++ " + ulong(l_row) * ld_b;"]
  , "  device const " ++ bBufTy ++ "* gBk = gBbase + k * ld_b;" )
boundaryRhsSetup RhsTransposed _ _ =
  ([], "  const ulong kr = k + ulong(l_row);")

emitBoundaryKLoop : Nat -> MetalMmaPlanInfo -> MetalState -> MetalState
emitBoundaryKLoop ind plan st0 =
  let matIn                  = fmtMatIn plan.inFmt
      zIn                    = fmtZeroLit plan.inFmt
      bBufTy                 = (mslTyInfo plan.pB.ty).name
      (bBaseLines, bStepLine) = boundaryRhsSetup plan.rhsLay bBufTy plan.pB.name
      st1 = emitLines ind
              ([ "bool okM[TM]; ulong offA[TM]; bool okN0[TN], okN1[TN]; uint cB0[TN], cB1[TN];"
               , "#pragma clang loop unroll(full)"
               , "for (uint mi = 0u; mi < TM; ++mi) { const uint gr = row_base + sg_r + mi * 8u + l_row; okM[mi] = (gr < dim_m); offA[mi] = ulong(min(gr, dim_m - 1u)) * ld_a + l_col; }"
               , "#pragma clang loop unroll(full)"
               , "for (uint ni = 0u; ni < TN; ++ni) { const uint gc0 = col_base + sg_c + ni * 8u + l_col; okN0[ni] = (gc0 < dim_n); okN1[ni] = (gc0 + 1u < dim_n); cB0[ni] = min(gc0, dim_n - 1u); cB1[ni] = min(gc0 + 1u, dim_n - 1u); }"
               ] ++ bBaseLines ++
               [ "for (; kb + 8u <= dim_k; kb += 8u) {"
               , "  const ulong k = ulong(kb); " ++ matIn ++ " mA[TM];"
               , "  #pragma clang loop unroll(full)"
               , "  for (uint mi = 0u; mi < TM; ++mi) { if (okM[mi]) {" ]) st0
      st2 = emitLines (ind + 2) (loadPairAssign plan.inFmt plan.alignedA "mA[mi]" (plan.pA.name ++ " + offA[mi] + k")) st1
      st3 = emitLines ind
              [ "  } else { mA[mi].thread_elements()[0] = " ++ zIn ++ "; mA[mi].thread_elements()[1] = " ++ zIn ++ "; } }"
              , bStepLine
              , "  #pragma clang loop unroll(full)"
              , "  for (uint ni = 0u; ni < TN; ++ni) {"
              , "    " ++ matIn ++ " mB;" ] st2
      st4 = foldl (\s, sl => emitBoundaryRhsSlice (ind + 2) plan sl s) st3 (rhsSlicesOf plan.contr.kind)
  in emitLines ind ["  }", "}"] st4

kTailRhsExprs : MetalMmaPlanInfo -> RhsSlice -> (String, String)
kTailRhsExprs plan sl =
  case plan.rhsLay of
    RhsNormal =>
      if sl.sliceOff == 0
        then (plan.pB.name ++ "[ulong(kr) * ld_b + gc0]", plan.pB.name ++ "[ulong(kr) * ld_b + gc0 + 1u]")
        else (plan.pB.name ++ "[ulong(kr) * ld_b + ulong(gc0) + " ++ show sl.sliceOff ++ "ul]",
              plan.pB.name ++ "[ulong(kr) * ld_b + ulong(gc0 + 1u) + " ++ show sl.sliceOff ++ "ul]")
    RhsTransposed =>
      if sl.sliceOff == 0
        then (plan.pB.name ++ "[ulong(gc0) * ld_b + kr]", plan.pB.name ++ "[ulong(gc0 + 1u) * ld_b + kr]")
        else (plan.pB.name ++ "[(ulong(gc0) + " ++ show sl.sliceOff ++ "ul) * ld_b + kr]",
              plan.pB.name ++ "[(ulong(gc0 + 1u) + " ++ show sl.sliceOff ++ "ul) * ld_b + kr]")

emitKTailRhsSlice : Nat -> MetalMmaPlanInfo -> RhsSlice -> MetalState -> MetalState
emitKTailRhsSlice ind plan sl st0 =
  let inTy     = fmtFragTy plan.inFmt
      zIn      = fmtZeroLit plan.inFmt
      (e0, e1) = kTailRhsExprs plan sl
      st1      = emitLines ind
                   [ "{ " ++ inTy ++ " b0 = " ++ zIn ++ ", b1 = " ++ zIn ++ ";"
                   , "  if (kr < dim_k) { if (gc0 < dim_n) b0 = " ++ loadScalarExpr plan.inFmt e0 ++ "; if (gc0 + 1u < dim_n) b1 = " ++ loadScalarExpr plan.inFmt e1 ++ "; }"
                   , "  mB.thread_elements()[0] = b0; mB.thread_elements()[1] = b1;" ] st0
      st2      = emitMacLoop (S ind) sl.accName st1
  in emitLine ind "}" st2

emitKTailStep : Nat -> MetalMmaPlanInfo -> MetalState -> MetalState
emitKTailStep ind plan st0 =
  let matIn = fmtMatIn plan.inFmt
      inTy  = fmtFragTy plan.inFmt
      zIn   = fmtZeroLit plan.inFmt
      st1   = emitLines ind
                [ "{ " ++ matIn ++ " mA[TM]; const uint k0 = kb + l_col, kr = kb + l_row;"
                , "  #pragma clang loop unroll(full)"
                , "  for (uint mi = 0u; mi < TM; ++mi) {"
                , "    const uint gr = row_base + sg_r + mi * 8u + l_row; " ++ inTy ++ " a0 = " ++ zIn ++ ", a1 = " ++ zIn ++ ";"
                , "    if (gr < dim_m) { if (k0 < dim_k) a0 = " ++ loadScalarExpr plan.inFmt (plan.pA.name ++ "[ulong(gr) * ld_a + k0]") ++ "; if (k0 + 1u < dim_k) a1 = " ++ loadScalarExpr plan.inFmt (plan.pA.name ++ "[ulong(gr) * ld_a + k0 + 1u]") ++ "; }"
                , "    mA[mi].thread_elements()[0] = a0; mA[mi].thread_elements()[1] = a1; }"
                , "  #pragma clang loop unroll(full)"
                , "  for (uint ni = 0u; ni < TN; ++ni) {"
                , "    const uint gc0 = col_base + sg_c + ni * 8u + l_col; " ++ matIn ++ " mB;" ] st0
      st2   = foldl (\s, sl => emitKTailRhsSlice (ind + 2) plan sl s) st1 (rhsSlicesOf plan.contr.kind)
  in emitLines ind ["  }", "}"] st2

emitDirectStore : Nat -> Bool -> Bool -> MmaOutFmt -> String -> MetalState -> MetalState
emitDirectStore ind fullGrid evenOut outFmt cName st0 =
  let outTy = outScalarTy outFmt
      ov2   = outVec2Ty outFmt
      emitFast : Nat -> MetalState -> MetalState
      emitFast i s =
        case outFmt of
          OutF32 =>
            emitLines i
              [ "#pragma clang loop unroll(full)"
              , "for (uint mi = 0u; mi < TM; ++mi) {"
              , "  #pragma clang loop unroll(full)"
              , "  for (uint ni = 0u; ni < TN; ++ni) simdgroup_store(acc[mi][ni], " ++ cName ++ " + ulong(row_base + sg_r + mi * 8u) * ld_c + col_base + sg_c + ni * 8u, ld_c);"
              , "}" ] s
          _ =>
            emitLines i
              [ "device " ++ outTy ++ "* gC = " ++ cName ++ " + ulong(row_base + sg_r + l_row) * ld_c + col_base + sg_c + l_col;"
              , "#pragma clang loop unroll(full)"
              , "for (uint mi = 0u; mi < TM; ++mi) {"
              , "  #pragma clang loop unroll(full)"
              , "  for (uint ni = 0u; ni < TN; ++ni) *(device " ++ ov2 ++ "*)(gC + ulong(mi * 8u) * ld_c + ni * 8u) = " ++ ov2 ++ "(" ++ castOutExpr outFmt "acc[mi][ni].thread_elements()[0]" ++ ", " ++ castOutExpr outFmt "acc[mi][ni].thread_elements()[1]" ++ ");"
              , "}" ] s
      canFast = case outFmt of
                  OutF32 => True
                  _      => evenOut
      emitScalar : Nat -> MetalState -> MetalState
      emitScalar i = emitLines i
        [ "#pragma clang loop unroll(full)"
        , "for (uint mi = 0u; mi < TM; ++mi) {"
        , "  const uint gr = row_base + sg_r + mi * 8u + l_row;"
        , "  if (gr < dim_m) {"
        , "    #pragma clang loop unroll(full)"
        , "    for (uint ni = 0u; ni < TN; ++ni) {"
        , "      const uint gc0 = col_base + sg_c + ni * 8u + l_col;"
        , "      if (gc0 < dim_n) " ++ cName ++ "[ulong(gr) * ld_c + gc0] = " ++ castOutExpr outFmt "acc[mi][ni].thread_elements()[0]" ++ ";"
        , "      if (gc0 + 1u < dim_n) " ++ cName ++ "[ulong(gr) * ld_c + gc0 + 1u] = " ++ castOutExpr outFmt "acc[mi][ni].thread_elements()[1]" ++ ";"
        , "    }"
        , "  }"
        , "}" ]
  in if fullGrid && canFast then emitFast ind st0
     else if canFast then
       emitScalar ind (emitLine ind "}" (emitLine (S ind) "return;" (emitFast (S ind) (emitLine ind "if (interiorSG) {" st0))))
     else emitScalar ind st0

emitGeGluStore : Nat -> Bool -> Bool -> MmaOutFmt -> String -> MetalState -> MetalState
emitGeGluStore ind fullGrid evenOut outFmt cName st0 =
  let outTy = outScalarTy outFmt
      ov2   = outVec2Ty outFmt
      emitFast : Nat -> MetalState -> MetalState
      emitFast i = emitLines i
        [ "device " ++ outTy ++ "* gC = " ++ cName ++ " + ulong(row_base + sg_r + l_row) * ld_c + col_base + sg_c + l_col;"
        , "#pragma clang loop unroll(full)"
        , "for (uint mi = 0u; mi < TM; ++mi) {"
        , "  #pragma clang loop unroll(full)"
        , "  for (uint ni = 0u; ni < TN; ++ni) {"
        , "    const float v0 = idris_geglu_f32(accG[mi][ni].thread_elements()[0], accU[mi][ni].thread_elements()[0]);"
        , "    const float v1 = idris_geglu_f32(accG[mi][ni].thread_elements()[1], accU[mi][ni].thread_elements()[1]);"
        , "    *(device " ++ ov2 ++ "*)(gC + ulong(mi * 8u) * ld_c + ni * 8u) = " ++ ov2 ++ "(" ++ castOutExpr outFmt "v0" ++ ", " ++ castOutExpr outFmt "v1" ++ ");"
        , "  }"
        , "}" ]
      emitScalar : Nat -> MetalState -> MetalState
      emitScalar i = emitLines i
        [ "#pragma clang loop unroll(full)"
        , "for (uint mi = 0u; mi < TM; ++mi) {"
        , "  const uint gr = row_base + sg_r + mi * 8u + l_row;"
        , "  if (gr < dim_m) {"
        , "    #pragma clang loop unroll(full)"
        , "    for (uint ni = 0u; ni < TN; ++ni) {"
        , "      const uint gc0 = col_base + sg_c + ni * 8u + l_col;"
        , "      if (gc0 < dim_n) {"
        , "        const float v0 = idris_geglu_f32(accG[mi][ni].thread_elements()[0], accU[mi][ni].thread_elements()[0]);"
        , "        " ++ cName ++ "[ulong(gr) * ld_c + gc0] = " ++ castOutExpr outFmt "v0" ++ ";"
        , "      }"
        , "      if (gc0 + 1u < dim_n) {"
        , "        const float v1 = idris_geglu_f32(accG[mi][ni].thread_elements()[1], accU[mi][ni].thread_elements()[1]);"
        , "        " ++ cName ++ "[ulong(gr) * ld_c + gc0 + 1u] = " ++ castOutExpr outFmt "v1" ++ ";"
        , "      }"
        , "    }"
        , "  }"
        , "}" ]
  in if fullGrid && evenOut then emitFast ind st0
     else if evenOut then
       emitScalar ind (emitLine ind "}" (emitLine (S ind) "return;" (emitFast (S ind) (emitLine ind "if (interiorSG) {" st0))))
     else emitScalar ind st0

emitAccInit : Nat -> CheckedContractionKind -> MetalState -> MetalState
emitAccInit ind CkDenseSingle =
  emitLines ind
    [ "simdgroup_float8x8 acc[TM][TN];"
    , "#pragma clang loop unroll(full)"
    , "for (uint mi = 0u; mi < TM; ++mi) {"
    , "  #pragma clang loop unroll(full)"
    , "  for (uint ni = 0u; ni < TN; ++ni) acc[mi][ni] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);"
    , "}" ]
emitAccInit ind (CkGateUpGeGlu _) =
  emitLines ind
    [ "simdgroup_float8x8 accG[TM][TN], accU[TM][TN];"
    , "#pragma clang loop unroll(full)"
    , "for (uint mi = 0u; mi < TM; ++mi) {"
    , "  #pragma clang loop unroll(full)"
    , "  for (uint ni = 0u; ni < TN; ++ni) {"
    , "    accG[mi][ni] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);"
    , "    accU[mi][ni] = make_filled_simdgroup_matrix<float, 8, 8>(0.0f);"
    , "  }"
    , "}" ]

emitSimdgroupMma : TileRasterOrder -> MetalMmaPlanInfo -> MetalState -> MetalState
emitSimdgroupMma raster plan st1 =
  let m        = plan.contr
      tc       = m.sched
      fullGrid = natMod m.rows tc.tileM == 0 && natMod m.cols tc.tileN == 0
      hasKRem  = natMod m.inner tc.tileK >= 8
      hasKTail = natMod m.inner 8 /= 0
      st2 = emitLines 1
              [ "constexpr uint BM = " ++ show tc.tileM ++ "u, BN = " ++ show tc.tileN ++ "u, BK = " ++ show tc.tileK ++ "u;"
              , "constexpr uint SGM = " ++ show tc.sgM ++ "u, SGN = " ++ show tc.sgN ++ "u;"
              , matrixDims m ] st1
      st3a = emitLines 1
               [ "if (row_base >= dim_m || col_base >= dim_n) { return; }"
               , "constexpr uint TM = (BM / SGM) / 8u, TN = (BN / SGN) / 8u;"
               , "const uint sg_r = (simd_id / SGN) * (TM * 8u), sg_c = (simd_id % SGN) * (TN * 8u);"
               , "const uint l_row = ((simd_lane >> 1u) & 3u) + ((simd_lane >> 4u) << 2u), l_col = ((simd_lane & 1u) << 1u) + (((simd_lane >> 3u) & 1u) << 2u);"
               ] (emitTileCoords 1 raster "BM" "BN" st2)
      st3 = emitLine 1 "uint kb = 0u;" (emitAccInit 1 m.kind st3a)
      stK = if fullGrid then
              emitInteriorKLoop 1 plan hasKRem st3
            else
              let sA = emitLines 1 ["const bool interiorSG = (row_base + sg_r + TM * 8u <= dim_m) && (col_base + sg_c + TN * 8u <= dim_n);", "if (interiorSG) {"] st3
                  sB = emitInteriorKLoop 2 plan hasKRem sA
              in emitLine 1 "}" (emitBoundaryKLoop 2 plan (emitLine 1 "} else {" sB))
      stT = if hasKTail then emitKTailStep 1 plan stK else stK
      stE = case m.kind of
              CkDenseSingle   => emitDirectStore 1 fullGrid plan.evenOut plan.outFmt plan.pC.name stT
              CkGateUpGeGlu _ => emitGeGluStore  1 fullGrid plan.evenOut plan.outFmt plan.pC.name stT
  in emitLine 0 "}" stE

public export
emitTensorMmaKernel : MetalEmitConfig -> GpuKernelSpec -> IndexedGraph -> CheckedContraction ->
                      MetalState -> Either String MetalState
emitTensorMmaKernel cfg spec ig m st0 = do
  plan <- parseMetalMmaPlan cfg spec ig m
  case cfg.mmaPlan of
    PlanMetal4Coop raster =>
      let st = emitSignature spec ig False (bindRootParams spec ig st0)
      in emitMetal4CoopTensorMma raster plan st
    PlanSimdgroup raster =>
      let stPre = case m.kind of
                    CkDenseSingle   => st0
                    CkGateUpGeGlu _ => emitGeGluHelper st0
          st    = emitSignature spec ig False (bindRootParams spec ig stPre)
      in Right (emitSimdgroupMma raster plan st)
