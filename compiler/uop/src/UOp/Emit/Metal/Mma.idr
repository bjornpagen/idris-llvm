-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Dense row-major GEMM (normal, transposed, and tile-blocked-N RHS, arbitrary strides,
||| FP32/FP16/BF16 output casts, explicit opt-in BF16-via-F16 rounding on M2, fused paired
||| GateUp + GeGLU, and fused Stage-1 online vocabulary projection) on Apple Metal
||| `simdgroup_matrix` (zero-SRAM, zero-barrier register-direct WMMA with truthful FP32
||| `simdgroup_float8x8` and native FP16 `simdgroup_half8x8` accumulation governed by
||| `MmaAccumPolicy`, plus full-MMA odd-tail support) and Metal 4.0 cooperative tensors
||| (`mpp::tensor_ops::matmul2d`).
module UOp.Emit.Metal.Mma

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.Schedule.Spec
import UOp.Types

%default total

-- 1. Closed Format, Layout, and Boundary-Validated Plan Representations

||| Closed input loading & matrix fragment format. Makes M2 native `bfloat`
||| emulation unrepresentable by type; `FmtBf16ViaF16` is selected only on
||| explicit `InputViaF16` opt-in on `GpuMetalM2`.
public export
data MmaInputFmt = FmtF32 | FmtF16 | FmtBf16Widen | FmtBf16ViaF16 | FmtBf16Native

public export
Eq MmaInputFmt where
  FmtF32        == FmtF32        = True
  FmtF16        == FmtF16        = True
  FmtBf16Widen  == FmtBf16Widen  = True
  FmtBf16ViaF16 == FmtBf16ViaF16 = True
  FmtBf16Native == FmtBf16Native = True
  _             == _             = False

public export
Show MmaInputFmt where
  show FmtF32        = "f32"
  show FmtF16        = "f16"
  show FmtBf16Widen  = "bf16_widen"
  show FmtBf16ViaF16 = "bf16_via_f16"
  show FmtBf16Native = "bf16_native"

||| Closed hardware accumulator matrix format for Apple Metal `simdgroup_matrix`
||| and Metal 4 cooperative tensors. Selected strictly once at the boundary from
||| `resolveMmaAccumPolicy`:
||| - `AccF32`: `simdgroup_float8x8` (`AccExactF32`, or `AccWidenedF16ToF32`
|||   only when `fpContract.allowAccWiden` is explicitly granted).
||| - `AccF16`: `simdgroup_half8x8` (`AccExactF16`, true hardware FP16
|||   accumulation with zero FP32 widening; restricted to `FmtF16` inputs,
|||   `OutF16` output, and `KindDenseSingle`).
public export
data MmaAccFmt = AccF32 | AccF16

public export
Eq MmaAccFmt where
  AccF32 == AccF32 = True
  AccF16 == AccF16 = True
  _      == _      = False

public export
Show MmaAccFmt where
  show AccF32 = "AccF32"
  show AccF16 = "AccF16"

public export
accMatTy : MmaAccFmt -> String
accMatTy AccF32 = "simdgroup_float8x8"
accMatTy AccF16 = "simdgroup_half8x8"

public export
accElemTy : MmaAccFmt -> String
accElemTy AccF32 = "float"
accElemTy AccF16 = "half"

public export
accZeroInit : MmaAccFmt -> String
accZeroInit AccF32 = "make_filled_simdgroup_matrix<float, 8, 8>(0.0f)"
accZeroInit AccF16 = "make_filled_simdgroup_matrix<half, 8, 8>(half(0.0h))"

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

Eq MmaOutFmt where
  OutF32  == OutF32  = True
  OutF16  == OutF16  = True
  OutBF16 == OutBF16 = True
  _       == _       = False

Show MmaOutFmt where
  show OutF32  = "f32"
  show OutF16  = "f16"
  show OutBF16 = "bf16"

||| Closed dense-single epilogue store mode pairing accumulator and output
||| formats so invalid combinations (`AccF16 -> OutF32`, `AccF16 -> OutBF16`)
||| are unrepresentable downstream.
data DenseStoreMode
  = StoreDirectNative MmaOutFmt
  | StoreNarrowFromF32 MmaOutFmt Bool

denseStoreOutFmt : DenseStoreMode -> MmaOutFmt
denseStoreOutFmt (StoreDirectNative f)    = f
denseStoreOutFmt (StoreNarrowFromF32 f _) = f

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

||| Closed RHS storage layout parsed once from `CheckedContraction.rhsStorage`.
data RhsLayout = RhsNormal | RhsTransposed | RhsBlockedN Nat

record ParsedRhs where
  constructor MkParsedRhs
  layout    : RhsLayout
  strideVal : Nat
  alignedB  : Bool

||| Closed FMA contraction mode for Stage-1 online vocabulary chunk reductions.
||| Parsed once at the boundary from `CkOnlineVocabStage1`'s `chunkAllowFma`:
||| - `FormBFmaAllowed`: emits hardware `fma(a, b, c)` in `idris_formb_*_fma`.
||| - `FormBFmaForbidden`: emits separate IEEE-754 `((a) * (b) + (c))` with
|||   zero `fma(` in `idris_formb_*_plain`, guarded separately so FMA and
|||   non-FMA Stage-1 kernels in one Metal module never collide.
data FormBFmaMode = FormBFmaAllowed | FormBFmaForbidden

formBFmaModeOf : Bool -> FormBFmaMode
formBFmaModeOf True  = FormBFmaAllowed
formBFmaModeOf False = FormBFmaForbidden

formBMulAdd : FormBFmaMode -> String -> String -> String -> String
formBMulAdd FormBFmaAllowed   a b c = "fma(" ++ a ++ ", " ++ b ++ ", " ++ c ++ ")"
formBMulAdd FormBFmaForbidden a b c = "((" ++ a ++ ") * (" ++ b ++ ") + (" ++ c ++ "))"

formBTag : FormBFmaMode -> String
formBTag FormBFmaAllowed   = "fma"
formBTag FormBFmaForbidden = "plain"

formBGuardMacro : FormBFmaMode -> String
formBGuardMacro FormBFmaAllowed   = "IDRIS_FORMB_ONLINE_FMA_DEFINED"
formBGuardMacro FormBFmaForbidden = "IDRIS_FORMB_ONLINE_PLAIN_DEFINED"

||| Boundary-validated parameters for fused Stage-1 online vocabulary projection.
record OnlineVocabStage1Plan where
  constructor MkOnlineVocabStage1Plan
  numChunks  : Nat
  chunkCols  : Nat
  fmaMode    : FormBFmaMode
  pInvTemp   : GpuKernelParam
  pSoftcap   : GpuKernelParam
  pMask      : Maybe GpuKernelParam
  pPartMax   : GpuKernelParam
  pPartSum   : GpuKernelParam
  pPartW     : GpuKernelParam
  pPartArgmx : GpuKernelParam

||| Closed execution-kind plan parsed once at the boundary so downstream emitters
||| carry only the validated fields legal for each contraction kind.
data MmaKindPlan
  = KindDenseSingle DenseStoreMode
  | KindGateUpGeGlu Nat MmaOutFmt Bool
  | KindOnlineVocabStage1 OnlineVocabStage1Plan

outFmtOf : MmaKindPlan -> MmaOutFmt
outFmtOf (KindDenseSingle sm)      = denseStoreOutFmt sm
outFmtOf (KindGateUpGeGlu _ f _)   = f
outFmtOf (KindOnlineVocabStage1 _) = OutF32

||| One RHS slice paired with its accumulator array name and N-axis element offset.
||| Single GEMM and Stage-1 online vocab carry `[("acc", 0)]`; fused GateUp+GeGLU carries
||| `[("accG", 0), ("accU", upOff)]`, sharing the single `mA[TM]` load across every K-step.
record RhsSlice where
  constructor MkRhsSlice
  accName  : String
  sliceOff : Nat

rhsSlicesOf : MmaKindPlan -> List RhsSlice
rhsSlicesOf (KindDenseSingle _)          = [MkRhsSlice "acc" 0]
rhsSlicesOf (KindGateUpGeGlu upOff _ _)  = [MkRhsSlice "accG" 0, MkRhsSlice "accU" upOff]
rhsSlicesOf (KindOnlineVocabStage1 _)    = [MkRhsSlice "acc" 0]

||| Boundary-validated Metal MMA plan parsed once from `CheckedContraction`.
||| All buffer slots, element formats, accumulator precision policy, layout,
||| strides, rounding, and alignment predicates are verified here so downstream
||| emitters never re-check or compare type strings.
record MetalMmaPlanInfo where
  constructor MkMetalMmaPlanInfo
  contr       : CheckedContraction
  pA          : GpuKernelParam
  pB          : GpuKernelParam
  pC          : GpuKernelParam
  inFmt       : MmaInputFmt
  accumPolicy : MmaAccumPolicy
  accFmt      : MmaAccFmt
  rhsLay      : RhsLayout
  rhsStride   : Nat
  alignedA    : Bool
  alignedB    : Bool
  kindPlan    : MmaKindPlan

require : Bool -> String -> Either String ()
require True  _   = Right ()
require False msg = Left msg

parseInputFmt : MetalTier -> MmaInputRounding -> Ty -> Ty -> Either String MmaInputFmt
parseInputFmt _          InputExact  TF32  TF32  = Right FmtF32
parseInputFmt _          InputExact  TF16  TF16  = Right FmtF16
parseInputFmt GpuMetalM2 InputExact  TBF16 TBF16 = Right FmtBf16Widen
parseInputFmt GpuMetalM2 InputViaF16 TBF16 TBF16 = Right FmtBf16ViaF16
parseInputFmt GpuMetalM6 InputExact  TBF16 TBF16 = Right FmtBf16Native
parseInputFmt GpuMetalM6 InputViaF16 TBF16 TBF16 =
  Left "Metal M6 native bfloat MMA refuses explicit InputViaF16 narrowing"
parseInputFmt _          InputViaF16 aEl   bEl   =
  Left ("InputViaF16 rounding is only valid for BF16xBF16 Metal MMA inputs (got "
        ++ show aEl ++ " x " ++ show bEl ++ ")")
parseInputFmt _          InputExact  aEl   bEl   =
  Left ("unsupported Metal MMA input element types: " ++ show aEl ++ " x " ++ show bEl)

parseOutFmt : Ty -> Either String MmaOutFmt
parseOutFmt TF32  = Right OutF32
parseOutFmt TF16  = Right OutF16
parseOutFmt TBF16 = Right OutBF16
parseOutFmt ty    = Left ("unsupported Metal MMA output element type: " ++ show ty)

parseAccumPolicy : Ty -> FpContract -> Either String (MmaAccumPolicy, MmaAccFmt)
parseAccumPolicy accTy fp =
  case resolveMmaAccumPolicy accTy fp of
    Nothing                 =>
      Left ("Metal MMA unsupported accumulation element type: " ++ show accTy)
    Just AccExactF32        => Right (AccExactF32, AccF32)
    Just AccWidenedF16ToF32 =>
      if fp.allowAccWiden
        then Right (AccWidenedF16ToF32, AccF32)
        else Left "Metal MMA AccWidenedF16ToF32 requires explicit fpContract.allowAccWiden"
    Just AccExactF16        => Right (AccExactF16, AccF16)

parseDenseStoreMode : MmaAccFmt -> MmaOutFmt -> Bool -> Either String DenseStoreMode
parseDenseStoreMode AccF32 OutF32  _       = Right (StoreDirectNative OutF32)
parseDenseStoreMode AccF32 OutF16  evenOut = Right (StoreNarrowFromF32 OutF16 evenOut)
parseDenseStoreMode AccF32 OutBF16 evenOut = Right (StoreNarrowFromF32 OutBF16 evenOut)
parseDenseStoreMode AccF16 OutF16  _       = Right (StoreDirectNative OutF16)
parseDenseStoreMode AccF16 outFmt  _       =
  Left ("Metal MMA AccExactF16 requires OutF16 output (got " ++ show outFmt
        ++ "); never silently widens to FP32")

epilogueMatchesKind : CheckedContractionKind -> ContractionEpilogue -> Bool
epilogueMatchesKind CkDenseSingle                         CEpiNone                           = True
epilogueMatchesKind (CkGateUpGeGlu _)                     CEpiGeGluHalf                      = True
epilogueMatchesKind (CkOnlineVocabStage1 _ _ _ _ _ _ _ _ _) (CEpiSoftcapOnlineVocab _ _ _ _ _) = True
epilogueMatchesKind _                                     _                                  = False

rhsRequiredStride : Bool -> CheckedContraction -> Nat
rhsRequiredStride True  m = m.inner
rhsRequiredStride False m =
  case m.kind of
    CkDenseSingle                       => m.cols
    CkGateUpGeGlu upOf                  => upOf + m.cols
    CkOnlineVocabStage1 _ _ _ _ _ _ _ _ _ => m.cols

parseRhsLayout : ContractionSchedule -> CheckedContraction -> Either String ParsedRhs
parseRhsLayout tc m =
  case m.rhsStorage of
    CheckedRhsStrided trans ldB => do
      require (trans == reprIsTransposed m.desc.rhs.repr)
        "Metal MMA RHS storage transpose flag contradicts operand descriptor"
      require (ldB >= rhsRequiredStride trans m)
        "Metal MMA RHS stride must cover matrix extent"
      let lay   = if trans then RhsTransposed else RhsNormal
          upAln = case m.kind of
                    CkGateUpGeGlu upOf => natMod upOf 2 == 0
                    _                  => True
          alnB  = not trans && natMod ldB 2 == 0 && upAln
      Right (MkParsedRhs lay ldB alnB)
    CheckedRhsBlockedN bn => do
      require (bn > 0 && bn == tc.tileN)
        "Metal MMA blocked-N RHS requires positive block width equal to tileN"
      require (case m.kind of
                 CkGateUpGeGlu upOf => natMod upOf bn == 0
                 _                  => True)
        "Metal MMA blocked-N RHS requires GateUp slice offset to be a multiple of block width"
      Right (MkParsedRhs (RhsBlockedN bn) bn True)

isValidMaskElem : Ty -> Bool
isValidMaskElem (TInt W8 Unsigned) = True
isValidMaskElem (TInt W32 Signed)  = True
isValidMaskElem _                  = False

parseRwArrayParam : GpuKernelSpec -> Nat -> Ty -> String -> Either String GpuKernelParam
parseRwArrayParam spec slot expectedTy label = do
  p <- paramAt spec slot
  require (isArrayTy p.ty && p.access == ParamReadWrite)
    ("Metal MMA " ++ label ++ " must be a read_write device array")
  require (arrayElemTy p.ty == expectedTy)
    ("Metal MMA " ++ label ++ " element type mismatch: expected " ++ show expectedTy ++ ", got " ++ show (arrayElemTy p.ty))
  Right p

parseScalarF32Param : GpuKernelSpec -> Nat -> String -> Either String GpuKernelParam
parseScalarF32Param spec slot label = do
  p <- paramAt spec slot
  require (not (isArrayTy p.ty) && p.ty == TF32)
    ("Metal MMA " ++ label ++ " must be a scalar TF32 parameter")
  Right p

parseOptionalMaskParam : GpuKernelSpec -> Maybe Nat -> Either String (Maybe GpuKernelParam)
parseOptionalMaskParam _    Nothing     = Right Nothing
parseOptionalMaskParam spec (Just slot) = do
  p <- paramAt spec slot
  require (isArrayTy p.ty && p.access == ParamReadOnly && isValidMaskElem (arrayElemTy p.ty))
    "Metal MMA online vocab mask must be a read_only uchar or int device array"
  Right (Just p)

parseKindPlan : GpuKernelSpec -> ContractionSchedule -> CheckedContraction -> GpuKernelParam -> Ty ->
                MmaAccFmt -> Either String MmaKindPlan
parseKindPlan spec tc m pC cEl accFmt =
  let aIdx = m.desc.lhs.bufSlot
      bIdx = m.desc.rhs.bufSlot
      cIdx = m.desc.outBufSlot
  in case m.kind of
       CkDenseSingle => do
         require (m.outStride >= m.cols) "Metal MMA output stride must cover matrix columns"
         outFmt    <- parseOutFmt cEl
         storeMode <- parseDenseStoreMode accFmt outFmt (natMod m.outStride 2 == 0)
         Right (KindDenseSingle storeMode)
       CkGateUpGeGlu upOff => do
         require (accFmt == AccF32)
           "Metal MMA AccExactF16 is only supported for dense single contractions (GateUp+GeGLU requires FP32 accumulation)"
         require (m.outStride >= m.cols) "Metal MMA output stride must cover matrix columns"
         outFmt <- parseOutFmt cEl
         Right (KindGateUpGeGlu upOff outFmt (natMod m.outStride 2 == 0))
       CkOnlineVocabStage1 numChunks chunkCols invTempSlot softcapSlot maskSlot partSumSlot partWSlot partArgmaxSlot chunkAllowFma => do
         require (accFmt == AccF32)
           "Metal MMA AccExactF16 is only supported for dense single contractions (online vocab stage-1 requires FP32 accumulation)"
         require (numChunks > 0 && chunkCols > 0 && m.outStride == numChunks)
           "Metal online vocab stage-1 requires positive chunks and one output per chunk"
         require (m.cols <= 2147483647) "Metal online vocab stage-1 requires dim_n <= INT32_MAX"
         require (tc.tileM == 64 && tc.tileN == 64 && tc.sgM == 2 && tc.sgN == 2)
           "Metal online vocab stage-1 requires 64x64 tile with 2x2 simdgroups"
         require (cEl == TF32) "Metal online vocab stage-1 partMax must be TF32"
         pSum   <- parseRwArrayParam spec partSumSlot TF32 "partSum"
         pW     <- parseRwArrayParam spec partWSlot TF32 "partW"
         pArgmx <- parseRwArrayParam spec partArgmaxSlot (TInt W32 Signed) "partArgmax"
         pInvT  <- parseScalarF32Param spec invTempSlot "invTemp"
         pScap  <- parseScalarF32Param spec softcapSlot "softcap"
         pMask  <- parseOptionalMaskParam spec maskSlot
         require (cIdx /= partSumSlot && cIdx /= partWSlot && cIdx /= partArgmaxSlot
                  && partSumSlot /= partWSlot && partSumSlot /= partArgmaxSlot && partWSlot /= partArgmaxSlot)
           "Metal online vocab stage-1 output buffers must be distinct"
         let inSlots  = aIdx :: bIdx :: maybe [] (\ms => [ms]) maskSlot
             outSlots = [cIdx, partSumSlot, partWSlot, partArgmaxSlot]
         require (all (\o => not (elem o inSlots)) outSlots)
           "Metal online vocab stage-1 output buffers cannot alias input buffers"
         Right (KindOnlineVocabStage1 (MkOnlineVocabStage1Plan numChunks chunkCols (formBFmaModeOf chunkAllowFma) pInvT pScap pMask pC pSum pW pArgmx))

parseMetalMmaPlan : MetalEmitConfig -> GpuKernelSpec -> IndexedGraph -> CheckedContraction ->
                    Either String MetalMmaPlanInfo
parseMetalMmaPlan cfg spec ig m = do
  let tc   = m.sched
      aIdx = m.desc.lhs.bufSlot
      bIdx = m.desc.rhs.bufSlot
      cIdx = m.desc.outBufSlot
  require (tc.tileKind == TileSimdgroupMma) "Metal MMA requires TileSimdgroupMma"
  require (fpContractAllowsMma m.desc.fpContract)
    ("Metal MMA requires both allowFma and allowReassoc (got "
     ++ fpContractName m.desc.fpContract ++ ")")
  require (epilogueMatchesKind m.kind m.desc.epilogue) "Metal MMA contraction kind does not match epilogue"
  require (m.desc.lhs.addr == AddrDirect && m.desc.rhs.addr == AddrDirect) "Metal MMA requires AddrDirect operands"
  require (not (reprIsTransposed m.desc.lhs.repr)) "Metal MMA does not support transposed LHS operand"
  (accumPolicy, accFmt) <- parseAccumPolicy m.desc.accTy m.desc.fpContract
  require (tc.tileM > 0 && tc.tileN > 0 && tc.tileK > 0 && tc.sgM > 0 && tc.sgN > 0)
    "Metal MMA requires positive tile and simdgroup dimensions"
  require (tc.tileM >= tc.sgM * 8 && natMod tc.tileM (tc.sgM * 8) == 0
           && tc.tileN >= tc.sgN * 8 && natMod tc.tileN (tc.sgN * 8) == 0
           && natMod tc.tileK 8 == 0)
    "Metal MMA tile dimensions must be positive multiples of 8x8 simdgroup tiles"
  require (m.rows > 0 && m.cols > 0 && m.inner > 0) "Metal MMA requires positive matrix extents"
  -- Every lane computes its tile coordinates before the boundary predicate.
  require (alignUpNat m.rows tc.tileM <= maxGpuUint32 &&
           alignUpNat m.cols tc.tileN <= maxGpuUint32)
    "Metal MMA padded row and column coordinates must fit uint"
  require (m.lhsStride >= m.inner) "Metal MMA LHS stride must cover inner dimension"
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
  inFmt    <- parseInputFmt cfg.tier m.inputRounding aEl bEl
  require (accFmt /= AccF16 || inFmt == FmtF16)
    ("Metal MMA AccExactF16 requires FP16 inputs (got " ++ show inFmt
     ++ "); never silently widens to FP32")
  rhsInfo  <- parseRhsLayout tc m
  kindPlan <- parseKindPlan spec tc m pC cEl accFmt
  let alignedA = natMod m.lhsStride 2 == 0
  Right (MkMetalMmaPlanInfo m pA pB pC inFmt accumPolicy accFmt rhsInfo.layout rhsInfo.strideVal alignedA rhsInfo.alignedB kindPlan)

-- 2. Format Helpers, Coordinates, and Inline Activation / Online Form-B Helpers

fmtFragTy : MmaInputFmt -> String
fmtFragTy FmtF32        = "float"
fmtFragTy FmtF16        = "half"
fmtFragTy FmtBf16Widen  = "float"
fmtFragTy FmtBf16ViaF16 = "half"
fmtFragTy FmtBf16Native = "bfloat"

fmtMatIn : MmaInputFmt -> String
fmtMatIn FmtF32        = "simdgroup_float8x8"
fmtMatIn FmtF16        = "simdgroup_half8x8"
fmtMatIn FmtBf16Widen  = "simdgroup_float8x8"
fmtMatIn FmtBf16ViaF16 = "simdgroup_half8x8"
fmtMatIn FmtBf16Native = "simdgroup_bfloat8x8"

fmtZeroLit : MmaInputFmt -> String
fmtZeroLit FmtF32        = "0.0f"
fmtZeroLit FmtF16        = "half(0.0h)"
fmtZeroLit FmtBf16Widen  = "0.0f"
fmtZeroLit FmtBf16ViaF16 = "half(0.0h)"
fmtZeroLit FmtBf16Native = "bfloat(0.0f)"

isDirectHwFmt : MmaInputFmt -> Bool
isDirectHwFmt FmtF32        = True
isDirectHwFmt FmtF16        = True
isDirectHwFmt FmtBf16Native = True
isDirectHwFmt FmtBf16Widen  = False
isDirectHwFmt FmtBf16ViaF16 = False

matrixDims : MetalMmaPlanInfo -> String
matrixDims plan =
  let m = plan.contr
  in "constexpr uint dim_m = " ++ show m.rows
     ++ "u, dim_n = " ++ show m.cols
     ++ "u; constexpr ulong dim_k = " ++ show m.inner
     ++ "ul, ld_a = " ++ show m.lhsStride
     ++ "ul, ld_b = " ++ show plan.rhsStride
     ++ "ul, ld_c = " ++ show m.outStride ++ "ul;"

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

argmaxIdentity : String
argmaxIdentity = mslIdentity DomainMax (TInt W32 Signed)

||| An empty part has zero mass and the signed minimum reduction's identity.
||| A valid negative infinity participates in argmax and gives NaN weight.
||| Finalize infinite winners only after all parts have merged, since a finite
||| winner can still replace a negative infinity. Parameterized by `FormBFmaMode`
||| so `FormBFmaForbidden` emits plain `((a) * (b) + (c))` with zero `fma(`
||| and separate include guards prevent collisions when FMA and non-FMA Stage-1
||| kernels appear in the same Metal module.
emitFormBOnlineHelpers : FormBFmaMode -> MetalState -> MetalState
emitFormBOnlineHelpers fma =
  let tag     = formBTag fma
      guard   = formBGuardMacro fma
      pushFn  = "idris_formb_push_" ++ tag
      mergeFn = "idris_formb_merge_" ++ tag
  in emitLines 0
       [ "#ifndef IDRIS_SOFTCAP_F32_DEFINED"
       , "#define IDRIS_SOFTCAP_F32_DEFINED"
       , "static inline float idris_softcap_f32(float z, float softcap) {"
       , "  const float sc_arg = z / softcap;"
       , "  const float two_a = 2.0f * sc_arg;"
       , "  const bool pos = (0.0f <= sc_arg);"
       , "  const float ex = exp(pos ? -two_a : two_a);"
       , "  const float th = (1.0f - ex) / (1.0f + ex);"
       , "  return softcap * (pos ? th : -th);"
       , "}"
       , "#endif"
       , "#ifndef " ++ guard
       , "#define " ++ guard
       , "static inline void " ++ pushFn ++ "(thread float& m, thread float& d, thread float& w, thread int& idx, float z, int c) {"
       , "  if (z == -INFINITY) { w = NAN; }"
       , "  if (d <= 0.0f) {"
       , "    if (isnan(z)) { m = NAN; d = NAN; w = NAN; idx = " ++ argmaxIdentity ++ "; return; }"
       , "    m = z; d = 1.0f; idx = c;"
       , "  } else if (z > m) {"
       , "    const float dm = z - m;"
       , "    const float sc = exp(-dm);"
       , "    if (!isnan(w)) w = (sc > 0.0f) ? (" ++ formBMulAdd fma "d" "dm" "w" ++ " * sc) : 0.0f;"
       , "    d = (sc > 0.0f) ? " ++ formBMulAdd fma "d" "sc" "1.0f" ++ " : 1.0f;"
       , "    m = z;"
       , "    idx = c;"
       , "  } else if (z == m) {"
       , "    d += 1.0f;"
       , "    idx = min(idx, c);"
       , "  } else if (z < m) {"
       , "    const float dz = m - z;"
       , "    const float ex = exp(-dz);"
       , "    if (ex > 0.0f) {"
       , "      w = " ++ formBMulAdd fma "ex" "dz" "w" ++ ";"
       , "      d += ex;"
       , "    }"
       , "  } else {"
       , "    m = NAN; d = NAN; w = NAN; idx = " ++ argmaxIdentity ++ ";"
       , "  }"
       , "}"
       , "static inline void " ++ mergeFn ++ "("
       , "    float ma, float da, float wa, int ia,"
       , "    float mb, float db, float wb, int ib,"
       , "    thread float& out_m, thread float& out_d, thread float& out_w, thread int& out_i) {"
       , "  if (isnan(da) || isnan(db) || isnan(ma) || isnan(mb)) {"
       , "    out_m = NAN; out_d = NAN; out_w = NAN; out_i = " ++ argmaxIdentity ++ "; return;"
       , "  }"
       , "  if (da <= 0.0f) { out_m = mb; out_d = db; out_w = wb; out_i = ib; return; }"
       , "  if (db <= 0.0f) { out_m = ma; out_d = da; out_w = wa; out_i = ia; return; }"
       , "  if (ma > mb) {"
       , "    const float dmb = ma - mb;"
       , "    const float scb = exp(-dmb);"
       , "    out_m = ma;"
       , "    out_d = (scb > 0.0f) ? " ++ formBMulAdd fma "db" "scb" "da" ++ " : da;"
       , "    out_w = (scb > 0.0f) ? " ++ formBMulAdd fma (formBMulAdd fma "db" "dmb" "wb") "scb" "wa" ++ " : wa;"
       , "    out_i = ia;"
       , "  } else if (mb > ma) {"
       , "    const float dma = mb - ma;"
       , "    const float sca = exp(-dma);"
       , "    out_m = mb;"
       , "    out_d = (sca > 0.0f) ? " ++ formBMulAdd fma "da" "sca" "db" ++ " : db;"
       , "    out_w = (sca > 0.0f) ? " ++ formBMulAdd fma (formBMulAdd fma "da" "dma" "wa") "sca" "wb" ++ " : wb;"
       , "    out_i = ib;"
       , "  } else {"
       , "    out_m = ma;"
       , "    out_d = da + db;"
       , "    out_w = wa + wb;"
       , "    out_i = min(ia, ib);"
       , "  }"
       , "  if (isnan(wa) || isnan(wb)) out_w = NAN;"
       , "}"
       , "#endif"
       ]

emitTileCoords : Nat -> TileRasterOrder -> String -> String -> MetalState -> MetalState
emitTileCoords ind RasterLinear bmE bnE =
  emitLine ind ("const uint row_base = tgid2.y * " ++ bmE ++ ", col_base = tgid2.x * " ++ bnE ++ ";")
emitTileCoords ind (RasterSerpentineM bandM1) bmE bnE =
  let gS = show (S bandM1) ++ "u"
  in emitLines ind
       [ "const uint num_m = 1u + (dim_m - 1u) / " ++ bmE ++ ", num_n = 1u + (dim_n - 1u) / " ++ bnE ++ ";"
       , "uint tile_m = tgid2.y, tile_n = tgid2.x;"
       , "if (num_m > 1u && num_n > 1u) {"
       , "  const uint grp = tgid2.y / " ++ gS ++ ", fm = grp * " ++ gS ++ ", gm = min(num_m - fm, " ++ gS ++ ");"
       , "  const ulong ig = ulong(tgid2.y - fm) * num_n + tgid2.x;"
       , "  tile_m = fm + uint(ig % gm); tile_n = uint(ig / gm);"
       , "  if (grp & 1u) tile_n = (num_n - 1u) - tile_n;"
       , "}"
       , "const uint row_base = tile_m * " ++ bmE ++ ", col_base = tile_n * " ++ bnE ++ ";"
       ]

-- 3. Metal 4.0 Cooperative Tensor (`mpp::tensor_ops::matmul2d`) Emitter

metal4RhsSpec : RhsLayout -> CheckedContraction -> Either String (Nat, String, String, String)
metal4RhsSpec RhsNormal m =
  Right (m.cols, "dextents<int32_t, 2>(int32_t(dim_n), int32_t(dim_k))", "tB.slice(int32_t(col_base), 0)", "false")
metal4RhsSpec RhsTransposed m =
  Right (m.inner, "dextents<int32_t, 2>(int32_t(dim_k), int32_t(dim_n))", "tB.slice(0, int32_t(col_base))", "true")
metal4RhsSpec (RhsBlockedN bn) _ =
  Left ("Metal 4 cooperative tensor matmul2d does not support blocked-N RHS layout (bn=" ++ show bn ++ ")")

emitMetal4CoopTensorMma : TileRasterOrder -> MetalMmaPlanInfo -> MetalState -> Either String MetalState
emitMetal4CoopTensorMma raster plan st2 = do
  let m  = plan.contr
      tc = m.sched
  outFmt <- case plan.kindPlan of
              KindDenseSingle sm => Right (denseStoreOutFmt sm)
              _ => Left "Metal 4 cooperative tensor matmul2d only supports dense single contractions"
  (expLdB, tBExt, sBSlice, trRight) <- metal4RhsSpec plan.rhsLay m
  require (max m.rows (max m.cols m.inner) <= 2147483647)
    "Metal 4 cooperative tensor extents must fit int32_t"
  require (m.lhsStride == m.inner && plan.rhsStride == expLdB && m.outStride == m.cols)
    "Metal 4 cooperative tensor matmul2d requires tight row strides"
  require (isDirectHwFmt plan.inFmt)
    "Metal 4 cooperative tensor matmul2d requires native input buffer format (metal-m6 for bfloat)"
  let inTy  = fmtFragTy plan.inFmt
      outTy = outScalarTy outFmt
      accTy = accElemTy plan.accFmt
      st2b  = emitTileCoords 1 raster "uint(BM)" "uint(BN)"
                (emitLines 1 ["constexpr int32_t BM = " ++ show tc.tileM ++ ", BN = " ++ show tc.tileN ++ ";", matrixDims plan] st2)
  Right $ emitLine 0 "}" $ emitLines 1
    [ "if (row_base >= dim_m || col_base >= dim_n) { return; }"
    , "auto tA = tensor<device " ++ inTy ++ ", dextents<int32_t, 2>, tensor_inline>(const_cast<device " ++ inTy ++ "*>(" ++ plan.pA.name ++ "), dextents<int32_t, 2>(int32_t(dim_k), int32_t(dim_m)));"
    , "auto tB = tensor<device " ++ inTy ++ ", dextents<int32_t, 2>, tensor_inline>(const_cast<device " ++ inTy ++ "*>(" ++ plan.pB.name ++ "), " ++ tBExt ++ ");"
    , "auto tC = tensor<device " ++ outTy ++ ", dextents<int32_t, 2>, tensor_inline>(" ++ plan.pC.name ++ ", dextents<int32_t, 2>(int32_t(dim_n), int32_t(dim_m)));"
    , "constexpr auto desc = matmul2d_descriptor(BM, BN, dynamic_length_v<int>, false, " ++ trRight ++ ", false, matmul2d_descriptor::mode::multiply);"
    , "matmul2d<desc, execution_simdgroups<" ++ show (tc.sgM * tc.sgN) ++ ">> matmulOp;"
    , "auto sA = tA.slice(0, int32_t(row_base)); auto sB = " ++ sBSlice ++ "; auto sC = tC.slice(int32_t(col_base), int32_t(row_base));"
    , "auto coopC = matmulOp.get_destination_cooperative_tensor<decltype(sA), decltype(sB), " ++ accTy ++ ">();"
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
       FmtBf16ViaF16 =>
         [ "const " ++ p ++ "ushort2 _u = *(device const " ++ p ++ "ushort2*)(" ++ ptr ++ ");"
         , "const float2 _f = as_type<float2>(uint2(uint(_u.x) << 16u, uint(_u.y) << 16u));"
         , dst ++ ".thread_elements()[0] = half(_f.x); " ++ dst ++ ".thread_elements()[1] = half(_f.y);" ]
       _ =>
         let vt = p ++ fmtFragTy fmt ++ "2"
         in [ "const " ++ vt ++ " _v = *(device const " ++ vt ++ "*)(" ++ ptr ++ ");"
            , dst ++ ".thread_elements()[0] = _v.x; " ++ dst ++ ".thread_elements()[1] = _v.y;" ]

loadScalarExpr : MmaInputFmt -> String -> String
loadScalarExpr FmtBf16Widen  e = "as_type<float>(uint(as_type<ushort>(" ++ e ++ ")) << 16u)"
loadScalarExpr FmtBf16ViaF16 e = "half(as_type<float>(uint(as_type<ushort>(" ++ e ++ ")) << 16u))"
loadScalarExpr FmtF32        e = "float(" ++ e ++ ")"
loadScalarExpr FmtF16        e = "half(" ++ e ++ ")"
loadScalarExpr FmtBf16Native e = "bfloat(" ++ e ++ ")"

blockedNIdxExpr : (bn : Nat) -> (sliceOff : Nat) -> (colExpr : String) -> (krExpr : String) -> String
blockedNIdxExpr bn sliceOff colExpr krExpr =
  let bnUl = show bn ++ "ul"
      cUl  = if sliceOff == 0
               then "ulong(" ++ colExpr ++ ")"
               else "(ulong(" ++ colExpr ++ ") + " ++ show sliceOff ++ "ul)"
  in "(" ++ cUl ++ " / " ++ bnUl ++ ") * (ulong(dim_k) * " ++ bnUl ++ ") + "
     ++ krExpr ++ " * " ++ bnUl ++ " + (" ++ cUl ++ " % " ++ bnUl ++ ")"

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
        FmtBf16ViaF16 =>
          let off = if sl.sliceOff == 0
                      then "ulong(ni * 8u) * ld_b + k"
                      else "(ulong(ni * 8u) + " ++ show sl.sliceOff ++ "ul) * ld_b + k"
          in [ "mB.thread_elements()[0] = half(as_type<float>(uint(gB0[" ++ off ++ "]) << 16u));"
             , "mB.thread_elements()[1] = half(as_type<float>(uint(gB1[" ++ off ++ "]) << 16u));" ]
        _ =>
          let row = if sl.sliceOff == 0
                      then "ulong(col_base + sg_c + ni * 8u)"
                      else "(ulong(col_base + sg_c + ni * 8u) + " ++ show sl.sliceOff ++ "ul)"
          in [ "simdgroup_load(mB, " ++ plan.pB.name ++ " + " ++ row ++ " * ld_b + k, ld_b, ulong2(0), true);" ]
    RhsBlockedN bn =>
      let bnUl = show bn ++ "ul"
          ptr  = if sl.sliceOff == 0
                   then "gB + k * " ++ bnUl ++ " + ni * 8u"
                   else "gB + " ++ show (natDiv sl.sliceOff bn) ++ "ul * (ulong(dim_k) * " ++ bnUl ++ ") + k * " ++ bnUl ++ " + ni * 8u"
      in loadPairAssign plan.inFmt True "mB" ptr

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
      st4   = foldl (\s, sl => emitStreamRhsSlice (S ind) plan sl s) st3 (rhsSlicesOf plan.kindPlan)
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
        FmtBf16ViaF16 =>
          [ "device const ushort* gB0 = (device const ushort*)" ++ plan.pB.name ++ " + ulong(col_base + sg_c + l_col) * ld_b + l_row;"
          , "device const ushort* gB1 = gB0 + ld_b;" ]
        _ => []
    RhsBlockedN bn =>
      let bnU  = show bn ++ "u"
          bnUl = show bn ++ "ul"
      in [ "device const " ++ bBufTy ++ "* gB = " ++ plan.pB.name
           ++ " + ulong(col_base / " ++ bnU ++ ") * (ulong(dim_k) * " ++ bnUl
           ++ ") + ulong(l_row) * " ++ bnUl ++ " + sg_c + l_col;" ]

emitInteriorKLoop : Nat -> MetalMmaPlanInfo -> Bool -> MetalState -> MetalState
emitInteriorKLoop ind plan hasKRem st0 =
  let aBufTy = (mslTyInfo plan.pA.ty).name
      bBufTy = (mslTyInfo plan.pB.ty).name
      st1 = emitLines ind
              ([ "device const " ++ aBufTy ++ "* gA = " ++ plan.pA.name ++ " + ulong(row_base + sg_r + l_row) * ld_a + l_col;" ]
               ++ interiorRhsPtrLines plan bBufTy
               ++ [ "for (; kb + BK <= dim_k; kb += BK) {"
                  , "  #pragma clang loop unroll(full)"
                  , "  for (uint kk = 0u; kk < BK; kk += 8u) { const ulong k = kb + kk;" ]) st0
      st2 = emitLines ind ["  }", "}"] (emitStreamWmmaStep (ind + 2) plan st1)
  in if hasKRem
       then emitLine ind "}" (emitStreamWmmaStep (S ind) plan (emitLine ind "for (; kb + 8u <= dim_k; kb += 8u) { const ulong k = kb;" st2))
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
    RhsBlockedN bn =>
      ( plan.pB.name ++ "[" ++ blockedNIdxExpr bn sl.sliceOff "cB0[ni]" "kr" ++ "]"
      , plan.pB.name ++ "[" ++ blockedNIdxExpr bn sl.sliceOff "cB1[ni]" "kr" ++ "]" )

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
boundaryRhsSetup (RhsBlockedN _) _ _ =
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
               , "  const ulong k = kb; " ++ matIn ++ " mA[TM];"
               , "  #pragma clang loop unroll(full)"
               , "  for (uint mi = 0u; mi < TM; ++mi) { if (okM[mi]) {" ]) st0
      st2 = emitLines (ind + 2) (loadPairAssign plan.inFmt plan.alignedA "mA[mi]" (plan.pA.name ++ " + offA[mi] + k")) st1
      st3 = emitLines ind
              [ "  } else { mA[mi].thread_elements()[0] = " ++ zIn ++ "; mA[mi].thread_elements()[1] = " ++ zIn ++ "; } }"
              , bStepLine
              , "  #pragma clang loop unroll(full)"
              , "  for (uint ni = 0u; ni < TN; ++ni) {"
              , "    " ++ matIn ++ " mB;" ] st2
      st4 = foldl (\s, sl => emitBoundaryRhsSlice (ind + 2) plan sl s) st3 (rhsSlicesOf plan.kindPlan)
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
    RhsBlockedN bn =>
      ( plan.pB.name ++ "[" ++ blockedNIdxExpr bn sl.sliceOff "gc0" "ulong(kr)" ++ "]"
      , plan.pB.name ++ "[" ++ blockedNIdxExpr bn sl.sliceOff "gc0 + 1u" "ulong(kr)" ++ "]" )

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
                [ "{ " ++ matIn ++ " mA[TM]; const ulong k0 = kb + l_col, kr = kb + l_row;"
                , "  #pragma clang loop unroll(full)"
                , "  for (uint mi = 0u; mi < TM; ++mi) {"
                , "    const uint gr = row_base + sg_r + mi * 8u + l_row; " ++ inTy ++ " a0 = " ++ zIn ++ ", a1 = " ++ zIn ++ ";"
                , "    if (gr < dim_m) { if (k0 < dim_k) a0 = " ++ loadScalarExpr plan.inFmt (plan.pA.name ++ "[ulong(gr) * ld_a + k0]") ++ "; if (k0 + 1u < dim_k) a1 = " ++ loadScalarExpr plan.inFmt (plan.pA.name ++ "[ulong(gr) * ld_a + k0 + 1u]") ++ "; }"
                , "    mA[mi].thread_elements()[0] = a0; mA[mi].thread_elements()[1] = a1; }"
                , "  #pragma clang loop unroll(full)"
                , "  for (uint ni = 0u; ni < TN; ++ni) {"
                , "    const uint gc0 = col_base + sg_c + ni * 8u + l_col; " ++ matIn ++ " mB;" ] st0
      st2   = foldl (\s, sl => emitKTailRhsSlice (ind + 2) plan sl s) st1 (rhsSlicesOf plan.kindPlan)
  in emitLines ind ["  }", "}"] st2

emitDirectStore : Nat -> Bool -> DenseStoreMode -> String -> MetalState -> MetalState
emitDirectStore ind fullGrid storeMode cName st0 =
  let emitScalar : (String -> String) -> Nat -> MetalState -> MetalState
      emitScalar fmtVal i = emitLines i
        [ "#pragma clang loop unroll(full)"
        , "for (uint mi = 0u; mi < TM; ++mi) {"
        , "  const uint gr = row_base + sg_r + mi * 8u + l_row;"
        , "  if (gr < dim_m) {"
        , "    #pragma clang loop unroll(full)"
        , "    for (uint ni = 0u; ni < TN; ++ni) {"
        , "      const uint gc0 = col_base + sg_c + ni * 8u + l_col;"
        , "      if (gc0 < dim_n) " ++ cName ++ "[ulong(gr) * ld_c + gc0] = " ++ fmtVal "acc[mi][ni].thread_elements()[0]" ++ ";"
        , "      if (gc0 + 1u < dim_n) " ++ cName ++ "[ulong(gr) * ld_c + gc0 + 1u] = " ++ fmtVal "acc[mi][ni].thread_elements()[1]" ++ ";"
        , "    }"
        , "  }"
        , "}" ]
  in case storeMode of
       StoreDirectNative _ =>
         let emitFast : Nat -> MetalState -> MetalState
             emitFast i = emitLines i
               [ "#pragma clang loop unroll(full)"
               , "for (uint mi = 0u; mi < TM; ++mi) {"
               , "  #pragma clang loop unroll(full)"
               , "  for (uint ni = 0u; ni < TN; ++ni) simdgroup_store(acc[mi][ni], " ++ cName ++ " + ulong(row_base + sg_r + mi * 8u) * ld_c + col_base + sg_c + ni * 8u, ulong(ld_c));"
               , "}" ]
         in if fullGrid then emitFast ind st0
            else emitScalar id ind (emitLine ind "}" (emitLine (S ind) "return;" (emitFast (S ind) (emitLine ind "if (interiorSG) {" st0))))
       StoreNarrowFromF32 outFmt evenOut =>
         let outTy = outScalarTy outFmt
             ov2   = outVec2Ty outFmt
             emitFast : Nat -> MetalState -> MetalState
             emitFast i = emitLines i
               [ "device " ++ outTy ++ "* gC = " ++ cName ++ " + ulong(row_base + sg_r + l_row) * ld_c + col_base + sg_c + l_col;"
               , "#pragma clang loop unroll(full)"
               , "for (uint mi = 0u; mi < TM; ++mi) {"
               , "  #pragma clang loop unroll(full)"
               , "  for (uint ni = 0u; ni < TN; ++ni) *(device " ++ ov2 ++ "*)(gC + ulong(mi * 8u) * ld_c + ni * 8u) = " ++ ov2 ++ "(" ++ castOutExpr outFmt "acc[mi][ni].thread_elements()[0]" ++ ", " ++ castOutExpr outFmt "acc[mi][ni].thread_elements()[1]" ++ ");"
               , "}" ]
         in if fullGrid && evenOut then emitFast ind st0
            else if evenOut then
              emitScalar (castOutExpr outFmt) ind (emitLine ind "}" (emitLine (S ind) "return;" (emitFast (S ind) (emitLine ind "if (interiorSG) {" st0))))
            else emitScalar (castOutExpr outFmt) ind st0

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

emitAccInit : Nat -> MmaAccFmt -> List RhsSlice -> MetalState -> MetalState
emitAccInit ind accFmt slices st0 =
  let matTy = accMatTy accFmt
      zInit = accZeroInit accFmt
      decls = map (\sl => matTy ++ " " ++ sl.accName ++ "[TM][TN];") slices
      fills = map (\sl => "    " ++ sl.accName ++ "[mi][ni] = " ++ zInit ++ ";") slices
  in emitLines ind
       (decls ++
        [ "#pragma clang loop unroll(full)"
        , "for (uint mi = 0u; mi < TM; ++mi) {"
        , "  #pragma clang loop unroll(full)"
        , "  for (uint ni = 0u; ni < TN; ++ni) {" ]
        ++ fills ++
        [ "  }"
        , "}" ]) st0

data SimdgroupEpilogue
  = DenseEpi DenseStoreMode
  | GeGluEpi MmaOutFmt Bool

-- Interior and boundary pointer bases require a complete eight-lane K tile.
-- A shorter reduction can only use the predicated scalar tail.
emitKTraversal : Nat -> MetalMmaPlanInfo -> Bool -> MetalState -> MetalState
emitKTraversal ind plan fullGrid st0 =
  let m = plan.contr
      hasKRem = natMod m.inner m.sched.tileK >= 8
      init = emitLine ind "ulong kb = 0ul;" (emitAccInit ind plan.accFmt (rhsSlicesOf plan.kindPlan) st0)
      -- Stores need the same coverage decision even for a tail-only product.
      st = if fullGrid then init else
             emitLine ind "const bool interiorSG = row_base + sg_r + TM * 8u <= dim_m && col_base + sg_c + TN * 8u <= dim_n;" init
      tiles = if m.inner < 8 then st
              else if fullGrid then emitInteriorKLoop ind plan hasKRem st
              else
                let sA = emitLine ind "if (interiorSG) {" st
                    sB = emitInteriorKLoop (S ind) plan hasKRem sA
                in emitLine ind "}" (emitBoundaryKLoop (S ind) plan (emitLine ind "} else {" sB))
  in if natMod m.inner 8 == 0 then tiles else emitKTailStep ind plan tiles

emitSimdgroupMma : TileRasterOrder -> MetalMmaPlanInfo -> SimdgroupEpilogue -> MetalState -> MetalState
emitSimdgroupMma raster plan epi st1 =
  let m        = plan.contr
      tc       = m.sched
      fullGrid = natMod m.rows tc.tileM == 0 && natMod m.cols tc.tileN == 0
      st2 = emitLines 1
              [ "constexpr uint BM = " ++ show tc.tileM ++ "u, BN = " ++ show tc.tileN ++ "u, BK = " ++ show tc.tileK ++ "u;"
              , "constexpr uint SGM = " ++ show tc.sgM ++ "u, SGN = " ++ show tc.sgN ++ "u;"
              , matrixDims plan ] st1
      st3a = emitLines 1
               [ "if (row_base >= dim_m || col_base >= dim_n) { return; }"
               , "constexpr uint TM = (BM / SGM) / 8u, TN = (BN / SGN) / 8u;"
               , "const uint sg_r = (simd_id / SGN) * (TM * 8u), sg_c = (simd_id % SGN) * (TN * 8u);"
               , "const uint l_row = ((simd_lane >> 1u) & 3u) + ((simd_lane >> 4u) << 2u), l_col = ((simd_lane & 1u) << 1u) + (((simd_lane >> 3u) & 1u) << 2u);"
               ] (emitTileCoords 1 raster "BM" "BN" st2)
      stT = emitKTraversal 1 plan fullGrid st3a
      stE = case epi of
              DenseEpi storeMode      => emitDirectStore 1 fullGrid storeMode plan.pC.name stT
              GeGluEpi outFmt evenOut => emitGeGluStore  1 fullGrid evenOut outFmt plan.pC.name stT
  in emitLine 0 "}" stE

-- 5. Fused Stage-1 Tiled Online Vocabulary Projection Emitter
--    Adjacent chunks can share a physical tile. Only columns in the source
--    chunk contribute to its four partial outputs.

emitVocabPushElem : Nat -> FormBFmaMode -> Maybe GpuKernelParam -> String -> String -> MetalState -> MetalState
emitVocabPushElem ind fma pMask gcVar elemIdx st0 =
  let pushFn = "idris_formb_push_" ++ formBTag fma
      body =
        [ "float _z = acc[mi][ni].thread_elements()[" ++ elemIdx ++ "] * _inv_temp;"
        , "if (_has_softcap) { _z = idris_softcap_f32(_z, _softcap); }"
        , pushFn ++ "(rm[mi], rd[mi], rw[mi], ri[mi], _z, int(" ++ gcVar ++ "));" ]
      cond = gcVar ++ " >= chunk_lo && " ++ gcVar ++ " < chunk_hi" ++
             maybe "" (\pm => " && " ++ pm.name ++ "[" ++ gcVar ++ "] != 0") pMask
  in emitLine ind "}" (emitLines (S ind) body (emitLine ind ("if (" ++ cond ++ ") {") st0))

emitVocabAccPush : Nat -> FormBFmaMode -> Bool -> Maybe GpuKernelParam -> MetalState -> MetalState
emitVocabAccPush ind fma fullGrid pMask st0 =
  let innerNi : Nat -> MetalState -> MetalState
      innerNi i s0 =
        let s1 = emitLines i
                   [ "#pragma clang loop unroll(full)"
                   , "for (uint ni = 0u; ni < TN; ++ni) {"
                   , "  const uint gc0 = col_base + sg_c + ni * 8u + l_col;"
                   , "  const uint gc1 = gc0 + 1u;" ] s0
            s2 = emitVocabPushElem (S i) fma pMask "gc0" "0" s1
            s3 = emitVocabPushElem (S i) fma pMask "gc1" "1" s2
        in emitLine i "}" s3
  in if fullGrid then
       let s1 = emitLines ind
                  [ "#pragma clang loop unroll(full)"
                  , "for (uint mi = 0u; mi < TM; ++mi) {" ] st0
       in emitLine ind "}" (innerNi (S ind) s1)
     else
       let s1 = emitLines ind
                  [ "#pragma clang loop unroll(full)"
                  , "for (uint mi = 0u; mi < TM; ++mi) {"
                  , "  const uint gr = row_base + sg_r + mi * 8u + l_row;"
                  , "  if (gr < dim_m) {" ] st0
       in emitLines ind ["  }", "}"] (innerNi (ind + 2) s1)

emitOnlineVocabStage1Mma : MetalMmaPlanInfo -> OnlineVocabStage1Plan -> MetalState -> MetalState
emitOnlineVocabStage1Mma plan vp st1 =
  let m        = plan.contr
      tc       = m.sched
      mergeFn  = "idris_formb_merge_" ++ formBTag vp.fmaMode
      fullGrid = natMod m.rows tc.tileM == 0 && natMod m.cols tc.tileN == 0
      st2 = emitLines 1
              [ "constexpr uint BM = " ++ show tc.tileM ++ "u, BN = " ++ show tc.tileN ++ "u, BK = " ++ show tc.tileK ++ "u;"
              , "constexpr uint SGM = " ++ show tc.sgM ++ "u, SGN = " ++ show tc.sgN ++ "u, NUM_CHUNKS = " ++ show vp.numChunks ++ "u;"
              , matrixDims plan
              , "threadgroup float _sm[BM][SGN], _sd[BM][SGN], _sw[BM][SGN];"
              , "threadgroup int _si[BM][SGN];"
              , "const uint row_base = tgid2.y * BM;"
              , "const uint chunk = tgid2.x;"
              , "if (row_base >= dim_m || chunk >= NUM_CHUNKS) { return; }"
              , "constexpr uint TM = (BM / SGM) / 8u, TN = (BN / SGN) / 8u;"
              , "const uint sg_id_m = simd_id / SGN, sg_id_n = simd_id % SGN;"
              , "const uint sg_r = sg_id_m * (TM * 8u), sg_c = sg_id_n * (TN * 8u);"
              , "const uint l_row = ((simd_lane >> 1u) & 3u) + ((simd_lane >> 4u) << 2u), l_col = ((simd_lane & 1u) << 1u) + (((simd_lane >> 3u) & 1u) << 2u);"
              , "const float _inv_temp = " ++ vp.pInvTemp.name ++ ";"
              , "const float _softcap = " ++ vp.pSoftcap.name ++ ";"
              , "const bool _has_softcap = (_softcap > 0.0f);"
              , "constexpr ulong CHUNK_COLS = " ++ show vp.chunkCols ++ "ul;"
              , "const ulong chunk_lo = ulong(chunk) * CHUNK_COLS;"
              , "const ulong chunk_hi = min(ulong(dim_n), chunk_lo + CHUNK_COLS);"
              , "float rm[TM], rd[TM], rw[TM];"
              , "int ri[TM];"
              , "#pragma clang loop unroll(full)"
              , "for (uint mi = 0u; mi < TM; ++mi) { rm[mi] = -INFINITY; rd[mi] = 0.0f; rw[mi] = 0.0f; ri[mi] = " ++ argmaxIdentity ++ "; }"
              , "for (ulong col = (chunk_lo / BN) * BN; chunk_lo < chunk_hi && col < chunk_hi; col += BN) {"
              , "  const uint col_base = uint(col);" ] st1
      stT = emitKTraversal 2 plan fullGrid st2
      stP = emitLine 1 "}" (emitVocabAccPush 2 vp.fmaMode fullGrid vp.pMask stT)
      stR = emitLines 1
              [ "#pragma clang loop unroll(full)"
              , "for (uint mi = 0u; mi < TM; ++mi) {"
              , "  float m0 = rm[mi], d0 = rd[mi], w0 = rw[mi];"
              , "  int i0 = ri[mi];"
              , "  {"
              , "    const float m1 = simd_shuffle_xor(m0, ushort(1u));"
              , "    const float d1 = simd_shuffle_xor(d0, ushort(1u));"
              , "    const float w1 = simd_shuffle_xor(w0, ushort(1u));"
              , "    const int i1 = simd_shuffle_xor(i0, ushort(1u));"
              , "    " ++ mergeFn ++ "(m0, d0, w0, i0, m1, d1, w1, i1, m0, d0, w0, i0);"
              , "  }"
              , "  {"
              , "    const float m1 = simd_shuffle_xor(m0, ushort(8u));"
              , "    const float d1 = simd_shuffle_xor(d0, ushort(8u));"
              , "    const float w1 = simd_shuffle_xor(w0, ushort(8u));"
              , "    const int i1 = simd_shuffle_xor(i0, ushort(8u));"
              , "    " ++ mergeFn ++ "(m0, d0, w0, i0, m1, d1, w1, i1, m0, d0, w0, i0);"
              , "  }"
              , "  if ((simd_lane & 9u) == 0u) {"
              , "    const uint lr = sg_r + mi * 8u + l_row;"
              , "    _sm[lr][sg_id_n] = m0;"
              , "    _sd[lr][sg_id_n] = d0;"
              , "    _sw[lr][sg_id_n] = w0;"
              , "    _si[lr][sg_id_n] = i0;"
              , "  }"
              , "}"
              , "threadgroup_barrier(mem_flags::mem_threadgroup);"
              , "if (sg_id_n == 0u && (simd_lane & 9u) == 0u) {"
              , "  #pragma clang loop unroll(full)"
              , "  for (uint mi = 0u; mi < TM; ++mi) {"
              , "    const uint lr = sg_r + mi * 8u + l_row;"
              , "    const uint gr = row_base + lr;"
              , "    if (gr < dim_m) {"
              , "      float fm, fd, fw;"
              , "      int fi;"
              , "      " ++ mergeFn ++ "("
              , "        _sm[lr][0], _sd[lr][0], _sw[lr][0], _si[lr][0],"
              , "        _sm[lr][1], _sd[lr][1], _sw[lr][1], _si[lr][1],"
              , "        fm, fd, fw, fi);"
              , "      if (fd > 0.0f && isinf(fm)) { fd = NAN; fw = NAN; }"
              , "      const ulong out_ix = ulong(gr) * ulong(NUM_CHUNKS) + ulong(chunk);"
              , "      " ++ vp.pPartMax.name ++ "[out_ix] = fm;"
              , "      " ++ vp.pPartSum.name ++ "[out_ix] = fd;"
              , "      " ++ vp.pPartW.name ++ "[out_ix] = fw;"
              , "      " ++ vp.pPartArgmx.name ++ "[out_ix] = fi;"
              , "    }"
              , "  }"
              , "}" ] stP
  in emitLine 0 "}" stR

mmaContractComment : MetalMmaPlanInfo -> String
mmaContractComment plan =
  "// idris-mma-contract: in=" ++ show plan.inFmt
  ++ " acc=" ++ accMatTy plan.accFmt
  ++ " out=" ++ show (outFmtOf plan.kindPlan)
  ++ " policy=" ++ show plan.accumPolicy
  ++ " contract=" ++ fpContractName plan.contr.desc.fpContract

public export
emitTensorMmaKernel : MetalEmitConfig -> GpuKernelSpec -> IndexedGraph -> CheckedContraction ->
                      MetalState -> Either String MetalState
emitTensorMmaKernel cfg spec ig m st0 = do
  plan <- parseMetalMmaPlan cfg spec ig m
  let emitHdr : MetalState -> MetalState
      emitHdr s = emitSignature spec ig False (emitLine 0 (mmaContractComment plan) (bindRootParams spec ig s))
  case cfg.mmaPlan of
    PlanMetal4Coop raster =>
      emitMetal4CoopTensorMma raster plan (emitHdr st0)
    PlanSimdgroup raster =>
      case plan.kindPlan of
        KindDenseSingle storeMode =>
          Right (emitSimdgroupMma raster plan (DenseEpi storeMode) (emitHdr st0))
        KindGateUpGeGlu _ outFmt evenOut =>
          Right (emitSimdgroupMma raster plan (GeGluEpi outFmt evenOut) (emitHdr (emitGeGluHelper st0)))
        KindOnlineVocabStage1 vocabPlan =>
          Right (emitOnlineVocabStage1Mma plan vocabPlan (emitHdr (emitFormBOnlineHelpers vocabPlan.fmaMode st0)))
