-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verify closed array workloads, admit each explicit launch, then emit Metal.
module EmitContractions

import Array.Device.Graph
import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import Data.Vect
import System
import System.Directory
import System.File
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.Metal
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Rangeify
import UOp.Schedule.Contraction
import UOp.Schedule.CostModel
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

-- Workload-specific constants

i32MaxVal : Integer
i32MaxVal = 2147483647

f64HalfBits : Bits64
f64HalfBits = 0x3FE0000000000000

f64OneBits : Bits64
f64OneBits = 0x3FF0000000000000

f64TwoBits : Bits64
f64TwoBits = 0x4000000000000000

f64GeluCoeffBits : Bits64
f64GeluCoeffBits = 0x3FA6E4E26D4801F7 -- 0.044715 (F32 0x3D372713)

f64BadGeluCoeffBits : Bits64
f64BadGeluCoeffBits = 0x3FA6E503FB374363 -- 0.044716 (F32 0x3D372820, off from 0.044715)

f64Sqrt2OverPiBits : Bits64
f64Sqrt2OverPiBits = 0x3FE9884533D43651 -- sqrt(2 / pi)

-- 2. Closed Workload Specification ADTs (Illegal Combinations Unrepresentable)

floatDTypeName : FloatDType -> String
floatDTypeName DtF32  = "f32"
floatDTypeName DtF16  = "f16"
floatDTypeName DtBF16 = "bf16"

||| Closed manifest/buffer element dtype (keeps integer `i64` strictly out of
||| dense floating-point contractions and blocked-N weight packing).
data BufferDType = BufFloat FloatDType | BufI64

bufferTy : BufferDType -> Ty
bufferTy (BufFloat dt) = floatTy dt
bufferTy BufI64        = TInt W64 Signed

0 bufferSum : (dt : BufferDType) -> ReduceTyping AcAdd (EmitContractions.bufferTy dt)
bufferSum (BufFloat dt) = ReduceFAdd {flt = floatProof dt}
bufferSum BufI64 = ReduceInt

bufferDTypeName : BufferDType -> String
bufferDTypeName (BufFloat dt) = floatDTypeName dt
bufferDTypeName BufI64        = "i64"

isUnblockedLayout : RhsLayout -> Bool
isUnblockedLayout RhsNormal       = True
isUnblockedLayout RhsTransposed   = True
isUnblockedLayout (RhsBlockedN _) = False

denseAccDType : DensePrec -> FloatDType
denseAccDType prec = (densePrecSpec prec).accDt

denseRounding : DensePrec -> MmaInputRounding
denseRounding prec = (densePrecSpec prec).rounding

||| GELU cubic coefficient selection: canonical `0.044715` vs intentionally
||| corrupted `0.044716` used to verify constant-value rejection soundness.
data GeluCoeff = GeluCoeffCanonical | GeluCoeffCorrupted

geluCoeffBits : GeluCoeff -> Bits64
geluCoeffBits GeluCoeffCanonical = f64GeluCoeffBits
geluCoeffBits GeluCoeffCorrupted = f64BadGeluCoeffBits

data ReduceOrder
  = OrderStrictFmaOnly
  | OrderReassocOnly
  | OrderReassocApprox

reduceOrder : ReduceOrder -> FpContract
reduceOrder OrderStrictFmaOnly = MkFpContract True False False False False
reduceOrder OrderReassocOnly   = MkFpContract False True False False False
reduceOrder OrderReassocApprox = MkFpContract False True False True False

data EmitProfile = EmitM2Live | EmitM5Simd | EmitM5Coop

data DenseMode
  = DenseExact
  | DenseContractOnly
  | DenseReassocOnly
  | DenseRelaxedMma      RhsLayout EmitProfile
  | DenseRelaxedMmaWiden RhsLayout EmitProfile

matrixArithmetic : FpContract
matrixArithmetic = MkFpContract True True False False False

denseArithmetic : DenseMode -> FpContract
denseArithmetic DenseExact = fpContractStrict
denseArithmetic DenseContractOnly = reduceOrder OrderStrictFmaOnly
denseArithmetic DenseReassocOnly = reduceOrder OrderReassocOnly
denseArithmetic (DenseRelaxedMma _ _) = matrixArithmetic
denseArithmetic (DenseRelaxedMmaWiden _ _) = { allowAccWiden := True } matrixArithmetic

bufferZero : (dt : BufferDType) -> RegionId -> BuildM (Operand (bufferTy dt))
bufferZero (BufFloat dt) = floatValue (floatTy dt) {flt = floatProof dt} 0
bufferZero BufI64 = extent 0

denseModeLayout : DenseMode -> RhsLayout
denseModeLayout (DenseRelaxedMma lay _)      = lay
denseModeLayout (DenseRelaxedMmaWiden lay _) = lay
denseModeLayout _                            = RhsNormal

||| Precision-to-mode legality invariant:
||| - `PrecBF16ViaF16F32` pairs strictly with live row-major M2 MMA verification.
||| - `DenseRelaxedMmaWiden` pairs strictly with `PrecF16` (the only precision whose
|||   declared accumulator is `TF16` and can be widened to `TF32`).
denseModeLegal : DensePrec -> DenseMode -> Bool
denseModeLegal PrecBF16ViaF16F32 (DenseRelaxedMma RhsNormal EmitM2Live) = True
denseModeLegal PrecBF16ViaF16F32 _                                      = False
denseModeLegal PrecF16           (DenseRelaxedMmaWiden _ EmitM2Live)    = True
denseModeLegal _                 (DenseRelaxedMmaWiden _ _)             = False
denseModeLegal _                 _                                      = True

||| Closed mask contract for fused online vocabulary Stage 1 (no bare `Bool` in catalog).
data VocabMaskMode = VocabUnmasked | VocabMasked

||| Closed softmax workload variants (un-oracled flag/graph combinations unrepresentable).
data SoftmaxVariant
  = SoftmaxOnlineReassocApprox
  | SoftmaxStrictFmaOnly
  | SoftmaxTempReassocApprox
  | SoftmaxAuxStoreReassocApprox

||| Closed row-sum workload variants (captures f32 warp, f32 strict, i64 and bf16 lane-0 gates).
data RowSumVariant
  = RowSumF32Warp
  | RowSumF32StrictFmaOnly
  | RowSumI64Reassoc
  | RowSumBF16Reassoc

||| Closed FP16 overflow silicon-divergence pair (`simdgroup_half8x8` vs explicit widened `simdgroup_float8x8`).
data F16OverflowMode = OverflowNativeF16Acc | OverflowWidenedF32Acc

data ManifestKind
  = KindDense
  | KindDenseF16Acc
  | KindDenseBT
  | KindDenseExact
  | KindF16AccOverflow
  | KindF16AccOverflowWidened
  | KindGeGlu
  | KindGateUpGeGluFused
  | KindGateUpGeGluFusedBT
  | KindGateUpBadConst
  | KindSoftmax
  | KindSoftmaxStrict
  | KindSoftmaxTemp
  | KindSoftmaxAux
  | KindVocabOnline
  | KindRowSum
  | KindRowSumStrict
  | KindRowSumI64
  | KindRowSumBF16
  | KindEmitOnly
  | KindPackBlk64
  | KindDenseBlk64
  | KindDenseBf16ViaF16
  | KindVocabFusedS1
  | KindVocabFusedS1Masked
  | KindVocabFusedS2
  | KindScSparseTop64

manifestKindStr : ManifestKind -> String
manifestKindStr KindDense                 = "dense"
manifestKindStr KindDenseF16Acc           = "dense_f16_acc"
manifestKindStr KindDenseBT               = "dense_bt"
manifestKindStr KindDenseExact            = "dense_exact"
manifestKindStr KindF16AccOverflow        = "f16_acc_overflow"
manifestKindStr KindF16AccOverflowWidened = "f16_acc_overflow_widened"
manifestKindStr KindGeGlu                 = "geglu"
manifestKindStr KindGateUpGeGluFused      = "gateup_geglu_fused"
manifestKindStr KindGateUpGeGluFusedBT    = "gateup_geglu_fused_bt"
manifestKindStr KindGateUpBadConst        = "gateup_bad_const"
manifestKindStr KindSoftmax               = "softmax"
manifestKindStr KindSoftmaxStrict         = "softmax_strict"
manifestKindStr KindSoftmaxTemp           = "softmax_temp"
manifestKindStr KindSoftmaxAux            = "softmax_aux"
manifestKindStr KindVocabOnline           = "vocab_online"
manifestKindStr KindRowSum                = "row_sum"
manifestKindStr KindRowSumStrict          = "row_sum_strict"
manifestKindStr KindRowSumI64             = "row_sum_i64"
manifestKindStr KindRowSumBF16            = "row_sum_bf16"
manifestKindStr KindEmitOnly              = "emit_only"
manifestKindStr KindPackBlk64             = "pack_blk64"
manifestKindStr KindDenseBlk64            = "dense_blk64"
manifestKindStr KindDenseBf16ViaF16       = "dense_bf16_via_f16"
manifestKindStr KindVocabFusedS1          = "vocab_fused_s1"
manifestKindStr KindVocabFusedS1Masked    = "vocab_fused_s1_masked"
manifestKindStr KindVocabFusedS2          = "vocab_fused_s2"
manifestKindStr KindScSparseTop64         = "sc_sparse_top64"

||| Closed expected launch contract coupling `usesMma`, `usesWarp`, and `launchMode`.
||| Contradictory combinations (such as MMA with `group_per_row` or warp reduction with
||| `element_1d`) are unrepresentable by construction.
data ExpectedLaunch
  = ExpectTiledMma
  | ExpectGroupPerRow
  | ExpectWarpPerRow
  | ExpectElement1D
  | ExpectElement2D

expectedLaunchMode : ExpectedLaunch -> String
expectedLaunchMode ExpectTiledMma    = "tiled_mma"
expectedLaunchMode ExpectGroupPerRow = "group_per_row"
expectedLaunchMode ExpectWarpPerRow  = "warp_per_row"
expectedLaunchMode ExpectElement1D   = "element_1d"
expectedLaunchMode ExpectElement2D   = "element_2d"

expectedUsesMma : ExpectedLaunch -> Bool
expectedUsesMma ExpectTiledMma = True
expectedUsesMma _              = False

expectedUsesWarp : ExpectedLaunch -> Bool
expectedUsesWarp ExpectGroupPerRow = True
expectedUsesWarp ExpectWarpPerRow  = True
expectedUsesWarp _                 = False

||| Closed expected MSL accumulator fragment contract verified directly against
||| emitted Metal source text at emission time.
data ExpectedAccFrag
  = AccFragHalf8x8
  | AccFragFloat8x8
  | AccFragCoopTensor
  | AccFragScalar

data WorkloadBody : Type where
  WDense            : (rows : Nat) -> (cols : Nat) -> (inner : Nat) ->
                      (prec : DensePrec) -> (mode : DenseMode) ->
                      {auto 0 modeOk : denseModeLegal prec mode = True} -> WorkloadBody
  WF16AccOverflow   : (rows : Nat) -> (cols : Nat) -> (inner : Nat) ->
                      F16OverflowMode -> WorkloadBody
  WGeGlu            : (rows : Nat) -> (halfCols : Nat) -> WorkloadBody
  WGateUpGeGluFused : (rows : Nat) -> (halfCols : Nat) -> (inner : Nat) ->
                      (prec : DensePrec) -> {auto 0 accF32 : denseAccDType prec = DtF32} ->
                      {auto 0 exactIn : denseRounding prec = InputExact} ->
                      (layout : RhsLayout) -> {auto 0 unblocked : isUnblockedLayout layout = True} ->
                      WorkloadBody
  WGateUpBadConst   : (rows : Nat) -> (halfCols : Nat) -> (inner : Nat) -> WorkloadBody
  WSoftmax          : (rows : Nat) -> (cols : Nat) -> SoftmaxVariant -> WorkloadBody
  WVocabOnline      : (rows : Nat) -> (cols : Nat) -> WorkloadBody
  WRowSum           : (rows : Nat) -> (cols : Nat) -> RowSumVariant -> WorkloadBody
  WPackBlk64        : (rows : Nat) -> (cols : Nat) -> FloatDType -> WorkloadBody
  WVocabFusedS1     : (rows : Nat) -> (cols : Nat) -> (inner : Nat) ->
                      (numChunks : Nat) -> {auto 0 posChunks : (numChunks > 0) = True} ->
                      (prec : DensePrec) -> {auto 0 accF32 : denseAccDType prec = DtF32} ->
                      {auto 0 exactIn : denseRounding prec = InputExact} ->
                      RhsLayout -> VocabMaskMode -> WorkloadBody
  WVocabFusedS2     : (rows : Nat) -> (numChunks : Nat) -> WorkloadBody
  WScSparseTop64    : (rows : Nat) -> (dimD : Nat) -> (topK : Nat) -> WorkloadBody

record WorkloadSpec where
  constructor MkWorkloadSpec
  name : String
  body : WorkloadBody

||| Single-dispatch workload metadata table derived once from `WorkloadBody` so
||| manifest kind, target profile, element dtypes, dimensions, expected launch,
||| and expected MSL accumulator fragment can never drift across separate tag switches.
record WorkloadMeta where
  constructor MkWorkloadMeta
  wmKind     : ManifestKind
  wmProfile  : EmitProfile
  wmInDt     : BufferDType
  wmOutDt    : BufferDType
  wmM        : Nat
  wmN        : Nat
  wmK        : Nat
  wmExpected : ExpectedLaunch
  wmAccFrag  : ExpectedAccFrag

gateUpKind : (layout : RhsLayout) -> (0 _ : isUnblockedLayout layout = True) -> ManifestKind
gateUpKind RhsNormal       _    = KindGateUpGeGluFused
gateUpKind RhsTransposed   _    = KindGateUpGeGluFusedBT
gateUpKind (RhsBlockedN _) Refl impossible

gateUpRhsStride : (layout : RhsLayout) -> (0 _ : isUnblockedLayout layout = True) ->
                  Nat -> UOpId -> BuildM UOpId
gateUpRhsStride RhsNormal       _    fullCols _  = emitI64 (cast fullCols) 0
gateUpRhsStride RhsTransposed   _    _        cK = pure cK
gateUpRhsStride (RhsBlockedN _) Refl _        _  impossible

workloadMeta : WorkloadBody -> WorkloadMeta
workloadMeta (WDense m n k prec (DenseRelaxedMma layout prof)) =
  let ps = densePrecSpec prec
      kd = case prof of
             EmitM2Live => case ps.rounding of
                             InputViaF16 => KindDenseBf16ViaF16
                             InputExact  => case (ps.accDt, layout) of
                                              (DtF16, RhsNormal)     => KindDenseF16Acc
                                              (_,     RhsNormal)     => KindDense
                                              (_,     RhsTransposed) => KindDenseBT
                                              (_,     RhsBlockedN _) => KindDenseBlk64
             _          => KindEmitOnly
      af = case prof of
             EmitM5Coop => AccFragCoopTensor
             _               => case ps.accDt of
                                  DtF16 => AccFragHalf8x8
                                  _     => AccFragFloat8x8
  in MkWorkloadMeta kd prof (BufFloat ps.inDt) (BufFloat ps.outDt) m n k ExpectTiledMma af
workloadMeta (WDense m n k prec (DenseRelaxedMmaWiden layout prof)) =
  let ps = densePrecSpec prec
      kd = case prof of
             EmitM2Live => case layout of
                             RhsNormal     => KindDense
                             RhsTransposed => KindDenseBT
                             RhsBlockedN _ => KindDenseBlk64
             _          => KindEmitOnly
      af = case prof of
             EmitM5Coop => AccFragCoopTensor
             _               => AccFragFloat8x8
  in MkWorkloadMeta kd prof (BufFloat ps.inDt) (BufFloat ps.outDt) m n k ExpectTiledMma af
workloadMeta (WDense m n k prec DenseExact) =
  let ps = densePrecSpec prec
  in MkWorkloadMeta KindDenseExact EmitM2Live (BufFloat ps.inDt) (BufFloat ps.outDt) m n k ExpectElement2D AccFragScalar
workloadMeta (WDense m n k prec DenseContractOnly) =
  let ps = densePrecSpec prec
  in MkWorkloadMeta KindDense EmitM2Live (BufFloat ps.inDt) (BufFloat ps.outDt) m n k ExpectElement2D AccFragScalar
workloadMeta (WDense m n k prec DenseReassocOnly) =
  let ps = densePrecSpec prec
  in MkWorkloadMeta KindDense EmitM2Live (BufFloat ps.inDt) (BufFloat ps.outDt) m n k ExpectElement2D AccFragScalar
workloadMeta (WF16AccOverflow m n k OverflowNativeF16Acc) =
  MkWorkloadMeta KindF16AccOverflow EmitM2Live (BufFloat DtF16) (BufFloat DtF16) m n k ExpectTiledMma AccFragHalf8x8
workloadMeta (WF16AccOverflow m n k OverflowWidenedF32Acc) =
  MkWorkloadMeta KindF16AccOverflowWidened EmitM2Live (BufFloat DtF16) (BufFloat DtF16) m n k ExpectTiledMma AccFragFloat8x8
workloadMeta (WGeGlu m n) =
  MkWorkloadMeta KindGeGlu EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n 0 ExpectElement2D AccFragScalar
workloadMeta (WGateUpGeGluFused m n k prec {unblocked} layout) =
  let ps = densePrecSpec prec
      kd = gateUpKind layout unblocked
  in MkWorkloadMeta kd EmitM2Live (BufFloat ps.inDt) (BufFloat ps.outDt) m n k ExpectTiledMma AccFragFloat8x8
workloadMeta (WGateUpBadConst m n k) =
  MkWorkloadMeta KindGateUpBadConst EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n k ExpectElement2D AccFragScalar
workloadMeta (WSoftmax m n SoftmaxOnlineReassocApprox) =
  MkWorkloadMeta KindSoftmax EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n 0 ExpectGroupPerRow AccFragScalar
workloadMeta (WSoftmax m n SoftmaxStrictFmaOnly) =
  MkWorkloadMeta KindSoftmaxStrict EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n 0 ExpectElement1D AccFragScalar
workloadMeta (WSoftmax m n SoftmaxTempReassocApprox) =
  MkWorkloadMeta KindSoftmaxTemp EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n 0 ExpectGroupPerRow AccFragScalar
workloadMeta (WSoftmax m n SoftmaxAuxStoreReassocApprox) =
  MkWorkloadMeta KindSoftmaxAux EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n 0 ExpectElement1D AccFragScalar
workloadMeta (WVocabOnline m n) =
  MkWorkloadMeta KindVocabOnline EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n 0 ExpectGroupPerRow AccFragScalar
workloadMeta (WRowSum m n RowSumF32Warp) =
  MkWorkloadMeta KindRowSum EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n 0 ExpectWarpPerRow AccFragScalar
workloadMeta (WRowSum m n RowSumF32StrictFmaOnly) =
  MkWorkloadMeta KindRowSumStrict EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n 0 ExpectElement1D AccFragScalar
workloadMeta (WRowSum m n RowSumI64Reassoc) =
  MkWorkloadMeta KindRowSumI64 EmitM2Live BufI64 BufI64 m n 0 ExpectElement1D AccFragScalar
workloadMeta (WRowSum m n RowSumBF16Reassoc) =
  MkWorkloadMeta KindRowSumBF16 EmitM2Live (BufFloat DtBF16) (BufFloat DtBF16) m n 0 ExpectElement1D AccFragScalar
workloadMeta (WPackBlk64 rows cols dt) =
  MkWorkloadMeta KindPackBlk64 EmitM2Live (BufFloat dt) (BufFloat dt) rows cols 0 ExpectElement2D AccFragScalar
workloadMeta (WVocabFusedS1 m n k _ prec _ maskMode) =
  let ps = densePrecSpec prec
      kd = case maskMode of
             VocabUnmasked => KindVocabFusedS1
             VocabMasked   => KindVocabFusedS1Masked
  in MkWorkloadMeta kd EmitM2Live (BufFloat ps.inDt) (BufFloat DtF32) m n k ExpectTiledMma AccFragFloat8x8
workloadMeta (WVocabFusedS2 rows chunks) =
  MkWorkloadMeta KindVocabFusedS2 EmitM2Live (BufFloat DtF32) (BufFloat DtF32) rows chunks 0 ExpectGroupPerRow AccFragScalar
workloadMeta (WScSparseTop64 rows dimD topK) =
  MkWorkloadMeta KindScSparseTop64 EmitM2Live (BufFloat DtF16) (BufFloat DtF32) rows dimD topK ExpectElement2D AccFragScalar

-- 3. Closed 45-Op UOp Graph Builders

||| Overflow-safe FP32 `tanh(x)` evaluated via negative-exponent `exp(-2|x|)`
||| so large `|x|` never overflows. Shared by GeGLU and vocabulary logit softcap.
emitTanhF32 : RegionId -> UOpId -> BuildM UOpId
emitTanhF32 r x = do
  cZero   <- emitFloatBits TF32 f64PosZeroBits r
  cOne    <- emitFloatBits TF32 f64OneBits r
  cTwo    <- emitFloatBits TF32 f64TwoBits r
  isPos   <- emitAlu AluFLe TBool r [cZero, x]
  twoX    <- emitAlu AluFMul TF32 r [cTwo, x]
  negTwoX <- emitAlu AluFNeg TF32 r [twoX]
  a       <- emitWhere TF32 r isPos negTwoX twoX
  e       <- emitAlu AluExp TF32 r [a]
  num     <- emitAlu AluFSub TF32 r [cOne, e]
  den     <- emitAlu AluFAdd TF32 r [cOne, e]
  t       <- emitAlu AluFDiv TF32 r [num, den]
  negT    <- emitAlu AluFNeg TF32 r [t]
  emitWhere TF32 r isPos t negT

||| Overflow-safe GeGLU activation in FP32:
||| `0.5 * g * (1 + tanh(sqrt(2/pi) * (g + c * g^3))) * u`
||| with `tanh(z)` evaluated via negative-exponent `exp(-2|z|)` so large `|z|` never overflows.
emitGeGluF32 : GeluCoeff -> RegionId -> UOpId -> UOpId -> BuildM UOpId
emitGeGluF32 coeff r g u = do
  cHalf   <- emitFloatBits TF32 f64HalfBits r
  cOne    <- emitFloatBits TF32 f64OneBits r
  cCoeff  <- emitFloatBits TF32 (geluCoeffBits coeff) r
  cScale  <- emitFloatBits TF32 f64Sqrt2OverPiBits r
  g2      <- emitAlu AluFMul TF32 r [g, g]
  g3      <- emitAlu AluFMul TF32 r [g2, g]
  cg3     <- emitAlu AluFMul TF32 r [cCoeff, g3]
  inner   <- emitAlu AluFAdd TF32 r [g, cg3]
  z       <- emitAlu AluFMul TF32 r [cScale, inner]
  th      <- emitTanhF32 r z
  oneTh   <- emitAlu AluFAdd TF32 r [cOne, th]
  halfG   <- emitAlu AluFMul TF32 r [cHalf, g]
  geluG   <- emitAlu AluFMul TF32 r [halfG, oneTh]
  emitAlu AluFMul TF32 r [geluG, u]

mkDenseFn : String -> Nat -> Nat -> Nat -> DensePrec -> DenseMode -> FnGraph
mkDenseFn nm m n k prec mode =
  denseGraph nm (FixedRows m) n k prec (denseModeLayout mode) (denseArithmetic mode) f64PosZeroBits

||| Elementwise GeGLU on packed GateUp output `H[m, 2*halfCols] -> Out[m, halfCols]`.
mkGeGluFn : String -> Nat -> Nat -> FnGraph
mkGeGluFn nm rows halfCols =
  let fArr     = TLArray 1 TF32
      fullCols = halfCols + halfCols
  in buildFnGraph nm TUnit $ do
       pH    <- blockParam fArr Borrow
       pO    <- blockParam fArr Unique
       cM    <- emitI64 (cast rows) 0
       cN    <- emitI64 (cast halfCols) 0
       cFull <- emitI64 (cast fullCols) 0
       pI    <- blockParam i64T Borrow
       pJ    <- blockParam i64T Borrow
       hRow  <- emitAlu AluMul i64T 2 [pI.argId, cFull]
       gIx   <- emitAlu AluAdd i64T 2 [hRow, pJ.argId]
       uBase <- emitAlu AluAdd i64T 2 [hRow, cN]
       uIx   <- emitAlu AluAdd i64T 2 [uBase, pJ.argId]
       gV    <- emitLoad TF32 2 pH.argId gIx
       uV    <- emitLoad TF32 2 pH.argId uIx
       res   <- emitGeGluF32 GeluCoeffCanonical 2 gV uV
       oRow  <- emitAlu AluMul i64T 2 [pI.argId, cN]
       oIx   <- emitAlu AluAdd i64T 2 [oRow, pJ.argId]
       stO   <- emitStore 2 pO.argId oIx res
       r2t   <- emitUnitRet 2
       rnN   <- emitRange AxisGlobal 1 cN 2
       r1t   <- emitUnitRet 1
       rnM   <- emitRange AxisGlobal 0 cM 1
       r0t   <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody    [pH, pO] [] [rnM]          r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody [pI] []     [rnN]          r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody [pJ] []     [gV, uV, stO]  r2t ]

||| Single-kernel fused GateUp + GeGLU with two `OpReduce AcAdd`s
||| over packed weights `B[K, 2*halfCols]` (`RhsNormal`) or `B[2*halfCols, K]`
||| (`RhsTransposed`). Widens narrow inputs to `TF32` inside both reductions,
||| evaluates overflow-safe GeGLU in `TF32`, and narrows post-activation when `outT /= TF32`.
mkGateUpGeGluFusedWithCoeff : String -> Nat -> Nat -> Nat ->
                              (prec : DensePrec) ->
                              {auto 0 accF32 : denseAccDType prec = DtF32} ->
                              {auto 0 exactIn : denseRounding prec = InputExact} ->
                              (layout : RhsLayout) ->
                              {auto 0 unblocked : isUnblockedLayout layout = True} ->
                              GeluCoeff -> FnGraph
mkGateUpGeGluFusedWithCoeff nm rows halfCols inner prec layout {unblocked} coeff =
  let ps       = densePrecSpec prec
      inT      = floatTy ps.inDt
      outT     = floatTy ps.outDt
      aT       = TLArray 1 inT
      oT       = TLArray 1 outT
      fullCols = halfCols + halfCols
      redFl    = matrixArithmetic
  in buildFnGraph nm TUnit $ do
       pA        <- blockParam aT Borrow
       pB        <- blockParam aT Borrow
       pO        <- blockParam oT Unique
       cM        <- emitI64 (cast rows) 0
       cN        <- emitI64 (cast halfCols) 0
       cK        <- extent inner 0
       rhsStride <- gateUpRhsStride layout unblocked fullCols cK.ref
       pI        <- blockParam i64T Borrow
       pJ        <- blockParam i64T Borrow
       z0        <- floatValue TF32 0 2
       jUp       <- emitAlu AluAdd i64T 2 [pJ.argId, cN]
       pK1       <- reductionIndex 3
       iK1       <- emitAlu AluMul i64T 3 [pI.argId, cK.ref]
       aIx1      <- emitAlu AluAdd i64T 3 [iK1, pK1.counter]
       aV1       <- emitLoad inT 3 pA.argId aIx1
       bIx1      <- emitRhsIndex layout 3 pK1.counter pJ.argId rhsStride cK.ref
       bV1       <- emitLoad inT 3 pB.argId bIx1
       aW1       <- if inT /= TF32 then emitCast CastNumWiden TF32 3 aV1 else pure aV1
       bW1       <- if inT /= TF32 then emitCast CastNumWiden TF32 3 bV1 else pure bV1
       pr1       <- aluValue AluFMul TF32 3 [aW1, bW1]
       (redGate, body3) <- emitReduce redFl AcAdd 2 cK z0 3 pK1 [aV1, bV1] pr1
       pK2       <- reductionIndex 4
       iK2       <- emitAlu AluMul i64T 4 [pI.argId, cK.ref]
       aIx2      <- emitAlu AluAdd i64T 4 [iK2, pK2.counter]
       aV2       <- emitLoad inT 4 pA.argId aIx2
       bIx2      <- emitRhsIndex layout 4 pK2.counter jUp rhsStride cK.ref
       bV2       <- emitLoad inT 4 pB.argId bIx2
       aW2       <- if inT /= TF32 then emitCast CastNumWiden TF32 4 aV2 else pure aV2
       bW2       <- if inT /= TF32 then emitCast CastNumWiden TF32 4 bV2 else pure bV2
       pr2       <- aluValue AluFMul TF32 4 [aW2, bW2]
       (redUp, body4) <- emitReduce redFl AcAdd 2 cK z0 4 pK2 [aV2, bV2] pr2
       resF32    <- emitGeGluF32 coeff 2 redGate.ref redUp.ref
       resOut    <- if outT /= TF32 then convertFloat CastNumNarrow ps.outDt 2 resF32 else pure resF32
       oRow      <- emitAlu AluMul i64T 2 [pI.argId, cN]
       oIx       <- emitAlu AluAdd i64T 2 [oRow, pJ.argId]
       stO       <- emitStore 2 pO.argId oIx resOut
       r2t       <- emitUnitRet 2
       rnN       <- emitRange AxisGlobal 1 cN 2
       r1t       <- emitUnitRet 1
       rnM       <- emitRange AxisGlobal 0 cM 1
       r0t       <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pO] [] [rnM]                  r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pI] []         [rnN]                  r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ] []         [redGate.ref, redUp.ref, stO]  r2t
            , body3
            , body4 ]

mkGateUpGeGluFusedFn : String -> Nat -> Nat -> Nat ->
                       (prec : DensePrec) ->
                       {auto 0 accF32 : denseAccDType prec = DtF32} ->
                       {auto 0 exactIn : denseRounding prec = InputExact} ->
                       (layout : RhsLayout) ->
                       {auto 0 unblocked : isUnblockedLayout layout = True} -> FnGraph
mkGateUpGeGluFusedFn nm rows halfCols inner prec layout =
  mkGateUpGeGluFusedWithCoeff nm rows halfCols inner prec layout GeluCoeffCanonical

||| Negative soundness workload: shares the exact `FnGraph` structure of
||| `mkGateUpGeGluFusedFn` except the GELU cubic constant is `0.044716`
||| (`0x3FA6E503FB374363` -> F32 `0x3D372820` /= `0x3D372713`). Must be rejected
||| by `parseContractionGraph` and fall back honestly to `element_2d` (`usesMma = 0`).
mkGateUpBadConstFn : String -> Nat -> Nat -> Nat -> FnGraph
mkGateUpBadConstFn nm rows halfCols inner =
  mkGateUpGeGluFusedWithCoeff nm rows halfCols inner PrecF32 RhsNormal GeluCoeffCorrupted

||| Row-wise Softmax `(pX, pO, pR, pC)`.
||| Reassociation permits a group to share the row and its writeback.
||| An FMA permission alone preserves the original serial order.
mkSoftmaxFn : String -> ReduceOrder -> FnGraph
mkSoftmaxFn nm ord =
  let fArr  = TLArray 1 TF32
      redFl = reduceOrder ord
  in buildFnGraph nm TUnit $ do
       pX     <- blockParam fArr Borrow
       pO     <- blockParam fArr Unique
       pR     <- blockParam i64T Borrow
       (pCArg, pC) <- typedParam i64T Borrow
       pRow   <- blockParam i64T Borrow
       rOff   <- emitAlu AluMul i64T 1 [pRow.argId, pC.ref]
       negInf <- floatValue TF32 f64NegInfBits 1
       z0     <- floatValue TF32 0 1
       c1     <- reductionIndex 2
       ix1    <- emitAlu AluAdd i64T 2 [rOff, c1.counter]
       ld1    <- loadValue TF32 2 pX.argId ix1
       (rMax, body2) <- emitReduce redFl AcMax 1 pC negInf 2 c1 [ld1.ref] ld1
       c2     <- reductionIndex 3
       ix2    <- emitAlu AluAdd i64T 3 [rOff, c2.counter]
       ld2    <- emitLoad TF32 3 pX.argId ix2
       df2    <- emitAlu AluFSub TF32 3 [ld2, rMax.ref]
       ex2    <- aluValue AluExp TF32 3 [df2]
       (rSum, body3) <- emitReduce redFl AcAdd 1 pC z0 3 c2 [ld2] ex2
       c3     <- blockParam i64T Borrow
       ix3    <- emitAlu AluAdd i64T 4 [rOff, c3.argId]
       ld3    <- emitLoad TF32 4 pX.argId ix3
       df3    <- emitAlu AluFSub TF32 4 [ld3, rMax.ref]
       ex3    <- emitAlu AluExp TF32 4 [df3]
       dv3    <- emitAlu AluFDiv TF32 4 [ex3, rSum.ref]
       st3    <- emitStore 4 pO.argId ix3 dv3
       r4t    <- emitUnitRet 4
       rnW    <- emitRange AxisLoop 1 pC.ref 4
       r1t    <- emitUnitRet 1
       rnR    <- emitRange AxisGlobal 0 pR.argId 1
       r0t    <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pCArg] [] [rnR]             r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow] []           [rMax.ref, rSum.ref, rnW] r1t
            , body2
            , body3
            , MkRegionNode 4 (Just 1) RgnRangeBody  [c3] []             [ld3, st3]        r4t ]

||| Both folds and the final column loop use the temperature parameter.
mkSoftmaxTempFn : String -> FnGraph
mkSoftmaxTempFn nm =
  let fArr  = TLArray 1 TF32
      redFl = reduceOrder OrderReassocApprox
  in buildFnGraph nm TUnit $ do
       pX       <- blockParam fArr Borrow
       pO       <- blockParam fArr Unique
       pR       <- blockParam i64T Borrow
       (pCArg, pC) <- typedParam i64T Borrow
       pInvTemp <- blockParam TF32 Borrow
       pRow     <- blockParam i64T Borrow
       rOff     <- emitAlu AluMul i64T 1 [pRow.argId, pC.ref]
       negInf   <- floatValue TF32 f64NegInfBits 1
       z0       <- floatValue TF32 0 1
       c1       <- reductionIndex 2
       ix1      <- emitAlu AluAdd i64T 2 [rOff, c1.counter]
       ld1      <- emitLoad TF32 2 pX.argId ix1
       sc1      <- aluValue AluFMul TF32 2 [ld1, pInvTemp.argId]
       (rMax, body2) <- emitReduce redFl AcMax 1 pC negInf 2 c1 [ld1] sc1
       c2       <- reductionIndex 3
       ix2      <- emitAlu AluAdd i64T 3 [rOff, c2.counter]
       ld2      <- emitLoad TF32 3 pX.argId ix2
       sc2      <- emitAlu AluFMul TF32 3 [ld2, pInvTemp.argId]
       df2      <- emitAlu AluFSub TF32 3 [sc2, rMax.ref]
       ex2      <- aluValue AluExp TF32 3 [df2]
       (rSum, body3) <- emitReduce redFl AcAdd 1 pC z0 3 c2 [ld2] ex2
       c3       <- blockParam i64T Borrow
       ix3      <- emitAlu AluAdd i64T 4 [rOff, c3.argId]
       ld3      <- emitLoad TF32 4 pX.argId ix3
       sc3      <- emitAlu AluFMul TF32 4 [ld3, pInvTemp.argId]
       df3      <- emitAlu AluFSub TF32 4 [sc3, rMax.ref]
       ex3      <- emitAlu AluExp TF32 4 [df3]
       dv3      <- emitAlu AluFDiv TF32 4 [ex3, rSum.ref]
       st3      <- emitStore 4 pO.argId ix3 dv3
       r4t      <- emitUnitRet 4
       rnW      <- emitRange AxisLoop 1 pC.ref 4
       r1t      <- emitUnitRet 1
       rnR      <- emitRange AxisGlobal 0 pR.argId 1
       r0t      <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pCArg, pInvTemp] [] [rnR]             r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow] []                     [rMax.ref, rSum.ref, rnW] r1t
            , body2
            , body3
            , MkRegionNode 4 (Just 1) RgnRangeBody  [c3] []                       [ld3, st3]        r4t ]

||| The intervening store must execute before the second reduction.
mkSoftmaxAuxStoreFn : String -> FnGraph
mkSoftmaxAuxStoreFn nm =
  let fArr  = TLArray 1 TF32
      redFl = reduceOrder OrderReassocApprox
  in buildFnGraph nm TUnit $ do
       pX      <- blockParam fArr Borrow
       pO      <- blockParam fArr Unique
       pRowMax <- blockParam fArr Unique
       pR      <- blockParam i64T Borrow
       (pCArg, pC) <- typedParam i64T Borrow
       pRow    <- blockParam i64T Borrow
       rOff    <- emitAlu AluMul i64T 1 [pRow.argId, pC.ref]
       negInf  <- floatValue TF32 f64NegInfBits 1
       z0      <- floatValue TF32 0 1
       c1      <- reductionIndex 2
       ix1     <- emitAlu AluAdd i64T 2 [rOff, c1.counter]
       ld1     <- loadValue TF32 2 pX.argId ix1
       (rMax, body2) <- emitReduce redFl AcMax 1 pC negInf 2 c1 [ld1.ref] ld1
       stMax   <- emitStore 1 pRowMax.argId pRow.argId rMax.ref
       c2      <- reductionIndex 3
       ix2     <- emitAlu AluAdd i64T 3 [rOff, c2.counter]
       ld2     <- emitLoad TF32 3 pX.argId ix2
       df2     <- emitAlu AluFSub TF32 3 [ld2, rMax.ref]
       ex2     <- aluValue AluExp TF32 3 [df2]
       (rSum, body3) <- emitReduce redFl AcAdd 1 pC z0 3 c2 [ld2] ex2
       c3      <- blockParam i64T Borrow
       ix3     <- emitAlu AluAdd i64T 4 [rOff, c3.argId]
       ld3     <- emitLoad TF32 4 pX.argId ix3
       df3     <- emitAlu AluFSub TF32 4 [ld3, rMax.ref]
       ex3     <- emitAlu AluExp TF32 4 [df3]
       dv3     <- emitAlu AluFDiv TF32 4 [ex3, rSum.ref]
       st3     <- emitStore 4 pO.argId ix3 dv3
       r4t     <- emitUnitRet 4
       rnW     <- emitRange AxisLoop 1 pC.ref 4
       r1t     <- emitUnitRet 1
       rnR     <- emitRange AxisGlobal 0 pR.argId 1
       r0t     <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pRowMax, pR, pCArg] [] [rnR]                    r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow] []                    [rMax.ref, stMax, rSum.ref, rnW] r1t
            , body2
            , body3
            , MkRegionNode 4 (Just 1) RgnRangeBody  [c3] []                      [ld3, st3]               r4t ]

||| Row-wise online vocabulary reduction `(pX, pLse, pEnt, pMax, pR, pC)` computing
||| log-sum-exp, Form-B non-negative shifted Shannon entropy, and row maximum.
||| All three reductions contribute to the final row stores.
mkVocabOnlineFn : String -> ReduceOrder -> FnGraph
mkVocabOnlineFn nm ord =
  let fArr  = TLArray 1 TF32
      redFl = reduceOrder ord
  in buildFnGraph nm TUnit $ do
       pX     <- blockParam fArr Borrow
       pLse   <- blockParam fArr Unique
       pEnt   <- blockParam fArr Unique
       pMax   <- blockParam fArr Unique
       pR     <- blockParam i64T Borrow
       (pCArg, pC) <- typedParam i64T Borrow
       pRow   <- blockParam i64T Borrow
       rOff   <- emitAlu AluMul i64T 1 [pRow.argId, pC.ref]
       negInf <- floatValue TF32 f64NegInfBits 1
       z0     <- floatValue TF32 0 1
       c1     <- reductionIndex 2
       ix1    <- emitAlu AluAdd i64T 2 [rOff, c1.counter]
       ld1    <- loadValue TF32 2 pX.argId ix1
       (rMax, body2) <- emitReduce redFl AcMax 1 pC negInf 2 c1 [ld1.ref] ld1
       c2     <- reductionIndex 3
       ix2    <- emitAlu AluAdd i64T 3 [rOff, c2.counter]
       ld2    <- emitLoad TF32 3 pX.argId ix2
       df2    <- emitAlu AluFSub TF32 3 [ld2, rMax.ref]
       ex2    <- aluValue AluExp TF32 3 [df2]
       (rSum, body3) <- emitReduce redFl AcAdd 1 pC z0 3 c2 [ld2] ex2
       c3     <- reductionIndex 4
       ix3    <- emitAlu AluAdd i64T 4 [rOff, c3.counter]
       ld3    <- emitLoad TF32 4 pX.argId ix3
       df3    <- emitAlu AluFSub TF32 4 [ld3, rMax.ref]
       ex3    <- emitAlu AluExp TF32 4 [df3]
       sh3    <- emitAlu AluFSub TF32 4 [rMax.ref, ld3]
       tm3    <- aluValue AluFMul TF32 4 [ex3, sh3]
       (rW, body4) <- emitReduce redFl AcAdd 1 pC z0 4 c3 [ld3] tm3
       logSum <- emitAlu AluLog TF32 1 [rSum.ref]
       lse    <- emitAlu AluFAdd TF32 1 [rMax.ref, logSum]
       wDiv   <- emitAlu AluFDiv TF32 1 [rW.ref, rSum.ref]
       ent    <- emitAlu AluFAdd TF32 1 [logSum, wDiv]
       stLse  <- emitStore 1 pLse.argId pRow.argId lse
       stEnt  <- emitStore 1 pEnt.argId pRow.argId ent
       stMax  <- emitStore 1 pMax.argId pRow.argId rMax.ref
       r1t    <- emitUnitRet 1
       rnR    <- emitRange AxisGlobal 0 pR.argId 1
       r0t    <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pLse, pEnt, pMax, pR, pCArg] [] [rnR]                                 r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow] []                         [rMax.ref, rSum.ref, rW.ref, stLse, stEnt, stMax] r1t
            , body2
            , body3
            , body4 ]

||| Row-wise single summation `(pX, pO, pR, pC)` computing `O[row] = sum_c X[row * C + c]`.
||| `OrderReassocOnly` (`4096`) lowers `f32` to cooperative 1-warp-per-row (`warp_per_row`),
||| while `i64` and `bf16` (lacking Metal `simd_sum` intrinsics) and `OrderStrictFmaOnly`
||| (`512`) stay exact sequential per row (`element_1d`).
mkRowSumFn : String -> BufferDType -> ReduceOrder -> FnGraph
mkRowSumFn nm dt ord =
  let elT   = bufferTy dt
      arrT  = TLArray 1 elT
      redFl = reduceOrder ord
  in buildFnGraph nm TUnit $ do
       pX   <- blockParam arrT Borrow
       pO   <- blockParam arrT Unique
       pR   <- blockParam i64T Borrow
       (pCArg, pC) <- typedParam i64T Borrow
       pRow <- blockParam i64T Borrow
       rOff <- emitAlu AluMul i64T 1 [pRow.argId, pC.ref]
       z0   <- bufferZero dt 1
       c1   <- reductionIndex 2
       ix1  <- emitAlu AluAdd i64T 2 [rOff, c1.counter]
       ld1  <- loadValue (bufferTy dt) 2 pX.argId ix1
       (rSum, body2) <- emitReduce redFl AcAdd {ok = bufferSum dt} 1 pC z0 2 c1 [ld1.ref] ld1
       stO  <- emitStore 1 pO.argId pRow.argId rSum.ref
       r1t  <- emitUnitRet 1
       rnR  <- emitRange AxisGlobal 0 pR.argId 1
       r0t  <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pCArg] [] [rnR]       r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow] []           [rSum.ref, stO] r1t
            , body2 ]

||| Weight repacking kernel `W[N, K] -> W_blk[N/64, K, 64]` over 2D `OpRange AxisGlobal`
||| (`rows = N`, `cols = K`). Lowers via `element_2d` using the exact same N-blocked index
||| formula (`emitBlockedNIndex 64`) as blocked-N contractions.
mkPackBlk64Fn : String -> Nat -> Nat -> FloatDType -> FnGraph
mkPackBlk64Fn nm rows cols dt =
  let elT  = floatTy dt
      arrT = TLArray 1 elT
  in buildFnGraph nm TUnit $ do
       pSrc  <- blockParam arrT Borrow
       pDst  <- blockParam arrT Unique
       cN    <- emitI64 (cast rows) 0
       cK    <- emitI64 (cast cols) 0
       pN    <- blockParam i64T Borrow
       pK    <- blockParam i64T Borrow
       srcR  <- emitAlu AluMul i64T 2 [pN.argId, cK]
       srcIx <- emitAlu AluAdd i64T 2 [srcR, pK.argId]
       dstIx <- emitBlockedNIndex 64 2 pK.argId pN.argId cK
       val   <- emitLoad elT 2 pSrc.argId srcIx
       stDst <- emitStore 2 pDst.argId dstIx val
       r2t   <- emitUnitRet 2
       rnK   <- emitRange AxisGlobal 1 cK 2
       r1t   <- emitUnitRet 1
       rnN   <- emitRange AxisGlobal 0 cN 1
       r0t   <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody    [pSrc, pDst] [] [rnN]        r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody [pN] []         [rnK]        r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody [pK] []         [val, stDst] r2t ]

||| Shared per-chunk logit body for Stage-1 Fused Online Vocabulary reductions.
||| Returns `(pC, col, valid, z, bodyStmts, dotRegionNode)`.
emitVocabChunkLogit : DensePrecSpec -> RhsLayout -> (rBody, rDot : RegionId) ->
                      UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Operand (TInt W64 Signed) ->
                      UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                      Maybe UOpId -> Operand TF32 ->
                      BuildM (IndexParam rBody, UOpId, UOpId, UOpId, List UOpId, RegionNode)
emitVocabChunkLogit ps layout rBody rDot pA pB pI pChunk cV cK cChunkCols pInvTemp pSoftcap cZeroI64 cI32Zero mMask zDot = do
  let inT = floatTy ps.inDt
  pC        <- reductionIndex rBody
  chunkBase <- emitAlu AluMul i64T rBody [pChunk, cChunkCols]
  col       <- emitAlu AluAdd i64T rBody [chunkBase, pC.counter]
  inBounds  <- emitAlu AluSLt TBool rBody [col, cV]
  (valid, maskStmts) <- case mMask of
    Nothing    => pure (inBounds, the (List UOpId) [])
    Just pMask => do
      safeCol <- emitWhere i64T rBody inBounds col cZeroI64
      mVal    <- emitLoad i32T rBody pMask safeCol
      mNz     <- emitAlu AluNe TBool rBody [mVal, cI32Zero]
      vAll    <- emitBoolAnd rBody inBounds mNz
      pure (vAll, [mVal])
  pKi   <- reductionIndex rDot
  iK    <- emitAlu AluMul i64T rDot [pI, cK.ref]
  aIx   <- emitAlu AluAdd i64T rDot [iK, pKi.counter]
  aV    <- emitLoad inT rDot pA aIx
  bIx   <- emitRhsIndex layout rDot pKi.counter col cV cK.ref
  bV    <- emitLoad inT rDot pB bIx
  let psF32 = { accDt := DtF32 } ps
  aW    <- emitAccumOperand psF32 rDot aV
  bW    <- emitAccumOperand psF32 rDot bV
  pr    <- aluValue AluFMul TF32 rDot [aW, bW]
  (dot, dotRgn) <- emitReduce matrixArithmetic AcAdd rBody cK zDot rDot pKi [aV, bV] pr
  z0     <- emitAlu AluFMul TF32 rBody [dot.ref, pInvTemp]
  cZeroF <- emitFloatBits TF32 f64PosZeroBits rBody
  hasCap <- emitAlu AluFLt TBool rBody [cZeroF, pSoftcap]
  scaled <- emitAlu AluFDiv TF32 rBody [z0, pSoftcap]
  th     <- emitTanhF32 rBody scaled
  capped <- emitAlu AluFMul TF32 rBody [pSoftcap, th]
  z      <- emitWhere TF32 rBody hasCap capped z0
  pure (pC, col, valid, z, maskStmts ++ [dot.ref], dotRgn)

||| Stage-1 Fused Online Vocabulary Contraction (`rows x cols x inner` split across
||| `numChunks` chunks of width `ceilDiv (ceilDiv cols 64) numChunks * 64`).
||| Computes per-chunk `(partMax, partSum, partW, partArgmax)` directly from the
||| temperature-scaled, overflow-safe softcapped dot products without materializing `[M, V]` logits.
mkVocabFusedStage1Fn : String -> Nat -> Nat -> Nat -> Nat -> DensePrec -> RhsLayout -> Bool -> FnGraph
mkVocabFusedStage1Fn nm rows cols inner numChunks prec layout hasMask =
  let ps        = densePrecSpec prec
      inT       = floatTy ps.inDt
      inArr     = TLArray 1 inT
      fArr      = TLArray 1 TF32
      i32Arr    = TLArray 1 i32T
      effChunks = max 1 numChunks
      chunkCols = natCeilDiv (natCeilDiv cols 64) effChunks * 64
      chunkFl   = reduceOrder OrderReassocApprox
  in buildFnGraph nm TUnit $ do
       pA          <- blockParam inArr Borrow
       pB          <- blockParam inArr Borrow
       pPartMax    <- blockParam fArr Unique
       pPartSum    <- blockParam fArr Unique
       pPartW      <- blockParam fArr Unique
       pPartArgmax <- blockParam i32Arr Unique
       pInvTemp    <- blockParam TF32 Borrow
       pSoftcap    <- blockParam TF32 Borrow
       maskArg     <- if hasMask then map Just (blockParam i32Arr Borrow) else pure Nothing
       let mMask = map (.argId) maskArg
       cM          <- emitI64 (cast rows) 0
       cV          <- emitI64 (cast cols) 0
       cK          <- extent inner 0
       cNumChunks  <- emitI64 (cast effChunks) 0
       cChunkCols  <- extent chunkCols 0
       cZeroI64    <- emitI64 0 0
       cI32Zero    <- int32 0 0
       cI32Max     <- int32 i32MaxVal 0
       pI          <- blockParam i64T Borrow
       pChunk      <- blockParam i64T Borrow
       negInf      <- floatValue TF32 f64NegInfBits 2
       z0          <- floatValue TF32 0 2
       -- Chunk reduction 1: rMax = AcMax (-inf) of (where valid z (-inf))
       (pC3, _, valid3, z3, stmts3, dotR4) <-
         emitVocabChunkLogit ps layout 3 4 pA.argId pB.argId pI.argId pChunk.argId cV cK cChunkCols.ref pInvTemp.argId pSoftcap.argId cZeroI64 cI32Zero.ref mMask z0
       zMasked3 <- whereValue TF32 3 valid3 z3 negInf.ref
       (rMax, body3) <- emitReduce chunkFl AcMax 2 cChunkCols negInf 3 pC3 stmts3 zMasked3
       -- Chunk reduction 2: rSum = AcAdd (+0) of (where valid (exp(z - rMax)) 0)
       (pC5, _, valid5, z5, stmts5, dotR6) <-
         emitVocabChunkLogit ps layout 5 6 pA.argId pB.argId pI.argId pChunk.argId cV cK cChunkCols.ref pInvTemp.argId pSoftcap.argId cZeroI64 cI32Zero.ref mMask z0
       df5  <- emitAlu AluFSub TF32 5 [z5, rMax.ref]
       ex5  <- emitAlu AluExp TF32 5 [df5]
       vS5  <- whereValue TF32 5 valid5 ex5 z0.ref
       (rSum, body5) <- emitReduce chunkFl AcAdd 2 cChunkCols z0 5 pC5 stmts5 vS5
       -- Chunk reduction 3: rW = AcAdd (+0) of (where valid (exp(z - rMax) * (rMax - z)) 0)
       (pC7, _, valid7, z7, stmts7, dotR8) <-
         emitVocabChunkLogit ps layout 7 8 pA.argId pB.argId pI.argId pChunk.argId cV cK cChunkCols.ref pInvTemp.argId pSoftcap.argId cZeroI64 cI32Zero.ref mMask z0
       df7 <- emitAlu AluFSub TF32 7 [z7, rMax.ref]
       ex7 <- emitAlu AluExp TF32 7 [df7]
       sh7 <- emitAlu AluFSub TF32 7 [rMax.ref, z7]
       tm7 <- emitAlu AluFMul TF32 7 [ex7, sh7]
       vW7 <- whereValue TF32 7 valid7 tm7 z0.ref
       (rW, body7) <- emitReduce chunkFl AcAdd 2 cChunkCols z0 7 pC7 stmts7 vW7
       -- Chunk reduction 4: rArgmax = AcMin (INT32_MAX) of (where (valid && z == rMax) (i32)col INT32_MAX)
       (pC9, col9, valid9, z9, stmts9, dotR10) <-
         emitVocabChunkLogit ps layout 9 10 pA.argId pB.argId pI.argId pChunk.argId cV cK cChunkCols.ref pInvTemp.argId pSoftcap.argId cZeroI64 cI32Zero.ref mMask z0
       eq9   <- emitAlu AluFEq TBool 9 [z9, rMax.ref]
       win9  <- emitBoolAnd 9 valid9 eq9
       col32 <- emitCast CastTrunc i32T 9 col9
       vA9   <- whereValue i32T 9 win9 col32 cI32Max.ref
       (rArg, body9) <- emitReduce chunkFl AcMin 2 cChunkCols cI32Max 9 pC9 stmts9 vA9
       -- Store chunk summaries at pI.argId * cNumChunks + pChunk.argId
       outRow   <- emitAlu AluMul i64T 2 [pI.argId, cNumChunks]
       outIx    <- emitAlu AluAdd i64T 2 [outRow, pChunk.argId]
       stMax    <- emitStore 2 pPartMax.argId outIx rMax.ref
       stSum    <- emitStore 2 pPartSum.argId outIx rSum.ref
       stW      <- emitStore 2 pPartW.argId outIx rW.ref
       stArgmax <- emitStore 2 pPartArgmax.argId outIx rArg.ref
       r2t      <- emitUnitRet 2
       rnChunk  <- emitRange AxisGlobal 1 cNumChunks 2
       r1t      <- emitUnitRet 1
       rnM      <- emitRange AxisGlobal 0 cM 1
       r0t      <- emitUnitRet 0
       let rootPs = [pA, pB, pPartMax, pPartSum, pPartW, pPartArgmax, pInvTemp, pSoftcap]
                    ++ maybe [] pure maskArg
       pure [ MkRegionNode 0  Nothing  RgnFnBody     rootPs []   [rnM]                                                 r0t
            , MkRegionNode 1  (Just 0) RgnRangeBody  [pI] []     [rnChunk]                                             r1t
            , MkRegionNode 2  (Just 1) RgnRangeBody  [pChunk] [] [rMax.ref, rSum.ref, rW.ref, rArg.ref, stMax, stSum, stW, stArgmax]   r2t
            , body3
            , dotR4
            , body5
            , dotR6
            , body7
            , dotR8
            , body9
            , dotR10 ]

||| Stage-2 Deterministic Cross-Chunk Online Vocabulary Merge
||| `(partMax, partSum, partW, partArgmax, outLse, outEnt, outMax, outArgmax, pRows, pNumChunks)`.
||| The empty-row guard is part of the scalar writeback.
mkVocabOnlineMergeStage2Fn : String -> FnGraph
mkVocabOnlineMergeStage2Fn nm =
  let fArr   = TLArray 1 TF32
      i32Arr = TLArray 1 i32T
      redFl  = reduceOrder OrderReassocApprox
  in buildFnGraph nm TUnit $ do
       pPartMax    <- blockParam fArr Borrow
       pPartSum    <- blockParam fArr Borrow
       pPartW      <- blockParam fArr Borrow
       pPartArgmax <- blockParam i32Arr Borrow
       pOutLse     <- blockParam fArr Unique
       pOutEnt     <- blockParam fArr Unique
       pOutMax     <- blockParam fArr Unique
       pOutArgmax  <- blockParam i32Arr Unique
       pRows       <- blockParam i64T Borrow
       (pNumChunksArg, pNumChunks) <- typedParam i64T Borrow
       pRow        <- blockParam i64T Borrow
       rOff        <- emitAlu AluMul i64T 1 [pRow.argId, pNumChunks.ref]
       negInf      <- floatValue TF32 f64NegInfBits 1
       z0          <- floatValue TF32 0 1
       i32Max      <- int32 i32MaxVal 1
       i32Neg1     <- int32 (-1) 1
       -- Reduction 1: global max across non-empty chunks (partSum > 0)
       c1   <- reductionIndex 2
       ix1  <- emitAlu AluAdd i64T 2 [rOff, c1.counter]
       pm1  <- emitLoad TF32 2 pPartMax.argId ix1
       ps1  <- emitLoad TF32 2 pPartSum.argId ix1
       ok1  <- emitAlu AluFLt TBool 2 [z0.ref, ps1]
       v1   <- whereValue TF32 2 ok1 pm1 negInf.ref
       (rMax, body2) <- emitReduce redFl AcMax 1 pNumChunks negInf 2 c1 [pm1, ps1] v1
       -- Reduction 2: rescaled sum of exp across non-empty chunks
       c2   <- reductionIndex 3
       ix2  <- emitAlu AluAdd i64T 3 [rOff, c2.counter]
       pm2  <- emitLoad TF32 3 pPartMax.argId ix2
       ps2  <- emitLoad TF32 3 pPartSum.argId ix2
       ok2  <- emitAlu AluFLt TBool 3 [z0.ref, ps2]
       df2  <- emitAlu AluFSub TF32 3 [pm2, rMax.ref]
       ex2  <- emitAlu AluExp TF32 3 [df2]
       sc2  <- emitAlu AluFMul TF32 3 [ps2, ex2]
       v2   <- whereValue TF32 3 ok2 sc2 z0.ref
       (rSum, body3) <- emitReduce redFl AcAdd 1 pNumChunks z0 3 c2 [pm2, ps2] v2
       -- Reduction 3: rescaled Form-B shifted entropy numerator across non-empty chunks
       c3   <- reductionIndex 4
       ix3  <- emitAlu AluAdd i64T 4 [rOff, c3.counter]
       pm3  <- emitLoad TF32 4 pPartMax.argId ix3
       ps3  <- emitLoad TF32 4 pPartSum.argId ix3
       pw3  <- emitLoad TF32 4 pPartW.argId ix3
       ok3  <- emitAlu AluFLt TBool 4 [z0.ref, ps3]
       df3  <- emitAlu AluFSub TF32 4 [pm3, rMax.ref]
       ex3  <- emitAlu AluExp TF32 4 [df3]
       sh3  <- emitAlu AluFSub TF32 4 [rMax.ref, pm3]
       psSh <- emitAlu AluFMul TF32 4 [ps3, sh3]
       wSh  <- emitAlu AluFAdd TF32 4 [pw3, psSh]
       tm3  <- emitAlu AluFMul TF32 4 [wSh, ex3]
       v3   <- whereValue TF32 4 ok3 tm3 z0.ref
       (rW, body4) <- emitReduce redFl AcAdd 1 pNumChunks z0 4 c3 [pm3, ps3, pw3] v3
       -- Reduction 4: deterministic lowest-index argmax across non-empty max-achieving chunks
       c4   <- reductionIndex 5
       ix4  <- emitAlu AluAdd i64T 5 [rOff, c4.counter]
       pm4  <- emitLoad TF32 5 pPartMax.argId ix4
       ps4  <- emitLoad TF32 5 pPartSum.argId ix4
       pa4  <- emitLoad i32T 5 pPartArgmax.argId ix4
       ok4  <- emitAlu AluFLt TBool 5 [z0.ref, ps4]
       eq4  <- emitAlu AluFEq TBool 5 [pm4, rMax.ref]
       eqV4 <- emitWhere i32T 5 eq4 pa4 i32Max.ref
       v4   <- whereValue i32T 5 ok4 eqV4 i32Max.ref
       (rArg, body5) <- emitReduce redFl AcMin 1 pNumChunks i32Max 5 c4 [pm4, ps4, pa4] v4
       -- Final row outputs with explicit empty-row guard (`rSum > 0`)
       hasAny <- emitAlu AluFLt TBool 1 [z0.ref, rSum.ref]
       logSum <- emitAlu AluLog TF32 1 [rSum.ref]
       lseRaw <- emitAlu AluFAdd TF32 1 [rMax.ref, logSum]
       wDiv   <- emitAlu AluFDiv TF32 1 [rW.ref, rSum.ref]
       entRaw <- emitAlu AluFAdd TF32 1 [logSum, wDiv]
       lseOut <- emitWhere TF32 1 hasAny lseRaw negInf.ref
       entOut <- emitWhere TF32 1 hasAny entRaw z0.ref
       maxOut <- emitWhere TF32 1 hasAny rMax.ref negInf.ref
       argOut <- emitWhere i32T 1 hasAny rArg.ref i32Neg1.ref
       stLse  <- emitStore 1 pOutLse.argId pRow.argId lseOut
       stEnt  <- emitStore 1 pOutEnt.argId pRow.argId entOut
       stMax  <- emitStore 1 pOutMax.argId pRow.argId maxOut
       stArg  <- emitStore 1 pOutArgmax.argId pRow.argId argOut
       r1t    <- emitUnitRet 1
       rnR    <- emitRange AxisGlobal 0 pRows.argId 1
       r0t    <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody
                [pPartMax, pPartSum, pPartW, pPartArgmax, pOutLse, pOutEnt, pOutMax, pOutArgmax, pRows, pNumChunksArg] []
                [rnR] r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow] [] [rMax.ref, rSum.ref, rW.ref, rArg.ref, stLse, stEnt, stMax, stArg] r1t
            , body2
            , body3
            , body4
            , body5 ]

||| Explicit sparse top-K embedding gather-dot (`pOut[i, d] = sum_{t < topK} pProb[i, t] * widen(pEmb[pIdx[i, t], d])`).
||| Distinct from dense self-conditioning; lowers directly via `element_2d` (indirect gather).
mkScEmbedSparseTop64Fn : String -> Nat -> Nat -> Nat -> FnGraph
mkScEmbedSparseTop64Fn nm rows dimD topK =
  let i32Arr = TLArray 1 i32T
      fArr   = TLArray 1 TF32
      hArr   = TLArray 1 TF16
      redFl  = (reduceOrder OrderStrictFmaOnly)
  in buildFnGraph nm TUnit $ do
       pIdx    <- blockParam i32Arr Borrow
       pProb   <- blockParam fArr Borrow
       pEmb    <- blockParam hArr Borrow
       pOut    <- blockParam fArr Unique
       cM      <- emitI64 (cast rows) 0
       cD      <- emitI64 (cast dimD) 0
       cTopK   <- extent topK 0
       pI      <- blockParam i64T Borrow
       pD      <- blockParam i64T Borrow
       z0      <- floatValue TF32 0 2
       pT      <- reductionIndex 3
       rowTopK <- emitAlu AluMul i64T 3 [pI.argId, cTopK.ref]
       ptIx    <- emitAlu AluAdd i64T 3 [rowTopK, pT.counter]
       probV   <- emitLoad TF32 3 pProb.argId ptIx
       idx32   <- emitLoad i32T 3 pIdx.argId ptIx
       idx64   <- emitCast CastSExt i64T 3 idx32
       embRow  <- emitAlu AluMul i64T 3 [idx64, cD]
       embIx   <- emitAlu AluAdd i64T 3 [embRow, pD.argId]
       embH    <- emitLoad TF16 3 pEmb.argId embIx
       embF    <- emitCast CastNumWiden TF32 3 embH
       prod    <- aluValue AluFMul TF32 3 [probV, embF]
       (red, body3) <- emitReduce redFl AcAdd 2 cTopK z0 3 pT [probV, idx32, embH] prod
       oRow    <- emitAlu AluMul i64T 2 [pI.argId, cD]
       oIx     <- emitAlu AluAdd i64T 2 [oRow, pD.argId]
       stO     <- emitStore 2 pOut.argId oIx red.ref
       r2t     <- emitUnitRet 2
       rnD     <- emitRange AxisGlobal 1 cD 2
       r1t     <- emitUnitRet 1
       rnM     <- emitRange AxisGlobal 0 cM 1
       r0t     <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pIdx, pProb, pEmb, pOut] [] [rnM]             r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pI] []                      [rnD]             r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody  [pD] []                      [red.ref, stO]        r2t
            , body3 ]

buildWorkloadGraph : WorkloadSpec -> FnGraph
buildWorkloadGraph w = case w.body of
  WDense m n k prec mode                     => mkDenseFn w.name m n k prec mode
  WF16AccOverflow m n k OverflowNativeF16Acc =>
    mkDenseFn w.name m n k PrecF16 (DenseRelaxedMma RhsNormal EmitM2Live)
  WF16AccOverflow m n k OverflowWidenedF32Acc =>
    mkDenseFn w.name m n k PrecF16 (DenseRelaxedMmaWiden RhsNormal EmitM2Live)
  WGeGlu m halfN                             => mkGeGluFn w.name m halfN
  WGateUpGeGluFused m n k prec {accF32} {exactIn} lay {unblocked} =>
    mkGateUpGeGluFusedFn w.name m n k prec {accF32} {exactIn} lay {unblocked}
  WGateUpBadConst m n k                      => mkGateUpBadConstFn w.name m n k
  WSoftmax _ _ SoftmaxOnlineReassocApprox    => mkSoftmaxFn w.name OrderReassocApprox
  WSoftmax _ _ SoftmaxStrictFmaOnly          => mkSoftmaxFn w.name OrderStrictFmaOnly
  WSoftmax _ _ SoftmaxTempReassocApprox      => mkSoftmaxTempFn w.name
  WSoftmax _ _ SoftmaxAuxStoreReassocApprox  => mkSoftmaxAuxStoreFn w.name
  WVocabOnline _ _                           => mkVocabOnlineFn w.name OrderReassocApprox
  WRowSum _ _ RowSumF32Warp                  => mkRowSumFn w.name (BufFloat DtF32)  OrderReassocOnly
  WRowSum _ _ RowSumF32StrictFmaOnly         => mkRowSumFn w.name (BufFloat DtF32)  OrderStrictFmaOnly
  WRowSum _ _ RowSumI64Reassoc               => mkRowSumFn w.name BufI64            OrderReassocOnly
  WRowSum _ _ RowSumBF16Reassoc              => mkRowSumFn w.name (BufFloat DtBF16) OrderReassocOnly
  WPackBlk64 rows cols dt                    => mkPackBlk64Fn w.name rows cols dt
  WVocabFusedS1 m n k chunks prec lay maskMd =>
    let hasMask = case maskMd of VocabMasked => True; VocabUnmasked => False
    in mkVocabFusedStage1Fn w.name m n k chunks prec lay hasMask
  WVocabFusedS2 _ _                          => mkVocabOnlineMergeStage2Fn w.name
  WScSparseTop64 rows dimD topK              => mkScEmbedSparseTop64Fn w.name rows dimD topK

||| Wave 0 Gate 5 quantization honesty probe: builds a verified `w4a`-style
||| `uitofp((u32 >> 0) & 15) * sc` reduction graph over raw `u32` weights and
||| `TF32` group scales (`kw >> 1`). Must NEVER be misclassified as `ReprPacked4 _`.
mkQuantBitShiftProbeFn : FnGraph
mkQuantBitShiftProbeFn =
  let fArr  = TLArray 1 TF32
      u32T  = TInt W32 Unsigned
      uArr  = TLArray 1 u32T
      redFl = matrixArithmetic
  in buildFnGraph "wave0_quant_bitshift_probe" TUnit $ do
       pA      <- blockParam fArr Borrow
       pW      <- blockParam uArr Borrow
       pSc     <- blockParam fArr Borrow
       pC      <- blockParam fArr Unique
       cM      <- emitI64 16 0
       cN      <- emitI64 16 0
       cKw     <- extent 16 0
       cHalfKw <- emitI64 8 0
       cOneI64 <- emitI64 1 0
       cSh0    <- emitU32 0 0
       cMask15 <- emitU32 15 0
       pI      <- blockParam i64T Borrow
       pJ      <- blockParam i64T Borrow
       z0      <- floatValue TF32 0 2
       pKw     <- reductionIndex 3
       aRow    <- emitAlu AluMul i64T 3 [pI.argId, cKw.ref]
       aIx     <- emitAlu AluAdd i64T 3 [aRow, pKw.counter]
       aV      <- emitLoad TF32 3 pA.argId aIx
       wRow    <- emitAlu AluMul i64T 3 [pJ.argId, cKw.ref]
       wIx     <- emitAlu AluAdd i64T 3 [wRow, pKw.counter]
       w32     <- emitLoad u32T 3 pW.argId wIx
       sh      <- emitAlu AluShrU u32T 3 [w32, cSh0]
       nib     <- emitAlu AluAnd u32T 3 [sh, cMask15]
       fW      <- emitCast CastUIToFP TF32 3 nib
       kwHalf  <- emitAlu AluShrS i64T 3 [pKw.counter, cOneI64]
       scRow   <- emitAlu AluMul i64T 3 [pJ.argId, cHalfKw]
       scIx    <- emitAlu AluAdd i64T 3 [scRow, kwHalf]
       scV     <- emitLoad TF32 3 pSc.argId scIx
       deq     <- emitAlu AluFMul TF32 3 [fW, scV]
       pr      <- aluValue AluFMul TF32 3 [aV, deq]
       (red, body3) <- emitReduce redFl AcAdd 2 cKw z0 3 pKw [aV, w32, scV] pr
       cRow    <- emitAlu AluMul i64T 2 [pI.argId, cN]
       cIx     <- emitAlu AluAdd i64T 2 [cRow, pJ.argId]
       stC     <- emitStore 2 pC.argId cIx red.ref
       r2t     <- emitUnitRet 2
       rnN     <- emitRange AxisGlobal 1 cN 2
       r1t     <- emitUnitRet 1
       rnM     <- emitRange AxisGlobal 0 cM 1
       r0t     <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pW, pSc, pC] [] [rnM]          r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pI] []              [rnN]          r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ] []              [red.ref, stC]     r2t
            , body3 ]

-- 4. Complete Workload Catalog (Shapes Strictly in M x N x K Order)

allWorkloads : List WorkloadSpec
allWorkloads =
  [ -- Dense 256x2816x2816 (row-major B[K, N])
    MkWorkloadSpec "dense_256x2816x2816_f32"                (WDense 256 2816 2816 PrecF32     (DenseRelaxedMma      RhsNormal EmitM2Live))
  , MkWorkloadSpec "dense_256x2816x2816_f16_f32"            (WDense 256 2816 2816 PrecF16F32  (DenseRelaxedMma      RhsNormal EmitM2Live))
  , MkWorkloadSpec "dense_256x2816x2816_f16"                (WDense 256 2816 2816 PrecF16     (DenseRelaxedMma      RhsNormal EmitM2Live))
  , MkWorkloadSpec "dense_f16_explicit_widen_256x2816x2816" (WDense 256 2816 2816 PrecF16     (DenseRelaxedMmaWiden RhsNormal EmitM2Live))
  , MkWorkloadSpec "dense_256x2816x2816_bf16_f32"           (WDense 256 2816 2816 PrecBF16F32 (DenseRelaxedMma      RhsNormal EmitM2Live))
    -- Post-reduction narrow casts (widen in reduction -> F32 acc -> narrow after reduction)
  , MkWorkloadSpec "dense_cast_256x2816x2816_f16_to_f16"   (WDense 256 2816 2816 PrecF16F32CastF16   (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "dense_cast_256x2816x2816_bf16_to_bf16" (WDense 256 2816 2816 PrecBF16F32CastBF16 (DenseRelaxedMma RhsNormal EmitM2Live))
    -- Transposed RHS B[N, K] dense contractions
  , MkWorkloadSpec "dense_bt_256x2816x2816_f32"            (WDense 256 2816   2816 PrecF32     (DenseRelaxedMma RhsTransposed EmitM2Live))
  , MkWorkloadSpec "dense_bt_256x2816x2816_f16_f32"        (WDense 256 2816   2816 PrecF16F32  (DenseRelaxedMma RhsTransposed EmitM2Live))
  , MkWorkloadSpec "dense_bt_256x2816x2816_bf16_f32"       (WDense 256 2816   2816 PrecBF16F32 (DenseRelaxedMma RhsTransposed EmitM2Live))
  , MkWorkloadSpec "odd_bt_17x35x53_f16_f32"               (WDense 17  35     53   PrecF16F32  (DenseRelaxedMma RhsTransposed EmitM2Live))
  , MkWorkloadSpec "vocab_lmhead_bt_256x262144x2816_f16_f32" (WDense 256 262144 2816 PrecF16F32 (DenseRelaxedMma RhsTransposed EmitM2Live))
    -- Contraction and reduction order are separate permissions.
  , MkWorkloadSpec "dense_exact_64x64x64_f32"              (WDense 64  64 64 PrecF32 DenseExact)
  , MkWorkloadSpec "dense_contract_only_17x35x53_f32"      (WDense 17  35 53 PrecF32 DenseContractOnly)
  , MkWorkloadSpec "dense_reassoc_only_17x35x53_f32"       (WDense 17  35 53 PrecF32 DenseReassocOnly)
    -- Odd tails (non-multiple-of-tile M, N, K)
  , MkWorkloadSpec "odd_17x35x53_f32"             (WDense 17  35   53   PrecF32     (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_17x35x53_f16_f32"         (WDense 17  35   53   PrecF16F32  (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_17x35x53_bf16_f32"        (WDense 17  35   53   PrecBF16F32 (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_131x705x355_f16_f32"      (WDense 131 705  355  PrecF16F32  (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_255x2813x2819_f32"        (WDense 255 2813 2819 PrecF32     (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_255x2813x2819_f16_f32"    (WDense 255 2813 2819 PrecF16F32  (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_255x2813x2819_bf16_f32"   (WDense 255 2813 2819 PrecBF16F32 (DenseRelaxedMma RhsNormal EmitM2Live))
    -- Packed-output QKV (256x8192x2816, N = 4096 + 2048 + 2048)
  , MkWorkloadSpec "qkv_256x8192x2816_f32"        (WDense 256 8192 2816 PrecF32     (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "qkv_256x8192x2816_f16_f32"    (WDense 256 8192 2816 PrecF16F32  (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "qkv_256x8192x2816_bf16_f32"   (WDense 256 8192 2816 PrecBF16F32 (DenseRelaxedMma RhsNormal EmitM2Live))
    -- GateUp + GeGLU (256x4224x2816 -> 256x2112) & paired-accumulator fused MMA
  , MkWorkloadSpec "gateup_256x4224x2816_f32"               (WDense 256 4224 2816 PrecF32     (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "gateup_256x4224x2816_f16_f32"           (WDense 256 4224 2816 PrecF16F32  (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "gateup_256x4224x2816_bf16_f32"          (WDense 256 4224 2816 PrecBF16F32 (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "geglu_256x2112_f32"                     (WGeGlu 256 2112)
  , MkWorkloadSpec "gateup_geglu_fused_256x2112x2816_f32"      (WGateUpGeGluFused 256 2112 2816 PrecF32           RhsNormal)
  , MkWorkloadSpec "gateup_geglu_fused_256x2112x2816_f16_f32"  (WGateUpGeGluFused 256 2112 2816 PrecF16F32        RhsNormal)
  , MkWorkloadSpec "gateup_geglu_fused_256x2112x2816_bf16_f32" (WGateUpGeGluFused 256 2112 2816 PrecBF16F32       RhsNormal)
  , MkWorkloadSpec "gateup_geglu_fused_256x2112x2816_f16_cast" (WGateUpGeGluFused 256 2112 2816 PrecF16F32CastF16 RhsNormal)
  , MkWorkloadSpec "gateup_geglu_fused_odd_17x35x53_f32"       (WGateUpGeGluFused 17  35   53   PrecF32           RhsNormal)
  , MkWorkloadSpec "gateup_geglu_fused_bt_256x2112x2816_f16_f32" (WGateUpGeGluFused 256 2112 2816 PrecF16F32      RhsTransposed)
    -- Negative soundness check: corrupted GELU constant 0.044716 must refuse MMA
  , MkWorkloadSpec "gateup_bad_const_17x35x53_f32"             (WGateUpBadConst 17 35 53)
    -- Vocabulary 256x262144x2816 + row-wise Softmax + online LSE/Entropy/Max
  , MkWorkloadSpec "vocab_lmhead_256x262144x2816_f32"      (WDense 256 262144 2816 PrecF32     (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "vocab_lmhead_256x262144x2816_f16_f32"  (WDense 256 262144 2816 PrecF16F32  (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "vocab_lmhead_256x262144x2816_bf16_f32" (WDense 256 262144 2816 PrecBF16F32 (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "vocab_softmax_256x262144_f32"          (WSoftmax 256 262144 SoftmaxOnlineReassocApprox)
  , MkWorkloadSpec "softmax_1x262144_f32"                  (WSoftmax 1   262144 SoftmaxOnlineReassocApprox)
  , MkWorkloadSpec "softmax_17x1027_f32"                   (WSoftmax 17  1027   SoftmaxOnlineReassocApprox)
  , MkWorkloadSpec "softmax_255x1027_f32"                  (WSoftmax 255 1027   SoftmaxOnlineReassocApprox)
  , MkWorkloadSpec "softmax_257x4099_f32"                  (WSoftmax 257 4099   SoftmaxOnlineReassocApprox)
  , MkWorkloadSpec "softmax_0x1027_f32"                    (WSoftmax 0   1027   SoftmaxOnlineReassocApprox)
  , MkWorkloadSpec "vocab_online_lse_ent_256x262144_f32"   (WVocabOnline 256 262144)
  , MkWorkloadSpec "vocab_online_lse_ent_1x262144_f32"     (WVocabOnline 1   262144)
  , MkWorkloadSpec "vocab_online_lse_ent_odd_17x1027_f32"  (WVocabOnline 17  1027)
  , MkWorkloadSpec "vocab_online_lse_ent_255x1027_f32"     (WVocabOnline 255 1027)
  , MkWorkloadSpec "vocab_online_lse_ent_257x4099_f32"     (WVocabOnline 257 4099)
  , MkWorkloadSpec "vocab_online_lse_ent_0x1027_f32"       (WVocabOnline 0   1027)
    -- Cooperative 1-warp-per-row reduction (reassociation only)
  , MkWorkloadSpec "row_sum_warp_17x1027_f32"              (WRowSum 17  1027 RowSumF32Warp)
  , MkWorkloadSpec "row_sum_warp_257x4099_f32"             (WRowSum 257 4099 RowSumF32Warp)
    -- Strict reduction order preservation (FMA only)
  , MkWorkloadSpec "row_sum_strict_fma_only_17x1027_f32"   (WRowSum  17 1027 RowSumF32StrictFmaOnly)
  , MkWorkloadSpec "softmax_strict_fma_only_17x1027_f32"   (WSoftmax 17 1027 SoftmaxStrictFmaOnly)
    -- Wave 0 Gate 2: Lane-0 partial-result elimination (i64 and bf16 lack Metal simd_sum)
  , MkWorkloadSpec "row_sum_i64_1x64"                      (WRowSum 1 64 RowSumI64Reassoc)
  , MkWorkloadSpec "row_sum_bf16_1x32"                     (WRowSum 1 32 RowSumBF16Reassoc)
    -- Scaled inputs and an intervening write exercise distinct row schedules.
  , MkWorkloadSpec "softmax_temp_17x257_f32"               (WSoftmax 17 257 SoftmaxTempReassocApprox)
  , MkWorkloadSpec "softmax_aux_store_17x257_f32"          (WSoftmax 17 257 SoftmaxAuxStoreReassocApprox)
    -- Wave 0 Gate 4: Live silicon PrecF16 (simdgroup_half8x8 -> +Inf) vs widened (simdgroup_float8x8 -> 0.0h)
  , MkWorkloadSpec "f16_acc_overflow_1x1x2048"             (WF16AccOverflow 1 1 2048 OverflowNativeF16Acc)
  , MkWorkloadSpec "f16_acc_overflow_widened_1x1x2048"     (WF16AccOverflow 1 1 2048 OverflowWidenedF32Acc)
    -- Target smoke-checks (emit_only)
  , MkWorkloadSpec "m5_dense_256x2816x2816_bf16_f32"       (WDense 256 2816 2816 PrecBF16F32 (DenseRelaxedMma RhsNormal EmitM5Simd))
  , MkWorkloadSpec "m5coop_dense_256x2816x2816_f16_f32"    (WDense 256 2816 2816 PrecF16F32  (DenseRelaxedMma RhsNormal EmitM5Coop))
    -- Wave C: Blocked-N packing (`W[N, K] -> W_blk[N/64, K, 64]`)
  , MkWorkloadSpec "pack_blk64_262144x2816_f16"            (WPackBlk64 262144 2816 DtF16)
  , MkWorkloadSpec "pack_blk64_262144x2816_bf16"           (WPackBlk64 262144 2816 DtBF16)
  , MkWorkloadSpec "pack_blk64_262144x2816_f32"            (WPackBlk64 262144 2816 DtF32)
    -- Wave C: Blocked-N vocabulary LM-head GEMMs
  , MkWorkloadSpec "vocab_lmhead_blk64_256x262144x2816_f16_f32"  (WDense 256 262144 2816 PrecF16F32  (DenseRelaxedMma (RhsBlockedN 64) EmitM2Live))
  , MkWorkloadSpec "vocab_lmhead_blk64_256x262144x2816_bf16_f32" (WDense 256 262144 2816 PrecBF16F32 (DenseRelaxedMma (RhsBlockedN 64) EmitM2Live))
  , MkWorkloadSpec "vocab_lmhead_blk64_256x262144x2816_f32"      (WDense 256 262144 2816 PrecF32     (DenseRelaxedMma (RhsBlockedN 64) EmitM2Live))
    -- Wave C: Explicit opt-in BF16 -> FP16 -> FP32 rounding contract (distinct from exact BF16)
  , MkWorkloadSpec "dense_bf16_via_fp16_256x2816x2816"     (WDense 256 2816 2816 PrecBF16ViaF16F32 (DenseRelaxedMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "gateup_256x4224x2816_bf16_via_fp16"    (WDense 256 4224 2816 PrecBF16ViaF16F32 (DenseRelaxedMma RhsNormal EmitM2Live))
    -- Wave C: 2-dispatch Fused Online Vocabulary (Stage 1 + Stage 2)
  , MkWorkloadSpec "vocab_fused_s1_256x262144x2816_f16_f32"  (WVocabFusedS1 256 262144 2816 64 PrecF16F32  (RhsBlockedN 64) VocabUnmasked)
  , MkWorkloadSpec "vocab_fused_s1_256x262144x2816_bf16_f32" (WVocabFusedS1 256 262144 2816 64 PrecBF16F32 (RhsBlockedN 64) VocabUnmasked)
  , MkWorkloadSpec "vocab_fused_s1_odd_17x4099x53_f32"       (WVocabFusedS1 17  4099   53   8  PrecF32     RhsNormal        VocabUnmasked)
  , MkWorkloadSpec "vocab_fused_s1_adv_17x515x53_f32"        (WVocabFusedS1 17  515    53   8  PrecF32     RhsNormal        VocabMasked)
  , MkWorkloadSpec "vocab_fused_s2_merge_f32"                (WVocabFusedS2 256 64)
    -- Wave C: Explicit sparse top-64 continuous embedding gather-dot
  , MkWorkloadSpec "sc_embed_sparse_top64_256x2816_f16_f32"  (WScSparseTop64 256 2816 64)
  ]

-- 5. Boundary Verification, Kernel Extraction, Emission & Manifest Formatting

startsWithChars : List Char -> List Char -> Bool
startsWithChars []        _         = True
startsWithChars (_ :: _)  []        = False
startsWithChars (x :: xs) (y :: ys) = x == y && startsWithChars xs ys

containsChars : List Char -> List Char -> Bool
containsChars needle []         = isNil needle
containsChars needle hs@(_ :: t) = startsWithChars needle hs || containsChars needle t

containsSubstr : String -> String -> Bool
containsSubstr needle haystack = containsChars (unpack needle) (unpack haystack)

data DetectedAccFrag = DetHalf8x8 | DetFloat8x8 | DetCoop | DetScalar

detectedAccFragStr : DetectedAccFrag -> String
detectedAccFragStr DetHalf8x8  = "simdgroup_half8x8"
detectedAccFragStr DetFloat8x8 = "simdgroup_float8x8"
detectedAccFragStr DetCoop     = "cooperative_tensor"
detectedAccFragStr DetScalar   = "scalar"

verifyEmittedMsl : String -> ExpectedAccFrag -> String -> Either String DetectedAccFrag
verifyEmittedMsl nm exp msl =
  let hasHalf  = containsSubstr "simdgroup_half8x8 acc" msl
      hasFloat = containsSubstr "simdgroup_float8x8 acc" msl
      hasHdr   = containsSubstr "// idris-mma-contract:" msl
  in case exp of
       AccFragHalf8x8 =>
         if not hasHalf
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": expected 'simdgroup_half8x8 acc'")
         else if hasFloat
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": unexpected 'simdgroup_float8x8 acc' on native FP16 acc")
         else if not hasHdr
           then Left ("MSL header missing for " ++ nm ++ ": expected '// idris-mma-contract:'")
         else Right DetHalf8x8
       AccFragFloat8x8 =>
         if not hasFloat
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": expected 'simdgroup_float8x8 acc'")
         else if hasHalf
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": unexpected 'simdgroup_half8x8 acc' on FP32 acc")
         else if not hasHdr
           then Left ("MSL header missing for " ++ nm ++ ": expected '// idris-mma-contract:'")
         else Right DetFloat8x8
       AccFragCoopTensor =>
         if hasHalf || hasFloat || not hasHdr || not (containsSubstr "matmul2d<" msl)
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": missing cooperative matrix multiply")
         else Right DetCoop
       AccFragScalar =>
         if hasHalf || hasFloat
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": unexpected simdgroup MMA acc on non-MMA kernel")
         else Right DetScalar

graphContractName : GpuKernelSpec p -> String
graphContractName spec = case spec.launch of
  MapTiledMma mm => fpContractName mm.desc.fpContract
  _ => fpContractName (fromMaybe fpContractStrict (head' (mapMaybe projection spec.body.nodes)))
  where
    projection : UOpNode -> Maybe FpContract
    projection n = case n.instr of
      InstReduce _ f _ => Just f
      _ => Nothing

warpReduction : LaunchMapping p -> Bool
warpReduction (MapWarpPerRow {}) = True
warpReduction (MapGroupPerRow {}) = True
warpReduction (MapGlobalReduce {}) = True
warpReduction (MapSingleGroup {}) = True
warpReduction _ = False

record EmittedWorkload where
  constructor MkEmittedWorkload
  name        : String
  metalFile   : String
  mslSource   : String
  manifestRow : String
  execution   : EmitProfile
  note        : String
  isF16MmaOut : Bool
  diagNote    : Maybe String

||| Boundary-checked launch summary returned by `verifyLaunchContract`.
||| Downstream formatting and diagnostics consume these fields directly without re-parsing `spec.launch`.
record VerifiedLaunch where
  constructor MkVerifiedLaunch
  vlMode       : String
  vlGridXRule  : String
  vlGridYRule  : String
  vlGridZRule  : String
  vlDescriptor : String
  gx, gy, gz, bz : Nat

boolBit : Bool -> String
boolBit True  = "1"
boolBit False = "0"

verifyLaunchContract : {p : GpuProfileId} -> String -> WorkloadMeta -> GpuKernelSpec p -> Either String VerifiedLaunch
verifyLaunchContract nm meta spec =
  let exp          = meta.wmExpected
      expMma       = expectedUsesMma exp
      expWarp      = expectedUsesWarp exp
      expMode      = expectedLaunchMode exp
      gotMode      = launchModeName spec.launch
      (rx, ry, rz) = launchGridRules spec.launch
      gxRule       = formatGridAxisRule rx
      gyRule       = formatGridAxisRule ry
      gzRule       = formatGridAxisRule rz
      desc         = formatLaunchDescriptor spec.launch
  in if spec.usesTensorMma /= expMma
       then Left ("MMA mismatch for " ++ nm ++ ": expected usesMma="
                  ++ boolBit expMma ++ ", got " ++ boolBit spec.usesTensorMma)
     else if (warpReduction spec.launch) /= expWarp
       then Left ("warp-reduce mismatch for " ++ nm ++ ": expected usesWarp="
                  ++ boolBit expWarp ++ ", got " ++ boolBit (warpReduction spec.launch))
     else if gotMode /= expMode
       then Left ("launchMode mismatch for " ++ nm ++ ": expected "
                  ++ expMode ++ ", got " ++ gotMode ++ " (" ++ desc ++ ")")
     else case projectGrid spec.launch argument of
       Left err => Left (nm ++ ": " ++ show err)
       Right DispatchEmpty => if meta.wmM == 0 then Right (MkVerifiedLaunch gotMode gxRule gyRule gzRule desc 0 1 1 1)
                               else Left (nm ++ ": unexpected empty grid")
       Right (DispatchRun x y z _ _ b) => Right (MkVerifiedLaunch gotMode gxRule gyRule gzRule desc x y z b)
  where
    -- Parametric workloads pass rows and columns immediately after the
    -- buffers. Both affect addresses even for a one-dimensional grid.
    argument : Nat -> Maybe Integer
    argument slot =
      let m = length (takeWhile (isArrayTy . (.ty)) spec.params)
      in if slot == m then Just (cast meta.wmM)
         else if slot == S m then Just (cast meta.wmN) else Nothing


record ManifestCtx where
  constructor MkManifestCtx
  mcWorkload  : WorkloadSpec
  mcMeta      : WorkloadMeta
  mcProfile   : GpuProfileId
  mcSpec      : GpuKernelSpec mcProfile
  mcLaunch    : VerifiedLaunch
  mcTileM     : Nat
  mcTileN     : Nat
  mcTileK     : Nat
  mcMetalFile : String

||| Single-source 24-column manifest schema: `(columnName, cellExtractor)`.
||| Header and data rows derive from this `Vect 24`, so column count or order drift is unrepresentable.
manifestColumns : Vect 24 (String, ManifestCtx -> String)
manifestColumns =
  [ ("name",        \c => c.mcWorkload.name)
  , ("kind",        \c => manifestKindStr c.mcMeta.wmKind)
  , ("in_ty",       \c => bufferDTypeName c.mcMeta.wmInDt)
  , ("out_ty",      \c => bufferDTypeName c.mcMeta.wmOutDt)
  , ("M",           \c => show c.mcMeta.wmM)
  , ("N",           \c => show c.mcMeta.wmN)
  , ("K",           \c => show c.mcMeta.wmK)
  , ("launchMode",  \c => c.mcLaunch.vlMode)
  , ("gridXRule",   \c => c.mcLaunch.vlGridXRule)
  , ("gridYRule",   \c => c.mcLaunch.vlGridYRule)
  , ("gridZRule",   \c => c.mcLaunch.vlGridZRule)
  , ("gridX",       \c => show c.mcLaunch.gx)
  , ("gridY",       \c => show c.mcLaunch.gy)
  , ("gridZ",       \c => show c.mcLaunch.gz)
  , ("blockX",      \c => show c.mcSpec.blockX)
  , ("blockY",      \c => show c.mcSpec.blockY)
  , ("blockZ",      \c => show c.mcLaunch.bz)
  , ("sharedBytes", \c => show c.mcSpec.sharedMemBytes)
  , ("usesMma",     \c => boolBit c.mcSpec.usesTensorMma)
  , ("usesWarp",    \c => boolBit (warpReduction c.mcSpec.launch))
  , ("tileM",       \c => show c.mcTileM)
  , ("tileN",       \c => show c.mcTileN)
  , ("tileK",       \c => show c.mcTileK)
  , ("metalFile",   \c => c.mcMetalFile)
  ]

manifestHeader : String
manifestHeader = joinBy "\t" (toList (map (\(hdr, _) => hdr) manifestColumns))

formatManifestRow : {p : GpuProfileId} -> WorkloadSpec -> WorkloadMeta -> GpuKernelSpec p -> VerifiedLaunch -> String -> String
formatManifestRow {p} w meta spec vl metalFile =
  let (tm, tn, tk) = case spec.launch of
                       MapTiledMma mm => (mm.sched.tileM, mm.sched.tileN, mm.sched.tileK)
                       _ => (0, 0, 0)
      ctx = MkManifestCtx w meta p spec vl tm tn tk metalFile
  in joinBy "\t" (toList (map (\(_, cell) => cell ctx) manifestColumns))

isBufF16 : BufferDType -> Bool
isBufF16 (BufFloat DtF16) = True
isBufF16 _                = False

-- A workload chooses its operation and profile explicitly. A failed choice is fatal.
request : {p : GpuProfileId} -> {auto 0 apple : gpuBackend p = BackendMetal} -> WorkloadMeta -> PlanRequest p
request {apple} meta = case meta.wmExpected of
  ExpectGroupPerRow => ReqGroupReduce {isMetal = apple}
  ExpectWarpPerRow => ReqWarpReduce
  ExpectTiledMma => case meta.wmProfile of
    EmitM5Simd => ReqMatrixFixed (MkContractionSchedule 64 64 32 2 2 128 1 False False 0 1 False False 0 1 1 TileSimdgroupMma 0)
    _ => ReqMatrixAuto
  _ => ReqElement

emitOneWorkload : WorkloadSpec -> Either String EmittedWorkload
emitOneWorkload w =
  let meta = workloadMeta w.body in
  case meta.wmProfile of
    EmitM2Live => emitOn ProfMetalM2Max meta
    _ => emitOn ProfMetalM5Ultra meta
  where
    emitOn : (p : GpuProfileId) -> {auto 0 apple : gpuBackend p = BackendMetal} ->
             WorkloadMeta -> Either String EmittedWorkload
    emitOn p {apple} meta = do
      let file = w.name ++ ".metal"
      kernel <- verifyKernel (gpuProfileTarget p) (buildWorkloadGraph w)
      Right spec <- pure (planGpuKernel p (request {p} {apple} meta) kernel)
        | Left err => Left (w.name ++ ": " ++ show err)
      vl <- verifyLaunchContract w.name meta spec
      source <- emitMetal {p} {apple} [spec]
      unless (containsSubstr ("kernel void " ++ w.name ++ "(") source) $
        Left ("missing entry point " ++ w.name)
      case meta.wmProfile of
        EmitM2Live => Right ()
        _ => unless (containsSubstr "// metal-m5-ultra" source) $
               Left ("missing M5 profile " ++ w.name)
      detAcc <- verifyEmittedMsl w.name meta.wmAccFrag source
      let note = "contract=" ++ graphContractName spec ++ ",acc_frag=" ++ detectedAccFragStr detAcc
          row = formatManifestRow w meta spec vl file
          f16 = spec.usesTensorMma && isBufF16 meta.wmInDt && isBufF16 meta.wmOutDt
          diag = if spec.usesTensorMma then Nothing else Just (w.name ++ " [" ++ vl.vlDescriptor ++ "; " ++ note ++ "]")
      Right (MkEmittedWorkload w.name file source row meta.wmProfile note f16 diag)

emitAllWorkloads : List WorkloadSpec -> Either String (List EmittedWorkload)
emitAllWorkloads [] = Right []
emitAllWorkloads (w :: ws) = do
  x  <- emitOneWorkload w
  xs <- emitAllWorkloads ws
  Right (x :: xs)

verifyWave0QuantHonesty : Either String String
verifyWave0QuantHonesty = do
  let fg = mkQuantBitShiftProbeFn
  Right _ <- pure (verifyFn PhPostArrays emptyTypeEnv [] [] fg)
    | Left err => Left ("quantization probe failed verifyFn: " ++ show err)
  case parseSeededContraction fg of
    Right (desc, _) => case desc.inputTy of
      TPacked4 _ => Left "raw u32 shift/mask was misclassified as a packed FP4 contraction"
      _ => Right "raw u32 shift/mask is not FP4"
    Left _ => Right "raw u32 shift/mask is not a direct contraction"

-- 6. CLI Entrypoint (`EmitContractions <out_dir>`)

ensureDir : String -> IO (Either String ())
ensureDir dir = do
  res <- createDir dir
  case res of
    Right ()        => pure (Right ())
    Left FileExists => pure (Right ())
    Left err        => pure (Left ("failed to create output directory " ++ dir ++ ": " ++ show err))

writeShaders : String -> List EmittedWorkload -> IO (Either String ())
writeShaders _   []        = pure (Right ())
writeShaders dir (e :: es) = do
  res <- writeFile (dir ++ "/" ++ e.metalFile) e.mslSource
  case res of
    Left err => pure (Left ("failed writing " ++ e.metalFile ++ ": " ++ show err))
    Right () => writeShaders dir es

writeManifests : String -> List EmittedWorkload -> IO (Either FileError ())
writeManifests dir emitted = do
  let (measured, unrun) = partition live emitted
  Right () <- save "emit-only.tsv" unrun | Left err => pure (Left err)
  putStrLn ("Hardware manifest " ++ show (length measured) ++
            ", unrun M5 emission checks " ++ show (length unrun))
  save "manifest.tsv" measured
  where
    live : EmittedWorkload -> Bool
    live w = case w.execution of
      EmitM2Live => True
      _ => False
    save : String -> List EmittedWorkload -> IO (Either FileError ())
    save file rows = writeFile (dir ++ "/" ++ file) (fastUnlines (manifestHeader :: map (.manifestRow) rows))

printDiags : List EmittedWorkload -> IO ()
printDiags []        = pure ()
printDiags (e :: es) = do
  case e.diagNote of
    Just msg => putStrLn ("  [non-MMA] " ++ msg)
    Nothing  => pure ()
  printDiags es

printMmaContracts : List EmittedWorkload -> IO ()
printMmaContracts []        = pure ()
printMmaContracts (e :: es) = do
  if e.isF16MmaOut
    then putStrLn ("  [wave0-mma-acc] " ++ e.name ++ ": " ++ e.note)
    else pure ()
  printMmaContracts es

parseOutDir : List String -> Either String String
parseOutDir (_ :: "--out-dir" :: d :: _) = Right d
parseOutDir (_ :: d :: _)                = Right d
parseOutDir _                            = Left "usage: EmitContractions <out_dir>"

export
covering
main : IO ()
main = do
  args <- getArgs
  case parseOutDir args of
    Left usage => do
      putStrLn usage
      exitWith (ExitFailure 1)
    Right outDir =>
      case verifyWave0QuantHonesty of
        Left err => do
          putStrLn ("EmitContractions FAILED: " ++ err)
          exitWith (ExitFailure 1)
        Right quantMsg =>
          case emitAllWorkloads allWorkloads of
            Left err => do
              putStrLn ("EmitContractions FAILED: " ++ err)
              exitWith (ExitFailure 1)
            Right emitted => do
              dirRes <- ensureDir outDir
              case dirRes of
                Left err => do
                  putStrLn ("EmitContractions FAILED: " ++ err)
                  exitWith (ExitFailure 1)
                Right () => do
                  shRes <- writeShaders outDir emitted
                  case shRes of
                    Left err => do
                      putStrLn ("EmitContractions FAILED: " ++ err)
                      exitWith (ExitFailure 1)
                    Right () => do
                      mRes <- writeManifests outDir emitted
                      case mRes of
                        Left err => do
                          putStrLn ("EmitContractions FAILED writing manifest.tsv: " ++ show err)
                          exitWith (ExitFailure 1)
                        Right () => do
                          let mmaCnt = length (filter (\e => isNothing e.diagNote) emitted)
                          putStrLn quantMsg
                          putStrLn ("EmitContractions: verified and emitted " ++ show (length emitted)
                                    ++ " Metal shaders (" ++ show mmaCnt ++ " MMA) to " ++ outDir)
                          printMmaContracts emitted
                          printDiags emitted
