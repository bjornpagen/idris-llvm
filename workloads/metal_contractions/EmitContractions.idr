-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Check each selected contraction and request its exact GPUP image.
module EmitContractions

import Array as Arr
import Array.Device
import Array.Device.Graph
import Data.Bits
import Data.DPair
import Data.List
import Data.Maybe
import Data.String
import Data.Vect
import Front
import System
import System.Directory
import System.File
import UOp.Arena
import UOp.Bits
import UOp.Emit.Delivery
import UOp.Emit.GpuBatch
import UOp.Emit.GpuCommon
import UOp.Emit.Metal
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Request
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- Workload-specific constants

i32MaxVal : Integer
i32MaxVal = 2147483647

f64HalfBits, f64OneBits, f64TwoBits, f64GeluCoeffBits, f64BadGeluCoeffBits, f64Sqrt2OverPiBits : Bits64
f64HalfBits = 0x3FE0000000000000
f64OneBits = 0x3FF0000000000000
f64TwoBits = 0x4000000000000000
f64GeluCoeffBits = 0x3FA6E4E26D4801F7 -- 0.044715 (F32 0x3D372713)
f64BadGeluCoeffBits = 0x3FA6E503FB374363 -- 0.044716 (F32 0x3D372820, off from 0.044715)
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

fmaOnly, reassocOnly, reassocApprox, matrixArithmetic : FpContract
fmaOnly = {allowFma := True} fpContractStrict
reassocOnly = {allowReassoc := True} fpContractStrict
reassocApprox = {allowApproxMath := True} reassocOnly
matrixArithmetic = {allowFma := True} reassocOnly

data EmitProfile = EmitM2Live | EmitSimd AppleFamily | EmitCoop AppleFamily

metalTier : EmitProfile -> MetalTier
metalTier EmitM2Live = MetalM2
metalTier (EmitSimd f) = MetalFamily f
metalTier (EmitCoop f) = MetalFamily f

data DenseMode
  = DenseExact
  | DenseContractOnly
  | DenseReassocOnly
  | DenseRelaxedMma      RhsLayout EmitProfile
  | DenseRelaxedMmaWiden RhsLayout EmitProfile

bufferZero : (dt : BufferDType) -> RegionId -> BuildM (Operand (bufferTy dt))
bufferZero (BufFloat dt) = floatValue (floatTy dt) {flt = floatProof dt} 0
bufferZero BufI64 = extent 0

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
  = RowSumF32Reassoc
  | RowSumF32StrictFmaOnly
  | RowSumI64Reassoc
  | RowSumBF16Reassoc

||| Closed FP16 overflow silicon-divergence pair (`simdgroup_half8x8` vs explicit widened `simdgroup_float8x8`).
data F16OverflowMode = OverflowRelaxedMmaF16Acc | OverflowRelaxedMmaWidenF32Acc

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
                      FpContract -> WorkloadBody
  WGateUpBadConst   : (rows : Nat) -> (halfCols : Nat) -> (inner : Nat) -> WorkloadBody
  WSoftmax          : (rows : Nat) -> (cols : Nat) -> SoftmaxVariant -> WorkloadBody
  WVocabOnline      : (rows : Nat) -> (cols : Nat) -> FpContract -> WorkloadBody
  WRowSum           : (rows : Nat) -> (cols : Nat) -> RowSumVariant -> WorkloadBody
  WPackBlk64        : (rows : Nat) -> (cols : Nat) -> FloatDType -> WorkloadBody
  WVocabFusedS1     : (rows : Nat) -> (cols : Nat) -> (inner : Nat) ->
                      (numChunks : Nat) -> {auto 0 posChunks : (numChunks > 0) = True} ->
                      (prec : DensePrec) -> {auto 0 accF32 : denseAccDType prec = DtF32} ->
                      {auto 0 exactIn : denseRounding prec = InputExact} ->
                      RhsLayout -> VocabMaskMode -> (dot, chunk : FpContract) -> WorkloadBody
  WVocabFusedS2     : (rows : Nat) -> (numChunks : Nat) -> FpContract -> WorkloadBody
  WScSparseTop64    : (rows : Nat) -> (dimD : Nat) -> (topK : Nat) -> FpContract -> WorkloadBody

record WorkloadSpec where
  constructor MkWorkloadSpec
  name : String
  body : WorkloadBody

||| The catalog fixes the expected launch and arithmetic before scheduling.
record WorkloadMeta where
  constructor MkWorkloadMeta
  wmKernel   : KernelSource
  wmGrant    : FpContract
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
gateUpRhsStride RhsNormal       _    fullCols _  = rootNat fullCols
gateUpRhsStride RhsTransposed   _    _        cK = pure cK
gateUpRhsStride (RhsBlockedN _) Refl _        _  impossible

denseCase : String -> Nat -> Nat -> Nat -> (prec : DensePrec) -> (mode : DenseMode) ->
            {auto 0 modeOk : denseModeLegal prec mode = True} -> WorkloadMeta
denseCase nm m n k prec mode =
  let ps = densePrecSpec prec
      build : RhsLayout -> FpContract -> ManifestKind -> EmitProfile -> ExpectedLaunch -> ExpectedAccFrag -> WorkloadMeta
      build layout fp kind profile =
        MkWorkloadMeta (denseProduct nm (FixedRows m) n k prec layout fp f64PosZeroBits)
                       fp kind profile (BufFloat ps.inDt) (BufFloat ps.outDt) m n k
      scalar : ManifestKind -> FpContract -> WorkloadMeta
      scalar kind fp = build RhsNormal fp kind EmitM2Live ExpectElement2D AccFragScalar
      matrix : RhsLayout -> EmitProfile -> FloatDType -> FpContract -> WorkloadMeta
      matrix layout prof acc fp =
        let kind = case (prof, ps.rounding, acc, layout) of
              (EmitM2Live, InputViaF16, _, _) => KindDenseBf16ViaF16
              (EmitM2Live, _, DtF16, RhsNormal) => KindDenseF16Acc
              (EmitM2Live, _, _, RhsNormal) => KindDense
              (EmitM2Live, _, _, RhsTransposed) => KindDenseBT
              (EmitM2Live, _, _, RhsBlockedN _) => KindDenseBlk64
              _ => KindEmitOnly
            frag = case (prof, acc) of
              (EmitCoop _, _) => AccFragCoopTensor
              (_, DtF16) => AccFragHalf8x8
              _ => AccFragFloat8x8
        in build layout fp kind prof ExpectTiledMma frag
  in case mode of
    DenseExact => scalar KindDenseExact fpContractStrict
    DenseContractOnly => scalar KindDense fmaOnly
    DenseReassocOnly => scalar KindDense reassocOnly
    DenseRelaxedMma layout prof => matrix layout prof ps.accDt matrixArithmetic
    DenseRelaxedMmaWiden layout prof => matrix layout prof DtF32 ({allowAccWiden := True} matrixArithmetic)

-- 3. Scoped UOp graph builders

closeRows : {row : RegionId} -> List BlockArg -> UOpId -> IndexParam row ->
            List UOpId -> List RegionNode -> BuildM (List RegionNode)
closeRows {row} ports rows i stmts children = do
  (outer, bodies) <- globalRange rootId row rows i stmts children
  pure (MkRegionNode rootId Nothing RgnFnBody ports [] [outer] !(emitUnitRet rootId) :: bodies)

closeGrid : {row, col : RegionId} -> List BlockArg -> UOpId -> UOpId ->
            IndexParam row -> IndexParam col -> List UOpId -> List RegionNode -> BuildM (List RegionNode)
closeGrid {row} {col} ports rows cols i j stmts children = do
  (inner, bodies) <- globalRange row col cols j stmts children
  closeRows ports rows i [inner] bodies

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

||| Elementwise GeGLU on packed GateUp output `H[m, 2*halfCols] -> Out[m, halfCols]`.
mkGeGluFn : String -> Nat -> Nat -> FnGraph
mkGeGluFn nm rows halfCols =
  let fArr     = TLArray 1 TF32
      fullCols = halfCols + halfCols
  in buildFnGraph nm TUnit $ do
       pH    <- blockParam fArr Borrow
       pO    <- blockParam fArr Unique
       [cM,cN,cFull] <- rootDims [rows,halfCols,fullCols]
       (row ** i) <- gridAxis
       (col ** j) <- gridAxis
       hRow  <- emitAlu AluMul i64T col [i.counter, cFull]
       gIx   <- emitAlu AluAdd i64T col [hRow, j.counter]
       uBase <- emitAlu AluAdd i64T col [hRow, cN]
       uIx   <- emitAlu AluAdd i64T col [uBase, j.counter]
       gV    <- emitLoad TF32 col pH.argId gIx
       uV    <- emitLoad TF32 col pH.argId uIx
       res   <- emitGeGluF32 GeluCoeffCanonical col gV uV
       oIx   <- rowIndex col i.counter cN j.counter
       stO   <- emitStore col pO.argId oIx res
       closeGrid [pH,pO] cM cN i j [gV,uV,stO] []

||| Single-kernel fused GateUp + GeGLU with two `OpReduce AcAdd`s
||| over packed weights `B[K, 2*halfCols]` (`RhsNormal`) or `B[2*halfCols, K]`
||| (`RhsTransposed`). Widens narrow inputs to `TF32` inside both reductions,
||| evaluates overflow-safe GeGLU in `TF32`, and narrows post-activation when `outT /= TF32`.
mkGateUpGeGluFusedFn : String -> Nat -> Nat -> Nat ->
                       (prec : DensePrec) ->
                       {auto 0 accF32 : denseAccDType prec = DtF32} ->
                       {auto 0 exactIn : denseRounding prec = InputExact} ->
                       (layout : RhsLayout) ->
                       {auto 0 unblocked : isUnblockedLayout layout = True} ->
                       FpContract -> GeluCoeff -> FnGraph
mkGateUpGeGluFusedFn nm rows halfCols inner prec layout {unblocked} redFl coeff =
  let ps       = densePrecSpec prec
      inT      = floatTy ps.inDt
      outT     = floatTy ps.outDt
      aT       = TLArray 1 inT
      oT       = TLArray 1 outT
      fullCols = halfCols + halfCols
  in buildFnGraph nm TUnit $ do
       pA        <- blockParam aT Borrow
       pB        <- blockParam aT Borrow
       pO        <- blockParam oT Unique
       [cM,cN]   <- rootDims [rows,halfCols]
       cK        <- extent inner rootId
       rhsStride <- gateUpRhsStride layout unblocked fullCols cK.ref
       (row ** i) <- gridAxis
       (col ** j) <- gridAxis
       z0        <- floatValue TF32 0 col
       jUp       <- emitAlu AluAdd i64T col [j.counter, cN]
       let project : UOpId -> BuildM (Operand TF32, RegionNode)
           project = \outCol => do
             (dot ** k) <- gridAxis
             aIx <- rowIndex dot i.counter cK.ref k.counter
             aV <- emitLoad inT dot pA.argId aIx
             bIx <- emitRhsIndex layout dot k.counter outCol rhsStride cK.ref
             bV <- emitLoad inT dot pB.argId bIx
             aW <- if inT /= TF32 then emitCast CastNumWiden TF32 dot aV else pure aV
             bW <- if inT /= TF32 then emitCast CastNumWiden TF32 dot bV else pure bV
             pr <- aluValue AluFMul TF32 dot [aW,bW]
             emitReduce redFl AcAdd col cK z0 dot k [aV,bV] pr
       (redGate, gateBody) <- project j.counter
       (redUp, upBody) <- project jUp
       resF32    <- emitGeGluF32 coeff col redGate.ref redUp.ref
       resOut    <- if outT /= TF32 then convertFloat CastNumNarrow ps.outDt col resF32 else pure resF32
       oIx       <- rowIndex col i.counter cN j.counter
       stO       <- emitStore col pO.argId oIx resOut
       closeGrid [pA,pB,pO] cM cN i j [redGate.ref,redUp.ref,stO] [gateBody,upBody]

||| Negative soundness workload: shares the exact `FnGraph` structure of
||| `mkGateUpGeGluFusedFn` except the GELU cubic constant is `0.044716`
||| (`0x3FA6E503FB374363` -> F32 `0x3D372820` /= `0x3D372713`). Must be rejected
||| by `parseContractionGraph` and fall back honestly to `element_2d` (`usesMma = 0`).
mkGateUpBadConstFn : String -> Nat -> Nat -> Nat -> FnGraph
mkGateUpBadConstFn nm rows halfCols inner =
  mkGateUpGeGluFusedFn nm rows halfCols inner PrecF32 RhsNormal matrixArithmetic GeluCoeffCorrupted

-- Each traversal reads its own input. The optional row store belongs
-- between the maximum and the sum, before the column loop writes back.
softmaxRows : FpContract -> List BlockArg -> BlockArg -> BlockArg -> BlockArg -> Operand (TInt W64 Signed) ->
              (RegionId -> Operand TF32 -> BuildM (Operand TF32)) ->
              (RegionId -> UOpId -> UOpId -> BuildM (List UOpId)) -> BuildM (List RegionNode)
softmaxRows redFl ports pX pO pR pC scale afterMax = do
  (row ** i) <- gridAxis
  off <- emitAlu AluMul i64T row [i.counter, pC.ref]
  negInf <- floatValue TF32 f64NegInfBits row
  z0 <- floatValue TF32 0 row
  (peak ** a) <- gridAxis
  ix1 <- emitAlu AluAdd i64T peak [off, a.counter]
  ld1 <- loadValue TF32 peak pX.argId ix1
  val1 <- scale peak ld1
  (rMax, maxBody) <- emitReduce redFl AcMax row pC negInf peak a [ld1.ref] val1
  extra <- afterMax row i.counter rMax.ref
  let shifted : RegionId -> UOpId -> BuildM (UOpId, UOpId, Operand TF32)
      shifted = \r,j => do
        ix <- emitAlu AluAdd i64T r [off,j]
        ld <- loadValue TF32 r pX.argId ix
        val <- scale r ld
        df <- emitAlu AluFSub TF32 r [val.ref, rMax.ref]
        ex <- aluValue AluExp TF32 r [df]
        pure (ix,ld.ref,ex)
  (sum ** b) <- gridAxis
  (_,ld2,ex2) <- shifted sum b.counter
  (rSum, sumBody) <- emitReduce redFl AcAdd row pC z0 sum b [ld2] ex2
  (write ** c) <- gridAxis
  (ix3,ld3,ex3) <- shifted write c.counter
  dv <- emitAlu AluFDiv TF32 write [ex3.ref, rSum.ref]
  st <- emitStore write pO.argId ix3 dv
  ret <- emitUnitRet write
  loop <- emitRange AxisLoop row pC.ref write
  closeRows ports pR.argId i (rMax.ref :: (extra ++ [rSum.ref,loop]))
    [maxBody,sumBody,MkRegionNode write (Just row) RgnRangeBody [c.indexArg] [] [ld3,st] ret]

emitExpShift : RegionId -> UOpId -> UOpId -> BuildM (Operand TF32)
emitExpShift r x m = do
  df <- emitAlu AluFSub TF32 r [x, m]
  aluValue AluExp TF32 r [df]

emitLseAndEnt : RegionId -> UOpId -> UOpId -> UOpId -> BuildM (UOpId, UOpId)
emitLseAndEnt r rMax rSum rW = do
  logSum <- emitAlu AluLog TF32 r [rSum]
  lse    <- emitAlu AluFAdd TF32 r [rMax, logSum]
  wDiv   <- emitAlu AluFDiv TF32 r [rW, rSum]
  ent    <- emitAlu AluFAdd TF32 r [logSum, wDiv]
  pure (lse, ent)

||| All softmax variants share one row kernel; reassociation allows a group to
||| share the row and its writeback while FMA-only preserves serial order.
mkSoftmaxVariantFn : String -> SoftmaxVariant -> FpContract -> FnGraph
mkSoftmaxVariantFn nm variant redFl =
  let fArr = TLArray 1 TF32
  in buildFnGraph nm TUnit $ do
       pX <- blockParam fArr Borrow
       pO <- blockParam fArr Unique
       case variant of
         SoftmaxTempReassocApprox => do
           pR <- blockParam i64T Borrow
           (pCArg, pC) <- typedParam i64T Borrow
           pInvTemp <- blockParam TF32 Borrow
           softmaxRows redFl [pX,pO,pR,pCArg,pInvTemp] pX pO pR pC
             (\r,x => aluValue AluFMul TF32 r [x.ref,pInvTemp.argId]) (\_,_,_ => pure [])
         SoftmaxAuxStoreReassocApprox => do
           pRowMax <- blockParam fArr Unique
           pR <- blockParam i64T Borrow
           (pCArg, pC) <- typedParam i64T Borrow
           softmaxRows redFl [pX,pO,pRowMax,pR,pCArg] pX pO pR pC
             (\_,x => pure x) (\r,i,x => pure <$> emitStore r pRowMax.argId i x)
         _ => do
           pR <- blockParam i64T Borrow
           (pCArg, pC) <- typedParam i64T Borrow
           softmaxRows redFl [pX,pO,pR,pCArg] pX pO pR pC (\_,x => pure x) (\_,_,_ => pure [])

||| Row-wise online vocabulary reduction `(pX, pLse, pEnt, pMax, pR, pC)` computing
||| log-sum-exp, Form-B non-negative shifted Shannon entropy, and row maximum.
||| All three reductions contribute to the final row stores.
mkVocabOnlineFn : String -> FpContract -> FnGraph
mkVocabOnlineFn nm redFl =
  let fArr  = TLArray 1 TF32
  in buildFnGraph nm TUnit $ do
       pX     <- blockParam fArr Borrow
       pLse   <- blockParam fArr Unique
       pEnt   <- blockParam fArr Unique
       pMax   <- blockParam fArr Unique
       pR     <- blockParam i64T Borrow
       (pCArg, pC) <- typedParam i64T Borrow
       (row ** i) <- gridAxis
       rOff   <- emitAlu AluMul i64T row [i.counter, pC.ref]
       negInf <- floatValue TF32 f64NegInfBits row
       z0     <- floatValue TF32 0 row
       let readX : BuildM (r : RegionId ** (IndexParam r, Operand TF32))
           readX = do
             (r ** c) <- gridAxis
             ix <- emitAlu AluAdd i64T r [rOff, c.counter]
             ld <- loadValue TF32 r pX.argId ix
             pure (r ** (c, ld))
       (peak ** (c1, ld1)) <- readX
       (rMax, maxBody) <- emitReduce redFl AcMax row pC negInf peak c1 [ld1.ref] ld1
       (sum ** (c2, ld2)) <- readX
       ex2    <- emitExpShift sum ld2.ref rMax.ref
       (rSum, sumBody) <- emitReduce redFl AcAdd row pC z0 sum c2 [ld2.ref] ex2
       (weight ** (c3, ld3)) <- readX
       ex3    <- emitExpShift weight ld3.ref rMax.ref
       sh3    <- emitAlu AluFSub TF32 weight [rMax.ref, ld3.ref]
       tm3    <- aluValue AluFMul TF32 weight [ex3.ref, sh3]
       (rW, weightBody) <- emitReduce redFl AcAdd row pC z0 weight c3 [ld3.ref] tm3
       (lse, ent) <- emitLseAndEnt row rMax.ref rSum.ref rW.ref
       stLse  <- emitStore row pLse.argId i.counter lse
       stEnt  <- emitStore row pEnt.argId i.counter ent
       stMax  <- emitStore row pMax.argId i.counter rMax.ref
       closeRows [pX,pLse,pEnt,pMax,pR,pCArg] pR.argId i
         [rMax.ref,rSum.ref,rW.ref,stLse,stEnt,stMax] [maxBody,sumBody,weightBody]

||| Row-wise single summation `(pX, pO, pR, pC)` computing `O[row] = sum_c X[row * C + c]`.
||| `reassocOnly` (`4096`) lowers `f32` to cooperative 1-warp-per-row (`warp_per_row`),
||| while `i64` and `bf16` (lacking Metal `simd_sum` intrinsics) and `fmaOnly`
||| (`512`) stay exact sequential per row (`element_1d`).
mkRowSumFn : String -> BufferDType -> FpContract -> FnGraph
mkRowSumFn nm dt redFl =
  let elT   = bufferTy dt
      arrT  = TLArray 1 elT
  in buildFnGraph nm TUnit $ do
       pX   <- blockParam arrT Borrow
       pO   <- blockParam arrT Unique
       pR   <- blockParam i64T Borrow
       (pCArg, pC) <- typedParam i64T Borrow
       (row ** i) <- gridAxis
       rOff <- emitAlu AluMul i64T row [i.counter, pC.ref]
       z0   <- bufferZero dt row
       (col ** j) <- gridAxis
       ix   <- emitAlu AluAdd i64T col [rOff, j.counter]
       ld   <- loadValue (bufferTy dt) col pX.argId ix
       (rSum, body) <- emitReduce redFl AcAdd {ok = bufferSum dt} row pC z0 col j [ld.ref] ld
       stO  <- emitStore row pO.argId i.counter rSum.ref
       closeRows [pX,pO,pR,pCArg] pR.argId i [rSum.ref,stO] [body]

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
       [cN,cK] <- rootDims [rows,cols]
       (row ** n) <- gridAxis
       (col ** k) <- gridAxis
       srcIx <- rowIndex col n.counter cK k.counter
       dstIx <- emitBlockedNIndex 64 col k.counter n.counter cK
       val   <- emitLoad elT col pSrc.argId srcIx
       stDst <- emitStore col pDst.argId dstIx val
       closeGrid [pSrc,pDst] cN cK n k [val,stDst] []

||| Shared per-chunk logit body for Stage-1 Fused Online Vocabulary reductions.
||| Each fold owns a separate logit traversal and nested dot product.
emitVocabChunkLogit : DensePrecSpec -> RhsLayout ->
                      UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Operand (TInt W64 Signed) ->
                      UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                      Maybe UOpId -> Operand TF32 -> FpContract ->
                      BuildM (r : RegionId ** (IndexParam r, UOpId, UOpId, UOpId, List UOpId, RegionNode))
emitVocabChunkLogit ps layout pA pB pI pChunk cV cK cChunkCols pInvTemp pSoftcap cZeroI64 cI32Zero mMask zDot dotLaw = do
  let inT = floatTy ps.inDt
  (rBody ** pC) <- gridAxis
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
  (rDot ** pKi) <- gridAxis
  aIx   <- rowIndex rDot pI cK.ref pKi.counter
  aV    <- emitLoad inT rDot pA aIx
  bIx   <- emitRhsIndex layout rDot pKi.counter col cV cK.ref
  bV    <- emitLoad inT rDot pB bIx
  let psF32 = { accDt := DtF32 } ps
  aW    <- emitAccumOperand psF32 rDot aV
  bW    <- emitAccumOperand psF32 rDot bV
  pr    <- aluValue AluFMul TF32 rDot [aW, bW]
  (dot, dotRgn) <- emitReduce dotLaw AcAdd rBody cK zDot rDot pKi [aV, bV] pr
  z0     <- emitAlu AluFMul TF32 rBody [dot.ref, pInvTemp]
  cZeroF <- emitFloatBits TF32 f64PosZeroBits rBody
  hasCap <- emitAlu AluFLt TBool rBody [cZeroF, pSoftcap]
  scaled <- emitAlu AluFDiv TF32 rBody [z0, pSoftcap]
  th     <- emitTanhF32 rBody scaled
  capped <- emitAlu AluFMul TF32 rBody [pSoftcap, th]
  z      <- emitWhere TF32 rBody hasCap capped z0
  pure (rBody ** (pC, col, valid, z, maskStmts ++ [dot.ref], dotRgn))

||| Stage-1 Fused Online Vocabulary Contraction (`rows x cols x inner` split across
||| `numChunks` chunks of width `ceilDiv (ceilDiv cols 64) numChunks * 64`).
||| Computes per-chunk `(partMax, partSum, partW, partArgmax)` directly from the
||| temperature-scaled, overflow-safe softcapped dot products without materializing `[M, V]` logits.
mkVocabFusedStage1Fn : String -> Nat -> Nat -> Nat -> Nat -> DensePrec -> RhsLayout -> Bool ->
                       (dotLaw, chunkFl : FpContract) -> FnGraph
mkVocabFusedStage1Fn nm rows cols inner numChunks prec layout hasMask dotLaw chunkFl =
  let ps        = densePrecSpec prec
      inT       = floatTy ps.inDt
      inArr     = TLArray 1 inT
      fArr      = TLArray 1 TF32
      i32Arr    = TLArray 1 i32T
      effChunks = max 1 numChunks
      chunkCols = natCeilDiv (natCeilDiv cols 64) effChunks * 64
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
       [cM,cV]     <- rootDims [rows,cols]
       cK          <- extent inner rootId
       cNumChunks  <- rootNat effChunks
       cChunkCols  <- extent chunkCols rootId
       cZeroI64    <- emitI64 0 rootId
       cI32Zero    <- int32 0 rootId
       cI32Max     <- int32 i32MaxVal rootId
       (row ** i) <- gridAxis
       (chunk ** j) <- gridAxis
       negInf      <- floatValue TF32 f64NegInfBits chunk
       z0          <- floatValue TF32 0 chunk
       let logit = emitVocabChunkLogit ps layout pA.argId pB.argId i.counter j.counter cV cK
                    cChunkCols.ref pInvTemp.argId pSoftcap.argId cZeroI64 cI32Zero.ref mMask z0 dotLaw
       -- Chunk reduction 1: rMax = AcMax (-inf) of (where valid z (-inf))
       (peak ** (a,_,validA,za,readsA,dotA)) <- logit
       masked <- whereValue TF32 peak validA za negInf.ref
       (rMax, maxBody) <- emitReduce chunkFl AcMax chunk cChunkCols negInf peak a readsA masked
       -- Chunk reduction 2: rSum = AcAdd (+0) of (where valid (exp(z - rMax)) 0)
       (sum ** (b,_,validB,zb,readsB,dotB)) <- logit
       exB <- emitExpShift sum zb rMax.ref
       vS  <- whereValue TF32 sum validB exB.ref z0.ref
       (rSum, sumBody) <- emitReduce chunkFl AcAdd chunk cChunkCols z0 sum b readsB vS
       -- Chunk reduction 3: rW = AcAdd (+0) of (where valid (exp(z - rMax) * (rMax - z)) 0)
       (weight ** (c,_,validC,zc,readsC,dotC)) <- logit
       exC <- emitExpShift weight zc rMax.ref
       shC <- emitAlu AluFSub TF32 weight [rMax.ref, zc]
       tmC <- emitAlu AluFMul TF32 weight [exC.ref, shC]
       vW  <- whereValue TF32 weight validC tmC z0.ref
       (rW, weightBody) <- emitReduce chunkFl AcAdd chunk cChunkCols z0 weight c readsC vW
       -- Chunk reduction 4: rArgmax = AcMin (INT32_MAX) of (where (valid && z == rMax) (i32)col INT32_MAX)
       (winner ** (d,col,validD,zd,readsD,dotD)) <- logit
       eq    <- emitAlu AluFEq TBool winner [zd, rMax.ref]
       win   <- emitBoolAnd winner validD eq
       col32 <- emitCast CastTrunc i32T winner col
       vA    <- whereValue i32T winner win col32 cI32Max.ref
       (rArg, argBody) <- emitReduce chunkFl AcMin chunk cChunkCols cI32Max winner d readsD vA
       outIx    <- rowIndex chunk i.counter cNumChunks j.counter
       stMax    <- emitStore chunk pPartMax.argId outIx rMax.ref
       stSum    <- emitStore chunk pPartSum.argId outIx rSum.ref
       stW      <- emitStore chunk pPartW.argId outIx rW.ref
       stArgmax <- emitStore chunk pPartArgmax.argId outIx rArg.ref
       let rootPs = [pA, pB, pPartMax, pPartSum, pPartW, pPartArgmax, pInvTemp, pSoftcap]
                    ++ maybe [] pure maskArg
       closeGrid rootPs cM cNumChunks i j
         [rMax.ref,rSum.ref,rW.ref,rArg.ref,stMax,stSum,stW,stArgmax]
         [maxBody,dotA,sumBody,dotB,weightBody,dotC,argBody,dotD]

||| Stage-2 Deterministic Cross-Chunk Online Vocabulary Merge
||| `(partMax, partSum, partW, partArgmax, outLse, outEnt, outMax, outArgmax, pRows, pNumChunks)`.
||| The empty-row guard is part of the scalar writeback.
mkVocabOnlineMergeStage2Fn : String -> FpContract -> FnGraph
mkVocabOnlineMergeStage2Fn nm redFl =
  let fArr   = TLArray 1 TF32
      i32Arr = TLArray 1 i32T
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
       (row ** i) <- gridAxis
       rOff   <- emitAlu AluMul i64T row [i.counter,pNumChunks.ref]
       negInf <- floatValue TF32 f64NegInfBits row
       z0     <- floatValue TF32 0 row
       i32Max <- int32 i32MaxVal row
       i32Neg1 <- int32 (-1) row
       let summary : BuildM (r : RegionId ** (IndexParam r,UOpId,UOpId,UOpId))
           summary = do
             (r ** j) <- gridAxis
             ix <- emitAlu AluAdd i64T r [rOff,j.counter]
             pm <- emitLoad TF32 r pPartMax.argId ix
             ps <- emitLoad TF32 r pPartSum.argId ix
             pure (r ** (j,ix,pm,ps))
       -- Reduction 1: global max across non-empty chunks (partSum > 0)
       (peak ** (c1,_,pm1,ps1)) <- summary
       ok1  <- emitAlu AluFLt TBool peak [z0.ref, ps1]
       v1   <- whereValue TF32 peak ok1 pm1 negInf.ref
       (rMax, maxBody) <- emitReduce redFl AcMax row pNumChunks negInf peak c1 [pm1, ps1] v1
       -- Reduction 2: rescaled sum of exp across non-empty chunks
       (sum ** (c2,_,pm2,ps2)) <- summary
       ok2  <- emitAlu AluFLt TBool sum [z0.ref, ps2]
       ex2  <- emitExpShift sum pm2 rMax.ref
       sc2  <- emitAlu AluFMul TF32 sum [ps2, ex2.ref]
       v2   <- whereValue TF32 sum ok2 sc2 z0.ref
       (rSum, sumBody) <- emitReduce redFl AcAdd row pNumChunks z0 sum c2 [pm2, ps2] v2
       -- Reduction 3: rescaled Form-B shifted entropy numerator across non-empty chunks
       (weight ** (c3,ix3,pm3,ps3)) <- summary
       pw3  <- emitLoad TF32 weight pPartW.argId ix3
       ok3  <- emitAlu AluFLt TBool weight [z0.ref, ps3]
       ex3  <- emitExpShift weight pm3 rMax.ref
       sh3  <- emitAlu AluFSub TF32 weight [rMax.ref, pm3]
       psSh <- emitAlu AluFMul TF32 weight [ps3, sh3]
       wSh  <- emitAlu AluFAdd TF32 weight [pw3, psSh]
       tm3  <- emitAlu AluFMul TF32 weight [wSh, ex3.ref]
       v3   <- whereValue TF32 weight ok3 tm3 z0.ref
       (rW, weightBody) <- emitReduce redFl AcAdd row pNumChunks z0 weight c3 [pm3, ps3, pw3] v3
       -- Reduction 4: deterministic lowest-index argmax across non-empty max-achieving chunks
       (winner ** (c4,ix4,pm4,ps4)) <- summary
       pa4  <- emitLoad i32T winner pPartArgmax.argId ix4
       ok4  <- emitAlu AluFLt TBool winner [z0.ref, ps4]
       eq4  <- emitAlu AluFEq TBool winner [pm4, rMax.ref]
       eqV4 <- emitWhere i32T winner eq4 pa4 i32Max.ref
       v4   <- whereValue i32T winner ok4 eqV4 i32Max.ref
       (rArg, argBody) <- emitReduce redFl AcMin row pNumChunks i32Max winner c4 [pm4, ps4, pa4] v4
       -- Final row outputs with explicit empty-row guard (`rSum > 0`)
       hasAny <- emitAlu AluFLt TBool row [z0.ref, rSum.ref]
       (lseRaw, entRaw) <- emitLseAndEnt row rMax.ref rSum.ref rW.ref
       lseOut <- emitWhere TF32 row hasAny lseRaw negInf.ref
       entOut <- emitWhere TF32 row hasAny entRaw z0.ref
       maxOut <- emitWhere TF32 row hasAny rMax.ref negInf.ref
       argOut <- emitWhere i32T row hasAny rArg.ref i32Neg1.ref
       stLse  <- emitStore row pOutLse.argId i.counter lseOut
       stEnt  <- emitStore row pOutEnt.argId i.counter entOut
       stMax  <- emitStore row pOutMax.argId i.counter maxOut
       stArg  <- emitStore row pOutArgmax.argId i.counter argOut
       closeRows [pPartMax,pPartSum,pPartW,pPartArgmax,pOutLse,pOutEnt,pOutMax,pOutArgmax,pRows,pNumChunksArg]
         pRows.argId i [rMax.ref,rSum.ref,rW.ref,rArg.ref,stLse,stEnt,stMax,stArg]
         [maxBody,sumBody,weightBody,argBody]

||| Explicit sparse top-K embedding gather-dot (`pOut[i, d] = sum_{t < topK} pProb[i, t] * widen(pEmb[pIdx[i, t], d])`).
||| Distinct from dense self-conditioning; lowers directly via `element_2d` (indirect gather).
mkScEmbedSparseTop64Fn : String -> Nat -> Nat -> Nat -> FpContract -> FnGraph
mkScEmbedSparseTop64Fn nm rows dimD topK redFl =
  let i32Arr = TLArray 1 i32T
      fArr   = TLArray 1 TF32
      hArr   = TLArray 1 TF16
  in buildFnGraph nm TUnit $ do
       pIdx    <- blockParam i32Arr Borrow
       pProb   <- blockParam fArr Borrow
       pEmb    <- blockParam hArr Borrow
       pOut    <- blockParam fArr Unique
       [cM,cD] <- rootDims [rows,dimD]
       cTopK <- extent topK rootId
       (row ** i) <- gridAxis
       (col ** j) <- gridAxis
       z0 <- floatValue TF32 0 col
       (dot ** t) <- gridAxis
       ptIx  <- rowIndex dot i.counter cTopK.ref t.counter
       probV <- emitLoad TF32 dot pProb.argId ptIx
       idx32 <- emitLoad i32T dot pIdx.argId ptIx
       idx64 <- emitCast CastSExt i64T dot idx32
       embIx <- rowIndex dot idx64 cD j.counter
       embH  <- emitLoad TF16 dot pEmb.argId embIx
       embF  <- emitCast CastNumWiden TF32 dot embH
       prod  <- aluValue AluFMul TF32 dot [probV, embF]
       (red, body) <- emitReduce redFl AcAdd col cTopK z0 dot t [probV, idx32, embH] prod
       oIx <- rowIndex col i.counter cD j.counter
       stO <- emitStore col pOut.argId oIx red.ref
       closeGrid [pIdx,pProb,pEmb,pOut] cM cD i j [red.ref,stO] [body]

f32Case : FpContract -> FnGraph -> ManifestKind -> Nat -> Nat -> Nat -> ExpectedLaunch -> WorkloadMeta
f32Case fp fg kind m n k launch =
  MkWorkloadMeta (generalKernel fg) fp kind EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n k launch AccFragScalar

workload : String -> WorkloadBody -> WorkloadMeta
workload nm (WDense m n k prec mode {modeOk}) = denseCase nm m n k prec mode {modeOk}
workload nm (WF16AccOverflow m n k OverflowRelaxedMmaF16Acc) =
  {wmKind := KindF16AccOverflow} (denseCase nm m n k PrecF16 (DenseRelaxedMma RhsNormal EmitM2Live))
workload nm (WF16AccOverflow m n k OverflowRelaxedMmaWidenF32Acc) =
  {wmKind := KindF16AccOverflowWidened} (denseCase nm m n k PrecF16 (DenseRelaxedMmaWiden RhsNormal EmitM2Live))
workload nm (WGateUpGeGluFused m n k prec {accF32} {exactIn} lay {unblocked} fp) =
  let ps = densePrecSpec prec
      fg = mkGateUpGeGluFusedFn nm m n k prec {accF32} {exactIn} lay {unblocked} fp GeluCoeffCanonical
  in MkWorkloadMeta (generalKernel fg) fp (gateUpKind lay unblocked) EmitM2Live
                    (BufFloat ps.inDt) (BufFloat ps.outDt) m n k ExpectTiledMma AccFragFloat8x8
workload nm (WVocabFusedS1 m n k chunks prec lay maskMode dotLaw chunkLaw) =
  let (kind, masked) = case maskMode of
        VocabUnmasked => (KindVocabFusedS1, False)
        VocabMasked => (KindVocabFusedS1Masked, True)
      fg = mkVocabFusedStage1Fn nm m n k chunks prec lay masked dotLaw chunkLaw
  -- The union admits the whole kernel. Each nested fold receives only its own grant.
  in MkWorkloadMeta (generalKernel fg) (combineRights dotLaw chunkLaw) kind EmitM2Live
                    (BufFloat (densePrecSpec prec).inDt) (BufFloat DtF32) m n k ExpectTiledMma AccFragFloat8x8
workload nm (WRowSum m n variant) =
  let (kind, dt, fp, launch) = case variant of
        RowSumF32Reassoc => (KindRowSum, BufFloat DtF32, reassocOnly, ExpectWarpPerRow)
        RowSumF32StrictFmaOnly => (KindRowSumStrict, BufFloat DtF32, fmaOnly, ExpectElement1D)
        RowSumI64Reassoc => (KindRowSumI64, BufI64, reassocOnly, ExpectElement1D)
        RowSumBF16Reassoc => (KindRowSumBF16, BufFloat DtBF16, reassocOnly, ExpectElement1D)
  in MkWorkloadMeta (generalKernel (mkRowSumFn nm dt fp)) fp kind EmitM2Live dt dt m n 0 launch AccFragScalar
workload nm (WPackBlk64 m n dt) =
  MkWorkloadMeta (generalKernel (mkPackBlk64Fn nm m n dt)) fpContractStrict KindPackBlk64 EmitM2Live
                 (BufFloat dt) (BufFloat dt) m n 0 ExpectElement2D AccFragScalar
workload nm (WScSparseTop64 m n k fp) =
  MkWorkloadMeta (generalKernel (mkScEmbedSparseTop64Fn nm m n k fp)) fp KindScSparseTop64 EmitM2Live
                 (BufFloat DtF16) (BufFloat DtF32) m n k ExpectElement2D AccFragScalar
workload nm (WGeGlu m n) = f32Case fpContractStrict (mkGeGluFn nm m n) KindGeGlu m n 0 ExpectElement2D
workload nm (WGateUpBadConst m n k) = f32Case matrixArithmetic (mkGateUpBadConstFn nm m n k) KindGateUpBadConst m n k ExpectElement2D
workload nm (WVocabOnline m n fp) = f32Case fp (mkVocabOnlineFn nm fp) KindVocabOnline m n 0 ExpectGroupPerRow
workload nm (WVocabFusedS2 m n fp) = f32Case fp (mkVocabOnlineMergeStage2Fn nm fp) KindVocabFusedS2 m n 0 ExpectGroupPerRow
workload nm (WSoftmax m n variant) =
  let (kind, fp, launch) = case variant of
        SoftmaxOnlineReassocApprox   => (KindSoftmax,       reassocApprox, ExpectGroupPerRow)
        SoftmaxStrictFmaOnly         => (KindSoftmaxStrict, fmaOnly,       ExpectElement1D)
        SoftmaxTempReassocApprox     => (KindSoftmaxTemp,   reassocApprox, ExpectGroupPerRow)
        SoftmaxAuxStoreReassocApprox => (KindSoftmaxAux,    reassocApprox, ExpectElement1D)
  in f32Case fp (mkSoftmaxVariantFn nm variant fp) kind m n 0 launch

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
       [cM,cN] <- rootDims [16,16]
       cKw <- extent 16 rootId
       [cHalfKw,cOneI64] <- rootDims [8,1]
       cSh0    <- emitU32 0 rootId
       cMask15 <- emitU32 15 rootId
       (row ** i) <- gridAxis
       (col ** j) <- gridAxis
       z0 <- floatValue TF32 0 col
       (dot ** kw) <- gridAxis
       aIx    <- rowIndex dot i.counter cKw.ref kw.counter
       aV     <- emitLoad TF32 dot pA.argId aIx
       wIx    <- rowIndex dot j.counter cKw.ref kw.counter
       w32    <- emitLoad u32T dot pW.argId wIx
       sh     <- emitAlu AluShrU u32T dot [w32, cSh0]
       nib    <- emitAlu AluAnd u32T dot [sh, cMask15]
       fW     <- emitCast CastUIToFP TF32 dot nib
       kwHalf <- emitAlu AluShrS i64T dot [kw.counter, cOneI64]
       scIx   <- rowIndex dot j.counter cHalfKw kwHalf
       scV    <- emitLoad TF32 dot pSc.argId scIx
       deq    <- emitAlu AluFMul TF32 dot [fW, scV]
       pr     <- aluValue AluFMul TF32 dot [aV, deq]
       (red, body) <- emitReduce redFl AcAdd col cKw z0 dot kw [aV, w32, scV] pr
       cIx <- rowIndex col i.counter cN j.counter
       stC <- emitStore col pC.argId cIx red.ref
       closeGrid [pA,pW,pSc,pC] cM cN i j [red.ref,stC] [body]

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
  , MkWorkloadSpec "gateup_geglu_fused_256x2112x2816_f32"      (WGateUpGeGluFused 256 2112 2816 PrecF32           RhsNormal matrixArithmetic)
  , MkWorkloadSpec "gateup_geglu_fused_256x2112x2816_f16_f32"  (WGateUpGeGluFused 256 2112 2816 PrecF16F32        RhsNormal matrixArithmetic)
  , MkWorkloadSpec "gateup_geglu_fused_256x2112x2816_bf16_f32" (WGateUpGeGluFused 256 2112 2816 PrecBF16F32       RhsNormal matrixArithmetic)
  , MkWorkloadSpec "gateup_geglu_fused_256x2112x2816_f16_cast" (WGateUpGeGluFused 256 2112 2816 PrecF16F32CastF16 RhsNormal matrixArithmetic)
  , MkWorkloadSpec "gateup_geglu_fused_odd_17x35x53_f32"       (WGateUpGeGluFused 17  35   53   PrecF32           RhsNormal matrixArithmetic)
  , MkWorkloadSpec "gateup_geglu_fused_bt_256x2112x2816_f16_f32" (WGateUpGeGluFused 256 2112 2816 PrecF16F32      RhsTransposed matrixArithmetic)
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
  , MkWorkloadSpec "vocab_online_lse_ent_256x262144_f32"   (WVocabOnline 256 262144 reassocApprox)
  , MkWorkloadSpec "vocab_online_lse_ent_1x262144_f32"     (WVocabOnline 1   262144 reassocApprox)
  , MkWorkloadSpec "vocab_online_lse_ent_odd_17x1027_f32"  (WVocabOnline 17  1027 reassocApprox)
  , MkWorkloadSpec "vocab_online_lse_ent_255x1027_f32"     (WVocabOnline 255 1027 reassocApprox)
  , MkWorkloadSpec "vocab_online_lse_ent_257x4099_f32"     (WVocabOnline 257 4099 reassocApprox)
  , MkWorkloadSpec "vocab_online_lse_ent_0x1027_f32"       (WVocabOnline 0   1027 reassocApprox)
    -- Cooperative 1-warp-per-row reduction (reassociation only)
  , MkWorkloadSpec "row_sum_warp_17x1027_f32"              (WRowSum 17  1027 RowSumF32Reassoc)
  , MkWorkloadSpec "row_sum_warp_257x4099_f32"             (WRowSum 257 4099 RowSumF32Reassoc)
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
  , MkWorkloadSpec "f16_acc_overflow_1x1x2048"             (WF16AccOverflow 1 1 2048 OverflowRelaxedMmaF16Acc)
  , MkWorkloadSpec "f16_acc_overflow_widened_1x1x2048"     (WF16AccOverflow 1 1 2048 OverflowRelaxedMmaWidenF32Acc)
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
  , MkWorkloadSpec "vocab_fused_s1_256x262144x2816_f16_f32"  (WVocabFusedS1 256 262144 2816 64 PrecF16F32  (RhsBlockedN 64) VocabUnmasked matrixArithmetic reassocApprox)
  , MkWorkloadSpec "vocab_fused_s1_256x262144x2816_bf16_f32" (WVocabFusedS1 256 262144 2816 64 PrecBF16F32 (RhsBlockedN 64) VocabUnmasked matrixArithmetic reassocApprox)
  , MkWorkloadSpec "vocab_fused_s1_odd_17x4099x53_f32"       (WVocabFusedS1 17  4099   53   8  PrecF32     RhsNormal        VocabUnmasked matrixArithmetic reassocApprox)
  , MkWorkloadSpec "vocab_fused_s1_adv_17x515x53_f32"        (WVocabFusedS1 17  515    53   8  PrecF32     RhsNormal        VocabMasked matrixArithmetic reassocApprox)
  , MkWorkloadSpec "vocab_fused_s2_merge_f32"                (WVocabFusedS2 256 64 reassocApprox)
    -- Wave C: Explicit sparse top-64 continuous embedding gather-dot
  , MkWorkloadSpec "sc_embed_sparse_top64_256x2816_f16_f32"  (WScSparseTop64 256 2816 64 fmaOnly)
  ] ++ concatMap familyWorkloads allGpuProfiles
  where
    familyWorkloads : GpuProfileId -> List WorkloadSpec
    familyWorkloads p@(ProfMetal (MetalFamily f)) =
      let stem = sanitizeKernelName (show p) in
      [ MkWorkloadSpec (stem ++ "_simd_dense_256x2816x2816_bf16_f32")
                       (WDense 256 2816 2816 PrecBF16F32 (DenseRelaxedMma RhsNormal (EmitSimd f)))
      , MkWorkloadSpec (stem ++ "_coop_dense_256x2816x2816_f16_f32")
                       (WDense 256 2816 2816 PrecF16F32 (DenseRelaxedMma RhsNormal (EmitCoop f))) ]
    familyWorkloads _ = []

-- 5. Boundary Verification, Kernel Extraction, Emission & Manifest Formatting

verifyEmittedMsl : String -> ExpectedAccFrag -> String -> Either String String
verifyEmittedMsl nm exp msl =
  let hasHalf  = isInfixOf "simdgroup_half8x8 acc" msl
      hasFloat = isInfixOf "simdgroup_float8x8 acc" msl
      hasHdr   = isInfixOf "// idris-mma-contract:" msl
      checkSimd : Bool -> Bool -> String -> String -> String -> Either String String
      checkSimd want other wantMsg otherMsg det =
        if not want then Left ("MSL acc_frag mismatch for " ++ nm ++ ": expected '" ++ wantMsg ++ "'")
        else if other then Left ("MSL acc_frag mismatch for " ++ nm ++ ": unexpected '" ++ otherMsg ++ "'")
        else if not hasHdr then Left ("MSL header missing for " ++ nm ++ ": expected '// idris-mma-contract:'")
        else Right det
  in case exp of
       AccFragHalf8x8  => checkSimd hasHalf hasFloat "simdgroup_half8x8 acc" "simdgroup_float8x8 acc' on native FP16 acc" "simdgroup_half8x8"
       AccFragFloat8x8 => checkSimd hasFloat hasHalf "simdgroup_float8x8 acc" "simdgroup_half8x8 acc' on FP32 acc" "simdgroup_float8x8"
       AccFragCoopTensor =>
         if hasHalf || hasFloat || not hasHdr || not (isInfixOf "matmul2d<" msl)
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": missing cooperative matrix multiply")
         else Right "cooperative_tensor"
       AccFragScalar =>
         if hasHalf || hasFloat
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": unexpected simdgroup MMA acc on non-MMA kernel")
         else Right "scalar"

warpReduction : LaunchMapping p -> Bool
warpReduction (MapWarpPerRow {}) = True
warpReduction (MapGroupPerRow {}) = True
warpReduction (MapGlobalReduce {}) = True
warpReduction (MapSingleGroup {}) = True
warpReduction _ = False

||| A request to the shared GPUP writer. The file name, source capture and
||| singleton program cannot be chosen independently of the approved launch.
public export
record RequiredPlan where
  constructor Require
  tier : MetalTier
  source : SourceGraph (gpuProfileTarget (ProfMetal tier)) UOp.ExtSym.noImports
  0 canonical : CanonicalCapture (gpuProfileTarget (ProfMetal tier)) source
  0 verified : VerifiedKernel
  0 fromSource : kernelSource verified ~=~ source
  0 spec : GpuKernelSpec (ProfMetal tier)
  0 selected : plannedKernel spec = verified
  0 ready : BoundLaunch (ProfMetal tier) spec
  image : GpuArtifact (ProfMetal tier)
  0 bound : artifactLaunch image ~=~ ready
  code : MetalSource (ProfMetal tier) [image]

export
planFile : RequiredPlan -> String
planFile plan = (artifactSpec plan.image).name ++ ".gpup"

record Prepared where
  constructor CheckedRow
  plan        : RequiredPlan
  manifestRow : String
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

verifyLaunchContract : {p : GpuProfileId} -> String -> WorkloadMeta -> GpuArtifact p -> Either String VerifiedLaunch
verifyLaunchContract nm meta image =
  let spec         = artifactSpec image
      exp          = meta.wmExpected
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
     else do
       -- Compare dimensions before ceiling division can hide a different row count.
       let ready = artifactLaunch image
           dims = [n | IntArg _ _ n <- boundArgs ready]
       unless (null dims || dims == [cast meta.wmM, cast meta.wmN])
         (Left (nm ++ ": argument dimensions differ from workload"))
       case boundGrid ready of
         DispatchEmpty => if meta.wmM == 0 then Right (MkVerifiedLaunch gotMode gxRule gyRule gzRule desc 0 0 0 1)
                           else Left (nm ++ ": unexpected empty grid")
         DispatchRun x y z _ _ b => Right (MkVerifiedLaunch gotMode gxRule gyRule gzRule desc x y z b)


record ManifestCtx where
  constructor MkManifestCtx
  mcPlan      : RequiredPlan
  mcMeta      : WorkloadMeta
  mcLaunch    : VerifiedLaunch
  mcTileM     : Nat
  mcTileN     : Nat
  mcTileK     : Nat

(.mcSpec) : (c : ManifestCtx) -> GpuKernelSpec (ProfMetal c.mcPlan.tier)
(.mcSpec) c = artifactSpec c.mcPlan.image

||| Single-source 24-column manifest schema: `(columnName, cellExtractor)`.
||| Header and data rows derive from this `Vect 24`, so column count or order drift is unrepresentable.
manifestColumns : Vect 24 (String, ManifestCtx -> String)
manifestColumns =
  [ ("name",        \c => c.mcSpec.name)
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
  , ("gpupFile",    \c => planFile c.mcPlan)
  ]

manifestHeader : String
manifestHeader = joinBy "\t" (toList (map (\(hdr, _) => hdr) manifestColumns))

formatManifestRow : RequiredPlan -> WorkloadMeta -> VerifiedLaunch -> String
formatManifestRow plan meta vl =
  let (tm, tn, tk) = case (artifactSpec plan.image).launch of
                       MapTiledMma mm => (mm.sched.tileM, mm.sched.tileN, mm.sched.tileK)
                       _ => (0, 0, 0)
      ctx = MkManifestCtx plan meta vl tm tn tk
  in joinBy "\t" (toList (map (\(_, cell) => cell ctx) manifestColumns))

isBufF16 : BufferDType -> Bool
isBufF16 (BufFloat DtF16) = True
isBufF16 _                = False

public export
record Inputs where
  constructor Supply
  constructed : ConstructedSources
  incoming : IncomingSources
  matrix : String -> Either String ContractionSchedule
  arguments : String -> Either String (List LaunchArg)

request : Inputs -> String -> (meta : WorkloadMeta) ->
          Either String (PlanRequest (ProfMetal (metalTier meta.wmProfile)))
request inputs name meta = case meta.wmExpected of
  ExpectGroupPerRow => Right ReqGroupReduce
  ExpectWarpPerRow => Right ReqWarpReduce
  ExpectTiledMma => case meta.wmProfile of
    EmitSimd _ => Right (ReqMatrixFixed (MkContractionSchedule 64 64 32 2 2 128 1 False False 0 1 False False 0 1 1 TileSimdgroupMma 0))
    _ => ReqMatrixFixed <$> inputs.matrix name
  _ => Right ReqElement

prepareWorkload : Inputs -> WorkloadSpec -> IO (Either String Prepared)
prepareWorkload inputs w = do
  let meta = workload w.name w.body
      tier = metalTier meta.wmProfile
      p = ProfMetal tier
  Right req <- pure (request inputs w.name meta) | Left err => pure (Left err)
  let order = Grid p req meta.wmGrant
  Right (Element src rights) <- translateKernelSource inputs.constructed inputs.incoming order meta.wmKernel | Left err => pure (Left err)
  pure $ do
    Element kernel issued <- mapFst show (verifySource order meta.wmKernel src (fst rights) (snd rights))
    Element spec selected <- mapFst show (planGpuKernel p req kernel meta.wmGrant (snd issued))
    args <- inputs.arguments w.name
    ready <- mapFst show (bindLaunch spec args)
    Element image exact <- mapFst show (authorizeLaunch ready)
    unless ((artifactSpec image).name == w.name) (Left ("wrong plan entry for " ++ w.name))
    vl <- verifyLaunchContract w.name meta image
    case w.body of
      WVocabFusedS1 _ _ _ chunks _ _ _ _ _ => unless (vl.gx == chunks) (Left ("wrong merge width for " ++ w.name))
      _ => Right ()
    code <- mapFst show (emitMetal {p = ProfMetal tier} [image])
    let plan = Require tier src (canonicalOf (snd rights)) kernel (snd (snd (fst issued))) spec (fst selected) ready image exact code
        source = code.metalSource
    unless (isPrefixOf ("// " ++ show p ++ "\n") source) (Left ("wrong profile for " ++ w.name))
    unless (isInfixOf ("kernel void " ++ w.name ++ "(") source) (Left ("missing entry point " ++ w.name))
    detAcc <- verifyEmittedMsl w.name meta.wmAccFrag source
    let note = "contract=" ++ fpContractName (artifactArithmetic image) ++ ",acc_frag=" ++ detAcc
        f16 = spec.usesTensorMma && isBufF16 meta.wmInDt && isBufF16 meta.wmOutDt
        diag = if spec.usesTensorMma then Nothing else Just (w.name ++ " [" ++ vl.vlDescriptor ++ "; " ++ note ++ "]")
    Right (CheckedRow plan (formatManifestRow plan meta vl) note f16 diag)

verifyWave0QuantHonesty : Either String String
verifyWave0QuantHonesty = do
  let fg = mkQuantBitShiftProbeFn
  Right linked <- pure (checkLinked PhPostArrays noImports (kernelModule fg []))
    | Left err => Left ("quantization probe failed checkLinked: " ++ show err)
  let [cb] = linkedBodies linked
    | _ => Left "quantization probe expected single checked body"
  case parseSeededContraction cb of
    Right (desc, _) => case desc.inputTy of
      TPacked4 _ => Left "raw u32 shift/mask was misclassified as a packed FP4 contraction"
      _ => Right "raw u32 shift/mask is not FP4"
    Left _ => Right "raw u32 shift/mask is not a direct contraction"

-- Each merge uses its producer's exact physical shape. The standalone
-- merge remains a separate control with its own independently pinned plan.
mergeFor : WorkloadSpec -> Maybe WorkloadSpec
mergeFor (MkWorkloadSpec name (WVocabFusedS1 rows _ _ chunks _ _ _ _ law)) =
  Just (MkWorkloadSpec (name ++ "_merge") (WVocabFusedS2 rows chunks law))
mergeFor _ = Nothing

manifest : String -> String -> List Prepared -> IO ()
manifest dir name rows = do
  Right () <- writeFile (dir ++ "/" ++ name) (fastUnlines (manifestHeader :: map (.manifestRow) rows))
    | Left err => die ("failed writing " ++ name ++ ": " ++ show err)
  pure ()

||| Return the complete, ordered obligations for the shared GPUP writer.
||| A manifest does not grant execution. The runner needs each sealed file
||| and an independent pin for its complete row and digest.
export
covering
main : Inputs -> String -> IO (List RequiredPlan)
main inputs dir = do
  Right quant <- pure verifyWave0QuantHonesty | Left err => die err
  let jobs = allWorkloads ++ mapMaybe mergeFor allWorkloads
  Right rows <- sequence <$> traverse (prepareWorkload inputs) jobs | Left err => die err
  case !(createDir dir) of
    Right () => pure ()
    Left FileExists => pure ()
    Left err => die ("cannot create " ++ dir ++ ": " ++ show err)
  let (live, unrun) = partition (\r => r.plan.tier == MetalM2) rows
  manifest dir "emit-only.tsv" unrun
  manifest dir "manifest.tsv" live
  putStrLn quant
  putStrLn ("GPUP plans required: " ++ show (length live) ++ " live, " ++ show (length unrun)
            ++ " unrun family, " ++ show (length (filter (isNothing . (.diagNote)) rows)) ++ " MMA")
  for_ rows $ \r => do
    when r.isF16MmaOut (putStrLn ("  [wave0-mma-acc] " ++ (artifactSpec r.plan.image).name ++ ": " ++ r.note))
    for_ r.diagNote (\msg => putStrLn ("  [non-MMA] " ++ msg))
  pure (map (.plan) (live ++ unrun))

-- Production GPUCC column-batch attachment (HQ 05:11 UTC): builds the six
-- aligned arguments (including `IndexArg W32` snapshots for indirect `Gather`
-- loads from `isZeroInt`/`intWidth`), emits the checked M2 Max Metal kernel,
-- and commits decoded physical results strictly through A5's checked editor.
export
batchLaunchArgs : ColumnBatch -> List LaunchArg
batchLaunchArgs batch =
  let inBytes  = (batch.defCount + 1) * 4
      outBytes = batch.defCount * 4
      arrI     = TLArray 1 i32T
      toNatVec = Arr.mapArray (\x => cast {to = Nat} (max 0 x))
  in [ BufferArg 0 ParamReadOnly arrI inBytes
     , BufferArg 1 ParamReadOnly arrI inBytes
     , IndexArg W32 2 (toNatVec batch.lhsRow)
     , IndexArg W32 3 (toNatVec batch.rhsRow)
     , BufferArg 4 ParamReadOnly arrI inBytes
     , BufferArg 5 ParamWriteOnly arrI outBytes ]

export
prepareAddZeroBatch :
  Inputs -> Bits64 -> (m : UIRModule) -> LinkedProof PhPostArrays noImports m ->
  IO (Either String (ColumnBatch, RequiredPlan))
prepareAddZeroBatch inputs rev m lp = case extractLinkedColumnBatch rev lp of
  Left err => pure (Left (show err))
  Right batch => do
    let order = Grid (ProfMetal MetalM2) ReqElement fpContractStrict
        ksrc  = generalKernel (addZeroBatchGraph batch.defCount)
    Right (Element src rights) <- translateKernelSource inputs.constructed inputs.incoming order ksrc
      | Left err => pure (Left err)
    pure $ do
      Element kernel issued <- mapFst show (verifySource order ksrc src (fst rights) (snd rights))
      Element spec selected <- mapFst show (planGpuKernel (ProfMetal MetalM2) ReqElement kernel fpContractStrict (snd issued))
      ready <- mapFst show (bindLaunch spec (batchLaunchArgs batch))
      Element image exact <- mapFst show (authorizeLaunch ready)
      code <- mapFst show (emitMetal {p = ProfMetal MetalM2} [image])
      let plan = Require MetalM2 src (canonicalOf (snd rights)) kernel (snd (snd (fst issued))) spec (fst selected) ready image exact code
      Right (batch, plan)

export
commitPhysicalAddZeroBatch :
  (m : UIRModule) -> LinkedProof PhPostArrays noImports m ->
  ExpectedDispatchJob -> PhysicalDispatchReceipt -> ColumnBatch -> List Int32 ->
  Either String (out : UIRModule ** LinkedProof PhPostArrays noImports out)
commitPhysicalAddZeroBatch m lp job receipt batch rawOut = do
  decoded <- mapFst show (decodeProposals batch rawOut)
  let oracle = referenceAddZeroBatch batch
      diff   = compareProposals decoded oracle
  unless (isNil diff.falsePositives && isNil diff.omissions)
    (Left ("GPU add-zero batch disagreed with independent CPU oracle: fp="
           ++ show (length diff.falsePositives) ++ ", om=" ++ show (length diff.omissions)))
  mapFst show (applyValidatedAddZero m lp job receipt batch decoded)
