-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verified 45-op UOp contraction workload builder and Metal shader emitter.
|||
||| Every kernel is constructed as a pure closed-45-op `FnGraph`, checked via
||| `verifyFn PhPostArrays emptyTypeEnv []`, extracted strictly through
||| `extractGpuKernelFromFn` (zero name matching, zero fabricated `CheckedContraction`),
||| and emitted strictly through `UOp.Emit.Metal`.
module EmitContractions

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
import UOp.Schedule.CostModel
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- 1. Exact Constants & Pure Total UOp Graph Builder

i64T : Ty
i64T = TInt W64 Signed

u64T : Ty
u64T = TInt W64 Unsigned

i32T : Ty
i32T = TInt W32 Signed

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

record GraphAcc where
  constructor MkGraphAcc
  nextId   : UOpId
  nodesRev : List UOpNode

data BuildM : Type -> Type where
  MkBuildM : (GraphAcc -> (a, GraphAcc)) -> BuildM a

runBuildM : BuildM a -> (a, List UOpNode)
runBuildM (MkBuildM f) =
  let (x, st) = f (MkGraphAcc 0 [])
  in (x, reverse st.nodesRev)

Functor BuildM where
  map g (MkBuildM f) = MkBuildM (\s => let (a, s1) = f s in (g a, s1))

Applicative BuildM where
  pure x = MkBuildM (\s => (x, s))
  (MkBuildM ff) <*> (MkBuildM fa) = MkBuildM $ \s =>
    let (g, s1) = ff s
        (a, s2) = fa s1
    in (g a, s2)

Monad BuildM where
  (MkBuildM fa) >>= k = MkBuildM $ \s =>
    let (a, s1) = fa s
        MkBuildM fb = k a
    in fb s1

emitNode : Bits16 -> Ty -> RegionId -> List UOpId -> Instruction -> BuildM UOpId
emitNode fl ty r src ins = MkBuildM $ \st =>
  let nid = st.nextId
      nd  = MkUOpNode nid fl ty r src ins
  in (nid, MkGraphAcc (S nid) (nd :: st.nodesRev))

emitParam : Nat -> OwnershipMode -> Ty -> RegionId -> BuildM UOpId
emitParam slot mode ty r = emitNode 0 ty r [] (InstParam slot mode)

emitI64 : Integer -> RegionId -> BuildM UOpId
emitI64 v r = emitNode 0 i64T r [] (InstConst (CBits W64 Signed (maskBits W64 v)))

emitU64 : Integer -> RegionId -> BuildM UOpId
emitU64 v r = emitNode 0 u64T r [] (InstConst (CBits W64 Unsigned (maskBits W64 v)))

emitI32 : Integer -> RegionId -> BuildM UOpId
emitI32 v r = emitNode 0 i32T r [] (InstConst (CBits W32 Signed (maskBits W32 v)))

emitBool : Bool -> RegionId -> BuildM UOpId
emitBool b r = emitNode 0 TBool r [] (InstConst (CBool b))

emitFloatBits : Ty -> Bits64 -> RegionId -> BuildM UOpId
emitFloatBits TF64 bits r = emitNode 0 TF64 r [] (InstConst (CF64 bits))
emitFloatBits ty   bits r = do
  c64 <- emitNode 0 TF64 r [] (InstConst (CF64 bits))
  emitNode 0 ty r [c64] (InstCast CastNumNarrow)

emitZero : Ty -> RegionId -> BuildM UOpId
emitZero (TInt w s) r = emitNode 0 (TInt w s) r [] (InstConst (CBits w s 0))
emitZero ty         r = emitFloatBits ty f64PosZeroBits r

emitAlu : AluOp -> Ty -> RegionId -> List UOpId -> BuildM UOpId
emitAlu op ty r srcs = emitNode 0 ty r srcs (InstAlu op)

emitCast : CastOp -> Ty -> RegionId -> UOpId -> BuildM UOpId
emitCast cop ty r src = emitNode 0 ty r [src] (InstCast cop)

emitWhere : Ty -> RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitWhere ty r cond tVal fVal = emitNode 0 ty r [cond, tVal, fVal] InstWhere

emitBoolAnd : RegionId -> UOpId -> UOpId -> BuildM UOpId
emitBoolAnd r a b = do
  cFalse <- emitBool False r
  emitWhere TBool r a b cFalse

emitLoad : Ty -> RegionId -> UOpId -> UOpId -> BuildM UOpId
emitLoad ty r buf ix = emitNode 0 ty r [buf, ix] (InstLoad LoadBorrow)

emitStore : RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitStore r buf ix val = emitNode 0 TUnit r [buf, ix, val] (InstStore StoreRaw)

emitRange : Bits16 -> AxisKind -> RegionId -> UOpId -> RegionId -> BuildM UOpId
emitRange fl ax r ext bodyR = emitNode fl TUnit r [ext] (InstRange ax bodyR)

emitReduce : Bits16 -> AcOp -> Ty -> RegionId -> UOpId -> UOpId -> RegionId -> BuildM UOpId
emitReduce fl ac ty r ext seed bodyR = emitNode fl ty r [ext, seed] (InstReduce ac bodyR)

emitReturn : RegionId -> UOpId -> BuildM UOpId
emitReturn r val = emitNode 0 TUnit r [val] InstReturn

emitUnitRet : RegionId -> BuildM UOpId
emitUnitRet r = do
  u <- emitNode 0 TUnit r [] (InstConst CUnit)
  emitReturn r u

buildFnGraph : String -> List (Ty, OwnershipMode) -> Ty -> BuildM (List RegionNode) -> FnGraph
buildFnGraph nm ps retT body =
  let (rgns, ns) = runBuildM body
  in MkFnGraph nm ps retT 0 ns rgns

-- 2. Closed Workload Specification ADTs (Illegal Combinations Unrepresentable)

data FloatDType = DtF32 | DtF16 | DtBF16

floatTy : FloatDType -> Ty
floatTy DtF32  = TF32
floatTy DtF16  = TF16
floatTy DtBF16 = TBF16

floatDTypeName : FloatDType -> String
floatDTypeName DtF32  = "f32"
floatDTypeName DtF16  = "f16"
floatDTypeName DtBF16 = "bf16"

||| Closed manifest/buffer element dtype (keeps integer `i64` strictly out of
||| dense floating-point contractions and blocked-N weight packing).
data BufferDType = BufFloat FloatDType | BufI64

bufferTy : BufferDType -> Ty
bufferTy (BufFloat dt) = floatTy dt
bufferTy BufI64        = i64T

bufferDTypeName : BufferDType -> String
bufferDTypeName (BufFloat dt) = floatDTypeName dt
bufferDTypeName BufI64        = "i64"

||| Supported power-of-2 N-block widths (`32`, `64`, `128`) matching `UOp.Schedule.Search`
||| blocked-N index parsing; unsupported block widths are unrepresentable.
isPow2Block : Nat -> Bool
isPow2Block bn = bn == 32 || bn == 64 || bn == 128

blockShiftOf : Nat -> Nat
blockShiftOf bn =
  if bn == 32 then 5
  else if bn == 64 then 6
  else 7

||| Storage orientation of the RHS weight matrix:
||| - `RhsNormal`: row-major `B[K, N]` (`k * N + j`).
||| - `RhsTransposed`: row-major transposed `B[N, K]` (`j * K + k`).
||| - `RhsBlockedN bn`: N-blocked `B_blk[N/bn, K, bn]`
|||   (`((j >> s) * (K * bn)) + (k * bn) + (j & (bn - 1))`).
data RhsLayout : Type where
  RhsNormal     : RhsLayout
  RhsTransposed : RhsLayout
  RhsBlockedN   : (bn : Nat) -> {auto 0 validBn : isPow2Block bn = True} -> RhsLayout

isUnblockedLayout : RhsLayout -> Bool
isUnblockedLayout RhsNormal       = True
isUnblockedLayout RhsTransposed   = True
isUnblockedLayout (RhsBlockedN _) = False

||| Precision contract `(input, accumulator, output, inputRounding)` for a contraction workload.
record DensePrecSpec where
  constructor MkDensePrecSpec
  inDt     : FloatDType
  accDt    : FloatDType
  outDt    : FloatDType
  rounding : MmaInputRounding

||| Legal contraction `(input, accumulator, output)` precision contracts.
||| Unsupported mixed combinations (such as `bf16 -> f16` or `f32 -> f16`) are
||| unrepresentable; `PrecBF16ViaF16F32` is an explicit opt-in `BF16 -> FP16 -> FP32`
||| rounding contract kept structurally distinct from exact `PrecBF16F32`.
data DensePrec
  = PrecF32
  | PrecF16F32
  | PrecF16
  | PrecBF16F32
  | PrecBF16ViaF16F32
  | PrecF16F32CastF16
  | PrecBF16F32CastBF16

densePrecSpec : DensePrec -> DensePrecSpec
densePrecSpec PrecF32             = MkDensePrecSpec DtF32  DtF32 DtF32  InputExact
densePrecSpec PrecF16F32          = MkDensePrecSpec DtF16  DtF32 DtF32  InputExact
densePrecSpec PrecF16             = MkDensePrecSpec DtF16  DtF16 DtF16  InputExact
densePrecSpec PrecBF16F32         = MkDensePrecSpec DtBF16 DtF32 DtF32  InputExact
densePrecSpec PrecBF16ViaF16F32   = MkDensePrecSpec DtBF16 DtF32 DtF32  InputViaF16
densePrecSpec PrecF16F32CastF16   = MkDensePrecSpec DtF16  DtF32 DtF16  InputExact
densePrecSpec PrecBF16F32CastBF16 = MkDensePrecSpec DtBF16 DtF32 DtBF16 InputExact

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

||| Honest floating-point reduction ordering & approximation contract on `OpReduce`:
||| - `OrderStrictFmaOnly`: `nfFpContractFlag` (512) ONLY — FMA allowed; strict order preserved.
||| - `OrderReassocOnly`: `nfReduceReassocFlag` (4096) ONLY — associative lane/warp reordering only.
||| - `OrderReassocApprox`: `nfReduceReassocFlag .|. nfApproxMathFlag` (20480) — associative
|||   reordering + online exp/rescaling.
data ReduceOrder
  = OrderStrictFmaOnly
  | OrderReassocOnly
  | OrderReassocApprox

reduceOrderFlags : ReduceOrder -> Bits16
reduceOrderFlags OrderStrictFmaOnly = UOp.Schedule.Spec.nfFpContractFlag
reduceOrderFlags OrderReassocOnly   = UOp.Schedule.Spec.nfReduceReassocFlag
reduceOrderFlags OrderReassocApprox = UOp.Schedule.Spec.nfReduceReassocFlag
                                      .|. UOp.Schedule.Spec.nfApproxMathFlag

data EmitProfile = EmitM2Live | EmitM6Smoke | EmitM4CoopSmoke

profileTarget : EmitProfile -> HwTarget
profileTarget EmitM2Live      = targetHardware TgtMetalM2
profileTarget EmitM6Smoke     = targetMetalM6
profileTarget EmitM4CoopSmoke = targetMetalM6

profileEmitter : EmitProfile -> UIRModule -> List GpuKernelSpec -> HwTarget -> Either String MetalEmitResult
profileEmitter EmitM2Live      = emitMetal
profileEmitter EmitM6Smoke     = emitMetalM6
profileEmitter EmitM4CoopSmoke = emitMetal4CoopTensor

||| Honest dense contraction execution contract (replaces conflated `ModeMmaContract`).
||| - `DenseExact`: `flags = 0` (exact sequential order, no FMA, no MMA).
||| - `DenseContractOnly`: `flags = 512` (FMA ONLY — does NOT authorize reassociation or MMA).
||| - `DenseReassocOnly`: `flags = 4096` (Reassociation ONLY — does NOT authorize FMA or MMA).
||| - `DenseRelaxedMma`: `flags = 4608` (FMA + Reassociation for MMA matching exact declared `accTy`).
||| - `DenseRelaxedMmaWiden`: `flags = 37376` (`4608 | 32768`, explicit `TF16 -> TF32` accumulator widening).
data DenseMode
  = DenseExact
  | DenseContractOnly
  | DenseReassocOnly
  | DenseRelaxedMma      RhsLayout EmitProfile
  | DenseRelaxedMmaWiden RhsLayout EmitProfile

denseModeFlags : DenseMode -> Bits16
denseModeFlags DenseExact                 = 0
denseModeFlags DenseContractOnly          = UOp.Schedule.Spec.nfFpContractFlag
denseModeFlags DenseReassocOnly           = UOp.Schedule.Spec.nfReduceReassocFlag
denseModeFlags (DenseRelaxedMma _ _)      = UOp.Schedule.Spec.nfRelaxedMmaFlag
denseModeFlags (DenseRelaxedMmaWiden _ _) = UOp.Schedule.Spec.nfRelaxedMmaFlag
                                            .|. UOp.Schedule.Spec.nfAllowAccWidenFlag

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
             EmitM4CoopSmoke => AccFragCoopTensor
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
             EmitM4CoopSmoke => AccFragCoopTensor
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
  MkWorkloadMeta KindSoftmaxTemp EmitM2Live (BufFloat DtF32) (BufFloat DtF32) m n 0 ExpectElement1D AccFragScalar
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

||| Emit N-blocked `[N/bn, K, bn]` linear index
||| `((colIdx >> s) * (kExt * bn)) + (kIdx * bn) + (colIdx & (bn - 1))`
||| using strictly typed `AluShrU` (via `CastBitcast` i64 <-> u64), `AluAnd`, `AluMul`, `AluAdd`.
emitBlockedNIndex : (bn : Nat) -> {auto 0 validBn : isPow2Block bn = True} ->
                    RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitBlockedNIndex bn r kIdx colIdx kExt = do
  let s     : Integer = cast (blockShiftOf bn)
      bnI   : Integer = cast bn
      maskI : Integer = bnI - 1
  cBn    <- emitI64 bnI r
  cMask  <- emitI64 maskI r
  cShU   <- emitU64 s r
  colU   <- emitCast CastBitcast u64T r colIdx
  blkU   <- emitAlu AluShrU u64T r [colU, cShU]
  blk    <- emitCast CastBitcast i64T r blkU
  kBn    <- emitAlu AluMul i64T r [kExt, cBn]
  blkOff <- emitAlu AluMul i64T r [blk, kBn]
  kOff   <- emitAlu AluMul i64T r [kIdx, cBn]
  inBlk  <- emitAlu AluAnd i64T r [colIdx, cMask]
  t0     <- emitAlu AluAdd i64T r [blkOff, kOff]
  emitAlu AluAdd i64T r [t0, inBlk]

||| Emit linear RHS element index for `B[K, rhsCols]` (`RhsNormal`: `k * rhsCols + col`),
||| transposed `B[rhsCols, K]` (`RhsTransposed`: `col * kExt + k`), or
||| N-blocked `B_blk[N/bn, K, bn]` (`RhsBlockedN bn`).
emitRhsIndex : RhsLayout -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitRhsIndex RhsNormal r kIdx colIdx rhsCols _ = do
  rowOff <- emitAlu AluMul i64T r [kIdx, rhsCols]
  emitAlu AluAdd i64T r [rowOff, colIdx]
emitRhsIndex RhsTransposed r kIdx colIdx _ kExt = do
  rowOff <- emitAlu AluMul i64T r [colIdx, kExt]
  emitAlu AluAdd i64T r [rowOff, kIdx]
emitRhsIndex (RhsBlockedN bn {validBn}) r kIdx colIdx _ kExt =
  emitBlockedNIndex bn {validBn} r kIdx colIdx kExt

||| Widen a loaded contraction input to the reduction accumulator type.
||| `InputViaF16` explicitly emits `TBF16 -> CastNumWiden TF32 -> CastNumNarrow TF16 -> CastNumWiden TF32`
||| (100% legal under `UOp.Op.castTypesOk`), keeping opt-in FP16 rounding distinct from exact BF16.
emitAccumOperand : DensePrecSpec -> RegionId -> UOpId -> BuildM UOpId
emitAccumOperand ps r raw =
  let inT  = floatTy ps.inDt
      accT = floatTy ps.accDt
  in case ps.rounding of
       InputViaF16 => do
         w32a <- emitCast CastNumWiden TF32 r raw
         n16  <- emitCast CastNumNarrow TF16 r w32a
         emitCast CastNumWiden TF32 r n16
       InputExact =>
         if inT /= accT then emitCast CastNumWiden accT r raw else pure raw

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

||| Dense contraction `C[m, n] = sum_k A[m, k] * B(...)` with static extents.
||| Supports row-major `B[K, N]` (`RhsNormal`), transposed `B[N, K]` (`RhsTransposed`),
||| N-blocked `B_blk[N/bn, K, bn]` (`RhsBlockedN bn`), inside-reduction widening
||| (including explicit `PrecBF16ViaF16F32`), post-reduction narrowing (`accT /= outT`),
||| and orthogonal `DenseMode` arithmetic flags (`0`, `512`, `4096`, `4608`, `37376`).
mkDenseFn : String -> Nat -> Nat -> Nat -> DensePrec -> DenseMode -> FnGraph
mkDenseFn nm rows cols inner prec mode =
  let ps     = densePrecSpec prec
      inT    = floatTy ps.inDt
      accT   = floatTy ps.accDt
      outT   = floatTy ps.outDt
      aT     = TLArray 1 inT
      cT     = TLArray 1 outT
      layout = denseModeLayout mode
      redFl  = denseModeFlags mode
  in buildFnGraph nm [(aT, Borrow), (aT, Borrow), (cT, Unique)] TUnit $ do
       pA   <- emitParam 0 Borrow aT 0
       pB   <- emitParam 1 Borrow aT 0
       pC   <- emitParam 2 Unique cT 0
       cM   <- emitI64 (cast rows) 0
       cN   <- emitI64 (cast cols) 0
       cK   <- emitI64 (cast inner) 0
       pI   <- emitParam 0 Borrow i64T 1
       pJ   <- emitParam 0 Borrow i64T 2
       z0   <- emitZero accT 2
       pKi  <- emitParam 0 Borrow i64T 3
       iK   <- emitAlu AluMul i64T 3 [pI, cK]
       aIx  <- emitAlu AluAdd i64T 3 [iK, pKi]
       aV   <- emitLoad inT 3 pA aIx
       bIx  <- emitRhsIndex layout 3 pKi pJ cN cK
       bV   <- emitLoad inT 3 pB bIx
       aW   <- emitAccumOperand ps 3 aV
       bW   <- emitAccumOperand ps 3 bV
       pr   <- emitAlu AluFMul accT 3 [aW, bW]
       r3t  <- emitReturn 3 pr
       red  <- emitReduce redFl AcAdd accT 2 cK z0 3
       outV <- if accT /= outT then emitCast CastNumNarrow outT 2 red else pure red
       iN   <- emitAlu AluMul i64T 2 [pI, cN]
       cIx  <- emitAlu AluAdd i64T 2 [iN, pJ]
       stC  <- emitStore 2 pC cIx outV
       r2t  <- emitUnitRet 2
       rnN  <- emitRange nfGpuKernel AxisGlobal 1 cN 2
       r1t  <- emitUnitRet 1
       rnM  <- emitRange nfGpuKernel AxisGlobal 0 cM 1
       r0t  <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC] [rnM]      r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]         [rnN]      r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]         [red, stC] r2t
            , MkRegionNode 3 (Just 2) RgnReduceBody [pKi]        [aV, bV]   r3t ]

||| Elementwise GeGLU on packed GateUp output `H[m, 2*halfCols] -> Out[m, halfCols]`.
mkGeGluFn : String -> Nat -> Nat -> FnGraph
mkGeGluFn nm rows halfCols =
  let fArr     = TLArray 1 TF32
      fullCols = halfCols + halfCols
  in buildFnGraph nm [(fArr, Borrow), (fArr, Unique)] TUnit $ do
       pH    <- emitParam 0 Borrow fArr 0
       pO    <- emitParam 1 Unique fArr 0
       cM    <- emitI64 (cast rows) 0
       cN    <- emitI64 (cast halfCols) 0
       cFull <- emitI64 (cast fullCols) 0
       pI    <- emitParam 0 Borrow i64T 1
       pJ    <- emitParam 0 Borrow i64T 2
       hRow  <- emitAlu AluMul i64T 2 [pI, cFull]
       gIx   <- emitAlu AluAdd i64T 2 [hRow, pJ]
       uBase <- emitAlu AluAdd i64T 2 [hRow, cN]
       uIx   <- emitAlu AluAdd i64T 2 [uBase, pJ]
       gV    <- emitLoad TF32 2 pH gIx
       uV    <- emitLoad TF32 2 pH uIx
       res   <- emitGeGluF32 GeluCoeffCanonical 2 gV uV
       oRow  <- emitAlu AluMul i64T 2 [pI, cN]
       oIx   <- emitAlu AluAdd i64T 2 [oRow, pJ]
       stO   <- emitStore 2 pO oIx res
       r2t   <- emitUnitRet 2
       rnN   <- emitRange nfGpuKernel AxisGlobal 1 cN 2
       r1t   <- emitUnitRet 1
       rnM   <- emitRange nfGpuKernel AxisGlobal 0 cM 1
       r0t   <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody    [pH, pO] [rnM]          r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody [pI]     [rnN]          r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody [pJ]     [gV, uV, stO]  r2t ]

||| Single-kernel fused GateUp + GeGLU with two `OpReduce AcAdd`s (`nfRelaxedMmaFlag = 4608`)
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
      redFl    = UOp.Schedule.Spec.nfRelaxedMmaFlag
  in buildFnGraph nm [(aT, Borrow), (aT, Borrow), (oT, Unique)] TUnit $ do
       pA        <- emitParam 0 Borrow aT 0
       pB        <- emitParam 1 Borrow aT 0
       pO        <- emitParam 2 Unique oT 0
       cM        <- emitI64 (cast rows) 0
       cN        <- emitI64 (cast halfCols) 0
       cK        <- emitI64 (cast inner) 0
       rhsStride <- gateUpRhsStride layout unblocked fullCols cK
       pI        <- emitParam 0 Borrow i64T 1
       pJ        <- emitParam 0 Borrow i64T 2
       z0        <- emitZero TF32 2
       jUp       <- emitAlu AluAdd i64T 2 [pJ, cN]
       pK1       <- emitParam 0 Borrow i64T 3
       iK1       <- emitAlu AluMul i64T 3 [pI, cK]
       aIx1      <- emitAlu AluAdd i64T 3 [iK1, pK1]
       aV1       <- emitLoad inT 3 pA aIx1
       bIx1      <- emitRhsIndex layout 3 pK1 pJ rhsStride cK
       bV1       <- emitLoad inT 3 pB bIx1
       aW1       <- if inT /= TF32 then emitCast CastNumWiden TF32 3 aV1 else pure aV1
       bW1       <- if inT /= TF32 then emitCast CastNumWiden TF32 3 bV1 else pure bV1
       pr1       <- emitAlu AluFMul TF32 3 [aW1, bW1]
       r3t       <- emitReturn 3 pr1
       redGate   <- emitReduce redFl AcAdd TF32 2 cK z0 3
       pK2       <- emitParam 0 Borrow i64T 4
       iK2       <- emitAlu AluMul i64T 4 [pI, cK]
       aIx2      <- emitAlu AluAdd i64T 4 [iK2, pK2]
       aV2       <- emitLoad inT 4 pA aIx2
       bIx2      <- emitRhsIndex layout 4 pK2 jUp rhsStride cK
       bV2       <- emitLoad inT 4 pB bIx2
       aW2       <- if inT /= TF32 then emitCast CastNumWiden TF32 4 aV2 else pure aV2
       bW2       <- if inT /= TF32 then emitCast CastNumWiden TF32 4 bV2 else pure bV2
       pr2       <- emitAlu AluFMul TF32 4 [aW2, bW2]
       r4t       <- emitReturn 4 pr2
       redUp     <- emitReduce redFl AcAdd TF32 2 cK z0 4
       resF32    <- emitGeGluF32 coeff 2 redGate redUp
       resOut    <- if outT /= TF32 then emitCast CastNumNarrow outT 2 resF32 else pure resF32
       oRow      <- emitAlu AluMul i64T 2 [pI, cN]
       oIx       <- emitAlu AluAdd i64T 2 [oRow, pJ]
       stO       <- emitStore 2 pO oIx resOut
       r2t       <- emitUnitRet 2
       rnN       <- emitRange nfGpuKernel AxisGlobal 1 cN 2
       r1t       <- emitUnitRet 1
       rnM       <- emitRange nfGpuKernel AxisGlobal 0 cM 1
       r0t       <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pO] [rnM]                  r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]         [rnN]                  r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]         [redGate, redUp, stO]  r2t
            , MkRegionNode 3 (Just 2) RgnReduceBody [pK1]        [aV1, bV1]             r3t
            , MkRegionNode 4 (Just 2) RgnReduceBody [pK2]        [aV2, bV2]             r4t ]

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
||| Uses `-INFINITY` seed for `AcMax` and `AxisLoop` for the writeback range so
||| launch depth stays 1; `OrderReassocApprox` (`20480`) enables parallel online
||| threadgroup reduction (`group_per_row`), while `OrderStrictFmaOnly` (`512`)
||| preserves strict sequential reduction order (`element_1d`).
mkSoftmaxFn : String -> ReduceOrder -> FnGraph
mkSoftmaxFn nm ord =
  let fArr  = TLArray 1 TF32
      redFl = reduceOrderFlags ord
  in buildFnGraph nm [(fArr, Borrow), (fArr, Unique), (i64T, Borrow), (i64T, Borrow)] TUnit $ do
       pX     <- emitParam 0 Borrow fArr 0
       pO     <- emitParam 1 Unique fArr 0
       pR     <- emitParam 2 Borrow i64T 0
       pC     <- emitParam 3 Borrow i64T 0
       pRow   <- emitParam 0 Borrow i64T 1
       rOff   <- emitAlu AluMul i64T 1 [pRow, pC]
       negInf <- emitFloatBits TF32 f64NegInfBits 1
       z0     <- emitZero TF32 1
       c1     <- emitParam 0 Borrow i64T 2
       ix1    <- emitAlu AluAdd i64T 2 [rOff, c1]
       ld1    <- emitLoad TF32 2 pX ix1
       r2t    <- emitReturn 2 ld1
       rMax   <- emitReduce redFl AcMax TF32 1 pC negInf 2
       c2     <- emitParam 0 Borrow i64T 3
       ix2    <- emitAlu AluAdd i64T 3 [rOff, c2]
       ld2    <- emitLoad TF32 3 pX ix2
       df2    <- emitAlu AluFSub TF32 3 [ld2, rMax]
       ex2    <- emitAlu AluExp TF32 3 [df2]
       r3t    <- emitReturn 3 ex2
       rSum   <- emitReduce redFl AcAdd TF32 1 pC z0 3
       c3     <- emitParam 0 Borrow i64T 4
       ix3    <- emitAlu AluAdd i64T 4 [rOff, c3]
       ld3    <- emitLoad TF32 4 pX ix3
       df3    <- emitAlu AluFSub TF32 4 [ld3, rMax]
       ex3    <- emitAlu AluExp TF32 4 [df3]
       dv3    <- emitAlu AluFDiv TF32 4 [ex3, rSum]
       st3    <- emitStore 4 pO ix3 dv3
       r4t    <- emitUnitRet 4
       rnW    <- emitRange nfGpuKernel AxisLoop 1 pC 4
       r1t    <- emitUnitRet 1
       rnR    <- emitRange nfGpuKernel AxisGlobal 0 pR 1
       r0t    <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pC] [rnR]             r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]           [rMax, rSum, rnW] r1t
            , MkRegionNode 2 (Just 1) RgnReduceBody [c1]             [ld1]             r2t
            , MkRegionNode 3 (Just 1) RgnReduceBody [c2]             [ld2]             r3t
            , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]             [ld3, st3]        r4t ]

||| Wave 0 Gate 3 negative `matchOnlineNormGraph` test: temperature-scaled
||| `softmax(x * invTemp)` with `flags = 20480` (`nfReduceReassoc | nfApproxMath`).
||| Must NOT match `NormSoftmax` (which would silently drop `invTemp`); lowers to
||| the exact general `element_1d` kernel (`usesWarp = 0`).
mkSoftmaxTempFn : String -> FnGraph
mkSoftmaxTempFn nm =
  let fArr  = TLArray 1 TF32
      redFl = reduceOrderFlags OrderReassocApprox
  in buildFnGraph nm [(fArr, Borrow), (fArr, Unique), (i64T, Borrow), (i64T, Borrow), (TF32, Borrow)] TUnit $ do
       pX       <- emitParam 0 Borrow fArr 0
       pO       <- emitParam 1 Unique fArr 0
       pR       <- emitParam 2 Borrow i64T 0
       pC       <- emitParam 3 Borrow i64T 0
       pInvTemp <- emitParam 4 Borrow TF32 0
       pRow     <- emitParam 0 Borrow i64T 1
       rOff     <- emitAlu AluMul i64T 1 [pRow, pC]
       negInf   <- emitFloatBits TF32 f64NegInfBits 1
       z0       <- emitZero TF32 1
       c1       <- emitParam 0 Borrow i64T 2
       ix1      <- emitAlu AluAdd i64T 2 [rOff, c1]
       ld1      <- emitLoad TF32 2 pX ix1
       sc1      <- emitAlu AluFMul TF32 2 [ld1, pInvTemp]
       r2t      <- emitReturn 2 sc1
       rMax     <- emitReduce redFl AcMax TF32 1 pC negInf 2
       c2       <- emitParam 0 Borrow i64T 3
       ix2      <- emitAlu AluAdd i64T 3 [rOff, c2]
       ld2      <- emitLoad TF32 3 pX ix2
       sc2      <- emitAlu AluFMul TF32 3 [ld2, pInvTemp]
       df2      <- emitAlu AluFSub TF32 3 [sc2, rMax]
       ex2      <- emitAlu AluExp TF32 3 [df2]
       r3t      <- emitReturn 3 ex2
       rSum     <- emitReduce redFl AcAdd TF32 1 pC z0 3
       c3       <- emitParam 0 Borrow i64T 4
       ix3      <- emitAlu AluAdd i64T 4 [rOff, c3]
       ld3      <- emitLoad TF32 4 pX ix3
       sc3      <- emitAlu AluFMul TF32 4 [ld3, pInvTemp]
       df3      <- emitAlu AluFSub TF32 4 [sc3, rMax]
       ex3      <- emitAlu AluExp TF32 4 [df3]
       dv3      <- emitAlu AluFDiv TF32 4 [ex3, rSum]
       st3      <- emitStore 4 pO ix3 dv3
       r4t      <- emitUnitRet 4
       rnW      <- emitRange nfGpuKernel AxisLoop 1 pC 4
       r1t      <- emitUnitRet 1
       rnR      <- emitRange nfGpuKernel AxisGlobal 0 pR 1
       r0t      <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pC, pInvTemp] [rnR]             r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]                     [rMax, rSum, rnW] r1t
            , MkRegionNode 2 (Just 1) RgnReduceBody [c1]                       [ld1]             r2t
            , MkRegionNode 3 (Just 1) RgnReduceBody [c2]                       [ld2]             r3t
            , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]                       [ld3, st3]        r4t ]

||| Wave 0 Gate 3 negative `matchOnlineNormGraph` test: softmax that ALSO stores
||| `rowMax[row]` to a second output buffer `pRowMax`, with `flags = 20480`.
||| Must NOT match `NormSoftmax` (which would drop the auxiliary `pRowMax` store);
||| lowers to the exact general `element_1d` kernel (`usesWarp = 0`).
mkSoftmaxAuxStoreFn : String -> FnGraph
mkSoftmaxAuxStoreFn nm =
  let fArr  = TLArray 1 TF32
      redFl = reduceOrderFlags OrderReassocApprox
  in buildFnGraph nm [(fArr, Borrow), (fArr, Unique), (fArr, Unique), (i64T, Borrow), (i64T, Borrow)] TUnit $ do
       pX      <- emitParam 0 Borrow fArr 0
       pO      <- emitParam 1 Unique fArr 0
       pRowMax <- emitParam 2 Unique fArr 0
       pR      <- emitParam 3 Borrow i64T 0
       pC      <- emitParam 4 Borrow i64T 0
       pRow    <- emitParam 0 Borrow i64T 1
       rOff    <- emitAlu AluMul i64T 1 [pRow, pC]
       negInf  <- emitFloatBits TF32 f64NegInfBits 1
       z0      <- emitZero TF32 1
       c1      <- emitParam 0 Borrow i64T 2
       ix1     <- emitAlu AluAdd i64T 2 [rOff, c1]
       ld1     <- emitLoad TF32 2 pX ix1
       r2t     <- emitReturn 2 ld1
       rMax    <- emitReduce redFl AcMax TF32 1 pC negInf 2
       stMax   <- emitStore 1 pRowMax pRow rMax
       c2      <- emitParam 0 Borrow i64T 3
       ix2     <- emitAlu AluAdd i64T 3 [rOff, c2]
       ld2     <- emitLoad TF32 3 pX ix2
       df2     <- emitAlu AluFSub TF32 3 [ld2, rMax]
       ex2     <- emitAlu AluExp TF32 3 [df2]
       r3t     <- emitReturn 3 ex2
       rSum    <- emitReduce redFl AcAdd TF32 1 pC z0 3
       c3      <- emitParam 0 Borrow i64T 4
       ix3     <- emitAlu AluAdd i64T 4 [rOff, c3]
       ld3     <- emitLoad TF32 4 pX ix3
       df3     <- emitAlu AluFSub TF32 4 [ld3, rMax]
       ex3     <- emitAlu AluExp TF32 4 [df3]
       dv3     <- emitAlu AluFDiv TF32 4 [ex3, rSum]
       st3     <- emitStore 4 pO ix3 dv3
       r4t     <- emitUnitRet 4
       rnW     <- emitRange nfGpuKernel AxisLoop 1 pC 4
       r1t     <- emitUnitRet 1
       rnR     <- emitRange nfGpuKernel AxisGlobal 0 pR 1
       r0t     <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pRowMax, pR, pC] [rnR]                    r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]                    [rMax, stMax, rSum, rnW] r1t
            , MkRegionNode 2 (Just 1) RgnReduceBody [c1]                      [ld1]                    r2t
            , MkRegionNode 3 (Just 1) RgnReduceBody [c2]                      [ld2]                    r3t
            , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]                      [ld3, st3]               r4t ]

||| Row-wise online vocabulary reduction `(pX, pLse, pEnt, pMax, pR, pC)` computing
||| log-sum-exp, Form-B non-negative shifted Shannon entropy, and row maximum.
||| `OrderReassocApprox` (`20480`) enables 1-pass cooperative threadgroup reduction (`group_per_row`);
||| `OrderStrictFmaOnly` (`512`) preserves strict sequential reduction order (`element_1d`).
mkVocabOnlineFn : String -> ReduceOrder -> FnGraph
mkVocabOnlineFn nm ord =
  let fArr  = TLArray 1 TF32
      redFl = reduceOrderFlags ord
  in buildFnGraph nm
       [ (fArr, Borrow), (fArr, Unique), (fArr, Unique), (fArr, Unique)
       , (i64T, Borrow), (i64T, Borrow) ] TUnit $ do
       pX     <- emitParam 0 Borrow fArr 0
       pLse   <- emitParam 1 Unique fArr 0
       pEnt   <- emitParam 2 Unique fArr 0
       pMax   <- emitParam 3 Unique fArr 0
       pR     <- emitParam 4 Borrow i64T 0
       pC     <- emitParam 5 Borrow i64T 0
       pRow   <- emitParam 0 Borrow i64T 1
       rOff   <- emitAlu AluMul i64T 1 [pRow, pC]
       negInf <- emitFloatBits TF32 f64NegInfBits 1
       z0     <- emitZero TF32 1
       c1     <- emitParam 0 Borrow i64T 2
       ix1    <- emitAlu AluAdd i64T 2 [rOff, c1]
       ld1    <- emitLoad TF32 2 pX ix1
       r2t    <- emitReturn 2 ld1
       rMax   <- emitReduce redFl AcMax TF32 1 pC negInf 2
       c2     <- emitParam 0 Borrow i64T 3
       ix2    <- emitAlu AluAdd i64T 3 [rOff, c2]
       ld2    <- emitLoad TF32 3 pX ix2
       df2    <- emitAlu AluFSub TF32 3 [ld2, rMax]
       ex2    <- emitAlu AluExp TF32 3 [df2]
       r3t    <- emitReturn 3 ex2
       rSum   <- emitReduce redFl AcAdd TF32 1 pC z0 3
       c3     <- emitParam 0 Borrow i64T 4
       ix3    <- emitAlu AluAdd i64T 4 [rOff, c3]
       ld3    <- emitLoad TF32 4 pX ix3
       df3    <- emitAlu AluFSub TF32 4 [ld3, rMax]
       ex3    <- emitAlu AluExp TF32 4 [df3]
       sh3    <- emitAlu AluFSub TF32 4 [rMax, ld3]
       tm3    <- emitAlu AluFMul TF32 4 [ex3, sh3]
       r4t    <- emitReturn 4 tm3
       rW     <- emitReduce redFl AcAdd TF32 1 pC z0 4
       logSum <- emitAlu AluLog TF32 1 [rSum]
       lse    <- emitAlu AluFAdd TF32 1 [rMax, logSum]
       wDiv   <- emitAlu AluFDiv TF32 1 [rW, rSum]
       ent    <- emitAlu AluFAdd TF32 1 [logSum, wDiv]
       stLse  <- emitStore 1 pLse pRow lse
       stEnt  <- emitStore 1 pEnt pRow ent
       stMax  <- emitStore 1 pMax pRow rMax
       r1t    <- emitUnitRet 1
       rnR    <- emitRange nfGpuKernel AxisGlobal 0 pR 1
       r0t    <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pLse, pEnt, pMax, pR, pC] [rnR]                                 r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]                         [rMax, rSum, rW, stLse, stEnt, stMax] r1t
            , MkRegionNode 2 (Just 1) RgnReduceBody [c1]                           [ld1]                                 r2t
            , MkRegionNode 3 (Just 1) RgnReduceBody [c2]                           [ld2]                                 r3t
            , MkRegionNode 4 (Just 1) RgnReduceBody [c3]                           [ld3]                                 r4t ]

||| Row-wise single summation `(pX, pO, pR, pC)` computing `O[row] = sum_c X[row * C + c]`.
||| `OrderReassocOnly` (`4096`) lowers `f32` to cooperative 1-warp-per-row (`warp_per_row`),
||| while `i64` and `bf16` (lacking Metal `simd_sum` intrinsics) and `OrderStrictFmaOnly`
||| (`512`) stay exact sequential per row (`element_1d`).
mkRowSumFn : String -> BufferDType -> ReduceOrder -> FnGraph
mkRowSumFn nm dt ord =
  let elT   = bufferTy dt
      arrT  = TLArray 1 elT
      redFl = reduceOrderFlags ord
  in buildFnGraph nm [(arrT, Borrow), (arrT, Unique), (i64T, Borrow), (i64T, Borrow)] TUnit $ do
       pX   <- emitParam 0 Borrow arrT 0
       pO   <- emitParam 1 Unique arrT 0
       pR   <- emitParam 2 Borrow i64T 0
       pC   <- emitParam 3 Borrow i64T 0
       pRow <- emitParam 0 Borrow i64T 1
       rOff <- emitAlu AluMul i64T 1 [pRow, pC]
       z0   <- emitZero elT 1
       c1   <- emitParam 0 Borrow i64T 2
       ix1  <- emitAlu AluAdd i64T 2 [rOff, c1]
       ld1  <- emitLoad elT 2 pX ix1
       r2t  <- emitReturn 2 ld1
       rSum <- emitReduce redFl AcAdd elT 1 pC z0 2
       stO  <- emitStore 1 pO pRow rSum
       r1t  <- emitUnitRet 1
       rnR  <- emitRange nfGpuKernel AxisGlobal 0 pR 1
       r0t  <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pC] [rnR]       r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]           [rSum, stO] r1t
            , MkRegionNode 2 (Just 1) RgnReduceBody [c1]             [ld1]       r2t ]

||| Weight repacking kernel `W[N, K] -> W_blk[N/64, K, 64]` over 2D `OpRange AxisGlobal`
||| (`rows = N`, `cols = K`). Lowers via `element_2d` using the exact same N-blocked index
||| formula (`emitBlockedNIndex 64`) as blocked-N contractions.
mkPackBlk64Fn : String -> Nat -> Nat -> FloatDType -> FnGraph
mkPackBlk64Fn nm rows cols dt =
  let elT  = floatTy dt
      arrT = TLArray 1 elT
  in buildFnGraph nm [(arrT, Borrow), (arrT, Unique)] TUnit $ do
       pSrc  <- emitParam 0 Borrow arrT 0
       pDst  <- emitParam 1 Unique arrT 0
       cN    <- emitI64 (cast rows) 0
       cK    <- emitI64 (cast cols) 0
       pN    <- emitParam 0 Borrow i64T 1
       pK    <- emitParam 0 Borrow i64T 2
       srcR  <- emitAlu AluMul i64T 2 [pN, cK]
       srcIx <- emitAlu AluAdd i64T 2 [srcR, pK]
       dstIx <- emitBlockedNIndex 64 2 pK pN cK
       val   <- emitLoad elT 2 pSrc srcIx
       stDst <- emitStore 2 pDst dstIx val
       r2t   <- emitUnitRet 2
       rnK   <- emitRange nfGpuKernel AxisGlobal 1 cK 2
       r1t   <- emitUnitRet 1
       rnN   <- emitRange nfGpuKernel AxisGlobal 0 cN 1
       r0t   <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody    [pSrc, pDst] [rnN]        r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody [pN]         [rnK]        r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody [pK]         [val, stDst] r2t ]

||| Shared per-chunk logit body for Stage-1 Fused Online Vocabulary reductions.
||| Returns `(pC, col, valid, z, bodyStmts, dotRegionNode)`.
emitVocabChunkLogit : DensePrecSpec -> RhsLayout -> RegionId -> RegionId ->
                      UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                      UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                      Maybe UOpId -> UOpId ->
                      BuildM (UOpId, UOpId, UOpId, UOpId, List UOpId, RegionNode)
emitVocabChunkLogit ps layout rBody rDot pA pB pI pChunk cV cK cChunkCols pInvTemp pSoftcap cZeroI64 cI32Zero mMask zDot = do
  let inT = floatTy ps.inDt
  pC        <- emitParam 0 Borrow i64T rBody
  chunkBase <- emitAlu AluMul i64T rBody [pChunk, cChunkCols]
  col       <- emitAlu AluAdd i64T rBody [chunkBase, pC]
  inBounds  <- emitAlu AluSLt TBool rBody [col, cV]
  (valid, maskStmts) <- case mMask of
    Nothing    => pure (inBounds, the (List UOpId) [])
    Just pMask => do
      safeCol <- emitWhere i64T rBody inBounds col cZeroI64
      mVal    <- emitLoad i32T rBody pMask safeCol
      mNz     <- emitAlu AluNe TBool rBody [mVal, cI32Zero]
      vAll    <- emitBoolAnd rBody inBounds mNz
      pure (vAll, [mVal])
  pKi   <- emitParam 0 Borrow i64T rDot
  iK    <- emitAlu AluMul i64T rDot [pI, cK]
  aIx   <- emitAlu AluAdd i64T rDot [iK, pKi]
  aV    <- emitLoad inT rDot pA aIx
  bIx   <- emitRhsIndex layout rDot pKi col cV cK
  bV    <- emitLoad inT rDot pB bIx
  let psF32 = { accDt := DtF32 } ps
  aW    <- emitAccumOperand psF32 rDot aV
  bW    <- emitAccumOperand psF32 rDot bV
  pr    <- emitAlu AluFMul TF32 rDot [aW, bW]
  rDotT <- emitReturn rDot pr
  let dotRgn = MkRegionNode rDot (Just rBody) RgnReduceBody [pKi] [aV, bV] rDotT
  dot    <- emitReduce UOp.Schedule.Spec.nfRelaxedMmaFlag AcAdd TF32 rBody cK zDot rDot
  z0     <- emitAlu AluFMul TF32 rBody [dot, pInvTemp]
  cZeroF <- emitFloatBits TF32 f64PosZeroBits rBody
  hasCap <- emitAlu AluFLt TBool rBody [cZeroF, pSoftcap]
  scaled <- emitAlu AluFDiv TF32 rBody [z0, pSoftcap]
  th     <- emitTanhF32 rBody scaled
  capped <- emitAlu AluFMul TF32 rBody [pSoftcap, th]
  z      <- emitWhere TF32 rBody hasCap capped z0
  pure (pC, col, valid, z, maskStmts ++ [dot], dotRgn)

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
      chunkFl   = reduceOrderFlags OrderReassocApprox
      basePs    = [ (inArr, Borrow), (inArr, Borrow)
                  , (fArr, Unique), (fArr, Unique), (fArr, Unique), (i32Arr, Unique)
                  , (TF32, Borrow), (TF32, Borrow) ]
      fnParams  = if hasMask then basePs ++ [(i32Arr, Borrow)] else basePs
  in buildFnGraph nm fnParams TUnit $ do
       pA          <- emitParam 0 Borrow inArr 0
       pB          <- emitParam 1 Borrow inArr 0
       pPartMax    <- emitParam 2 Unique fArr 0
       pPartSum    <- emitParam 3 Unique fArr 0
       pPartW      <- emitParam 4 Unique fArr 0
       pPartArgmax <- emitParam 5 Unique i32Arr 0
       pInvTemp    <- emitParam 6 Borrow TF32 0
       pSoftcap    <- emitParam 7 Borrow TF32 0
       mMask       <- if hasMask then map Just (emitParam 8 Borrow i32Arr 0) else pure Nothing
       cM          <- emitI64 (cast rows) 0
       cV          <- emitI64 (cast cols) 0
       cK          <- emitI64 (cast inner) 0
       cNumChunks  <- emitI64 (cast effChunks) 0
       cChunkCols  <- emitI64 (cast chunkCols) 0
       cZeroI64    <- emitI64 0 0
       cI32Zero    <- emitI32 0 0
       cI32Max     <- emitI32 i32MaxVal 0
       pI          <- emitParam 0 Borrow i64T 1
       pChunk      <- emitParam 0 Borrow i64T 2
       negInf      <- emitFloatBits TF32 f64NegInfBits 2
       z0          <- emitZero TF32 2
       -- Chunk reduction 1: rMax = AcMax (-inf) of (where valid z (-inf))
       (pC3, _, valid3, z3, stmts3, dotR4) <-
         emitVocabChunkLogit ps layout 3 4 pA pB pI pChunk cV cK cChunkCols pInvTemp pSoftcap cZeroI64 cI32Zero mMask z0
       zMasked3 <- emitWhere TF32 3 valid3 z3 negInf
       r3t      <- emitReturn 3 zMasked3
       rMax     <- emitReduce chunkFl AcMax TF32 2 cChunkCols negInf 3
       -- Chunk reduction 2: rSum = AcAdd (+0) of (where valid (exp(z - rMax)) 0)
       (pC5, _, valid5, z5, stmts5, dotR6) <-
         emitVocabChunkLogit ps layout 5 6 pA pB pI pChunk cV cK cChunkCols pInvTemp pSoftcap cZeroI64 cI32Zero mMask z0
       df5  <- emitAlu AluFSub TF32 5 [z5, rMax]
       ex5  <- emitAlu AluExp TF32 5 [df5]
       vS5  <- emitWhere TF32 5 valid5 ex5 z0
       r5t  <- emitReturn 5 vS5
       rSum <- emitReduce chunkFl AcAdd TF32 2 cChunkCols z0 5
       -- Chunk reduction 3: rW = AcAdd (+0) of (where valid (exp(z - rMax) * (rMax - z)) 0)
       (pC7, _, valid7, z7, stmts7, dotR8) <-
         emitVocabChunkLogit ps layout 7 8 pA pB pI pChunk cV cK cChunkCols pInvTemp pSoftcap cZeroI64 cI32Zero mMask z0
       df7 <- emitAlu AluFSub TF32 7 [z7, rMax]
       ex7 <- emitAlu AluExp TF32 7 [df7]
       sh7 <- emitAlu AluFSub TF32 7 [rMax, z7]
       tm7 <- emitAlu AluFMul TF32 7 [ex7, sh7]
       vW7 <- emitWhere TF32 7 valid7 tm7 z0
       r7t <- emitReturn 7 vW7
       rW  <- emitReduce chunkFl AcAdd TF32 2 cChunkCols z0 7
       -- Chunk reduction 4: rArgmax = AcMin (INT32_MAX) of (where (valid && z == rMax) (i32)col INT32_MAX)
       (pC9, col9, valid9, z9, stmts9, dotR10) <-
         emitVocabChunkLogit ps layout 9 10 pA pB pI pChunk cV cK cChunkCols pInvTemp pSoftcap cZeroI64 cI32Zero mMask z0
       eq9   <- emitAlu AluFEq TBool 9 [z9, rMax]
       win9  <- emitBoolAnd 9 valid9 eq9
       col32 <- emitCast CastTrunc i32T 9 col9
       vA9   <- emitWhere i32T 9 win9 col32 cI32Max
       r9t   <- emitReturn 9 vA9
       rArg  <- emitReduce chunkFl AcMin i32T 2 cChunkCols cI32Max 9
       -- Store chunk summaries at pI * cNumChunks + pChunk
       outRow   <- emitAlu AluMul i64T 2 [pI, cNumChunks]
       outIx    <- emitAlu AluAdd i64T 2 [outRow, pChunk]
       stMax    <- emitStore 2 pPartMax outIx rMax
       stSum    <- emitStore 2 pPartSum outIx rSum
       stW      <- emitStore 2 pPartW outIx rW
       stArgmax <- emitStore 2 pPartArgmax outIx rArg
       r2t      <- emitUnitRet 2
       rnChunk  <- emitRange nfGpuKernel AxisGlobal 1 cNumChunks 2
       r1t      <- emitUnitRet 1
       rnM      <- emitRange nfGpuKernel AxisGlobal 0 cM 1
       r0t      <- emitUnitRet 0
       let rootPs = [pA, pB, pPartMax, pPartSum, pPartW, pPartArgmax, pInvTemp, pSoftcap]
                    ++ maybe [] (\m => [m]) mMask
       pure [ MkRegionNode 0  Nothing  RgnFnBody     rootPs   [rnM]                                                 r0t
            , MkRegionNode 1  (Just 0) RgnRangeBody  [pI]     [rnChunk]                                             r1t
            , MkRegionNode 2  (Just 1) RgnRangeBody  [pChunk] [rMax, rSum, rW, rArg, stMax, stSum, stW, stArgmax]   r2t
            , MkRegionNode 3  (Just 2) RgnReduceBody [pC3]    stmts3                                                r3t
            , dotR4
            , MkRegionNode 5  (Just 2) RgnReduceBody [pC5]    stmts5                                                r5t
            , dotR6
            , MkRegionNode 7  (Just 2) RgnReduceBody [pC7]    stmts7                                                r7t
            , dotR8
            , MkRegionNode 9  (Just 2) RgnReduceBody [pC9]    stmts9                                                r9t
            , dotR10 ]

||| Stage-2 Deterministic Cross-Chunk Online Vocabulary Merge
||| `(partMax, partSum, partW, partArgmax, outLse, outEnt, outMax, outArgmax, pRows, pNumChunks)`.
||| Lowers to 1-pass cooperative threadgroup merge (`group_per_row`) with empty-row safety.
mkVocabOnlineMergeStage2Fn : String -> FnGraph
mkVocabOnlineMergeStage2Fn nm =
  let fArr   = TLArray 1 TF32
      i32Arr = TLArray 1 i32T
      redFl  = reduceOrderFlags OrderReassocApprox
  in buildFnGraph nm
       [ (fArr, Borrow), (fArr, Borrow), (fArr, Borrow), (i32Arr, Borrow)
       , (fArr, Unique), (fArr, Unique), (fArr, Unique), (i32Arr, Unique)
       , (i64T, Borrow), (i64T, Borrow) ] TUnit $ do
       pPartMax    <- emitParam 0 Borrow fArr 0
       pPartSum    <- emitParam 1 Borrow fArr 0
       pPartW      <- emitParam 2 Borrow fArr 0
       pPartArgmax <- emitParam 3 Borrow i32Arr 0
       pOutLse     <- emitParam 4 Unique fArr 0
       pOutEnt     <- emitParam 5 Unique fArr 0
       pOutMax     <- emitParam 6 Unique fArr 0
       pOutArgmax  <- emitParam 7 Unique i32Arr 0
       pRows       <- emitParam 8 Borrow i64T 0
       pNumChunks  <- emitParam 9 Borrow i64T 0
       pRow        <- emitParam 0 Borrow i64T 1
       rOff        <- emitAlu AluMul i64T 1 [pRow, pNumChunks]
       negInf      <- emitFloatBits TF32 f64NegInfBits 1
       z0          <- emitZero TF32 1
       i32Max      <- emitI32 i32MaxVal 1
       i32Neg1     <- emitI32 (-1) 1
       -- Reduction 1: global max across non-empty chunks (partSum > 0)
       c1   <- emitParam 0 Borrow i64T 2
       ix1  <- emitAlu AluAdd i64T 2 [rOff, c1]
       pm1  <- emitLoad TF32 2 pPartMax ix1
       ps1  <- emitLoad TF32 2 pPartSum ix1
       ok1  <- emitAlu AluFLt TBool 2 [z0, ps1]
       v1   <- emitWhere TF32 2 ok1 pm1 negInf
       r2t  <- emitReturn 2 v1
       rMax <- emitReduce redFl AcMax TF32 1 pNumChunks negInf 2
       -- Reduction 2: rescaled sum of exp across non-empty chunks
       c2   <- emitParam 0 Borrow i64T 3
       ix2  <- emitAlu AluAdd i64T 3 [rOff, c2]
       pm2  <- emitLoad TF32 3 pPartMax ix2
       ps2  <- emitLoad TF32 3 pPartSum ix2
       ok2  <- emitAlu AluFLt TBool 3 [z0, ps2]
       df2  <- emitAlu AluFSub TF32 3 [pm2, rMax]
       ex2  <- emitAlu AluExp TF32 3 [df2]
       sc2  <- emitAlu AluFMul TF32 3 [ps2, ex2]
       v2   <- emitWhere TF32 3 ok2 sc2 z0
       r3t  <- emitReturn 3 v2
       rSum <- emitReduce redFl AcAdd TF32 1 pNumChunks z0 3
       -- Reduction 3: rescaled Form-B shifted entropy numerator across non-empty chunks
       c3   <- emitParam 0 Borrow i64T 4
       ix3  <- emitAlu AluAdd i64T 4 [rOff, c3]
       pm3  <- emitLoad TF32 4 pPartMax ix3
       ps3  <- emitLoad TF32 4 pPartSum ix3
       pw3  <- emitLoad TF32 4 pPartW ix3
       ok3  <- emitAlu AluFLt TBool 4 [z0, ps3]
       df3  <- emitAlu AluFSub TF32 4 [pm3, rMax]
       ex3  <- emitAlu AluExp TF32 4 [df3]
       sh3  <- emitAlu AluFSub TF32 4 [rMax, pm3]
       psSh <- emitAlu AluFMul TF32 4 [ps3, sh3]
       wSh  <- emitAlu AluFAdd TF32 4 [pw3, psSh]
       tm3  <- emitAlu AluFMul TF32 4 [wSh, ex3]
       v3   <- emitWhere TF32 4 ok3 tm3 z0
       r4t  <- emitReturn 4 v3
       rW   <- emitReduce redFl AcAdd TF32 1 pNumChunks z0 4
       -- Reduction 4: deterministic lowest-index argmax across non-empty max-achieving chunks
       c4   <- emitParam 0 Borrow i64T 5
       ix4  <- emitAlu AluAdd i64T 5 [rOff, c4]
       pm4  <- emitLoad TF32 5 pPartMax ix4
       ps4  <- emitLoad TF32 5 pPartSum ix4
       pa4  <- emitLoad i32T 5 pPartArgmax ix4
       ok4  <- emitAlu AluFLt TBool 5 [z0, ps4]
       eq4  <- emitAlu AluFEq TBool 5 [pm4, rMax]
       eqV4 <- emitWhere i32T 5 eq4 pa4 i32Max
       v4   <- emitWhere i32T 5 ok4 eqV4 i32Max
       r5t  <- emitReturn 5 v4
       rArg <- emitReduce redFl AcMin i32T 1 pNumChunks i32Max 5
       -- Final row outputs with explicit empty-row guard (`rSum > 0`)
       hasAny <- emitAlu AluFLt TBool 1 [z0, rSum]
       logSum <- emitAlu AluLog TF32 1 [rSum]
       lseRaw <- emitAlu AluFAdd TF32 1 [rMax, logSum]
       wDiv   <- emitAlu AluFDiv TF32 1 [rW, rSum]
       entRaw <- emitAlu AluFAdd TF32 1 [logSum, wDiv]
       lseOut <- emitWhere TF32 1 hasAny lseRaw negInf
       entOut <- emitWhere TF32 1 hasAny entRaw z0
       maxOut <- emitWhere TF32 1 hasAny rMax negInf
       argOut <- emitWhere i32T 1 hasAny rArg i32Neg1
       stLse  <- emitStore 1 pOutLse pRow lseOut
       stEnt  <- emitStore 1 pOutEnt pRow entOut
       stMax  <- emitStore 1 pOutMax pRow maxOut
       stArg  <- emitStore 1 pOutArgmax pRow argOut
       r1t    <- emitUnitRet 1
       rnR    <- emitRange nfGpuKernel AxisGlobal 0 pRows 1
       r0t    <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody
                [pPartMax, pPartSum, pPartW, pPartArgmax, pOutLse, pOutEnt, pOutMax, pOutArgmax, pRows, pNumChunks]
                [rnR] r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow] [rMax, rSum, rW, rArg, stLse, stEnt, stMax, stArg] r1t
            , MkRegionNode 2 (Just 1) RgnReduceBody [c1]   [pm1, ps1]      r2t
            , MkRegionNode 3 (Just 1) RgnReduceBody [c2]   [pm2, ps2]      r3t
            , MkRegionNode 4 (Just 1) RgnReduceBody [c3]   [pm3, ps3, pw3] r4t
            , MkRegionNode 5 (Just 1) RgnReduceBody [c4]   [pm4, ps4, pa4] r5t ]

||| Explicit sparse top-K embedding gather-dot (`pOut[i, d] = sum_{t < topK} pProb[i, t] * widen(pEmb[pIdx[i, t], d])`).
||| Distinct from dense self-conditioning; lowers directly via `element_2d` (indirect gather).
mkScEmbedSparseTop64Fn : String -> Nat -> Nat -> Nat -> FnGraph
mkScEmbedSparseTop64Fn nm rows dimD topK =
  let i32Arr = TLArray 1 i32T
      fArr   = TLArray 1 TF32
      hArr   = TLArray 1 TF16
      redFl  = UOp.Schedule.Spec.nfFpContractFlag
  in buildFnGraph nm [(i32Arr, Borrow), (fArr, Borrow), (hArr, Borrow), (fArr, Unique)] TUnit $ do
       pIdx    <- emitParam 0 Borrow i32Arr 0
       pProb   <- emitParam 1 Borrow fArr 0
       pEmb    <- emitParam 2 Borrow hArr 0
       pOut    <- emitParam 3 Unique fArr 0
       cM      <- emitI64 (cast rows) 0
       cD      <- emitI64 (cast dimD) 0
       cTopK   <- emitI64 (cast topK) 0
       pI      <- emitParam 0 Borrow i64T 1
       pD      <- emitParam 0 Borrow i64T 2
       z0      <- emitZero TF32 2
       pT      <- emitParam 0 Borrow i64T 3
       rowTopK <- emitAlu AluMul i64T 3 [pI, cTopK]
       ptIx    <- emitAlu AluAdd i64T 3 [rowTopK, pT]
       probV   <- emitLoad TF32 3 pProb ptIx
       idx32   <- emitLoad i32T 3 pIdx ptIx
       idx64   <- emitCast CastSExt i64T 3 idx32
       embRow  <- emitAlu AluMul i64T 3 [idx64, cD]
       embIx   <- emitAlu AluAdd i64T 3 [embRow, pD]
       embH    <- emitLoad TF16 3 pEmb embIx
       embF    <- emitCast CastNumWiden TF32 3 embH
       prod    <- emitAlu AluFMul TF32 3 [probV, embF]
       r3t     <- emitReturn 3 prod
       red     <- emitReduce redFl AcAdd TF32 2 cTopK z0 3
       oRow    <- emitAlu AluMul i64T 2 [pI, cD]
       oIx     <- emitAlu AluAdd i64T 2 [oRow, pD]
       stO     <- emitStore 2 pOut oIx red
       r2t     <- emitUnitRet 2
       rnD     <- emitRange nfGpuKernel AxisGlobal 1 cD 2
       r1t     <- emitUnitRet 1
       rnM     <- emitRange nfGpuKernel AxisGlobal 0 cM 1
       r0t     <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pIdx, pProb, pEmb, pOut] [rnM]             r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]                      [rnD]             r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody  [pD]                      [red, stO]        r2t
            , MkRegionNode 3 (Just 2) RgnReduceBody [pT]                      [probV, idx32, embH] r3t ]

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
      redFl = UOp.Schedule.Spec.nfRelaxedMmaFlag
  in buildFnGraph "wave0_quant_bitshift_probe"
       [(fArr, Borrow), (uArr, Borrow), (fArr, Borrow), (fArr, Unique)] TUnit $ do
       pA      <- emitParam 0 Borrow fArr 0
       pW      <- emitParam 1 Borrow uArr 0
       pSc     <- emitParam 2 Borrow fArr 0
       pC      <- emitParam 3 Unique fArr 0
       cM      <- emitI64 16 0
       cN      <- emitI64 16 0
       cKw     <- emitI64 16 0
       cHalfKw <- emitI64 8 0
       cOneI64 <- emitI64 1 0
       cSh0    <- emitNode 0 u32T 0 [] (InstConst (CBits W32 Unsigned 0))
       cMask15 <- emitNode 0 u32T 0 [] (InstConst (CBits W32 Unsigned 15))
       pI      <- emitParam 0 Borrow i64T 1
       pJ      <- emitParam 0 Borrow i64T 2
       z0      <- emitZero TF32 2
       pKw     <- emitParam 0 Borrow i64T 3
       aRow    <- emitAlu AluMul i64T 3 [pI, cKw]
       aIx     <- emitAlu AluAdd i64T 3 [aRow, pKw]
       aV      <- emitLoad TF32 3 pA aIx
       wRow    <- emitAlu AluMul i64T 3 [pJ, cKw]
       wIx     <- emitAlu AluAdd i64T 3 [wRow, pKw]
       w32     <- emitLoad u32T 3 pW wIx
       sh      <- emitAlu AluShrU u32T 3 [w32, cSh0]
       nib     <- emitAlu AluAnd u32T 3 [sh, cMask15]
       fW      <- emitCast CastUIToFP TF32 3 nib
       kwHalf  <- emitAlu AluShrS i64T 3 [pKw, cOneI64]
       scRow   <- emitAlu AluMul i64T 3 [pJ, cHalfKw]
       scIx    <- emitAlu AluAdd i64T 3 [scRow, kwHalf]
       scV     <- emitLoad TF32 3 pSc scIx
       deq     <- emitAlu AluFMul TF32 3 [fW, scV]
       pr      <- emitAlu AluFMul TF32 3 [aV, deq]
       r3t     <- emitReturn 3 pr
       red     <- emitReduce redFl AcAdd TF32 2 cKw z0 3
       cRow    <- emitAlu AluMul i64T 2 [pI, cN]
       cIx     <- emitAlu AluAdd i64T 2 [cRow, pJ]
       stC     <- emitStore 2 pC cIx red
       r2t     <- emitUnitRet 2
       rnN     <- emitRange nfGpuKernel AxisGlobal 1 cN 2
       r1t     <- emitUnitRet 1
       rnM     <- emitRange nfGpuKernel AxisGlobal 0 cM 1
       r0t     <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pW, pSc, pC] [rnM]          r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]              [rnN]          r1t
            , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]              [red, stC]     r2t
            , MkRegionNode 3 (Just 2) RgnReduceBody [pKw]             [aV, w32, scV] r3t ]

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
    -- Strict arithmetic (FpExactOrder, flags = 0) & Wave 0 Gate 1 flag separation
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
    -- Cooperative 1-warp-per-row reduction (nfReduceReassocFlag = 4096 ONLY)
  , MkWorkloadSpec "row_sum_warp_17x1027_f32"              (WRowSum 17  1027 RowSumF32Warp)
  , MkWorkloadSpec "row_sum_warp_257x4099_f32"             (WRowSum 257 4099 RowSumF32Warp)
    -- Strict reduction order preservation (nfFpContractFlag = 512 ONLY)
  , MkWorkloadSpec "row_sum_strict_fma_only_17x1027_f32"   (WRowSum  17 1027 RowSumF32StrictFmaOnly)
  , MkWorkloadSpec "softmax_strict_fma_only_17x1027_f32"   (WSoftmax 17 1027 SoftmaxStrictFmaOnly)
    -- Wave 0 Gate 2: Lane-0 partial-result elimination (i64 and bf16 lack Metal simd_sum)
  , MkWorkloadSpec "row_sum_i64_1x64"                      (WRowSum 1 64 RowSumI64Reassoc)
  , MkWorkloadSpec "row_sum_bf16_1x32"                     (WRowSum 1 32 RowSumBF16Reassoc)
    -- Wave 0 Gate 3: Negative matchOnlineNormGraph whole-graph guessing gates
  , MkWorkloadSpec "softmax_temp_17x257_f32"               (WSoftmax 17 257 SoftmaxTempReassocApprox)
  , MkWorkloadSpec "softmax_aux_store_17x257_f32"          (WSoftmax 17 257 SoftmaxAuxStoreReassocApprox)
    -- Wave 0 Gate 4: Live silicon PrecF16 (simdgroup_half8x8 -> +Inf) vs widened (simdgroup_float8x8 -> 0.0h)
  , MkWorkloadSpec "f16_acc_overflow_1x1x2048"             (WF16AccOverflow 1 1 2048 OverflowNativeF16Acc)
  , MkWorkloadSpec "f16_acc_overflow_widened_1x1x2048"     (WF16AccOverflow 1 1 2048 OverflowWidenedF32Acc)
    -- Target smoke-checks (emit_only)
  , MkWorkloadSpec "m6_dense_256x2816x2816_bf16_f32"       (WDense 256 2816 2816 PrecBF16F32 (DenseRelaxedMma RhsNormal EmitM6Smoke))
  , MkWorkloadSpec "m4coop_dense_256x2816x2816_f16_f32"    (WDense 256 2816 2816 PrecF16F32  (DenseRelaxedMma RhsNormal EmitM4CoopSmoke))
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

data DetectedAccFrag = DetHalf8x8 | DetFloat8x8 | DetScalar

detectedAccFragStr : DetectedAccFrag -> String
detectedAccFragStr DetHalf8x8  = "simdgroup_half8x8"
detectedAccFragStr DetFloat8x8 = "simdgroup_float8x8"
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
         if hasHalf || hasFloat
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": unexpected simdgroup_matrix acc on Metal 4 coop tensor")
         else if not hasHdr
           then Left ("MSL header missing for " ++ nm ++ ": expected '// idris-mma-contract:'")
         else Right DetScalar
       AccFragScalar =>
         if hasHalf || hasFloat
           then Left ("MSL acc_frag mismatch for " ++ nm ++ ": unexpected simdgroup MMA acc on non-MMA kernel")
         else Right DetScalar

graphContractName : FnGraph -> GpuKernelSpec -> String
graphContractName fg spec =
  case spec.contraction of
    Just mm => UOp.Schedule.Spec.fpContractName mm.desc.fpContract
    Nothing =>
      case filter (\n => n.op == OpReduce) fg.nodes of
        (r :: _) => UOp.Schedule.Spec.fpContractName (UOp.Schedule.Spec.parseFpContract r.flags)
        []       => UOp.Schedule.Spec.fpContractName (UOp.Schedule.Spec.parseFpContract 0)

record EmittedWorkload where
  constructor MkEmittedWorkload
  name        : String
  metalFile   : String
  mslSource   : String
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

boolBit : Bool -> String
boolBit True  = "1"
boolBit False = "0"

verifyLaunchContract : String -> ExpectedLaunch -> GpuKernelSpec -> Either String VerifiedLaunch
verifyLaunchContract nm exp spec =
  let expMma       = expectedUsesMma exp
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
     else if spec.usesWarpReduce /= expWarp
       then Left ("warp-reduce mismatch for " ++ nm ++ ": expected usesWarp="
                  ++ boolBit expWarp ++ ", got " ++ boolBit spec.usesWarpReduce)
     else if gotMode /= expMode
       then Left ("launchMode mismatch for " ++ nm ++ ": expected "
                  ++ expMode ++ ", got " ++ gotMode ++ " (" ++ desc ++ ")")
     else if gxRule == "unresolved" || gyRule == "unresolved" || gzRule == "unresolved"
       then Left ("unresolved launch grid rule for " ++ nm ++ ": ("
                  ++ gxRule ++ ", " ++ gyRule ++ ", " ++ gzRule ++ ")")
     else Right (MkVerifiedLaunch gotMode gxRule gyRule gzRule desc)

contractionDiagnostic : HwTarget -> FnGraph -> GpuKernelSpec -> VerifiedLaunch -> String -> Maybe String
contractionDiagnostic target fg spec vl noteStr =
  case spec.contraction of
    Just _  => Nothing
    Nothing =>
      let reason = case parseContractionGraph fg of
                     Left rej => "parseContractionGraph -> " ++ show rej
                     Right vc =>
                       let d     = vc.desc
                           notes = explainContractionSelection (hwProfileForTarget target) d
                           extra = case notes of
                                     [] => ""
                                     _  => " [" ++ joinBy "; " notes ++ "]"
                           cName = UOp.Schedule.Spec.fpContractName d.fpContract
                       in if d.fpMode == FpExactOrder
                            then "contraction valid as " ++ cName ++ " (MMA refused to preserve arithmetic contract)" ++ extra
                            else "contraction schedule rejected by target (" ++ cName ++ ")" ++ extra
      in Just (fg.fnName ++ " [" ++ vl.vlDescriptor ++ "; " ++ noteStr ++ "]: " ++ reason)

record ManifestCtx where
  constructor MkManifestCtx
  mcWorkload  : WorkloadSpec
  mcMeta      : WorkloadMeta
  mcSpec      : GpuKernelSpec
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
  , ("gridX",       \c => show c.mcSpec.gridX)
  , ("gridY",       \c => show c.mcSpec.gridY)
  , ("gridZ",       \c => show c.mcSpec.gridZ)
  , ("blockX",      \c => show c.mcSpec.blockX)
  , ("blockY",      \c => show c.mcSpec.blockY)
  , ("blockZ",      \c => show c.mcSpec.blockZ)
  , ("sharedBytes", \c => show c.mcSpec.sharedMemBytes)
  , ("usesMma",     \c => boolBit c.mcSpec.usesTensorMma)
  , ("usesWarp",    \c => boolBit c.mcSpec.usesWarpReduce)
  , ("tileM",       \c => show c.mcTileM)
  , ("tileN",       \c => show c.mcTileN)
  , ("tileK",       \c => show c.mcTileK)
  , ("metalFile",   \c => c.mcMetalFile)
  ]

manifestHeader : String
manifestHeader = joinBy "\t" (toList (map (\(hdr, _) => hdr) manifestColumns))

formatManifestRow : WorkloadSpec -> WorkloadMeta -> GpuKernelSpec -> VerifiedLaunch -> String -> String
formatManifestRow w meta spec vl metalFile =
  let (tm, tn, tk) = case spec.contraction of
                       Just mm => (mm.sched.tileM, mm.sched.tileN, mm.sched.tileK)
                       Nothing => (0, 0, 0)
      ctx          = MkManifestCtx w meta spec vl tm tn tk metalFile
  in joinBy "\t" (toList (map (\(_, cell) => cell ctx) manifestColumns))

isBufF16 : BufferDType -> Bool
isBufF16 (BufFloat DtF16) = True
isBufF16 _                = False

emitOneWorkload : WorkloadSpec -> Either String EmittedWorkload
emitOneWorkload w = do
  let fg     = buildWorkloadGraph w
      meta   = workloadMeta w.body
      prof   = meta.wmProfile
      target = profileTarget prof
      file   = w.name ++ ".metal"
  case verifyFn PhPostArrays emptyTypeEnv [] fg of
    Left err => Left ("verifyFn failed for " ++ w.name ++ ": " ++ show err)
    Right _  =>
      case extractGpuKernelFromFn target fg of
        Nothing   => Left ("extractGpuKernelFromFn returned Nothing for " ++ w.name)
        Just spec => do
          vl     <- verifyLaunchContract w.name meta.wmExpected spec
          res    <- profileEmitter prof (MkUIRModule fg.fnName [] [fg]) [spec] target
          detAcc <- verifyEmittedMsl w.name meta.wmAccFrag res.mslSource
          let cName   = graphContractName fg spec
              noteStr = "contract=" ++ cName ++ ",acc_frag=" ++ detectedAccFragStr detAcc
              row     = formatManifestRow w meta spec vl file
              f16Mma  = isJust spec.contraction && isBufF16 meta.wmInDt && isBufF16 meta.wmOutDt
              diag    = contractionDiagnostic target fg spec vl noteStr
          Right (MkEmittedWorkload w.name file res.mslSource row noteStr f16Mma diag)

emitAllWorkloads : List WorkloadSpec -> Either String (List EmittedWorkload)
emitAllWorkloads [] = Right []
emitAllWorkloads (w :: ws) = do
  x  <- emitOneWorkload w
  xs <- emitAllWorkloads ws
  Right (x :: xs)

||| Wave 0 Gate 5 assertion: verifies that `uitofp((u32 >> 0) & 15) * sc` passes
||| `verifyFn PhPostArrays` and is NEVER misclassified as `ReprPacked4 _` by
||| `extractContractionChecked`.
verifyWave0QuantHonesty : Either String String
verifyWave0QuantHonesty =
  let fg = mkQuantBitShiftProbeFn
  in case verifyFn PhPostArrays emptyTypeEnv [] fg of
       Left err =>
         Left ("Wave 0 Gate 5 probe graph failed verifyFn: " ++ show err)
       Right _ =>
         case extractContractionChecked fg of
           Right d =>
             if isPackedRepr d.lhs.repr || isPackedRepr d.rhs.repr
               then Left ("Wave 0 Gate 5 FAILED: uitofp((u32>>0)&15)*sc misclassified as ReprPacked4 ("
                          ++ show (reprElemTy d.lhs.repr) ++ ", " ++ show (reprElemTy d.rhs.repr) ++ ")")
               else Right "[wave0-quant-check] uitofp((u32>>0)&15)*sc rejected from ReprPacked4 P4E2M1: PASS"
           Left _ =>
             Right "[wave0-quant-check] uitofp((u32>>0)&15)*sc rejected from ReprPacked4 P4E2M1: PASS"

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

||| 3-line `selectWeightLayout` cost-model report for `vocab_lmhead_256x262144x2816_f16_f32`
||| across `reuseCount = 1, 14, 48` (comparing tied vs untied embeddings).
formatWeightLayoutReport : List String
formatWeightLayoutReport =
  let hw = hwProfileFor HwMetalM2Max
      fg = mkDenseFn "vocab_lmhead_256x262144x2816_f16_f32" 256 262144 2816 PrecF16F32 (DenseRelaxedMma RhsNormal EmitM2Live)
  in case parseContractionGraph fg of
       Left err => ["  [weight-layout] parseContractionGraph failed: " ++ show err]
       Right vc =>
         case selectContractionSchedule hw vc.desc of
           Left err => ["  [weight-layout] selectContractionSchedule failed: " ++ show err]
           Right sched => map (fmtReuse hw vc.desc sched) [1, 14, 48]
  where
    fmtChoice : String -> WeightLayoutChoice -> String
    fmtChoice tag c =
      tag ++ "=" ++ show c.layout
      ++ "(packEstNs=" ++ show c.packEstNs
      ++ ", amortizedPackNs=" ++ show c.amortizedPackNs
      ++ ", persistentExtraBytes=" ++ show c.persistentExtraBytes
      ++ ", totalAmortizedNs=" ++ show c.totalAmortizedNs ++ ")"

    fmtReuse : HwProfile -> ContractionDesc -> ContractionSchedule -> Nat -> String
    fmtReuse hw desc sched r =
      let tied   = selectWeightLayout hw desc sched (MkLayoutLifetime r True False)
          untied = selectWeightLayout hw desc sched (MkLayoutLifetime r False True)
      in "  [weight-layout vocab_lmhead_256x262144x2816_f16_f32 reuse=" ++ show r ++ "] "
         ++ fmtChoice "tied" tied ++ " | " ++ fmtChoice "untied" untied

printLines : List String -> IO ()
printLines []        = pure ()
printLines (l :: ls) = do
  putStrLn l
  printLines ls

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
                      let manifestTxt = fastUnlines (manifestHeader :: map (.manifestRow) emitted)
                      mRes <- writeFile (outDir ++ "/manifest.tsv") manifestTxt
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
                          printLines formatWeightLayoutReport
                          printDiags emitted
