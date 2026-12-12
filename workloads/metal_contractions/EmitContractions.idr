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

data ElemDType = DtF32 | DtF16 | DtBF16

elemTy : ElemDType -> Ty
elemTy DtF32  = TF32
elemTy DtF16  = TF16
elemTy DtBF16 = TBF16

elemDTypeName : ElemDType -> String
elemDTypeName DtF32  = "f32"
elemDTypeName DtF16  = "f16"
elemDTypeName DtBF16 = "bf16"

||| Storage orientation of the RHS weight matrix:
||| - `RhsNormal`: row-major `B[K, N]` (`k * N + j`).
||| - `RhsTransposed`: row-major transposed `B[N, K]` (`j * K + k`).
data RhsLayout = RhsNormal | RhsTransposed

||| Precision triple `(input, accumulator, output)` for a contraction workload.
record DensePrecSpec where
  constructor MkDensePrecSpec
  inDt  : ElemDType
  accDt : ElemDType
  outDt : ElemDType

||| Legal contraction `(input, accumulator, output)` precision triples.
||| Unsupported mixed combinations (such as `bf16 -> f16` or `f32 -> f16`) are
||| unrepresentable; `PrecF16` accumulates in `f16` while `PrecF16F32CastF16`
||| widens inside the reduction to `f32` and narrows post-reduction to `f16`.
data DensePrec
  = PrecF32
  | PrecF16F32
  | PrecF16
  | PrecBF16F32
  | PrecF16F32CastF16
  | PrecBF16F32CastBF16

densePrecSpec : DensePrec -> DensePrecSpec
densePrecSpec PrecF32             = MkDensePrecSpec DtF32  DtF32 DtF32
densePrecSpec PrecF16F32          = MkDensePrecSpec DtF16  DtF32 DtF32
densePrecSpec PrecF16             = MkDensePrecSpec DtF16  DtF16 DtF16
densePrecSpec PrecBF16F32         = MkDensePrecSpec DtBF16 DtF32 DtF32
densePrecSpec PrecF16F32CastF16   = MkDensePrecSpec DtF16  DtF32 DtF16
densePrecSpec PrecBF16F32CastBF16 = MkDensePrecSpec DtBF16 DtF32 DtBF16

denseAccDType : DensePrec -> ElemDType
denseAccDType prec = (densePrecSpec prec).accDt

||| GELU cubic coefficient selection: canonical `0.044715` vs intentionally
||| corrupted `0.044716` used to verify constant-value rejection soundness.
data GeluCoeff = GeluCoeffCanonical | GeluCoeffCorrupted

geluCoeffBits : GeluCoeff -> Bits64
geluCoeffBits GeluCoeffCanonical = f64GeluCoeffBits
geluCoeffBits GeluCoeffCorrupted = f64BadGeluCoeffBits

data ContractionMode = ModeMmaContract | ModeExactOrder

||| Floating-point reduction ordering contract on `OpReduce`:
||| - `OrderReassoc`: sets `nfReduceReassoc` (authorizes cross-lane/online reordering).
||| - `OrderStrictFmaOnly`: sets `nfFpContract` only (FMA allowed; reduction order strictly preserved).
data ReduceOrder = OrderReassoc | OrderStrictFmaOnly

reduceOrderFlags : ReduceOrder -> Bits16
reduceOrderFlags OrderReassoc       = nfGpuKernel .|. nfReduceReassoc
reduceOrderFlags OrderStrictFmaOnly = nfGpuKernel .|. nfFpContract

data EmitProfile = EmitM2Live | EmitM6Smoke | EmitM4CoopSmoke

profileTarget : EmitProfile -> HwTarget
profileTarget EmitM2Live      = targetHardware TgtMetalM2
profileTarget EmitM6Smoke     = targetMetalM6
profileTarget EmitM4CoopSmoke = targetMetalM6

profileEmitter : EmitProfile -> UIRModule -> List GpuKernelSpec -> HwTarget -> Either String MetalEmitResult
profileEmitter EmitM2Live      = emitMetal
profileEmitter EmitM6Smoke     = emitMetalM6
profileEmitter EmitM4CoopSmoke = emitMetal4CoopTensor

||| Legal dense contraction execution contract.
||| Exact-order (`flags = 0`) is paired strictly with live row-major M2 verification,
||| making un-oracled `(RhsTransposed, ModeExactOrder)` and emit-only exact cases unrepresentable.
data DenseMode
  = DenseMma RhsLayout EmitProfile
  | DenseExact

data ManifestKind
  = KindDense
  | KindDenseBT
  | KindDenseExact
  | KindGeGlu
  | KindGateUpGeGluFused
  | KindGateUpGeGluFusedBT
  | KindGateUpBadConst
  | KindSoftmax
  | KindSoftmaxStrict
  | KindVocabOnline
  | KindRowSum
  | KindRowSumStrict
  | KindEmitOnly

manifestKindStr : ManifestKind -> String
manifestKindStr KindDense              = "dense"
manifestKindStr KindDenseBT            = "dense_bt"
manifestKindStr KindDenseExact         = "dense_exact"
manifestKindStr KindGeGlu              = "geglu"
manifestKindStr KindGateUpGeGluFused   = "gateup_geglu_fused"
manifestKindStr KindGateUpGeGluFusedBT = "gateup_geglu_fused_bt"
manifestKindStr KindGateUpBadConst     = "gateup_bad_const"
manifestKindStr KindSoftmax            = "softmax"
manifestKindStr KindSoftmaxStrict      = "softmax_strict"
manifestKindStr KindVocabOnline        = "vocab_online"
manifestKindStr KindRowSum             = "row_sum"
manifestKindStr KindRowSumStrict       = "row_sum_strict"
manifestKindStr KindEmitOnly           = "emit_only"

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

data WorkloadBody : Type where
  WDense            : (rows : Nat) -> (cols : Nat) -> (inner : Nat) ->
                      DensePrec -> DenseMode -> WorkloadBody
  WGeGlu            : (rows : Nat) -> (halfCols : Nat) -> WorkloadBody
  WGateUpGeGluFused : (rows : Nat) -> (halfCols : Nat) -> (inner : Nat) ->
                      (prec : DensePrec) -> {auto 0 accF32 : denseAccDType prec = DtF32} ->
                      RhsLayout -> WorkloadBody
  WGateUpBadConst   : (rows : Nat) -> (halfCols : Nat) -> (inner : Nat) -> WorkloadBody
  WSoftmax          : (rows : Nat) -> (cols : Nat) -> ReduceOrder -> WorkloadBody
  WVocabOnline      : (rows : Nat) -> (cols : Nat) -> WorkloadBody
  WRowSum           : (rows : Nat) -> (cols : Nat) -> ReduceOrder -> WorkloadBody

record WorkloadSpec where
  constructor MkWorkloadSpec
  name : String
  body : WorkloadBody

||| Single-dispatch workload metadata table derived once from `WorkloadBody` so
||| manifest kind, target profile, element dtypes, dimensions, and expected launch
||| can never drift across separate tag switches.
record WorkloadMeta where
  constructor MkWorkloadMeta
  wmKind     : ManifestKind
  wmProfile  : EmitProfile
  wmInDt     : ElemDType
  wmOutDt    : ElemDType
  wmM        : Nat
  wmN        : Nat
  wmK        : Nat
  wmExpected : ExpectedLaunch

workloadMeta : WorkloadBody -> WorkloadMeta
workloadMeta (WDense m n k prec (DenseMma layout prof)) =
  let ps = densePrecSpec prec
      kd = case prof of
             EmitM2Live => case layout of
                             RhsNormal     => KindDense
                             RhsTransposed => KindDenseBT
             _          => KindEmitOnly
  in MkWorkloadMeta kd prof ps.inDt ps.outDt m n k ExpectTiledMma
workloadMeta (WDense m n k prec DenseExact) =
  let ps = densePrecSpec prec
  in MkWorkloadMeta KindDenseExact EmitM2Live ps.inDt ps.outDt m n k ExpectElement2D
workloadMeta (WGeGlu m n) =
  MkWorkloadMeta KindGeGlu EmitM2Live DtF32 DtF32 m n 0 ExpectElement2D
workloadMeta (WGateUpGeGluFused m n k prec layout) =
  let ps = densePrecSpec prec
      kd = case layout of
             RhsNormal     => KindGateUpGeGluFused
             RhsTransposed => KindGateUpGeGluFusedBT
  in MkWorkloadMeta kd EmitM2Live ps.inDt ps.outDt m n k ExpectTiledMma
workloadMeta (WGateUpBadConst m n k) =
  MkWorkloadMeta KindGateUpBadConst EmitM2Live DtF32 DtF32 m n k ExpectElement2D
workloadMeta (WSoftmax m n OrderReassoc) =
  MkWorkloadMeta KindSoftmax EmitM2Live DtF32 DtF32 m n 0 ExpectGroupPerRow
workloadMeta (WSoftmax m n OrderStrictFmaOnly) =
  MkWorkloadMeta KindSoftmaxStrict EmitM2Live DtF32 DtF32 m n 0 ExpectElement1D
workloadMeta (WVocabOnline m n) =
  MkWorkloadMeta KindVocabOnline EmitM2Live DtF32 DtF32 m n 0 ExpectGroupPerRow
workloadMeta (WRowSum m n OrderReassoc) =
  MkWorkloadMeta KindRowSum EmitM2Live DtF32 DtF32 m n 0 ExpectWarpPerRow
workloadMeta (WRowSum m n OrderStrictFmaOnly) =
  MkWorkloadMeta KindRowSumStrict EmitM2Live DtF32 DtF32 m n 0 ExpectElement1D

-- 3. Closed 45-Op UOp Graph Builders

||| Emit linear RHS element index for `B[K, rhsCols]` (`RhsNormal`: `k * rhsCols + col`)
||| or transposed `B[rhsCols, K]` (`RhsTransposed`: `col * kExt + k`).
emitRhsIndex : RhsLayout -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitRhsIndex RhsNormal r kIdx colIdx rhsCols _ = do
  rowOff <- emitAlu AluMul i64T r [kIdx, rhsCols]
  emitAlu AluAdd i64T r [rowOff, colIdx]
emitRhsIndex RhsTransposed r kIdx colIdx _ kExt = do
  rowOff <- emitAlu AluMul i64T r [colIdx, kExt]
  emitAlu AluAdd i64T r [rowOff, kIdx]

||| Overflow-safe GeGLU activation in FP32:
||| `0.5 * g * (1 + tanh(sqrt(2/pi) * (g + c * g^3))) * u`
||| with `tanh(z)` evaluated via negative-exponent `exp(-2|z|)` so large `|z|` never overflows.
emitGeGluF32 : GeluCoeff -> RegionId -> UOpId -> UOpId -> BuildM UOpId
emitGeGluF32 coeff r g u = do
  cZero   <- emitFloatBits TF32 f64PosZeroBits r
  cHalf   <- emitFloatBits TF32 f64HalfBits r
  cOne    <- emitFloatBits TF32 f64OneBits r
  cTwo    <- emitFloatBits TF32 f64TwoBits r
  cCoeff  <- emitFloatBits TF32 (geluCoeffBits coeff) r
  cScale  <- emitFloatBits TF32 f64Sqrt2OverPiBits r
  g2      <- emitAlu AluFMul TF32 r [g, g]
  g3      <- emitAlu AluFMul TF32 r [g2, g]
  cg3     <- emitAlu AluFMul TF32 r [cCoeff, g3]
  inner   <- emitAlu AluFAdd TF32 r [g, cg3]
  z       <- emitAlu AluFMul TF32 r [cScale, inner]
  isPos   <- emitAlu AluFLe TBool r [cZero, z]
  twoZ    <- emitAlu AluFMul TF32 r [cTwo, z]
  negTwoZ <- emitAlu AluFNeg TF32 r [twoZ]
  a       <- emitWhere TF32 r isPos negTwoZ twoZ
  e       <- emitAlu AluExp TF32 r [a]
  num     <- emitAlu AluFSub TF32 r [cOne, e]
  den     <- emitAlu AluFAdd TF32 r [cOne, e]
  t       <- emitAlu AluFDiv TF32 r [num, den]
  negT    <- emitAlu AluFNeg TF32 r [t]
  th      <- emitWhere TF32 r isPos t negT
  oneTh   <- emitAlu AluFAdd TF32 r [cOne, th]
  halfG   <- emitAlu AluFMul TF32 r [cHalf, g]
  geluG   <- emitAlu AluFMul TF32 r [halfG, oneTh]
  emitAlu AluFMul TF32 r [geluG, u]

||| Dense contraction `C[m, n] = sum_k A[m, k] * B(...)` with static extents.
||| Supports row-major `B[K, N]` (`RhsNormal`) and transposed `B[N, K]` (`RhsTransposed`),
||| inside-reduction widening (`inT /= accT`), and post-reduction narrowing (`accT /= outT`).
||| `ModeMmaContract` sets `nfFpContract` on `OpReduce`; `ModeExactOrder` sets `flags = 0`.
mkDenseFn : String -> Nat -> Nat -> Nat -> DensePrec -> RhsLayout -> ContractionMode -> FnGraph
mkDenseFn nm rows cols inner prec layout mode =
  let ps    = densePrecSpec prec
      inT   = elemTy ps.inDt
      accT  = elemTy ps.accDt
      outT  = elemTy ps.outDt
      aT    = TLArray 1 inT
      cT    = TLArray 1 outT
      redFl : Bits16 = case mode of
                         ModeMmaContract => nfGpuKernel .|. nfFpContract
                         ModeExactOrder  => 0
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
       aW   <- if inT /= accT then emitCast CastNumWiden accT 3 aV else pure aV
       bW   <- if inT /= accT then emitCast CastNumWiden accT 3 bV else pure bV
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

||| Single-kernel fused GateUp + GeGLU with two `OpReduce AcAdd`s (`nfFpContract`)
||| over packed weights `B[K, 2*halfCols]` (`RhsNormal`) or `B[2*halfCols, K]`
||| (`RhsTransposed`). Widens narrow inputs to `TF32` inside both reductions,
||| evaluates overflow-safe GeGLU in `TF32`, and narrows post-activation when `outT /= TF32`.
mkGateUpGeGluFusedWithCoeff : String -> Nat -> Nat -> Nat ->
                              (prec : DensePrec) ->
                              {auto 0 accF32 : denseAccDType prec = DtF32} ->
                              RhsLayout -> GeluCoeff -> FnGraph
mkGateUpGeGluFusedWithCoeff nm rows halfCols inner prec layout coeff =
  let ps       = densePrecSpec prec
      inT      = elemTy ps.inDt
      outT     = elemTy ps.outDt
      aT       = TLArray 1 inT
      oT       = TLArray 1 outT
      fullCols = halfCols + halfCols
      redFl    = nfGpuKernel .|. nfFpContract
  in buildFnGraph nm [(aT, Borrow), (aT, Borrow), (oT, Unique)] TUnit $ do
       pA        <- emitParam 0 Borrow aT 0
       pB        <- emitParam 1 Borrow aT 0
       pO        <- emitParam 2 Unique oT 0
       cM        <- emitI64 (cast rows) 0
       cN        <- emitI64 (cast halfCols) 0
       cK        <- emitI64 (cast inner) 0
       rhsStride <- case layout of
                      RhsNormal     => emitI64 (cast fullCols) 0
                      RhsTransposed => pure cK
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
                       RhsLayout -> FnGraph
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
||| launch depth stays 1; `OrderReassoc` enables parallel online threadgroup
||| reduction (`group_per_row`), while `OrderStrictFmaOnly` preserves strict
||| sequential reduction order (`element_1d`).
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

||| Row-wise online vocabulary reduction `(pX, pLse, pEnt, pMax, pR, pC)` computing
||| log-sum-exp, Form-B non-negative shifted Shannon entropy, and row maximum.
||| `OrderReassoc` enables 1-pass cooperative threadgroup reduction (`group_per_row`);
||| `OrderStrictFmaOnly` preserves strict sequential reduction order (`element_1d`).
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
||| `OrderReassoc` lowers to cooperative 1-warp-per-row (`warp_per_row`);
||| `OrderStrictFmaOnly` refuses warp reordering and stays sequential per row (`element_1d`).
mkRowSumFn : String -> ReduceOrder -> FnGraph
mkRowSumFn nm ord =
  let fArr  = TLArray 1 TF32
      redFl = reduceOrderFlags ord
  in buildFnGraph nm [(fArr, Borrow), (fArr, Unique), (i64T, Borrow), (i64T, Borrow)] TUnit $ do
       pX   <- emitParam 0 Borrow fArr 0
       pO   <- emitParam 1 Unique fArr 0
       pR   <- emitParam 2 Borrow i64T 0
       pC   <- emitParam 3 Borrow i64T 0
       pRow <- emitParam 0 Borrow i64T 1
       rOff <- emitAlu AluMul i64T 1 [pRow, pC]
       z0   <- emitZero TF32 1
       c1   <- emitParam 0 Borrow i64T 2
       ix1  <- emitAlu AluAdd i64T 2 [rOff, c1]
       ld1  <- emitLoad TF32 2 pX ix1
       r2t  <- emitReturn 2 ld1
       rSum <- emitReduce redFl AcAdd TF32 1 pC z0 2
       stO  <- emitStore 1 pO pRow rSum
       r1t  <- emitUnitRet 1
       rnR  <- emitRange nfGpuKernel AxisGlobal 0 pR 1
       r0t  <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pC] [rnR]       r0t
            , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]           [rSum, stO] r1t
            , MkRegionNode 2 (Just 1) RgnReduceBody [c1]             [ld1]       r2t ]

buildWorkloadGraph : WorkloadSpec -> FnGraph
buildWorkloadGraph w = case w.body of
  WDense m n k prec (DenseMma layout _)      => mkDenseFn w.name m n k prec layout ModeMmaContract
  WDense m n k prec DenseExact               => mkDenseFn w.name m n k prec RhsNormal ModeExactOrder
  WGeGlu m halfN                             => mkGeGluFn w.name m halfN
  WGateUpGeGluFused m n k prec {accF32} lay  => mkGateUpGeGluFusedFn w.name m n k prec {accF32} lay
  WGateUpBadConst m n k                      => mkGateUpBadConstFn w.name m n k
  WSoftmax _ _ ord                           => mkSoftmaxFn w.name ord
  WVocabOnline _ _                           => mkVocabOnlineFn w.name OrderReassoc
  WRowSum _ _ ord                            => mkRowSumFn w.name ord

-- 4. Complete Workload Catalog (Shapes Strictly in M x N x K Order)

allWorkloads : List WorkloadSpec
allWorkloads =
  [ -- Dense 256x2816x2816 (row-major B[K, N])
    MkWorkloadSpec "dense_256x2816x2816_f32"      (WDense 256 2816 2816 PrecF32     (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "dense_256x2816x2816_f16_f32"  (WDense 256 2816 2816 PrecF16F32  (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "dense_256x2816x2816_f16"      (WDense 256 2816 2816 PrecF16     (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "dense_256x2816x2816_bf16_f32" (WDense 256 2816 2816 PrecBF16F32 (DenseMma RhsNormal EmitM2Live))
    -- Post-reduction narrow casts (widen in reduction -> F32 acc -> narrow after reduction)
  , MkWorkloadSpec "dense_cast_256x2816x2816_f16_to_f16"   (WDense 256 2816 2816 PrecF16F32CastF16   (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "dense_cast_256x2816x2816_bf16_to_bf16" (WDense 256 2816 2816 PrecBF16F32CastBF16 (DenseMma RhsNormal EmitM2Live))
    -- Transposed RHS B[N, K] dense contractions
  , MkWorkloadSpec "dense_bt_256x2816x2816_f32"            (WDense 256 2816   2816 PrecF32     (DenseMma RhsTransposed EmitM2Live))
  , MkWorkloadSpec "dense_bt_256x2816x2816_f16_f32"        (WDense 256 2816   2816 PrecF16F32  (DenseMma RhsTransposed EmitM2Live))
  , MkWorkloadSpec "dense_bt_256x2816x2816_bf16_f32"       (WDense 256 2816   2816 PrecBF16F32 (DenseMma RhsTransposed EmitM2Live))
  , MkWorkloadSpec "odd_bt_17x35x53_f16_f32"               (WDense 17  35     53   PrecF16F32  (DenseMma RhsTransposed EmitM2Live))
  , MkWorkloadSpec "vocab_lmhead_bt_256x262144x2816_f16_f32" (WDense 256 262144 2816 PrecF16F32 (DenseMma RhsTransposed EmitM2Live))
    -- Strict arithmetic (FpExactOrder, flags = 0, no nfFpContract)
  , MkWorkloadSpec "dense_exact_64x64x64_f32"     (WDense 64 64 64 PrecF32 DenseExact)
    -- Odd tails (non-multiple-of-tile M, N, K)
  , MkWorkloadSpec "odd_17x35x53_f32"             (WDense 17  35   53   PrecF32     (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_17x35x53_f16_f32"         (WDense 17  35   53   PrecF16F32  (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_17x35x53_bf16_f32"        (WDense 17  35   53   PrecBF16F32 (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_131x705x355_f16_f32"      (WDense 131 705  355  PrecF16F32  (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_255x2813x2819_f32"        (WDense 255 2813 2819 PrecF32     (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_255x2813x2819_f16_f32"    (WDense 255 2813 2819 PrecF16F32  (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "odd_255x2813x2819_bf16_f32"   (WDense 255 2813 2819 PrecBF16F32 (DenseMma RhsNormal EmitM2Live))
    -- Packed-output QKV (256x8192x2816, N = 4096 + 2048 + 2048)
  , MkWorkloadSpec "qkv_256x8192x2816_f32"        (WDense 256 8192 2816 PrecF32     (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "qkv_256x8192x2816_f16_f32"    (WDense 256 8192 2816 PrecF16F32  (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "qkv_256x8192x2816_bf16_f32"   (WDense 256 8192 2816 PrecBF16F32 (DenseMma RhsNormal EmitM2Live))
    -- GateUp + GeGLU (256x4224x2816 -> 256x2112) & paired-accumulator fused MMA
  , MkWorkloadSpec "gateup_256x4224x2816_f32"               (WDense 256 4224 2816 PrecF32     (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "gateup_256x4224x2816_f16_f32"           (WDense 256 4224 2816 PrecF16F32  (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "gateup_256x4224x2816_bf16_f32"          (WDense 256 4224 2816 PrecBF16F32 (DenseMma RhsNormal EmitM2Live))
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
  , MkWorkloadSpec "vocab_lmhead_256x262144x2816_f32"      (WDense 256 262144 2816 PrecF32     (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "vocab_lmhead_256x262144x2816_f16_f32"  (WDense 256 262144 2816 PrecF16F32  (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "vocab_lmhead_256x262144x2816_bf16_f32" (WDense 256 262144 2816 PrecBF16F32 (DenseMma RhsNormal EmitM2Live))
  , MkWorkloadSpec "vocab_softmax_256x262144_f32"          (WSoftmax 256 262144 OrderReassoc)
  , MkWorkloadSpec "softmax_1x262144_f32"                  (WSoftmax 1   262144 OrderReassoc)
  , MkWorkloadSpec "softmax_17x1027_f32"                   (WSoftmax 17  1027   OrderReassoc)
  , MkWorkloadSpec "softmax_255x1027_f32"                  (WSoftmax 255 1027   OrderReassoc)
  , MkWorkloadSpec "softmax_257x4099_f32"                  (WSoftmax 257 4099   OrderReassoc)
  , MkWorkloadSpec "softmax_0x1027_f32"                    (WSoftmax 0   1027   OrderReassoc)
  , MkWorkloadSpec "vocab_online_lse_ent_256x262144_f32"   (WVocabOnline 256 262144)
  , MkWorkloadSpec "vocab_online_lse_ent_1x262144_f32"     (WVocabOnline 1   262144)
  , MkWorkloadSpec "vocab_online_lse_ent_odd_17x1027_f32"  (WVocabOnline 17  1027)
  , MkWorkloadSpec "vocab_online_lse_ent_255x1027_f32"     (WVocabOnline 255 1027)
  , MkWorkloadSpec "vocab_online_lse_ent_257x4099_f32"     (WVocabOnline 257 4099)
  , MkWorkloadSpec "vocab_online_lse_ent_0x1027_f32"       (WVocabOnline 0   1027)
    -- Cooperative 1-warp-per-row reduction (nfReduceReassoc)
  , MkWorkloadSpec "row_sum_warp_17x1027_f32"              (WRowSum 17  1027 OrderReassoc)
  , MkWorkloadSpec "row_sum_warp_257x4099_f32"             (WRowSum 257 4099 OrderReassoc)
    -- Strict reduction order preservation (nfFpContract only, without nfReduceReassoc)
  , MkWorkloadSpec "row_sum_strict_fma_only_17x1027_f32"   (WRowSum  17 1027 OrderStrictFmaOnly)
  , MkWorkloadSpec "softmax_strict_fma_only_17x1027_f32"   (WSoftmax 17 1027 OrderStrictFmaOnly)
    -- Target smoke-checks (emit_only)
  , MkWorkloadSpec "m6_dense_256x2816x2816_bf16_f32"       (WDense 256 2816 2816 PrecBF16F32 (DenseMma RhsNormal EmitM6Smoke))
  , MkWorkloadSpec "m4coop_dense_256x2816x2816_f16_f32"    (WDense 256 2816 2816 PrecF16F32  (DenseMma RhsNormal EmitM4CoopSmoke))
  ]

-- 5. Boundary Verification, Kernel Extraction, Emission & Manifest Formatting

record EmittedWorkload where
  constructor MkEmittedWorkload
  name        : String
  metalFile   : String
  mslSource   : String
  manifestRow : String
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

contractionDiagnostic : HwTarget -> FnGraph -> GpuKernelSpec -> VerifiedLaunch -> Maybe String
contractionDiagnostic target fg spec vl =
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
                       in if d.fpMode == FpExactOrder
                            then "contraction valid as FpExactOrder (MMA refused to preserve exact reduction order)" ++ extra
                            else "contraction schedule rejected by target" ++ extra
      in Just (fg.fnName ++ " [" ++ vl.vlDescriptor ++ "]: " ++ reason)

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
  , ("in_ty",       \c => elemDTypeName c.mcMeta.wmInDt)
  , ("out_ty",      \c => elemDTypeName c.mcMeta.wmOutDt)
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
          vl  <- verifyLaunchContract w.name meta.wmExpected spec
          res <- profileEmitter prof (MkUIRModule fg.fnName [] [fg]) [spec] target
          let row  = formatManifestRow w meta spec vl file
              diag = contractionDiagnostic target fg spec vl
          Right (MkEmittedWorkload w.name file res.mslSource row diag)

emitAllWorkloads : List WorkloadSpec -> Either String (List EmittedWorkload)
emitAllWorkloads [] = Right []
emitAllWorkloads (w :: ws) = do
  x  <- emitOneWorkload w
  xs <- emitAllWorkloads ws
  Right (x :: xs)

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
                      let mmaCnt  = length (filter (\e => isNothing e.diagNote) emitted)
                      putStrLn ("EmitContractions: verified and emitted " ++ show (length emitted)
                                ++ " Metal shaders (" ++ show mmaCnt ++ " MMA) to " ++ outDir)
                      printDiags emitted
