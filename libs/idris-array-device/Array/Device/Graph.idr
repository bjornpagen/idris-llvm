-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lower array operations into ordered range and reduction regions.
module Array.Device.Graph

import Array.ML.Ops
import Data.Bits
import Data.List
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Rangeify
import public UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.Typed
import UOp.Types

%default total

export
i64T : Ty
i64T = TInt W64 Signed

export
u64T : Ty
u64T = TInt W64 Unsigned

public export
data FloatDType = DtF32 | DtF16 | DtBF16

export
floatTy : FloatDType -> Ty
floatTy DtF32  = TF32
floatTy DtF16  = TF16
floatTy DtBF16 = TBF16

export
0 floatProof : (dt : FloatDType) -> IsArithFloat (Graph.floatTy dt)
floatProof DtF32 = AFF32
floatProof DtF16 = AFF16
floatProof DtBF16 = AFBF16

||| Supported power-of-2 N-block widths (`32`, `64`, `128`) matching `UOp.Schedule.Search`
||| blocked-N index parsing; unsupported block widths are unrepresentable.
public export
isPow2Block : Nat -> Bool
isPow2Block bn = bn == 32 || bn == 64 || bn == 128

export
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
public export
data RhsLayout : Type where
  RhsNormal     : RhsLayout
  RhsTransposed : RhsLayout
  RhsBlockedN   : (bn : Nat) -> {auto 0 validBn : isPow2Block bn = True} -> RhsLayout

||| Precision contract `(input, accumulator, output, inputRounding)` for a contraction.
public export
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
public export
data DensePrec
  = PrecF32
  | PrecF16F32
  | PrecF16
  | PrecBF16F32
  | PrecBF16ViaF16F32
  | PrecF16F32CastF16
  | PrecBF16F32CastBF16

public export
densePrecSpec : DensePrec -> DensePrecSpec
densePrecSpec PrecF32             = MkDensePrecSpec DtF32  DtF32 DtF32  InputExact
densePrecSpec PrecF16F32          = MkDensePrecSpec DtF16  DtF32 DtF32  InputExact
densePrecSpec PrecF16             = MkDensePrecSpec DtF16  DtF16 DtF16  InputExact
densePrecSpec PrecBF16F32         = MkDensePrecSpec DtBF16 DtF32 DtF32  InputExact
densePrecSpec PrecBF16ViaF16F32   = MkDensePrecSpec DtBF16 DtF32 DtF32  InputViaF16
densePrecSpec PrecF16F32CastF16   = MkDensePrecSpec DtF16  DtF32 DtF16  InputExact
densePrecSpec PrecBF16F32CastBF16 = MkDensePrecSpec DtBF16 DtF32 DtBF16 InputExact

||| Emit N-blocked `[N/bn, K, bn]` linear index
||| `((colIdx >> s) * (kExt * bn)) + (kIdx * bn) + (colIdx & (bn - 1))`
||| using strictly typed `AluShrU` (via `CastBitcast` i64 <-> u64), `AluAnd`, `AluMul`, `AluAdd`.
export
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
export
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
export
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


||| The scalar row argument follows all buffer arguments. Its slot and
||| the region parameter list both follow from the same ordered signature.
public export
data RowExtent = FixedRows Nat | ArgumentRows

export
arrayKernel : String -> RowExtent -> Vect n (Ty, OwnershipMode) ->
              (Vect n UOpId -> UOpId -> BuildM (UOpId, List RegionNode)) -> FnGraph
arrayKernel nm rows buffers body =
  let args = toList buffers ++ case rows of
               FixedRows _ => []
               ArgumentRows => [(i64T, Borrow)]
  in buildFnGraph nm args TUnit $ do
       ps <- params 0 buffers
       (bound, root) <- case rows of
         FixedRows m => do
           c <- emitI64 (cast m) 0
           pure (c, toList ps)
         ArgumentRows => do
           p <- emitParam (length buffers) Borrow i64T 0
           pure (p, toList ps ++ [p])
       (loop, regions) <- body ps bound
       ret <- emitUnitRet 0
       pure (MkRegionNode 0 Nothing RgnFnBody root [loop] ret :: regions)
  where
    params : Nat -> Vect k (Ty, OwnershipMode) -> BuildM (Vect k UOpId)
    params i [] = pure []
    params i ((t, mode) :: rest) = [| emitParam i mode t 0 :: params (S i) rest |]

-- Empty domains have no addresses. Keep the physical pitch positive
-- without substituting it for a zero trip count.
pitch : Nat -> UOpId -> BuildM UOpId
pitch Z _ = emitI64 1 0
pitch (S _) bound = pure bound

||| Output axes are independent. The inner reduction carries the user's
||| arithmetic permissions and the source seed rounded to the accumulator.
export
denseGraph : String -> RowExtent -> Nat -> Nat -> DensePrec -> RhsLayout -> Bits16 -> Bits64 -> FnGraph
denseGraph nm rows cols inner prec layout redFl seed =
  let ps     = densePrecSpec prec
      inT    = floatTy ps.inDt
      accT   = floatTy ps.accDt
      outT   = floatTy ps.outDt
      aT     = TLArray 1 inT
      cT     = TLArray 1 outT
  in arrayKernel nm rows [(aT, Borrow), (aT, Borrow), (cT, Unique)] $ \[pA, pB, pC], cM => do
       cN   <- emitI64 (cast cols) 0
       cK   <- extent inner 0
       ldN  <- pitch cols cN
       ldK  <- pitch inner cK.ref
       pI   <- emitParam 0 Borrow i64T 1
       pJ   <- emitParam 0 Borrow i64T 2
       z0   <- floatValue (floatTy ps.accDt) {flt = floatProof ps.accDt} seed 2
       pKi  <- reductionIndex 3
       iK   <- emitAlu AluMul i64T 3 [pI, ldK]
       aIx  <- emitAlu AluAdd i64T 3 [iK, pKi.counter]
       aV   <- emitLoad inT 3 pA aIx
       bIx  <- emitRhsIndex layout 3 pKi.counter pJ ldN ldK
       bV   <- emitLoad inT 3 pB bIx
       aW   <- emitAccumOperand ps 3 aV
       bW   <- emitAccumOperand ps 3 bV
       pr   <- aluValue AluFMul (floatTy ps.accDt) 3 [aW, bW]
       (red, dot) <- emitReduce redFl AcAdd {ok = ReduceFAdd {flt = floatProof ps.accDt}}
                          2 cK z0 3 pKi [aV, bV] pr
       outV <- if accT /= outT then emitCast CastNumNarrow outT 2 red.ref else pure red.ref
       iN   <- emitAlu AluMul i64T 2 [pI, ldN]
       cIx  <- emitAlu AluAdd i64T 2 [iN, pJ]
       stC  <- emitStore 2 pC cIx outV
       r2t  <- emitUnitRet 2
       rnN  <- emitRange nfGpuKernel AxisGlobal 1 cN 2
       r1t  <- emitUnitRet 1
       rnM  <- emitRange nfGpuKernel AxisGlobal 0 cM 1
       pure (rnM, [ MkRegionNode 1 (Just 0) RgnRangeBody  [pI]  [rnN]      r1t
                  , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]  [red.ref, stC] r2t
                  , dot ])

||| Both consumers read the original backing. A transpose exchanges
||| coefficients, and a broadcast has a zero coefficient.
public export
data RowAction = Scale Bits64 | Sum Bits16 Bits64 (RowResult Bits64)

scaleInto : RegionId -> UOpId -> Bits64 -> UOpId -> UOpId -> BuildM UOpId
scaleInto r dst bits index val = do
  factor <- emitFloatBits TF32 bits r
  scaled <- emitAlu AluFMul TF32 r [val, factor]
  emitStore r dst index scaled

-- The writer closes over the result parameters of this signature.
-- Every store consumes the same completed reduction directly.
data RowBody = MapBody UOpId Bits64
             | FoldBody Bits16 Bits64 (UOpId -> Operand TF32 -> BuildM (List UOpId))

export
rowGraph : String -> RowExtent -> TensorBindingDesc -> RowAction -> FnGraph
rowGraph nm rows x action =
  let src = (TLArray 1 TF32, Borrow)
      out = (TLArray 1 TF32, Unique)
  in case action of
       Scale f => arrayKernel nm rows [src, out] $ \[buf, dst] => build buf (MapBody dst f)
       Sum flags seed RawRows => arrayKernel nm rows [src, out] $ \[buf, dst] =>
         build buf (FoldBody flags seed (\i, red => do
           st <- emitStore 1 dst i red.ref
           pure [st]))
       Sum flags seed (ScaledRows f) => arrayKernel nm rows [src, out] $ \[buf, dst] =>
         build buf (FoldBody flags seed (\i, red => do
           st <- scaleInto 1 dst f i red.ref
           pure [st]))
       Sum flags seed (BothRows f) => arrayKernel nm rows [src, out, out] $ \[buf, raw, dst] =>
         build buf (FoldBody flags seed (\i, red => do
           st <- emitStore 1 raw i red.ref
           scaled <- scaleInto 1 dst f i red.ref
           pure [st, scaled]))
  where
    build : UOpId -> RowBody -> UOpId -> BuildM (UOpId, List RegionNode)
    build src body m = do
       n <- extent x.cols 0
       rs <- emitI64 (cast x.rowStride) 0
       cs <- emitI64 (cast x.colStride) 0
       off <- emitI64 (cast x.offset) 0
       i <- emitParam 0 Borrow i64T 1
       j <- reductionIndex 2
       ri <- emitAlu AluMul i64T 2 [i, rs]
       cj <- emitAlu AluMul i64T 2 [j.counter, cs]
       base <- emitAlu AluAdd i64T 2 [ri, cj]
       ix <- emitAlu AluAdd i64T 2 [base, off]
       val <- loadValue TF32 2 src ix
       (stmts, inner) <- case body of
         MapBody dst bits => do
           start <- emitAlu AluMul i64T 2 [i, n.ref]
           out <- emitAlu AluAdd i64T 2 [start, j.counter]
           store <- scaleInto 2 dst bits out val.ref
           ret <- emitUnitRet 2
           loop <- emitRange nfGpuKernel AxisGlobal 1 n.ref 2
           pure (the (List UOpId) [loop], MkRegionNode 2 (Just 1) RgnRangeBody [j.counter] [val.ref, store] ret)
         FoldBody flags bits write => do
           seed <- floatValue TF32 bits 1
           (red, fold) <- emitReduce flags AcAdd 1 n seed 2 j [val.ref] val
           stores <- write i red
           pure (red.ref :: stores, fold)
       exit <- emitUnitRet 1
       outer <- emitRange nfGpuKernel AxisGlobal 0 m 1
       pure (outer, [MkRegionNode 1 (Just 0) RgnRangeBody [i] stmts exit, inner])

||| Each row owns one result. Equal adjacent offsets return the seed.
export
weightedGraph : String -> RowExtent -> Bits64 -> FnGraph
weightedGraph nm rows bits =
  let ix = (TLArray 1 i64T, Borrow)
      src = (TLArray 1 TF32, Borrow)
  in arrayKernel nm rows [ix, ix, src, src, (TLArray 1 TF32, Unique)] $
       \[offsets, indices, weights, samples, dst], m => do
         one <- emitI64 1 0
         i <- emitParam 0 Borrow i64T 1
         next <- emitAlu AluAdd i64T 1 [i, one]
         lo <- emitLoad i64T 1 offsets i
         hi <- emitLoad i64T 1 offsets next
         count <- aluValue AluSub i64T 1 [hi, lo]
         j <- reductionIndex 2
         p <- emitAlu AluAdd i64T 2 [lo, j.counter]
         idx <- emitLoad i64T 2 indices p
         w <- emitLoad TF32 2 weights p
         x <- emitLoad TF32 2 samples idx
         term <- aluValue AluFMul TF32 2 [x, w]
         seed <- floatValue TF32 bits 1
         (red, fold) <- emitReduce 0 AcAdd 1 count seed 2 j [idx, w, x] term
         st <- emitStore 1 dst i red.ref
         exit <- emitUnitRet 1
         outer <- emitRange nfGpuKernel AxisGlobal 0 m 1
         pure (outer, [MkRegionNode 1 (Just 0) RgnRangeBody [i] [lo, hi, red.ref, st] exit,
                       fold])
