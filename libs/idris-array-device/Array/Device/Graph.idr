-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lower array operations into ordered range and reduction regions.
module Array.Device.Graph

import Array.ML.Ops
import Data.List
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import public UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.Typed
import UOp.Types

%default total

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

export
convertFloat : CastOp -> FloatDType -> RegionId -> UOpId -> BuildM UOpId
convertFloat op dt r u =
  emitCast op (floatTy dt) r u {scalar = floatCast op (floatProof dt)}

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
emitRhsIndex RhsNormal r kIdx colIdx rhsCols _ = rowIndex r kIdx rhsCols colIdx
emitRhsIndex RhsTransposed r kIdx colIdx _ kExt = rowIndex r colIdx kExt kIdx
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
         if inT /= accT then convertFloat CastNumWiden ps.accDt r raw else pure raw


export
rootNat : Nat -> BuildM UOpId
rootNat n = emitI64 (cast n) rootId

export
rootDims : Vect n Nat -> BuildM (Vect n UOpId)
rootDims = traverse rootNat

||| Keep the loop counter paired with the fresh region that binds it.
export
gridAxis : BuildM (r : RegionId ** IndexParam r)
gridAxis = do
  r <- freshRgn
  i <- reductionIndex r
  pure (r ** i)

export
globalRange : RegionId -> (r : RegionId) -> UOpId -> IndexParam r ->
              List UOpId -> List RegionNode -> BuildM (UOpId, List RegionNode)
globalRange parent r n i stmts nested = do
  end <- emitUnitRet r
  loop <- emitRange AxisGlobal parent n r
  pure (loop, MkRegionNode r (Just parent) RgnRangeBody [i.indexArg] [] stmts end :: nested)

||| The scalar row argument follows all buffer arguments. Its slot and
||| the region parameter list both follow from the same ordered signature.
public export
data RowExtent = FixedRows Nat | ArgumentRows

export
arrayKernel : String -> RowExtent -> Vect n (Ty, OwnershipMode) ->
              (Vect n UOpId -> UOpId -> BuildM (UOpId, List RegionNode)) -> FnGraph
arrayKernel nm rows buffers body = buildFnGraph nm TUnit $ do
       ps <- traverse (uncurry blockParam) buffers
       (bound, root) <- case rows of
         FixedRows m => do
           c <- rootNat m
           pure (c, toList ps)
         ArgumentRows => do
           p <- blockParam i64T Borrow
           pure (p.argId, toList ps ++ [p])
       (loop, regions) <- body (map argId ps) bound
       ret <- emitUnitRet rootId
       pure (MkRegionNode rootId Nothing RgnFnBody root [] [loop] ret :: regions)

||| Output axes are independent. The inner reduction carries the user's
||| arithmetic permissions and the source seed rounded to the accumulator.
export
denseGraph : String -> RowExtent -> Nat -> Nat -> DensePrec -> RhsLayout -> FpContract -> Bits64 -> FnGraph
denseGraph nm rows cols inner prec layout contract seed =
  let ps     = densePrecSpec prec
      inT    = floatTy ps.inDt
      accT   = floatTy ps.accDt
      outT   = floatTy ps.outDt
      aT     = TLArray 1 inT
      cT     = TLArray 1 outT
  in arrayKernel nm rows [(aT, Borrow), (aT, Borrow), (cT, Unique)] $ \[pA, pB, pC], cM => do
       cN   <- rootNat cols
       cK   <- extent inner rootId
       ldN  <- pitch cols cN
       ldK  <- pitch inner cK.ref
       (row ** i) <- gridAxis
       (col ** j) <- gridAxis
       z0   <- floatValue (floatTy ps.accDt) {flt = floatProof ps.accDt} seed col
       (term ** k) <- gridAxis
       aIx  <- rowIndex term i.counter ldK k.counter
       aV   <- emitLoad inT term pA aIx
       bIx  <- emitRhsIndex layout term k.counter j.counter ldN ldK
       bV   <- emitLoad inT term pB bIx
       aW   <- emitAccumOperand ps term aV
       bW   <- emitAccumOperand ps term bV
       pr   <- aluValue AluFMul (floatTy ps.accDt) term [aW, bW]
       (red, dot) <- emitReduce contract AcAdd {ok = ReduceFAdd {flt = floatProof ps.accDt}}
                          col cK z0 term k [aV, bV] pr
       outV <- if accT /= outT then convertFloat CastNumNarrow ps.outDt col red.ref else pure red.ref
       cIx  <- rowIndex col i.counter ldN j.counter
       stC  <- emitStore col pC cIx outV
       (loop, children) <- globalRange row col cN j [red.ref, stC] [dot]
       globalRange rootId row cM i [loop] children

||| Both consumers read the original backing. A transpose exchanges
||| coefficients, and a broadcast has a zero coefficient.
public export
data RowAction = Scale Bits64 | Sum FpContract Bits64 (RowResult Bits64)

scaleInto : RegionId -> UOpId -> Bits64 -> UOpId -> UOpId -> BuildM UOpId
scaleInto r dst bits index val = do
  factor <- emitFloatBits TF32 bits r
  scaled <- emitAlu AluFMul TF32 r [val, factor]
  emitStore r dst index scaled

-- The writer closes over the result parameters of this signature.
-- Every store consumes the same completed reduction directly.
data RowBody = MapBody UOpId Bits64
             | FoldBody FpContract Bits64 (RegionId -> UOpId -> Operand TF32 -> BuildM (List UOpId))

export
rowGraph : String -> RowExtent -> TensorBindingDesc -> RowAction -> FnGraph
rowGraph nm rows x action =
  let src = (TLArray 1 TF32, Borrow)
      out = (TLArray 1 TF32, Unique)
  in case action of
       Scale f => arrayKernel nm rows [src, out] $ \[buf, dst] => build buf (MapBody dst f)
       Sum contract seed RawRows => arrayKernel nm rows [src, out] $ \[buf, dst] =>
         build buf (FoldBody contract seed (\r, i, red => pure <$> emitStore r dst i red.ref))
       Sum contract seed (ScaledRows f) => arrayKernel nm rows [src, out] $ \[buf, dst] =>
         build buf (FoldBody contract seed (\r, i, red => pure <$> scaleInto r dst f i red.ref))
       Sum contract seed (BothRows f) => arrayKernel nm rows [src, out, out] $ \[buf, raw, dst] =>
         build buf (FoldBody contract seed (\r, i, red => do
           st <- emitStore r raw i red.ref
           scaled <- scaleInto r dst f i red.ref
           pure [st, scaled]))
  where
    build : UOpId -> RowBody -> UOpId -> BuildM (UOpId, List RegionNode)
    build src body m = do
       n <- extent x.cols rootId
       rs <- if x.rowStride == x.cols then pure n.ref else rootNat x.rowStride
       (row ** idx) <- gridAxis
       let i = idx.counter
       (col ** j) <- gridAxis
       ix <- if x.offset == 0 && x.colStride == 1
         then rowIndex col i rs j.counter
         else do
           [cs, off] <- rootDims [x.colStride, x.offset]
           cj <- emitAlu AluMul i64T col [j.counter, cs]
           base <- rowIndex col i rs cj
           emitAlu AluAdd i64T col [base, off]
       val <- loadValue TF32 col src ix
       (stmts, inner) <- case body of
         MapBody dst bits => do
           out <- rowIndex col i n.ref j.counter
           store <- scaleInto col dst bits out val.ref
           (loop, children) <- globalRange row col n.ref j [val.ref, store] []
           pure (the (List UOpId) [loop], children)
         FoldBody contract bits write => do
           seed <- floatValue TF32 bits row
           (red, fold) <- emitReduce contract AcAdd row n seed col j [val.ref] val
           stores <- write row i red
           pure (red.ref :: stores, [fold])
       globalRange rootId row m idx stmts inner

||| Each row owns one result. Equal adjacent offsets return the seed.
export
weightedGraph : String -> RowExtent -> Bits64 -> FnGraph
weightedGraph nm rows bits =
  let ix = (TLArray 1 i64T, Borrow)
      src = (TLArray 1 TF32, Borrow)
  in arrayKernel nm rows [ix, ix, src, src, (TLArray 1 TF32, Unique)] $
       \[offsets, indices, weights, samples, dst], m => do
         one <- rootNat 1
         (row ** rowArg) <- gridAxis
         let i = rowArg.counter
         next <- emitAlu AluAdd i64T row [i, one]
         lo <- emitLoad i64T row offsets i
         hi <- emitLoad i64T row offsets next
         count <- aluValue AluSub i64T row [hi, lo]
         (col ** j) <- gridAxis
         p <- emitAlu AluAdd i64T col [lo, j.counter]
         idx <- emitLoad i64T col indices p
         w <- emitLoad TF32 col weights p
         x <- emitLoad TF32 col samples idx
         term <- aluValue AluFMul TF32 col [x, w]
         seed <- floatValue TF32 bits row
         (red, fold) <- emitReduce fpContractStrict AcAdd row count seed col j [idx, w, x] term
         st <- emitStore row dst i red.ref
         globalRange rootId row m rowArg [lo, hi, red.ref, st] [fold]
