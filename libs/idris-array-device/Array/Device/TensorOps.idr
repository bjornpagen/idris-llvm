-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General-purpose, compiler-verified 2D/ND tensor `FnGraph` builders
||| (vectorized im2col, register-tiled direct Conv2D + bias + activation +
||| optional spatial crop, bias + activation, 2D max/avg pooling,
||| pixel-shuffle + bias + optional skip concat, and 2D crop + bias + activation).
|||
||| Every builder produces a closed, `%default total` FP32 `FnGraph` with
||| provably in-bounds indexing and zero model- or domain-specific hardcoding.
module Array.Device.TensorOps

import Data.Bits
import Data.List
import Data.Nat
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.Typed
import UOp.Types

%default total

------------------------------------------------------------------------------
-- Public Closed Configuration ADTs & Arithmetic Contracts
------------------------------------------------------------------------------

||| Relaxed FMA + reassociation floating-point contract enabling hardware
||| matrix engines (`simdgroup_matrix` WMMA on Apple Metal / Tensor Cores on PTX).
public export
fpContractRelaxedMma : FpContract
fpContractRelaxedMma = MkFpContract True True False False False

||| Pointwise activation applied after bias addition.
public export
data Activation
  = ActLinear
  | ActRelu
  | ActReluClamp01

public export
Eq Activation where
  ActLinear      == ActLinear      = True
  ActRelu        == ActRelu        = True
  ActReluClamp01 == ActReluClamp01 = True
  _              == _              = False

public export
Show Activation where
  show ActLinear      = "linear"
  show ActRelu        = "relu"
  show ActReluClamp01 = "relu_clamp01"

||| Spatial pooling reduction operator.
public export
data PoolKind
  = PoolMax
  | PoolAvg

public export
Eq PoolKind where
  PoolMax == PoolMax = True
  PoolAvg == PoolAvg = True
  _       == _       = False

public export
Show PoolKind where
  show PoolMax = "max"
  show PoolAvg = "avg"

------------------------------------------------------------------------------
-- Exact Output Dimension Arithmetic
------------------------------------------------------------------------------

||| Exact 1D output extent for 2D convolution / im2col:
||| `floor((dim + 2*pad - k) / stride) + 1` when `stride > 0`, `k > 0`, and
||| `dim + 2*pad >= k`, otherwise `0`.
public export
im2colOutDim : (dim, k, pad, stride : Nat) -> Nat
im2colOutDim dim k pad stride =
  let padded = dim + 2 * pad
  in if k == 0 || stride == 0 || padded < k
       then 0
       else S (natDiv (minus padded k) stride)

||| Exact 1D output extent for valid 2D spatial pooling:
||| `floor((dim - k) / stride) + 1` when `stride > 0`, `k > 0`, and
||| `dim >= k`, otherwise `0`. Equals `dim / stride` whenever `k == stride`
||| (e.g. 2x2 stride 2) and stays strictly in-bounds for all `k, stride`.
public export
poolOutDim : (dim, k, stride : Nat) -> Nat
poolOutDim dim k stride =
  if k == 0 || stride == 0 || dim < k
    then 0
    else S (natDiv (minus dim k) stride)

------------------------------------------------------------------------------
-- Tensor helpers over the shared `UOp.Schedule.Apply` builder
------------------------------------------------------------------------------

bufF32 : Ty
bufF32 = TLArray 1 TF32

f64OneBits : Bits64
f64OneBits = 0x3FF0000000000000

shl64 : Nat -> Bits64 -> Bits64
shl64 Z     v = v
shl64 (S k) v = shl64 k (shiftL v 1)

shr64 : Nat -> Bits64 -> Bits64
shr64 Z     v = v
shr64 (S k) v = shr64 k (shiftR v 1)

-- Pure IEEE-754 binary64 encoding for an exact nonnegative integer (no FFI).
natToF64Bits : Nat -> Bits64
natToF64Bits Z = f64PosZeroBits
natToF64Bits n =
  let v : Bits64 = cast n
      e : Nat = highestBit 64 0 v
      expBits : Bits64 = shiftL (cast (1023 + e)) 52
      lead : Bits64 = shl64 e 1
      rem : Bits64 = v `xor` lead
      frac : Bits64 =
        if e <= 52
          then shl64 (minus 52 e) rem
          else shr64 (minus e 52) rem
  in expBits .|. (frac .&. 0x000FFFFFFFFFFFFF)
  where
    highestBit : Nat -> Nat -> Bits64 -> Nat
    highestBit Z acc _ = acc
    highestBit (S fuel) acc x =
      let next = shiftR x 1
      in if next == 0 then acc else highestBit fuel (S acc) next

||| Compute `(x / d, x mod d)` for nonnegative `x` and constant `d >= 1` using
||| at most ONE division and ZERO modulo ops, with `rem` clamped to `[0, d - 1]`
||| so static interval analysis proves exact bounds.
divModConst : RegionId -> UOpId -> Nat -> BuildM (UOpId, UOpId)
divModConst r x d =
  if d <= 1
    then do
      z <- emitI64 0 r
      pure (x, z)
    else do
      cZero <- emitI64 0 r
      cD <- emitI64 (cast d) r
      cDMax <- emitI64 (cast (minus d 1)) r
      q <- emitAlu AluEuclidDiv i64T r [x, cD]
      qd <- emitAlu AluMul i64T r [q, cD]
      remRaw <- emitAlu AluSub i64T r [x, qd]
      remCap <- emitAlu AluMin i64T r [remRaw, cDMax]
      rem <- emitAlu AluMax i64T r [cZero, remCap]
      pure (q, rem)

natList : Nat -> List Nat
natList n = go 0 n
  where
    go : Nat -> Nat -> List Nat
    go _ Z     = []
    go i (S k) = i :: go (S i) k

applyActivation : Activation -> RegionId -> UOpId -> BuildM UOpId
applyActivation ActLinear _ v = pure v
applyActivation ActRelu r v = do
  z0 <- emitFloatBits TF32 f64PosZeroBits r
  pos <- emitAlu AluFLt TBool r [z0, v]
  emitWhere TF32 r pos v z0
applyActivation ActReluClamp01 r v = do
  z0 <- emitFloatBits TF32 f64PosZeroBits r
  one <- emitFloatBits TF32 f64OneBits r
  pos <- emitAlu AluFLt TBool r [z0, v]
  relu <- emitWhere TF32 r pos v z0
  ltOne <- emitAlu AluFLt TBool r [relu, one]
  emitWhere TF32 r ltOne relu one

buildGrid2DKernel : String -> Vect n (Ty, OwnershipMode) -> Nat -> Nat ->
                    (Vect n UOpId -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId ->
                     BuildM (List UOpId, List UOpId, List RegionNode)) ->
                    FnGraph
buildGrid2DKernel nm params rows cols bodyFn =
  buildFnGraph nm TUnit $ do
        ps <- traverse (uncurry blockParam) params
        r1 <- freshRgn
        r2 <- freshRgn
        cRows <- emitI64 (cast rows) 0
        cCols <- emitI64 (cast cols) 0
        ldCols <- pitch cols cCols
        pR <- blockParam i64T Borrow
        pC <- blockParam i64T Borrow
        (r1PreStmts, innerStmts, extraRgns) <- bodyFn (map argId ps) r1 r2 pR.argId pC.argId ldCols
        r2t <- emitUnitRet r2
        rnC <- emitRange AxisGlobal r1 cCols r2
        r1t <- emitUnitRet r1
        rnR <- emitRange AxisGlobal 0 cRows r1
        r0t <- emitUnitRet 0
        pure (MkRegionNode 0 Nothing RgnFnBody (toList ps) [] [rnR] r0t
              :: MkRegionNode r1 (Just 0) RgnRangeBody [pR] [] (r1PreStmts ++ [rnC]) r1t
              :: MkRegionNode r2 (Just r1) RgnRangeBody [pC] [] innerStmts r2t
              :: extraRgns)

buildGrid1DKernel : String -> Vect n (Ty, OwnershipMode) -> Nat ->
                    (Vect n UOpId -> RegionId -> UOpId ->
                     BuildM (List UOpId, List RegionNode)) ->
                    FnGraph
buildGrid1DKernel nm params count bodyFn =
  buildFnGraph nm TUnit $ do
        ps <- traverse (uncurry blockParam) params
        r1 <- freshRgn
        cCount <- emitI64 (cast count) 0
        pI <- blockParam i64T Borrow
        (r1Stmts, extraRgns) <- bodyFn (map argId ps) r1 pI.argId
        r1t <- emitUnitRet r1
        rnI <- emitRange AxisGlobal 0 cCount r1
        r0t <- emitUnitRet 0
        pure (MkRegionNode 0 Nothing RgnFnBody (toList ps) [] [rnI] r0t
              :: MkRegionNode r1 (Just 0) RgnRangeBody [pI] [] r1Stmts r1t
              :: extraRgns)

------------------------------------------------------------------------------
-- Public General 2D/ND Tensor Kernel Builders
------------------------------------------------------------------------------

||| General 2D `im2col` lowering from NHWC `[h, w, cin]` to `[hOut * wOut, kh * kw * cin]`.
|||
||| Column layout is `col = ((ky * kw) + kx) * cin + c`, matching standard
||| `[kh, kw, cin, cout]` weights flattened to `[kh * kw * cin, cout]`.
||| When `cin` is a positive multiple of 4, lowers as a 1D `256`-thread kernel
||| with a 4-lane `#pragma unroll` channel vector loop for coalesced 128-bit
||| loads/stores and amortized coordinate math. Out-of-bounds padded pixels are
||| 2D NHWC `im2col` for a contiguous horizontal strip of `hSlice` output rows
||| starting at output row `oyStart`: maps input `x : [h, w, cin]` to a compact
||| 2D patch matrix `[hOut * wOut, kh * kw * cin]` where
||| `hOut = min hSlice (im2colOutDim h kh padH strideH - oyStart)`.
||| Out-of-bounds padded pixels (including top/bottom borders) are zero-filled via
||| branchless `InstWhere` with provably in-bounds clamped loads, while interior
||| strip boundaries read the exact neighboring halo rows from `x`.
|||
||| Buffer slots:
||| - `0`: `x`   (Borrow, `[h * w * cin]` F32)
||| - `1`: `out` (Unique, `[hOut * wOut * kh * kw * cin]` F32)
export
im2col2dSliceGraph : (name : String) ->
                     (h, w, cin, kh, kw, padH, padW, strideH, strideW, oyStart, hSlice : Nat) -> FnGraph
im2col2dSliceGraph name h w cin kh kw padH padW strideH strideW oyStart hSlice =
  let hFull  = im2colOutDim h kh padH strideH
      hOut   = min hSlice (minus hFull oyStart)
      wOut   = im2colOutDim w kw padW strideW
      rows   = hOut * wOut
      kTotal = kh * kw
      cols   = kTotal * cin
  in if h > 0 && w > 0 && cin > 0 && rows > 0 && cols > 0 && modNatNZ cin 4 ItIsSucc == 0
       then
         let cGroups = divNatNZ cin 4 ItIsSucc
             nTiles  = rows * kTotal * cGroups
         in buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Unique)] nTiles $
              \[pX, pOut], r1, tid => do
                rV <- freshRgn
                pV <- blockParam i64T Borrow
                cFour <- emitI64 4 0
                cH <- emitI64 (cast h) 0
                cW <- emitI64 (cast w) 0
                cCin <- emitI64 (cast cin) 0
                cHMax <- emitI64 (cast (minus h 1)) 0
                cWMax <- emitI64 (cast (minus w 1)) 0
                cZero <- emitI64 0 0
                cPadH <- emitI64 (cast padH) 0
                cPadW <- emitI64 (cast padW) 0
                cStrH <- emitI64 (cast strideH) 0
                cStrW <- emitI64 (cast strideW) 0
                (t1, cg) <- divModConst r1 tid cGroups
                (r, kIdx) <- divModConst r1 t1 kTotal
                (sy, ox) <- divModConst r1 r wOut
                oy <- if oyStart == 0
                        then pure sy
                        else do
                          cOyStart <- emitI64 (cast oyStart) 0
                          emitAlu AluAdd i64T r1 [sy, cOyStart]
                (ky, kx) <- divModConst r1 kIdx kw
                oyS <- emitAlu AluMul i64T r1 [oy, cStrH]
                iyRaw <- emitAlu AluAdd i64T r1 [oyS, ky]
                iy <- emitAlu AluSub i64T r1 [iyRaw, cPadH]
                oxS <- emitAlu AluMul i64T r1 [ox, cStrW]
                ixRaw <- emitAlu AluAdd i64T r1 [oxS, kx]
                ix <- emitAlu AluSub i64T r1 [ixRaw, cPadW]
                yGe0 <- emitAlu AluSLe TBool r1 [cZero, iy]
                yLtH <- emitAlu AluSLt TBool r1 [iy, cH]
                xGe0 <- emitAlu AluSLe TBool r1 [cZero, ix]
                xLtW <- emitAlu AluSLt TBool r1 [ix, cW]
                yOk <- emitBoolAnd r1 yGe0 yLtH
                xOk <- emitBoolAnd r1 xGe0 xLtW
                inBounds <- emitBoolAnd r1 yOk xOk
                iyCap <- emitAlu AluMin i64T r1 [iy, cHMax]
                safeY <- emitAlu AluMax i64T r1 [cZero, iyCap]
                ixCap <- emitAlu AluMin i64T r1 [ix, cWMax]
                safeX <- emitAlu AluMax i64T r1 [cZero, ixCap]
                yx <- rowIndex r1 safeY cW safeX
                cBase <- emitAlu AluMul i64T r1 [cg, cFour]
                inBase <- rowIndex r1 yx cCin cBase
                inIdx <- emitAlu AluAdd i64T rV [inBase, pV.argId]
                rawV <- emitLoad TF32 rV pX inIdx
                z0 <- emitFloatBits TF32 f64PosZeroBits rV
                val <- emitWhere TF32 rV inBounds rawV z0
                outIdx <- rowIndex rV tid cFour pV.argId
                st <- emitStore rV pOut outIdx val
                rVt <- emitUnitRet rV
                rnV <- emitRange AxisUnroll r1 cFour rV
                pure ([inBounds, inBase, rnV], [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] [rawV, st] rVt])
       else
         buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Unique)] rows cols $
           \[pX, pOut], r1, r2, r, col, ldCols => do
             outIdx <- rowIndex r2 r ldCols col
             if h == 0 || w == 0 || cin == 0 || rows == 0 || cols == 0
               then do
                 z0 <- emitFloatBits TF32 f64PosZeroBits r2
                 st <- emitStore r2 pOut outIdx z0
                 pure ([], [st], [])
               else do
                 cH <- emitI64 (cast h) 0
                 cW <- emitI64 (cast w) 0
                 cCin <- emitI64 (cast cin) 0
                 cHMax <- emitI64 (cast (minus h 1)) 0
                 cWMax <- emitI64 (cast (minus w 1)) 0
                 cZero <- emitI64 0 0
                 cPadH <- emitI64 (cast padH) 0
                 cPadW <- emitI64 (cast padW) 0
                 cStrH <- emitI64 (cast strideH) 0
                 cStrW <- emitI64 (cast strideW) 0
                 (sy, ox) <- divModConst r1 r wOut
                 oy <- if oyStart == 0
                         then pure sy
                         else do
                           cOyStart <- emitI64 (cast oyStart) 0
                           emitAlu AluAdd i64T r1 [sy, cOyStart]
                 (kIdx, c) <- divModConst r2 col cin
                 (ky, kx) <- divModConst r2 kIdx kw
                 oyS <- emitAlu AluMul i64T r2 [oy, cStrH]
                 iyRaw <- emitAlu AluAdd i64T r2 [oyS, ky]
                 iy <- emitAlu AluSub i64T r2 [iyRaw, cPadH]
                 oxS <- emitAlu AluMul i64T r2 [ox, cStrW]
                 ixRaw <- emitAlu AluAdd i64T r2 [oxS, kx]
                 ix <- emitAlu AluSub i64T r2 [ixRaw, cPadW]
                 yGe0 <- emitAlu AluSLe TBool r2 [cZero, iy]
                 yLtH <- emitAlu AluSLt TBool r2 [iy, cH]
                 xGe0 <- emitAlu AluSLe TBool r2 [cZero, ix]
                 xLtW <- emitAlu AluSLt TBool r2 [ix, cW]
                 yOk <- emitBoolAnd r2 yGe0 yLtH
                 xOk <- emitBoolAnd r2 xGe0 xLtW
                 inBounds <- emitBoolAnd r2 yOk xOk
                 iyCap <- emitAlu AluMin i64T r2 [iy, cHMax]
                 safeY <- emitAlu AluMax i64T r2 [cZero, iyCap]
                 ixCap <- emitAlu AluMin i64T r2 [ix, cWMax]
                 safeX <- emitAlu AluMax i64T r2 [cZero, ixCap]
                 yx <- rowIndex r2 safeY cW safeX
                 safeIdx <- rowIndex r2 yx cCin c
                 rawV <- emitLoad TF32 r2 pX safeIdx
                 z0 <- emitFloatBits TF32 f64PosZeroBits r2
                 val <- emitWhere TF32 r2 inBounds rawV z0
                 st <- emitStore r2 pOut outIdx val
                 pure ([oy, ox], [rawV, st], [])

||| 2D NHWC `im2col`: maps input `x : [h, w, cin]` to a 2D patch matrix
||| `[hOut * wOut, kh * kw * cin]`. Out-of-bounds padded pixels are
||| zero-filled via branchless `InstWhere` with provably in-bounds clamped loads.
|||
||| Buffer slots:
||| - `0`: `x`   (Borrow, `[h * w * cin]` F32)
||| - `1`: `out` (Unique, `[hOut * wOut * kh * kw * cin]` F32)
export
im2col2dGraph : (name : String) ->
                (h, w, cin, kh, kw, padH, padW, strideH, strideW : Nat) -> FnGraph
im2col2dGraph name h w cin kh kw padH padW strideH strideW =
  im2col2dSliceGraph name h w cin kh kw padH padW strideH strideW 0 (im2colOutDim h kh padH strideH)

||| Fused bias addition and pointwise activation on a `[rows, cols]` F32 slice,
||| writing into rows `[outRowStart .. outRowStart + rows - 1]` of `out`:
||| `out[r + outRowStart, c] = act(x[r, c] + bias[c])`.
|||
||| Buffer slots:
||| - `0`: `x`    (Borrow, `[rows * cols]` F32)
||| - `1`: `bias` (Borrow, `[cols]` F32)
||| - `2`: `out`  (Unique, `[(outRowStart + rows) * cols]` F32 or larger)
export
biasActSliceGraph : (name : String) -> (rows, cols, outRowStart : Nat) -> Activation -> FnGraph
biasActSliceGraph name rows cols outRowStart act =
  if rows > 0 && cols > 0 && modNatNZ cols 4 ItIsSucc == 0
    then
      let nGroups = divNatNZ cols 4 ItIsSucc
          nTiles  = rows * nGroups
      in buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] nTiles $
           \[pX, pBias, pOut], r1, tid => do
             rV <- freshRgn
             pV <- blockParam i64T Borrow
             cFour <- emitI64 4 0
             (_, cg) <- divModConst r1 tid nGroups
             cBase <- emitAlu AluMul i64T r1 [cg, cFour]
             inIdx <- rowIndex rV tid cFour pV.argId
             outIdx <- if outRowStart == 0
                         then pure inIdx
                         else do
                           cVecShift <- emitI64 (cast (outRowStart * nGroups)) 0
                           outTile <- emitAlu AluAdd i64T rV [tid, cVecShift]
                           rowIndex rV outTile cFour pV.argId
             bIdx <- emitAlu AluAdd i64T rV [cBase, pV.argId]
             xv <- emitLoad TF32 rV pX inIdx
             bv <- emitLoad TF32 rV pBias bIdx
             s <- emitAlu AluFAdd TF32 rV [xv, bv]
             v <- applyActivation act rV s
             st <- emitStore rV pOut outIdx v
             rVt <- emitUnitRet rV
             rnV <- emitRange AxisUnroll r1 cFour rV
             pure ([cBase, rnV], [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] [xv, bv, st] rVt])
    else
      buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cols $
        \[pX, pBias, pOut], _, r2, r, c, ldCols => do
          inIdx <- rowIndex r2 r ldCols c
          outIdx <- if outRowStart == 0
                      then pure inIdx
                      else do
                        cRowOff <- emitI64 (cast outRowStart) 0
                        outR <- emitAlu AluAdd i64T r2 [r, cRowOff]
                        rowIndex r2 outR ldCols c
          xv <- emitLoad TF32 r2 pX inIdx
          bv <- emitLoad TF32 r2 pBias c
          s <- emitAlu AluFAdd TF32 r2 [xv, bv]
          v <- applyActivation act r2 s
          st <- emitStore r2 pOut outIdx v
          pure ([], [xv, bv, st], [])

||| Fused bias addition and pointwise activation on a `[rows, cols]` F32 matrix:
||| `out[r, c] = act(x[r, c] + bias[c])`.
|||
||| Buffer slots:
||| - `0`: `x`    (Borrow, `[rows * cols]` F32)
||| - `1`: `bias` (Borrow, `[cols]` F32)
||| - `2`: `out`  (Unique, `[rows * cols]` F32)
export
biasActGraph : (name : String) -> (rows, cols : Nat) -> Activation -> FnGraph
biasActGraph name rows cols act = biasActSliceGraph name rows cols 0 act

-- Both grids reduce exactly the same input window in source order.
poolWindow : PoolKind -> Nat -> RegionId -> (body : RegionId) -> IndexParam body ->
             UOpId -> UOpId -> UOpId -> UOpId -> BuildM (List UOpId, RegionNode)
poolWindow kind count parent body k input ix out dst = do
  n <- extent count 0
  x <- loadValue TF32 body input ix
  (acc, rgn) <- case kind of
    PoolMax => do
      seed <- floatValue TF32 f64NegInfBits parent
      emitReduce fpContractStrict AcMax parent n seed body k [x.ref] x
    PoolAvg => do
      seed <- floatValue TF32 f64PosZeroBits parent
      emitReduce fpContractStrict AcAdd parent n seed body k [x.ref] x
  value <- case kind of
    PoolMax => pure acc.ref
    PoolAvg => do
      denom <- emitFloatBits TF32 (natToF64Bits count) parent
      emitAlu AluFDiv TF32 parent [acc.ref, denom]
  st <- emitStore parent out dst value
  pure ([acc.ref, st], rgn)

||| General valid 2D spatial pooling (`PoolMax` or `PoolAvg`) on NHWC `[h, w, c]`
||| producing `[hOut, wOut, c]` where `hOut = poolOutDim h kh strideH`,
||| `wOut = poolOutDim w kw strideW`.
|||
||| Buffer slots:
||| - `0`: `x`   (Borrow, `[h * w * c]` F32)
||| - `1`: `out` (Unique, `[hOut * wOut * c]` F32)
export
pool2dGraph : (name : String) -> PoolKind ->
              (h, w, c, kh, kw, strideH, strideW : Nat) -> FnGraph
pool2dGraph name kind h w c kh kw strideH strideW =
  let hOut = poolOutDim h kh strideH
      wOut = poolOutDim w kw strideW
      rows = hOut * wOut
      kTotal = kh * kw
  in if rows > 0 && c > 0 && kTotal > 0 && modNatNZ c 4 ItIsSucc == 0
       then
         let nGroups = divNatNZ c 4 ItIsSucc
             nTiles  = rows * nGroups
         in buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Unique)] nTiles $
              \[pX, pOut], r1, tid => do
                rV <- freshRgn
                rRed <- freshRgn
                pV <- blockParam i64T Borrow
                kArg <- reductionIndex rRed
                cFour <- emitI64 4 0
                cW <- emitI64 (cast w) 0
                cC <- emitI64 (cast c) 0
                cStrH <- emitI64 (cast strideH) 0
                cStrW <- emitI64 (cast strideW) 0
                (pos, cg) <- divModConst r1 tid nGroups
                (oy, ox) <- divModConst r1 pos wOut
                oyBase <- emitAlu AluMul i64T r1 [oy, cStrH]
                oxBase <- emitAlu AluMul i64T r1 [ox, cStrW]
                cBase <- emitAlu AluMul i64T r1 [cg, cFour]
                ch <- emitAlu AluAdd i64T rV [cBase, pV.argId]
                outIdx <- rowIndex rV tid cFour pV.argId
                (ky, kx) <- divModConst rRed kArg.counter kw
                iy <- emitAlu AluAdd i64T rRed [oyBase, ky]
                ix <- emitAlu AluAdd i64T rRed [oxBase, kx]
                yx <- rowIndex rRed iy cW ix
                inIdx <- rowIndex rRed yx cC ch
                (redStmts, rgnRed) <- poolWindow kind kTotal rV rRed kArg pX inIdx pOut outIdx
                rVt <- emitUnitRet rV
                rnV <- emitRange AxisUnroll r1 cFour rV
                pure ([oyBase, oxBase, cBase, rnV],
                      [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] redStmts rVt, rgnRed])
       else
         buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Unique)] rows c $
           \[pX, pOut], r1, r2, pos, ch, ldC => do
             outIdx <- rowIndex r2 pos ldC ch
             if rows == 0 || c == 0 || kTotal == 0
               then do
                 z0 <- emitFloatBits TF32 f64PosZeroBits r2
                 st <- emitStore r2 pOut outIdx z0
                 pure ([], [st], [])
               else do
                 rRed <- freshRgn
                 cW <- emitI64 (cast w) 0
                 cC <- emitI64 (cast c) 0
                 cStrH <- emitI64 (cast strideH) 0
                 cStrW <- emitI64 (cast strideW) 0
                 (oy, ox) <- divModConst r1 pos wOut
                 oyBase <- emitAlu AluMul i64T r1 [oy, cStrH]
                 oxBase <- emitAlu AluMul i64T r1 [ox, cStrW]
                 kArg <- reductionIndex rRed
                 (ky, kx) <- divModConst rRed kArg.counter kw
                 iy <- emitAlu AluAdd i64T rRed [oyBase, ky]
                 ix <- emitAlu AluAdd i64T rRed [oxBase, kx]
                 yx <- rowIndex rRed iy cW ix
                 inIdx <- rowIndex rRed yx cC ch
                 (stmts, rgn) <- poolWindow kind kTotal r2 rRed kArg pX inIdx pOut outIdx
                 pure ([oyBase, oxBase], stmts, [rgn])

||| Fused sub-pixel upsampling (depth-to-space / pixel-shuffle), bias addition,
||| and optional channel concatenation with a skip tensor.
|||
||| Maps input `x : [h, w, sh * sw * cout]` and `bias : [cout]` (plus optional
||| `skip : [h * sh, w * sw, cskip]` when `cskip > 0`) to
||| `out : [h * sh, w * sw, cout + cskip]`:
||| - `oy = iy * sh + dy`, `ox = ix * sw + dx`
||| - for `ch < cout`: `x[((iy * w + ix) * (sh * sw) + (dy * sw + dx)) * cout + ch] + bias[ch]`
||| - for `ch >= cout` (`cskip > 0`): `skip[(oy * (w * sw) + ox) * cskip + (ch - cout)]`
|||
||| Buffer slots:
||| - When `cskip == 0`: `0: x`, `1: bias`, `2: out`
||| - When `cskip > 0`:  `0: x`, `1: bias`, `2: skip`, `3: out`
export
pixelShuffleBiasConcatGraph : (name : String) ->
                              (h, w, sh, sw, cout, cskip : Nat) -> FnGraph
pixelShuffleBiasConcatGraph name h w sh sw cout cskip =
  let hOut = h * sh
      wOut = w * sw
      rows = hOut * wOut
      cTotal = cout + cskip
  in case cskip of
       Z =>
         if rows > 0 && cout > 0 && modNatNZ cout 4 ItIsSucc == 0
           then
             let nGroups = divNatNZ cout 4 ItIsSucc
                 nTiles  = rows * nGroups
             in buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] nTiles $
                  \[pX, pBias, pOut], r1, tid => do
                    rV <- freshRgn
                    pV <- blockParam i64T Borrow
                    cFour <- emitI64 4 0
                    cW <- emitI64 (cast w) 0
                    cShSw <- emitI64 (cast (sh * sw)) 0
                    cSw <- emitI64 (cast sw) 0
                    cCout <- emitI64 (cast cout) 0
                    (pos, cg) <- divModConst r1 tid nGroups
                    (oy, ox) <- divModConst r1 pos wOut
                    (iy, dy) <- divModConst r1 oy sh
                    (ix, dx) <- divModConst r1 ox sw
                    inPix <- rowIndex r1 iy cW ix
                    subPix <- rowIndex r1 dy cSw dx
                    slotBase <- rowIndex r1 inPix cShSw subPix
                    cBase <- emitAlu AluMul i64T r1 [cg, cFour]
                    xBase <- rowIndex r1 slotBase cCout cBase
                    xIdx <- emitAlu AluAdd i64T rV [xBase, pV.argId]
                    bIdx <- emitAlu AluAdd i64T rV [cBase, pV.argId]
                    xv <- emitLoad TF32 rV pX xIdx
                    bv <- emitLoad TF32 rV pBias bIdx
                    val <- emitAlu AluFAdd TF32 rV [xv, bv]
                    outIdx <- rowIndex rV tid cFour pV.argId
                    st <- emitStore rV pOut outIdx val
                    rVt <- emitUnitRet rV
                    rnV <- emitRange AxisUnroll r1 cFour rV
                    pure ([cBase, xBase, rnV], [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] [xv, bv, st] rVt])
           else
             buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cTotal $
               \[pX, pBias, pOut], r1, r2, pos, ch, ldCols => do
                 outIdx <- rowIndex r2 pos ldCols ch
                 if rows == 0 || cout == 0
                   then do
                     z0 <- emitFloatBits TF32 f64PosZeroBits r2
                     st <- emitStore r2 pOut outIdx z0
                     pure ([], [st], [])
                   else do
                     cW <- emitI64 (cast w) 0
                     cShSw <- emitI64 (cast (sh * sw)) 0
                     cSw <- emitI64 (cast sw) 0
                     cCout <- emitI64 (cast cout) 0
                     (oy, ox) <- divModConst r1 pos wOut
                     (iy, dy) <- divModConst r1 oy sh
                     (ix, dx) <- divModConst r1 ox sw
                     inPix <- rowIndex r1 iy cW ix
                     subPix <- rowIndex r1 dy cSw dx
                     slotBase <- rowIndex r1 inPix cShSw subPix
                     xIdx <- rowIndex r2 slotBase cCout ch
                     xv <- emitLoad TF32 r2 pX xIdx
                     bv <- emitLoad TF32 r2 pBias ch
                     val <- emitAlu AluFAdd TF32 r2 [xv, bv]
                     st <- emitStore r2 pOut outIdx val
                     pure ([slotBase], [xv, bv, st], [])
       S _ =>
         if rows > 0 && cout > 0 && modNatNZ cout 4 ItIsSucc == 0 && modNatNZ cskip 4 ItIsSucc == 0
           then
             let nGroups = divNatNZ cTotal 4 ItIsSucc
                 nTiles  = rows * nGroups
             in buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] nTiles $
                  \[pX, pBias, pSkip, pOut], r1, tid => do
                    rV <- freshRgn
                    pV <- blockParam i64T Borrow
                    cFour <- emitI64 4 0
                    cW <- emitI64 (cast w) 0
                    cShSw <- emitI64 (cast (sh * sw)) 0
                    cSw <- emitI64 (cast sw) 0
                    cCout <- emitI64 (cast cout) 0
                    cCoutBaseMax <- emitI64 (cast (minus cout 4)) 0
                    cCskip <- emitI64 (cast cskip) 0
                    cZero <- emitI64 0 0
                    (pos, cg) <- divModConst r1 tid nGroups
                    (oy, ox) <- divModConst r1 pos wOut
                    (iy, dy) <- divModConst r1 oy sh
                    (ix, dx) <- divModConst r1 ox sw
                    inPix <- rowIndex r1 iy cW ix
                    subPix <- rowIndex r1 dy cSw dx
                    slotBase <- rowIndex r1 inPix cShSw subPix
                    cBase <- emitAlu AluMul i64T r1 [cg, cFour]
                    isMain <- emitAlu AluSLt TBool r1 [cBase, cCout]
                    safeCBase <- emitAlu AluMin i64T r1 [cBase, cCoutBaseMax]
                    xBase <- rowIndex r1 slotBase cCout safeCBase
                    chSub <- emitAlu AluSub i64T r1 [cBase, cCout]
                    skipCBase <- emitAlu AluMax i64T r1 [cZero, chSub]
                    skipBase <- rowIndex r1 pos cCskip skipCBase
                    xIdx <- emitAlu AluAdd i64T rV [xBase, pV.argId]
                    bIdx <- emitAlu AluAdd i64T rV [safeCBase, pV.argId]
                    skipIdx <- emitAlu AluAdd i64T rV [skipBase, pV.argId]
                    xv <- emitLoad TF32 rV pX xIdx
                    bv <- emitLoad TF32 rV pBias bIdx
                    mainVal <- emitAlu AluFAdd TF32 rV [xv, bv]
                    sv <- emitLoad TF32 rV pSkip skipIdx
                    val <- emitWhere TF32 rV isMain mainVal sv
                    outIdx <- rowIndex rV tid cFour pV.argId
                    st <- emitStore rV pOut outIdx val
                    rVt <- emitUnitRet rV
                    rnV <- emitRange AxisUnroll r1 cFour rV
                    pure ([isMain, safeCBase, xBase, skipBase, rnV],
                          [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] [xv, bv, sv, st] rVt])
           else
             buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cTotal $
               \[pX, pBias, pSkip, pOut], r1, r2, pos, ch, ldCols => do
                 outIdx <- rowIndex r2 pos ldCols ch
                 if rows == 0
                   then do
                     z0 <- emitFloatBits TF32 f64PosZeroBits r2
                     st <- emitStore r2 pOut outIdx z0
                     pure ([], [st], [])
                   else if cout == 0
                     then do
                       cCskip <- emitI64 (cast cskip) 0
                       skipIdx <- rowIndex r2 pos cCskip ch
                       sv <- emitLoad TF32 r2 pSkip skipIdx
                       st <- emitStore r2 pOut outIdx sv
                       pure ([], [sv, st], [])
                     else do
                       cW <- emitI64 (cast w) 0
                       cShSw <- emitI64 (cast (sh * sw)) 0
                       cSw <- emitI64 (cast sw) 0
                       cCout <- emitI64 (cast cout) 0
                       cCoutMax <- emitI64 (cast (minus cout 1)) 0
                       cCskip <- emitI64 (cast cskip) 0
                       cZero <- emitI64 0 0
                       (oy, ox) <- divModConst r1 pos wOut
                       (iy, dy) <- divModConst r1 oy sh
                       (ix, dx) <- divModConst r1 ox sw
                       inPix <- rowIndex r1 iy cW ix
                       subPix <- rowIndex r1 dy cSw dx
                       slotBase <- rowIndex r1 inPix cShSw subPix
                       isMain <- emitAlu AluSLt TBool r2 [ch, cCout]
                       safeCh <- emitAlu AluMin i64T r2 [ch, cCoutMax]
                       xIdx <- rowIndex r2 slotBase cCout safeCh
                       xv <- emitLoad TF32 r2 pX xIdx
                       bv <- emitLoad TF32 r2 pBias safeCh
                       mainVal <- emitAlu AluFAdd TF32 r2 [xv, bv]
                       chSub <- emitAlu AluSub i64T r2 [ch, cCout]
                       skipCh <- emitAlu AluMax i64T r2 [cZero, chSub]
                       skipIdx <- rowIndex r2 pos cCskip skipCh
                       sv <- emitLoad TF32 r2 pSkip skipIdx
                       val <- emitWhere TF32 r2 isMain mainVal sv
                       st <- emitStore r2 pOut outIdx val
                       pure ([slotBase], [xv, bv, sv, st], [])

||| Fused 2D spatial crop, bias addition, and pointwise activation on NHWC
||| `[h, w, c]` producing `[h - cropTop - cropBottom, w - cropLeft - cropRight, c]`.
|||
||| Buffer slots:
||| - `0`: `x`    (Borrow, `[h * w * c]` F32)
||| - `1`: `bias` (Borrow, `[c]` F32)
||| - `2`: `out`  (Unique, `[hOut * wOut * c]` F32)
export
crop2dBiasActGraph : (name : String) ->
                     (h, w, c, cropTop, cropBottom, cropLeft, cropRight : Nat) ->
                     Activation -> FnGraph
crop2dBiasActGraph name h w c cropTop cropBottom cropLeft cropRight act =
  let hOut = minus h (cropTop + cropBottom)
      wOut = minus w (cropLeft + cropRight)
      rows = hOut * wOut
  in buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows c $
       \[pX, pBias, pOut], r1, r2, pos, ch, ldC => do
         outIdx <- rowIndex r2 pos ldC ch
         if rows == 0 || c == 0
           then do
             z0 <- emitFloatBits TF32 f64PosZeroBits r2
             st <- emitStore r2 pOut outIdx z0
             pure ([], [st], [])
           else do
             cW <- emitI64 (cast w) 0
             cC <- emitI64 (cast c) 0
             cTop <- emitI64 (cast cropTop) 0
             cLeft <- emitI64 (cast cropLeft) 0
             (oy, ox) <- divModConst r1 pos wOut
             iy <- emitAlu AluAdd i64T r1 [oy, cTop]
             ix <- emitAlu AluAdd i64T r1 [ox, cLeft]
             yx <- rowIndex r1 iy cW ix
             inIdx <- rowIndex r2 yx cC ch
             xv <- emitLoad TF32 r2 pX inIdx
             bv <- emitLoad TF32 r2 pBias ch
             s <- emitAlu AluFAdd TF32 r2 [xv, bv]
             v <- applyActivation act r2 s
             st <- emitStore r2 pOut outIdx v
             pure ([yx], [xv, bv, st], [])

------------------------------------------------------------------------------
-- Register-Tiled Direct 2D Convolution + Bias + Activation (+ Optional Crop)
------------------------------------------------------------------------------

-- Load `uStep` contiguous input floats at `(pixBase + ciBase) + u` with
-- NaN-safe branchless zero-padding (`select(0.0f, x[...], inBounds)`),
-- anchoring each masked value immediately so raw loads do not stay live.
loadMaskedInVec : RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                  List Nat -> BuildM (List UOpId, List UOpId)
loadMaskedInVec r pX pixBase ciBase inBounds z0 us = do
  tapBase <- emitAlu AluAdd i64T r [pixBase, ciBase]
  (lds, vals) <- go tapBase us
  pure (tapBase :: lds, vals)
  where
    go : UOpId -> List Nat -> BuildM (List UOpId, List UOpId)
    go _ [] = pure ([], [])
    go base (u :: rem) = do
      cU <- emitI64 (cast u) 0
      xIdx <- emitAlu AluAdd i64T r [base, cU]
      raw <- emitLoad TF32 r pX xIdx
      val <- emitWhere TF32 r inBounds raw z0
      (restLds, restVals) <- go base rem
      pure (raw :: val :: restLds, val :: restVals)

-- Update `tc` register-promoted local accumulators for one `(xVal, rowOff)` step
-- using a single shared weight base pointer `wBaseCg + (rowOff + t)` so the
-- backend emits base+immediate contiguous vector weight loads with zero inner multiplies.
accumRowTC : RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Nat ->
             List Nat -> BuildM (List UOpId)
accumRowTC _ _ _ _ _ _ [] = pure []
accumRowTC r pW sAcc xVal wBaseCg rowOff (t :: ts) = do
  cT <- emitI64 (cast t) 0
  cOff <- emitI64 (cast (rowOff + t)) 0
  wIdx <- emitAlu AluAdd i64T r [wBaseCg, cOff]
  wv <- emitLoad TF32 r pW wIdx
  a0 <- emitLoad TF32 r sAcc cT
  a1 <- emitAlu AluFma TF32 r [xVal, wv, a0]
  st <- emitStore r sAcc cT a1
  rest <- accumRowTC r pW sAcc xVal wBaseCg rowOff ts
  pure (wv :: a0 :: st :: rest)

-- Update `tc` register-promoted local accumulators across all `(xVal, u)` pairs (`TW = 1`).
accumChannelsTC : RegionId -> UOpId -> UOpId -> UOpId -> Nat ->
                  List (UOpId, Nat) -> List Nat -> BuildM (List UOpId)
accumChannelsTC _ _ _ _ _ [] _ = pure []
accumChannelsTC r pW sAcc wBaseCg rowStride ((xVal, u) :: rest) ts = do
  here <- accumRowTC r pW sAcc xVal wBaseCg (u * rowStride) ts
  more <- accumChannelsTC r pW sAcc wBaseCg rowStride rest ts
  pure (here ++ more)

-- Update `2 * cout` register-promoted local accumulators for one `(xL, xR, rowOff)` step
-- using a single shared weight base pointer `wBaseCg + (rowOff + co)` so every loaded
-- weight uses a compile-time constant offset and is shared across 2 adjacent pixels.
accumRowTW2 : RegionId -> UOpId -> UOpId -> Nat -> UOpId -> UOpId -> UOpId -> Nat ->
              List Nat -> BuildM (List UOpId)
accumRowTW2 _ _ _ _ _ _ _ _ [] = pure []
accumRowTW2 r pW sAcc cout xL xR wBaseCg rowOff (co :: cos) = do
  c0 <- emitI64 (cast co) 0
  c1 <- emitI64 (cast (cout + co)) 0
  cOff <- emitI64 (cast (rowOff + co)) 0
  wIdx <- emitAlu AluAdd i64T r [wBaseCg, cOff]
  wv <- emitLoad TF32 r pW wIdx
  a0 <- emitLoad TF32 r sAcc c0
  a0' <- emitAlu AluFma TF32 r [xL, wv, a0]
  st0 <- emitStore r sAcc c0 a0'
  a1 <- emitLoad TF32 r sAcc c1
  a1' <- emitAlu AluFma TF32 r [xR, wv, a1]
  st1 <- emitStore r sAcc c1 a1'
  rest <- accumRowTW2 r pW sAcc cout xL xR wBaseCg rowOff cos
  pure (wv :: a0 :: st0 :: a1 :: st1 :: rest)

-- Update `2 * cout` register-promoted local accumulators across all `(xL, xR, rowOff)` triples.
accumChannelsTW2 : RegionId -> UOpId -> UOpId -> Nat -> UOpId ->
                   List (UOpId, UOpId, Nat) -> List Nat -> BuildM (List UOpId)
accumChannelsTW2 _ _ _ _ _ [] _ = pure []
accumChannelsTW2 r pW sAcc cout wBaseCg ((xL, xR, rowOff) :: rest) cos = do
  here <- accumRowTW2 r pW sAcc cout xL xR wBaseCg rowOff cos
  more <- accumChannelsTW2 r pW sAcc cout wBaseCg rest cos
  pure (here ++ more)

-- Initialize `sAcc[t] = pBias[cBase + t]` for `t` in `ts`.
initBiasTC : RegionId -> UOpId -> UOpId -> UOpId -> List Nat -> BuildM (List UOpId)
initBiasTC _ _ _ _ [] = pure []
initBiasTC r pBias sAcc cBase (t :: ts) = do
  cT <- emitI64 (cast t) 0
  bIdx <- emitAlu AluAdd i64T r [cBase, cT]
  bv <- emitLoad TF32 r pBias bIdx
  st <- emitStore r sAcc cT bv
  rest <- initBiasTC r pBias sAcc cBase ts
  pure (bv :: st :: rest)

-- Initialize `sAcc[co] = sAcc[cout + co] = pBias[co]` with a single bias load per channel.
initBiasTW2 : RegionId -> UOpId -> UOpId -> Nat -> List Nat -> BuildM (List UOpId)
initBiasTW2 _ _ _ _ [] = pure []
initBiasTW2 r pBias sAcc cout (co :: cos) = do
  c0 <- emitI64 (cast co) 0
  c1 <- emitI64 (cast (cout + co)) 0
  bv <- emitLoad TF32 r pBias c0
  st0 <- emitStore r sAcc c0 bv
  st1 <- emitStore r sAcc c1 bv
  rest <- initBiasTW2 r pBias sAcc cout cos
  pure (bv :: st0 :: st1 :: rest)

-- Lookup helper for small compile-time tap vectors (length <= 4).
nthDefault : UOpId -> Nat -> List UOpId -> UOpId
nthDefault def _ [] = def
nthDefault _ Z (x :: _) = x
nthDefault def (S k) (_ :: xs) = nthDefault def k xs

-- Build `(ok_j, pixBase_j)` for horizontal taps `j = 0 .. nTaps - 1` around `ox0`.
buildHorizTaps : RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                 UOpId -> UOpId -> UOpId -> UOpId -> List Nat ->
                 BuildM (List (UOpId, UOpId))
buildHorizTaps _ _ _ _ _ _ _ _ _ _ [] = pure []
buildHorizTaps r ox0 yOk rowBase cW cWMax cCin cZero cPadW _ (j :: js) = do
  cJ <- emitI64 (cast j) 0
  ixRaw <- emitAlu AluAdd i64T r [ox0, cJ]
  ix <- emitAlu AluSub i64T r [ixRaw, cPadW]
  xGe0 <- emitAlu AluSLe TBool r [cZero, ix]
  xLtW <- emitAlu AluSLt TBool r [ix, cW]
  xOk <- emitBoolAnd r xGe0 xLtW
  ok <- emitBoolAnd r yOk xOk
  ixCap <- emitAlu AluMin i64T r [ix, cWMax]
  safeX <- emitAlu AluMax i64T r [cZero, ixCap]
  yx <- emitAlu AluAdd i64T r [rowBase, safeX]
  pixBase <- emitAlu AluMul i64T r [yx, cCin]
  rest <- buildHorizTaps r ox0 yOk rowBase cW cWMax cCin cZero cPadW cZero js
  pure ((ok, pixBase) :: rest)

-- Load `uStep` input floats for each horizontal tap `(ok_j, pixBase_j)`.
loadAllTapVecs : RegionId -> UOpId -> UOpId -> UOpId -> List Nat ->
                 List (UOpId, UOpId) -> BuildM (List UOpId, List (List UOpId))
loadAllTapVecs _ _ _ _ _ [] = pure ([], [])
loadAllTapVecs r pX ciBase z0 us ((ok, pixBase) :: rest) = do
  (lds, vals) <- loadMaskedInVec r pX pixBase ciBase ok z0 us
  (restLds, restVals) <- loadAllTapVecs r pX ciBase z0 us rest
  pure (lds ++ restLds, vals :: restVals)

-- Assemble `(x_left, x_right, rowOff)` triples for every `(kx, u)` in TW = 2 mode,
-- where `rowOff = (kx * cin + u) * cout` is a compile-time constant offset from `wBaseCg`.
assembleTW2Triples : UOpId -> Nat -> Nat -> List (List UOpId) -> List Nat -> List Nat ->
                     List (UOpId, UOpId, Nat)
assembleTW2Triples _ _ _ _ [] _ = []
assembleTW2Triples z0 cin cout tapVecs (kx :: kxs) us =
  let leftVec  = case drop kx tapVecs of
                   (v :: _) => v
                   []       => []
      rightVec = case drop (S kx) tapVecs of
                   (v :: _) => v
                   []       => []
      here = map (\u => (nthDefault z0 u leftVec, nthDefault z0 u rightVec, (kx * cin + u) * cout)) us
  in here ++ assembleTW2Triples z0 cin cout tapVecs kxs us

-- TW = 2 horizontal pixel tiling + full `cout` channel tiling (`1 < cout <= 16`).
directConv2dTW2 : (name : String) ->
                  (h, w, cin, cout, kh, kw, padH, padW, strideH : Nat) ->
                  (hOut, wOut, cropTop, cropLeft : Nat) ->
                  Activation -> FnGraph
directConv2dTW2 name h w cin cout kh kw padH padW strideH hOut wOut cropTop cropLeft act =
  let wTiles  = divNatNZ wOut 2 ItIsSucc
      nTiles  = hOut * wTiles
      outSpan = 2 * cout
      uStep : Nat = if modNatNZ cin 4 ItIsSucc == 0 then 4 else 1
      cGroups = case uStep of
                  4 => divNatNZ cin 4 ItIsSucc
                  _ => cin
      us      = natList uStep
      cos     = natList cout
      kxs     = natList kw
      nTaps   = S kw -- 2 + kw - 1 horizontal input taps shared across 2 output pixels
      tapsIdx = natList nTaps
  in buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] nTiles $
       \[pX, pW, pBias, pOut], r1, tid => do
         rStore <- freshRgn
         rKy <- freshRgn
         rCg <- freshRgn
         pT <- blockParam i64T Borrow
         pKy <- blockParam i64T Borrow
         pCg <- blockParam i64T Borrow
         cOutSpan <- emitI64 (cast outSpan) 0
         cH <- emitI64 (cast h) 0
         cW <- emitI64 (cast w) 0
         cCin <- emitI64 (cast cin) 0
         cKh <- emitI64 (cast kh) 0
         cWKyStride <- emitI64 (cast (kw * cin * cout)) 0
         cWCgStride <- emitI64 (cast (uStep * cout)) 0
         cHMax <- emitI64 (cast (minus h 1)) 0
         cWMax <- emitI64 (cast (minus w 1)) 0
         cZero <- emitI64 0 0
         cTwo <- emitI64 2 0
         cUStep <- emitI64 (cast uStep) 0
         cCGroups <- emitI64 (cast cGroups) 0
         cPadH <- emitI64 (cast padH) 0
         cPadW <- emitI64 (cast padW) 0
         cStrH <- emitI64 (cast strideH) 0
         cCropTop <- emitI64 (cast cropTop) 0
         cCropLeft <- emitI64 (cast cropLeft) 0
         -- Allocate register-promoted local accumulators `sAcc[2 * cout]`.
         sAcc <- emitAllocLocal TF32 r1 cOutSpan
         -- Construct the trailing output store range BEFORE the compute loops in `fg.nodes`
         -- so `MapElement1D` output-partition verification selects `(tid, t)` directly,
         -- while scheduling `rnStore` LAST in `r1.stmts` execution order.
         accFinal <- emitLoad TF32 rStore sAcc pT.argId
         outVal <- applyActivation act rStore accFinal
         outIdx <- rowIndex rStore tid cOutSpan pT.argId
         stOut <- emitStore rStore pOut outIdx outVal
         rStoreT <- emitUnitRet rStore
         rnStore <- emitRange AxisUnroll r1 cOutSpan rStore
         -- Initialize accumulators with broadcast bias.
         biasInitStmts <- initBiasTW2 r1 pBias sAcc cout cos
         -- Pixel coordinates anchored once per thread.
         (oy, oxTile) <- divModConst r1 tid wTiles
         cy <- emitAlu AluAdd i64T r1 [oy, cCropTop]
         oxPair <- emitAlu AluMul i64T r1 [oxTile, cTwo]
         ox0 <- emitAlu AluAdd i64T r1 [oxPair, cCropLeft]
         -- Vertical kernel loop `ky = 0 .. kh - 1` (`#pragma unroll`).
         cyS <- emitAlu AluMul i64T rKy [cy, cStrH]
         iyRaw <- emitAlu AluAdd i64T rKy [cyS, pKy.argId]
         iy <- emitAlu AluSub i64T rKy [iyRaw, cPadH]
         yGe0 <- emitAlu AluSLe TBool rKy [cZero, iy]
         yLtH <- emitAlu AluSLt TBool rKy [iy, cH]
         yOk <- emitBoolAnd rKy yGe0 yLtH
         iyCap <- emitAlu AluMin i64T rKy [iy, cHMax]
         safeY <- emitAlu AluMax i64T rKy [cZero, iyCap]
         rowBase <- emitAlu AluMul i64T rKy [safeY, cW]
         wBaseKy <- emitAlu AluMul i64T rKy [pKy.argId, cWKyStride]
         taps <- buildHorizTaps rKy ox0 yOk rowBase cW cWMax cCin cZero cPadW cZero tapsIdx
         let tapAnchors = concatMap (\(ok, pb) => [ok, pb]) taps
         -- Input-channel loop `cg = 0 .. cGroups - 1` (unrolled by `uStep`) with a
         -- single shared weight base pointer `wBaseCg` + compile-time constant offsets.
         ciBase <- emitAlu AluMul i64T rCg [pCg.argId, cUStep]
         wCgOff <- emitAlu AluMul i64T rCg [pCg.argId, cWCgStride]
         wBaseCg <- emitAlu AluAdd i64T rCg [wBaseKy, wCgOff]
         z0 <- emitFloatBits TF32 f64PosZeroBits rCg
         (xLds, tapVecs) <- loadAllTapVecs rCg pX ciBase z0 us taps
         let triples = assembleTW2Triples z0 cin cout tapVecs kxs us
         macStmts <- accumChannelsTW2 rCg pW sAcc cout wBaseCg triples cos
         rCgT <- emitUnitRet rCg
         rnCg <- emitRange AxisLoop rKy cCGroups rCg
         rKyT <- emitUnitRet rKy
         rnKy <- emitRange AxisUnroll r1 cKh rKy
         pure (sAcc :: biasInitStmts ++ [cy, ox0, rnKy, rnStore],
               [ MkRegionNode rStore (Just r1) RgnRangeBody [pT] [] [accFinal, stOut] rStoreT
               , MkRegionNode rKy (Just r1) RgnRangeBody [pKy] [] (wBaseKy :: tapAnchors ++ [rnCg]) rKyT
               , MkRegionNode rCg (Just rKy) RgnRangeBody [pCg] [] (ciBase :: wBaseCg :: xLds ++ macStmts) rCgT
               ])

-- General `TC`-channel register-tiled direct Conv2D (`TC in {16, 8, 4, 1}`).
directConv2dTC : (name : String) ->
                 (h, w, cin, cout, kh, kw, padH, padW, strideH, strideW : Nat) ->
                 (hOut, wOut, cropTop, cropLeft, tc : Nat) ->
                 Activation -> FnGraph
directConv2dTC name h w cin cout kh kw padH padW strideH strideW hOut wOut cropTop cropLeft tc act =
  let outRows  = hOut * wOut
      nCGroups = case tc of
                   Z   => 1
                   S m => divNatNZ cout (S m) ItIsSucc
      nTiles   = outRows * nCGroups
      uStep : Nat = if modNatNZ cin 4 ItIsSucc == 0 then 4 else 1
      cGroups  = case uStep of
                   4 => divNatNZ cin 4 ItIsSucc
                   _ => cin
      us       = natList uStep
      ts       = natList tc
      noPad1x1 = kh == 1 && kw == 1 && padH == 0 && padW == 0
  in buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] nTiles $
       \[pX, pW, pBias, pOut], r1, tid => do
         cTc <- emitI64 (cast tc) 0
         cH <- emitI64 (cast h) 0
         cW <- emitI64 (cast w) 0
         cCin <- emitI64 (cast cin) 0
         cKh <- emitI64 (cast kh) 0
         cKw <- emitI64 (cast kw) 0
         cWKyStride <- emitI64 (cast (kw * cin * cout)) 0
         cWKxStride <- emitI64 (cast (cin * cout)) 0
         cWCgStride <- emitI64 (cast (uStep * cout)) 0
         cHMax <- emitI64 (cast (minus h 1)) 0
         cWMax <- emitI64 (cast (minus w 1)) 0
         cZero <- emitI64 0 0
         cUStep <- emitI64 (cast uStep) 0
         cCGroups <- emitI64 (cast cGroups) 0
         cPadH <- emitI64 (cast padH) 0
         cPadW <- emitI64 (cast padW) 0
         cStrH <- emitI64 (cast strideH) 0
         cStrW <- emitI64 (cast strideW) 0
         cCropTop <- emitI64 (cast cropTop) 0
         cCropLeft <- emitI64 (cast cropLeft) 0
         -- Allocate register-promoted local accumulators `sAcc[tc]`.
         sAcc <- emitAllocLocal TF32 r1 cTc
         -- When `tc > 1`, allocate `rnStore` FIRST among depth-1 ranges so `MapElement1D`
         -- output-partition verification matches `(tid, t)`, while running it LAST in `r1`.
         (storeStmts, storeRgns) <-
           if tc == 1
             then pure (the (List UOpId) [], the (List RegionNode) [])
             else do
               rStore <- freshRgn
               pT <- blockParam i64T Borrow
               accFinal <- emitLoad TF32 rStore sAcc pT.argId
               outVal <- applyActivation act rStore accFinal
               outIdx <- rowIndex rStore tid cTc pT.argId
               stOut <- emitStore rStore pOut outIdx outVal
               rStoreT <- emitUnitRet rStore
               rnStore <- emitRange AxisUnroll r1 cTc rStore
               pure (the (List UOpId) [rnStore], the (List RegionNode) [MkRegionNode rStore (Just r1) RgnRangeBody [pT] [] [accFinal, stOut] rStoreT])
         -- Thread coordinates anchored once per thread.
         (pos, cgOut) <- divModConst r1 tid nCGroups
         (oy, ox) <- divModConst r1 pos wOut
         cy <- emitAlu AluAdd i64T r1 [oy, cCropTop]
         cx <- emitAlu AluAdd i64T r1 [ox, cCropLeft]
         cBase <- emitAlu AluMul i64T r1 [cgOut, cTc]
         -- Initialize accumulators with bias slice `bias[cBase .. cBase + tc - 1]`.
         biasInitStmts <- initBiasTC r1 pBias sAcc cBase ts
         -- Compute loops: fast zero-pad-free 1x1 path vs general `(kh, kw)` path.
         (compStmts, compRgns) <-
           if noPad1x1
             then do
               rCg <- freshRgn
               pCg <- blockParam i64T Borrow
               iy <- emitAlu AluMul i64T r1 [cy, cStrH]
               ix <- emitAlu AluMul i64T r1 [cx, cStrW]
               iyCap <- emitAlu AluMin i64T r1 [iy, cHMax]
               safeY <- emitAlu AluMax i64T r1 [cZero, iyCap]
               ixCap <- emitAlu AluMin i64T r1 [ix, cWMax]
               safeX <- emitAlu AluMax i64T r1 [cZero, ixCap]
               yx <- rowIndex r1 safeY cW safeX
               pixBase <- emitAlu AluMul i64T r1 [yx, cCin]
               ciBase <- emitAlu AluMul i64T rCg [pCg.argId, cUStep]
               wCgOff <- emitAlu AluMul i64T rCg [pCg.argId, cWCgStride]
               wBaseCg <- emitAlu AluAdd i64T rCg [cBase, wCgOff]
               bTrue <- emitBool True rCg
               z0 <- emitFloatBits TF32 f64PosZeroBits rCg
               (xLds, xVals) <- loadMaskedInVec rCg pX pixBase ciBase bTrue z0 us
               macStmts <- accumChannelsTC rCg pW sAcc wBaseCg cout (zip xVals us) ts
               rCgT <- emitUnitRet rCg
               rnCg <- emitRange AxisLoop r1 cCGroups rCg
               pure (the (List UOpId) [pixBase, rnCg], the (List RegionNode) [MkRegionNode rCg (Just r1) RgnRangeBody [pCg] [] (ciBase :: wBaseCg :: xLds ++ macStmts) rCgT])
             else do
               rKy <- freshRgn
               rKx <- freshRgn
               rCg <- freshRgn
               pKy <- blockParam i64T Borrow
               pKx <- blockParam i64T Borrow
               pCg <- blockParam i64T Borrow
               cyS <- emitAlu AluMul i64T rKy [cy, cStrH]
               iyRaw <- emitAlu AluAdd i64T rKy [cyS, pKy.argId]
               iy <- emitAlu AluSub i64T rKy [iyRaw, cPadH]
               yGe0 <- emitAlu AluSLe TBool rKy [cZero, iy]
               yLtH <- emitAlu AluSLt TBool rKy [iy, cH]
               yOk <- emitBoolAnd rKy yGe0 yLtH
               iyCap <- emitAlu AluMin i64T rKy [iy, cHMax]
               safeY <- emitAlu AluMax i64T rKy [cZero, iyCap]
               rowBase <- emitAlu AluMul i64T rKy [safeY, cW]
               wKyOff <- emitAlu AluMul i64T rKy [pKy.argId, cWKyStride]
               wBaseKy <- emitAlu AluAdd i64T rKy [cBase, wKyOff]
               cxS <- emitAlu AluMul i64T rKx [cx, cStrW]
               ixRaw <- emitAlu AluAdd i64T rKx [cxS, pKx.argId]
               ix <- emitAlu AluSub i64T rKx [ixRaw, cPadW]
               xGe0 <- emitAlu AluSLe TBool rKx [cZero, ix]
               xLtW <- emitAlu AluSLt TBool rKx [ix, cW]
               xOk <- emitBoolAnd rKx xGe0 xLtW
               inBounds <- emitBoolAnd rKx yOk xOk
               ixCap <- emitAlu AluMin i64T rKx [ix, cWMax]
               safeX <- emitAlu AluMax i64T rKx [cZero, ixCap]
               yx <- emitAlu AluAdd i64T rKx [rowBase, safeX]
               pixBase <- emitAlu AluMul i64T rKx [yx, cCin]
               wKxOff <- emitAlu AluMul i64T rKx [pKx.argId, cWKxStride]
               wBaseKx <- emitAlu AluAdd i64T rKx [wBaseKy, wKxOff]
               ciBase <- emitAlu AluMul i64T rCg [pCg.argId, cUStep]
               wCgOff <- emitAlu AluMul i64T rCg [pCg.argId, cWCgStride]
               wBaseCg <- emitAlu AluAdd i64T rCg [wBaseKx, wCgOff]
               z0 <- emitFloatBits TF32 f64PosZeroBits rCg
               (xLds, xVals) <- loadMaskedInVec rCg pX pixBase ciBase inBounds z0 us
               macStmts <- accumChannelsTC rCg pW sAcc wBaseCg cout (zip xVals us) ts
               rCgT <- emitUnitRet rCg
               rnCg <- emitRange AxisLoop rKx cCGroups rCg
               rKxT <- emitUnitRet rKx
               rnKx <- emitRange AxisUnroll rKy cKw rKx
               rKyT <- emitUnitRet rKy
               rnKy <- emitRange AxisUnroll r1 cKh rKy
               pure (the (List UOpId) [rnKy],
                     the (List RegionNode)
                       [ MkRegionNode rKy (Just r1) RgnRangeBody [pKy] [] [yOk, rowBase, wBaseKy, rnKx] rKyT
                       , MkRegionNode rKx (Just rKy) RgnRangeBody [pKx] [] [inBounds, pixBase, wBaseKx, rnCg] rKxT
                       , MkRegionNode rCg (Just rKx) RgnRangeBody [pCg] [] (ciBase :: wBaseCg :: xLds ++ macStmts) rCgT
                       ])
         -- Scalar `tc == 1` stores directly to `pOut[tid]`.
         finalStoreStmts <-
           if tc == 1
             then do
               acc0 <- emitLoad TF32 r1 sAcc cZero
               outVal <- applyActivation act r1 acc0
               stOut <- emitStore r1 pOut tid outVal
               pure (the (List UOpId) [acc0, stOut])
             else pure storeStmts
         pure (sAcc :: cBase :: cy :: cx :: biasInitStmts ++ compStmts ++ finalStoreStmts,
               storeRgns ++ compRgns)

chooseDirectChannelTile : (cin, cout : Nat) -> Nat
chooseDirectChannelTile _ cout =
  if modNatNZ cout 8 ItIsSucc == 0 then 8
  else if modNatNZ cout 4 ItIsSucc == 0 then 4
  else 1

||| Fused register-tiled direct 2D NHWC convolution, spatial crop, bias
||| addition, and pointwise activation in a single verified GPU kernel with
||| ZERO `im2col` scratch workspace.
|||
||| Computes the exact same result as:
||| 1. `im2col2dGraph h w cin kh kw padH padW strideH strideW`
||| 2. matrix multiply against `weight : [kh * kw * cin, cout]`
||| 3. `crop2dBiasActGraph hConv wConv cout cropTop cropBottom cropLeft cropRight act`
||| while computing ONLY the cropped `[hOut, wOut, cout]` output pixels.
|||
||| Buffer slots:
||| - `0`: `x`      (Borrow, `[h * w * cin]` F32)
||| - `1`: `weight` (Borrow, `[kh * kw * cin * cout]` F32)
||| - `2`: `bias`   (Borrow, `[cout]` F32)
||| - `3`: `out`    (Unique, `[hOut * wOut * cout]` F32)
export
directConv2dCropBiasActGraph :
  (name : String) ->
  (h, w, cin, cout, kh, kw, padH, padW, strideH, strideW : Nat) ->
  (cropTop, cropBottom, cropLeft, cropRight : Nat) ->
  Activation -> FnGraph
directConv2dCropBiasActGraph name h w cin cout kh kw padH padW strideH strideW cropTop cropBottom cropLeft cropRight act =
  let hConv   = im2colOutDim h kh padH strideH
      wConv   = im2colOutDim w kw padW strideW
      hOut    = minus hConv (cropTop + cropBottom)
      wOut    = minus wConv (cropLeft + cropRight)
      outRows = hOut * wOut
  in if outRows == 0 || cout == 0
       then
         buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] outRows cout $
           \[_, _, _, pOut], _, r2, r, c, ldCols => do
             outIdx <- rowIndex r2 r ldCols c
             z0 <- emitFloatBits TF32 f64PosZeroBits r2
             st <- emitStore r2 pOut outIdx z0
             pure ([], [st], [])
       else if h == 0 || w == 0 || cin == 0 || kh == 0 || kw == 0
         then
           buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] outRows cout $
             \[_, _, pBias, pOut], _, r2, r, c, ldCols => do
               outIdx <- rowIndex r2 r ldCols c
               bv <- emitLoad TF32 r2 pBias c
               v <- applyActivation act r2 bv
               st <- emitStore r2 pOut outIdx v
               pure ([], [bv, st], [])
         else if strideW == 1 && kh <= 3 && kw <= 3 && cout > 1 && cout <= 16
                 && cin <= 64 && modNatNZ wOut 2 ItIsSucc == 0
           then directConv2dTW2 name h w cin cout kh kw padH padW strideH hOut wOut cropTop cropLeft act
           else
             let tc = chooseDirectChannelTile cin cout
             in directConv2dTC name h w cin cout kh kw padH padW strideH strideW hOut wOut cropTop cropLeft tc act

||| Fused register-tiled direct 2D NHWC convolution, bias addition, and
||| pointwise activation in a single verified GPU kernel with ZERO `im2col`
||| scratch workspace.
|||
||| Buffer slots:
||| - `0`: `x`      (Borrow, `[h * w * cin]` F32)
||| - `1`: `weight` (Borrow, `[kh * kw * cin * cout]` F32)
||| - `2`: `bias`   (Borrow, `[cout]` F32)
||| - `3`: `out`    (Unique, `[hOut * wOut * cout]` F32)
export
directConv2dBiasActGraph :
  (name : String) ->
  (h, w, cin, cout, kh, kw, padH, padW, strideH, strideW : Nat) ->
  Activation -> FnGraph
directConv2dBiasActGraph name h w cin cout kh kw padH padW strideH strideW act =
  directConv2dCropBiasActGraph name h w cin cout kh kw padH padW strideH strideW 0 0 0 0 act

------------------------------------------------------------------------------
-- Fused Direct Transposed 2D Convolution (Kernel = Stride) + Bias + Concat
------------------------------------------------------------------------------

-- Load `uStep` contiguous input channels at `(inBase + ciBase) + u` (no bounds mask).
loadInVec : RegionId -> UOpId -> UOpId -> UOpId -> List Nat -> BuildM (List UOpId, List UOpId)
loadInVec r pX inBase ciBase us = do
  tapBase <- emitAlu AluAdd i64T r [inBase, ciBase]
  (lds, vals) <- go tapBase us
  pure (tapBase :: lds, vals)
  where
    go : UOpId -> List Nat -> BuildM (List UOpId, List UOpId)
    go _ [] = pure ([], [])
    go base (u :: rem) = do
      cU <- emitI64 (cast u) 0
      xIdx <- emitAlu AluAdd i64T r [base, cU]
      xv <- emitLoad TF32 r pX xIdx
      (restLds, restVals) <- go base rem
      pure (xv :: restLds, xv :: restVals)

-- Copy `cskip` skip channels from `pSkip[skipBase + c]` into `sAcc[cout + c]`.
copySkipToAcc : RegionId -> UOpId -> UOpId -> UOpId -> Nat -> List Nat -> BuildM (List UOpId)
copySkipToAcc _ _ _ _ _ [] = pure []
copySkipToAcc r pSkip sAcc skipBase cout (c :: cs) = do
  cC <- emitI64 (cast c) 0
  cDst <- emitI64 (cast (cout + c)) 0
  sIdx <- emitAlu AluAdd i64T r [skipBase, cC]
  sv <- emitLoad TF32 r pSkip sIdx
  st <- emitStore r sAcc cDst sv
  rest <- copySkipToAcc r pSkip sAcc skipBase cout cs
  pure (sv :: st :: rest)

projectChannel : (r, body : RegionId) -> Operand (TInt W64 Signed) ->
                 (input, weights, bias, base, offset, stride, ch : UOpId) ->
                 BuildM (UOpId, UOpId, RegionNode)
projectChannel r body cin input weights bias base offset stride ch = do
  seed <- loadValue TF32 r bias ch
  k <- reductionIndex body
  xi <- emitAlu AluAdd i64T body [base, k.counter]
  x <- emitLoad TF32 body input xi
  wc <- emitAlu AluAdd i64T body [offset, ch]
  wi <- rowIndex body k.counter stride wc
  w <- emitLoad TF32 body weights wi
  item <- aluValue AluFMul TF32 body [x, w]
  (sum, region) <- emitReduce fpContractStrict AcAdd r cin seed body k [x,w] item
  pure (seed.ref, sum.ref, region)

||| Fused stride-`(sh, sw)` kernel-`(sh, sw)` transposed 2D convolution, bias
||| addition, and optional channel concatenation with a skip tensor in a single
||| verified GPU kernel with ZERO intermediate pre-shuffle scratch workspace.
|||
||| Computes the exact same result as:
||| 1. `denseGraph [h*w, cin] x [cin, sh * sw * cout] -> [h*w, sh * sw * cout]`
||| 2. `pixelShuffleBiasConcatGraph h w sh sw cout cskip`
|||
||| Buffer slots:
||| - When `cskip == 0`: `0: x`, `1: weight`, `2: bias`, `3: out`
||| - When `cskip > 0`:  `0: x`, `1: weight`, `2: bias`, `3: skip`, `4: out`
export
directConvTranspose2dBiasConcatGraph :
  (name : String) -> (h, w, sh, sw, cin, cout, cskip : Nat) -> FnGraph
directConvTranspose2dBiasConcatGraph name h w sh sw cin cout cskip =
  let hOut   = h * sh
      wOut   = w * sw
      rows   = hOut * wOut
      colsS  = sh * sw * cout
      cTotal = cout + cskip
      uStep : Nat = if cin > 0 && modNatNZ cin 4 ItIsSucc == 0 then 4 else 1
      cGroups = case uStep of
                  4 => divNatNZ cin 4 ItIsSucc
                  _ => cin
      us     = natList uStep
      cos    = natList cout
      skips  = natList cskip
  in case cskip of
       Z =>
         if rows > 0 && cin > 0 && cout > 0 && cout <= 32
           then
             buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows $
               \[pX, pW, pBias, pOut], r1, tid => do
                 rStore <- freshRgn
                 rCg <- freshRgn
                 pT <- blockParam i64T Borrow
                 pCg <- blockParam i64T Borrow
                 cW <- emitI64 (cast w) 0
                 cSw <- emitI64 (cast sw) 0
                 cCin <- emitI64 (cast cin) 0
                 cCout <- emitI64 (cast cout) 0
                 cColsS <- emitI64 (cast colsS) 0
                 cWCgStride <- emitI64 (cast (uStep * colsS)) 0
                 cZero <- emitI64 0 0
                 cUStep <- emitI64 (cast uStep) 0
                 cCGroups <- emitI64 (cast cGroups) 0
                 sAcc <- emitAllocLocal TF32 r1 cCout
                 accFinal <- emitLoad TF32 rStore sAcc pT.argId
                 outIdx <- rowIndex rStore tid cCout pT.argId
                 stOut <- emitStore rStore pOut outIdx accFinal
                 rStoreT <- emitUnitRet rStore
                 rnStore <- emitRange AxisUnroll r1 cCout rStore
                 biasInitStmts <- initBiasTC r1 pBias sAcc cZero cos
                 (oy, ox) <- divModConst r1 tid wOut
                 (iy, dy) <- divModConst r1 oy sh
                 (ix, dx) <- divModConst r1 ox sw
                 inPix <- rowIndex r1 iy cW ix
                 inBase <- emitAlu AluMul i64T r1 [inPix, cCin]
                 subPix <- rowIndex r1 dy cSw dx
                 subOff <- emitAlu AluMul i64T r1 [subPix, cCout]
                 ciBase <- emitAlu AluMul i64T rCg [pCg.argId, cUStep]
                 wCgOff <- emitAlu AluMul i64T rCg [pCg.argId, cWCgStride]
                 wBaseCg <- emitAlu AluAdd i64T rCg [subOff, wCgOff]
                 (xLds, xVals) <- loadInVec rCg pX inBase ciBase us
                 macStmts <- accumChannelsTC rCg pW sAcc wBaseCg colsS (zip xVals us) cos
                 rCgT <- emitUnitRet rCg
                 rnCg <- emitRange AxisLoop r1 cCGroups rCg
                 pure (sAcc :: biasInitStmts ++ [inBase, subOff, rnCg, rnStore],
                       [ MkRegionNode rStore (Just r1) RgnRangeBody [pT] [] [accFinal, stOut] rStoreT
                       , MkRegionNode rCg (Just r1) RgnRangeBody [pCg] [] (ciBase :: wBaseCg :: xLds ++ macStmts) rCgT
                       ])
           else
             buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cTotal $
               \[pX, pW, pBias, pOut], r1, r2, pos, ch, ldCols => do
                 outIdx <- rowIndex r2 pos ldCols ch
                 if rows == 0 || cout == 0
                   then do
                     z0 <- emitFloatBits TF32 f64PosZeroBits r2
                     st <- emitStore r2 pOut outIdx z0
                     pure ([], [st], [])
                   else do
                     rRed <- freshRgn
                     cW <- emitI64 (cast w) 0
                     cSw <- emitI64 (cast sw) 0
                     cCin <- extent cin 0
                     cCout <- emitI64 (cast cout) 0
                     cColsS <- emitI64 (cast colsS) 0
                     (oy, ox) <- divModConst r1 pos wOut
                     (iy, dy) <- divModConst r1 oy sh
                     (ix, dx) <- divModConst r1 ox sw
                     inPix <- rowIndex r1 iy cW ix
                     inBase <- emitAlu AluMul i64T r1 [inPix, cCin.ref]
                     subPix <- rowIndex r1 dy cSw dx
                     subOff <- emitAlu AluMul i64T r1 [subPix, cCout]
                     (bv, red, rgn) <- projectChannel r2 rRed cCin pX pW pBias inBase subOff cColsS ch
                     st <- emitStore r2 pOut outIdx red
                     pure ([inBase, subOff], [bv, red, st], [rgn])
       S _ =>
         if rows > 0 && cin > 0 && cout > 0 && cTotal <= 32
           then
             buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows $
               \[pX, pW, pBias, pSkip, pOut], r1, tid => do
                 rStore <- freshRgn
                 rCg <- freshRgn
                 pT <- blockParam i64T Borrow
                 pCg <- blockParam i64T Borrow
                 cW <- emitI64 (cast w) 0
                 cSw <- emitI64 (cast sw) 0
                 cCin <- emitI64 (cast cin) 0
                 cCout <- emitI64 (cast cout) 0
                 cCskip <- emitI64 (cast cskip) 0
                 cCTotal <- emitI64 (cast cTotal) 0
                 cColsS <- emitI64 (cast colsS) 0
                 cWCgStride <- emitI64 (cast (uStep * colsS)) 0
                 cZero <- emitI64 0 0
                 cUStep <- emitI64 (cast uStep) 0
                 cCGroups <- emitI64 (cast cGroups) 0
                 sAcc <- emitAllocLocal TF32 r1 cCTotal
                 accFinal <- emitLoad TF32 rStore sAcc pT.argId
                 outIdx <- rowIndex rStore tid cCTotal pT.argId
                 stOut <- emitStore rStore pOut outIdx accFinal
                 rStoreT <- emitUnitRet rStore
                 rnStore <- emitRange AxisUnroll r1 cCTotal rStore
                 biasInitStmts <- initBiasTC r1 pBias sAcc cZero cos
                 (oy, ox) <- divModConst r1 tid wOut
                 (iy, dy) <- divModConst r1 oy sh
                 (ix, dx) <- divModConst r1 ox sw
                 inPix <- rowIndex r1 iy cW ix
                 inBase <- emitAlu AluMul i64T r1 [inPix, cCin]
                 subPix <- rowIndex r1 dy cSw dx
                 subOff <- emitAlu AluMul i64T r1 [subPix, cCout]
                 ciBase <- emitAlu AluMul i64T rCg [pCg.argId, cUStep]
                 wCgOff <- emitAlu AluMul i64T rCg [pCg.argId, cWCgStride]
                 wBaseCg <- emitAlu AluAdd i64T rCg [subOff, wCgOff]
                 (xLds, xVals) <- loadInVec rCg pX inBase ciBase us
                 macStmts <- accumChannelsTC rCg pW sAcc wBaseCg colsS (zip xVals us) cos
                 rCgT <- emitUnitRet rCg
                 rnCg <- emitRange AxisLoop r1 cCGroups rCg
                 skipBase <- emitAlu AluMul i64T r1 [tid, cCskip]
                 skipCopyStmts <- copySkipToAcc r1 pSkip sAcc skipBase cout skips
                 pure (sAcc :: biasInitStmts ++ [inBase, subOff, rnCg, skipBase] ++ skipCopyStmts ++ [rnStore],
                       [ MkRegionNode rStore (Just r1) RgnRangeBody [pT] [] [accFinal, stOut] rStoreT
                       , MkRegionNode rCg (Just r1) RgnRangeBody [pCg] [] (ciBase :: wBaseCg :: xLds ++ macStmts) rCgT
                       ])
           else
             buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cTotal $
               \[pX, pW, pBias, pSkip, pOut], r1, r2, pos, ch, ldCols => do
                 outIdx <- rowIndex r2 pos ldCols ch
                 if rows == 0
                   then do
                     z0 <- emitFloatBits TF32 f64PosZeroBits r2
                     st <- emitStore r2 pOut outIdx z0
                     pure ([], [st], [])
                   else if cout == 0
                     then do
                       cCskip <- emitI64 (cast cskip) 0
                       skipIdx <- rowIndex r2 pos cCskip ch
                       sv <- emitLoad TF32 r2 pSkip skipIdx
                       st <- emitStore r2 pOut outIdx sv
                       pure ([], [sv, st], [])
                     else do
                       rRed <- freshRgn
                       cW <- emitI64 (cast w) 0
                       cSw <- emitI64 (cast sw) 0
                       cCin <- extent cin 0
                       cCout <- emitI64 (cast cout) 0
                       cCoutMax <- emitI64 (cast (minus cout 1)) 0
                       cCskip <- emitI64 (cast cskip) 0
                       cColsS <- emitI64 (cast colsS) 0
                       cZero <- emitI64 0 0
                       (oy, ox) <- divModConst r1 pos wOut
                       (iy, dy) <- divModConst r1 oy sh
                       (ix, dx) <- divModConst r1 ox sw
                       inPix <- rowIndex r1 iy cW ix
                       inBase <- emitAlu AluMul i64T r1 [inPix, cCin.ref]
                       subPix <- rowIndex r1 dy cSw dx
                       subOff <- emitAlu AluMul i64T r1 [subPix, cCout]
                       isMain <- emitAlu AluSLt TBool r2 [ch, cCout]
                       safeCh <- emitAlu AluMin i64T r2 [ch, cCoutMax]
                       (bv, red, rgn) <- projectChannel r2 rRed cCin pX pW pBias inBase subOff cColsS safeCh
                       chSub <- emitAlu AluSub i64T r2 [ch, cCout]
                       skipCh <- emitAlu AluMax i64T r2 [cZero, chSub]
                       skipIdx <- rowIndex r2 pos cCskip skipCh
                       sv <- emitLoad TF32 r2 pSkip skipIdx
                       val <- emitWhere TF32 r2 isMain red sv
                       st <- emitStore r2 pOut outIdx val
                       pure ([inBase, subOff], [bv, red, sv, st], [rgn])
