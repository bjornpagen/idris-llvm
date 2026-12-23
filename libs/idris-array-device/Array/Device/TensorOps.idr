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

||| Choose the smallest power-of-two strip count `s` dividing `hOut` such that
||| an `im2col` strip `[hOut/s * wOut, kh * kw * cin]` of F32 elements fits
||| within `maxScratchBytes` (useful for keeping temporary im2col buffers inside
||| last-level cache and bounding peak scratch workspace memory).
public export
chooseIm2colRowStrips : (hOut, wOut, cin, kh, kw, maxScratchBytes : Nat) -> Nat
chooseIm2colRowStrips hOut wOut cin kh kw maxScratchBytes =
  if hOut == 0 || wOut == 0 || cin == 0 || kh == 0 || kw == 0 || maxScratchBytes == 0
    then 1
    else pick [1, 2, 4, 8, 16, 32]
  where
    fits : Nat -> Bool
    fits s =
      case s of
        Z   => False
        S m =>
          modNatNZ hOut (S m) ItIsSucc == 0 &&
          let sh = divNatNZ hOut (S m) ItIsSucc
          in sh * wOut * kh * kw * cin * 4 <= maxScratchBytes

    pick : List Nat -> Nat
    pick []        = 1
    pick (s :: ss) = if fits s then s else pick ss

------------------------------------------------------------------------------
-- Pure Total Local UOp Graph Builder (Supports InstWhere, AllocLocal, Loops)
------------------------------------------------------------------------------

i64T : Ty
i64T = TInt W64 Signed

bufF32 : Ty
bufF32 = TLArray 1 TF32

f64ZeroBits : Bits64
f64ZeroBits = 0x0000000000000000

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
natToF64Bits Z = f64ZeroBits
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

record TAcc where
  constructor MkTAcc
  nextId   : UOpId
  nextRgn  : RegionId
  nodesRev : List UOpNode

data TBuildM : Type -> Type where
  MkTBuildM : (TAcc -> (a, TAcc)) -> TBuildM a

runTBuildM : TBuildM a -> (a, List UOpNode)
runTBuildM (MkTBuildM f) =
  let (x, st) = f (MkTAcc 0 1 [])
  in (x, reverse st.nodesRev)

Functor TBuildM where
  map g (MkTBuildM f) = MkTBuildM (\s => let (a, s1) = f s in (g a, s1))

Applicative TBuildM where
  pure x = MkTBuildM (\s => (x, s))
  (MkTBuildM ff) <*> (MkTBuildM fa) = MkTBuildM $ \s =>
    let (g, s1) = ff s
        (a, s2) = fa s1
    in (g a, s2)

Monad TBuildM where
  (MkTBuildM fa) >>= k = MkTBuildM $ \s =>
    let (a, s1) = fa s
        MkTBuildM fb = k a
    in fb s1

fresh : (UOpId -> UOpNode) -> TBuildM UOpId
fresh mk = MkTBuildM $ \st =>
  let nid = st.nextId
  in (nid, MkTAcc (S nid) st.nextRgn (mk nid :: st.nodesRev))

freshRgn : TBuildM RegionId
freshRgn = MkTBuildM $ \st =>
  let rid = st.nextRgn
  in (rid, { nextRgn := S rid } st)

tBlockParam : Ty -> OwnershipMode -> TBuildM BlockArg
tBlockParam ty mode = MkTBuildM $ \st =>
  (MkBlockArg st.nextId ty mode, { nextId $= S } st)

tRecipe : RegionId -> PureKey -> TBuildM UOpId
tRecipe r key = fresh (\u => recipeNode u r key)

tI64 : Integer -> RegionId -> TBuildM UOpId
tI64 n r = tRecipe r (PKConst (CBits W64 Signed (maskBits W64 n)))

tBool : Bool -> RegionId -> TBuildM UOpId
tBool b r = tRecipe r (PKConst (CBool b))

tF32Bits : Bits64 -> RegionId -> TBuildM UOpId
tF32Bits bits r = do
  c64 <- tRecipe r (PKConst (CF64 bits))
  tRecipe r (PKCast CastNumNarrow TF32 c64 {scalar = floatCast CastNumNarrow AFF32})

tAlu : (op : AluOp) -> Ty -> RegionId -> (xs : List UOpId) ->
       {auto 0 size : aluArity op = length xs} -> TBuildM UOpId
tAlu op ty r xs {size} = tRecipe r (PKAlu op ty xs {size})

tWhere : (ty : Ty) -> {auto 0 scalar : isManagedTy ty = False} ->
         RegionId -> UOpId -> UOpId -> UOpId -> TBuildM UOpId
tWhere ty {scalar} r cond tVal fVal = tRecipe r (PKWhere ty cond tVal fVal {scalar})

tBoolAnd : RegionId -> UOpId -> UOpId -> TBuildM UOpId
tBoolAnd r a b = do
  cFalse <- tBool False r
  tWhere TBool r a b cFalse

tAllocLocal : RegionId -> UOpId -> TBuildM UOpId
tAllocLocal r countId = fresh (\u => (mkStmtNode u bufF32 r [countId] (InstAlloc AllocLocal)).node)

tLoad : Ty -> RegionId -> UOpId -> UOpId -> TBuildM UOpId
tLoad ty r buf ix = fresh (\u => (mkStmtNode u ty r [buf, ix] InstLoad).node)

tStore : RegionId -> UOpId -> UOpId -> UOpId -> TBuildM UOpId
tStore r buf ix val = fresh (\u => (mkStmtNode u TUnit r [buf, ix, val] InstStore).node)

tRange : AxisKind -> RegionId -> UOpId -> RegionId -> TBuildM UOpId
tRange ax r ext bodyR = fresh (\u => (mkStmtNode u TUnit r [ext] (InstRange ax bodyR)).node)

tReturn : RegionId -> UOpId -> TBuildM UOpId
tReturn r val = fresh (\u => (mkTermNode u r [val] InstReturn).node)

tUnitRet : RegionId -> TBuildM UOpId
tUnitRet r = do
  u <- tRecipe r (PKConst CUnit)
  tReturn r u

tReduce : FpContract -> (ac : AcOp) -> (t : Ty) -> {auto 0 ok : ReduceTyping ac t} ->
          RegionId -> UOpId -> UOpId -> RegionId -> BlockArg -> List UOpId -> UOpId ->
          TBuildM (UOpId, RegionNode)
tReduce contract ac t {ok} parent count seed body ivArg stmts elemId = do
  ret <- tReturn body elemId
  res <- fresh (\u => mkReduction u contract ac t {ok} parent count seed body)
  pure (res, MkRegionNode body (Just parent) RgnReduceBody [ivArg] [] stmts ret)

tRowIdx : RegionId -> UOpId -> UOpId -> UOpId -> TBuildM UOpId
tRowIdx r i pitch j = do
  base <- tAlu AluMul i64T r [i, pitch]
  tAlu AluAdd i64T r [base, j]

tPitch : Nat -> UOpId -> TBuildM UOpId
tPitch Z     _     = tI64 1 0
tPitch (S _) bound = pure bound

||| Compute `(x / d, x mod d)` for nonnegative `x` and constant `d >= 1` using
||| at most ONE division and ZERO modulo ops, with `rem` clamped to `[0, d - 1]`
||| so static interval analysis proves exact bounds.
tDivModConst : RegionId -> UOpId -> Nat -> TBuildM (UOpId, UOpId)
tDivModConst r x d =
  if d <= 1
    then do
      z <- tI64 0 r
      pure (x, z)
    else do
      cZero <- tI64 0 r
      cD <- tI64 (cast d) r
      cDMax <- tI64 (cast (minus d 1)) r
      q <- tAlu AluEuclidDiv i64T r [x, cD]
      qd <- tAlu AluMul i64T r [q, cD]
      remRaw <- tAlu AluSub i64T r [x, qd]
      remCap <- tAlu AluMin i64T r [remRaw, cDMax]
      rem <- tAlu AluMax i64T r [cZero, remCap]
      pure (q, rem)

natList : Nat -> List Nat
natList n = go 0 n
  where
    go : Nat -> Nat -> List Nat
    go _ Z     = []
    go i (S k) = i :: go (S i) k

applyActivation : Activation -> RegionId -> UOpId -> TBuildM UOpId
applyActivation ActLinear _ v = pure v
applyActivation ActRelu r v = do
  z0 <- tF32Bits f64ZeroBits r
  pos <- tAlu AluFLt TBool r [z0, v]
  tWhere TF32 r pos v z0
applyActivation ActReluClamp01 r v = do
  z0 <- tF32Bits f64ZeroBits r
  one <- tF32Bits f64OneBits r
  pos <- tAlu AluFLt TBool r [z0, v]
  relu <- tWhere TF32 r pos v z0
  ltOne <- tAlu AluFLt TBool r [relu, one]
  tWhere TF32 r ltOne relu one

buildGrid2DKernel : String -> Vect n (Ty, OwnershipMode) -> Nat -> Nat ->
                    (Vect n UOpId -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId ->
                     TBuildM (List UOpId, List UOpId, List RegionNode)) ->
                    FnGraph
buildGrid2DKernel nm params rows cols bodyFn =
  let (rgns, ns) = runTBuildM $ do
        ps <- traverse (uncurry tBlockParam) params
        r1 <- freshRgn
        r2 <- freshRgn
        cRows <- tI64 (cast rows) 0
        cCols <- tI64 (cast cols) 0
        ldCols <- tPitch cols cCols
        pR <- tBlockParam i64T Borrow
        pC <- tBlockParam i64T Borrow
        (r1PreStmts, innerStmts, extraRgns) <- bodyFn (map argId ps) r1 r2 pR.argId pC.argId ldCols
        r2t <- tUnitRet r2
        rnC <- tRange AxisGlobal r1 cCols r2
        r1t <- tUnitRet r1
        rnR <- tRange AxisGlobal 0 cRows r1
        r0t <- tUnitRet 0
        pure (MkRegionNode 0 Nothing RgnFnBody (toList ps) [] [rnR] r0t
              :: MkRegionNode r1 (Just 0) RgnRangeBody [pR] [] (r1PreStmts ++ [rnC]) r1t
              :: MkRegionNode r2 (Just r1) RgnRangeBody [pC] [] innerStmts r2t
              :: extraRgns)
  in MkFnGraph nm TUnit 0 ns rgns

buildGrid1DKernel : String -> Vect n (Ty, OwnershipMode) -> Nat ->
                    (Vect n UOpId -> RegionId -> UOpId ->
                     TBuildM (List UOpId, List RegionNode)) ->
                    FnGraph
buildGrid1DKernel nm params count bodyFn =
  let (rgns, ns) = runTBuildM $ do
        ps <- traverse (uncurry tBlockParam) params
        r1 <- freshRgn
        cCount <- tI64 (cast count) 0
        pI <- tBlockParam i64T Borrow
        (r1Stmts, extraRgns) <- bodyFn (map argId ps) r1 pI.argId
        r1t <- tUnitRet r1
        rnI <- tRange AxisGlobal 0 cCount r1
        r0t <- tUnitRet 0
        pure (MkRegionNode 0 Nothing RgnFnBody (toList ps) [] [rnI] r0t
              :: MkRegionNode r1 (Just 0) RgnRangeBody [pI] [] r1Stmts r1t
              :: extraRgns)
  in MkFnGraph nm TUnit 0 ns rgns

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
                pV <- tBlockParam i64T Borrow
                cFour <- tI64 4 0
                cH <- tI64 (cast h) 0
                cW <- tI64 (cast w) 0
                cCin <- tI64 (cast cin) 0
                cHMax <- tI64 (cast (minus h 1)) 0
                cWMax <- tI64 (cast (minus w 1)) 0
                cZero <- tI64 0 0
                cPadH <- tI64 (cast padH) 0
                cPadW <- tI64 (cast padW) 0
                cStrH <- tI64 (cast strideH) 0
                cStrW <- tI64 (cast strideW) 0
                (t1, cg) <- tDivModConst r1 tid cGroups
                (r, kIdx) <- tDivModConst r1 t1 kTotal
                (sy, ox) <- tDivModConst r1 r wOut
                oy <- if oyStart == 0
                        then pure sy
                        else do
                          cOyStart <- tI64 (cast oyStart) 0
                          tAlu AluAdd i64T r1 [sy, cOyStart]
                (ky, kx) <- tDivModConst r1 kIdx kw
                oyS <- tAlu AluMul i64T r1 [oy, cStrH]
                iyRaw <- tAlu AluAdd i64T r1 [oyS, ky]
                iy <- tAlu AluSub i64T r1 [iyRaw, cPadH]
                oxS <- tAlu AluMul i64T r1 [ox, cStrW]
                ixRaw <- tAlu AluAdd i64T r1 [oxS, kx]
                ix <- tAlu AluSub i64T r1 [ixRaw, cPadW]
                yGe0 <- tAlu AluSLe TBool r1 [cZero, iy]
                yLtH <- tAlu AluSLt TBool r1 [iy, cH]
                xGe0 <- tAlu AluSLe TBool r1 [cZero, ix]
                xLtW <- tAlu AluSLt TBool r1 [ix, cW]
                yOk <- tBoolAnd r1 yGe0 yLtH
                xOk <- tBoolAnd r1 xGe0 xLtW
                inBounds <- tBoolAnd r1 yOk xOk
                iyCap <- tAlu AluMin i64T r1 [iy, cHMax]
                safeY <- tAlu AluMax i64T r1 [cZero, iyCap]
                ixCap <- tAlu AluMin i64T r1 [ix, cWMax]
                safeX <- tAlu AluMax i64T r1 [cZero, ixCap]
                yx <- tRowIdx r1 safeY cW safeX
                cBase <- tAlu AluMul i64T r1 [cg, cFour]
                inBase <- tRowIdx r1 yx cCin cBase
                inIdx <- tAlu AluAdd i64T rV [inBase, pV.argId]
                rawV <- tLoad TF32 rV pX inIdx
                z0 <- tF32Bits f64ZeroBits rV
                val <- tWhere TF32 rV inBounds rawV z0
                outIdx <- tRowIdx rV tid cFour pV.argId
                st <- tStore rV pOut outIdx val
                rVt <- tUnitRet rV
                rnV <- tRange AxisUnroll r1 cFour rV
                pure ([inBounds, inBase, rnV], [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] [rawV, st] rVt])
       else
         buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Unique)] rows cols $
           \[pX, pOut], r1, r2, r, col, ldCols => do
             outIdx <- tRowIdx r2 r ldCols col
             if h == 0 || w == 0 || cin == 0 || rows == 0 || cols == 0
               then do
                 z0 <- tF32Bits f64ZeroBits r2
                 st <- tStore r2 pOut outIdx z0
                 pure ([], [st], [])
               else do
                 cH <- tI64 (cast h) 0
                 cW <- tI64 (cast w) 0
                 cCin <- tI64 (cast cin) 0
                 cHMax <- tI64 (cast (minus h 1)) 0
                 cWMax <- tI64 (cast (minus w 1)) 0
                 cZero <- tI64 0 0
                 cPadH <- tI64 (cast padH) 0
                 cPadW <- tI64 (cast padW) 0
                 cStrH <- tI64 (cast strideH) 0
                 cStrW <- tI64 (cast strideW) 0
                 (sy, ox) <- tDivModConst r1 r wOut
                 oy <- if oyStart == 0
                         then pure sy
                         else do
                           cOyStart <- tI64 (cast oyStart) 0
                           tAlu AluAdd i64T r1 [sy, cOyStart]
                 (kIdx, c) <- tDivModConst r2 col cin
                 (ky, kx) <- tDivModConst r2 kIdx kw
                 oyS <- tAlu AluMul i64T r2 [oy, cStrH]
                 iyRaw <- tAlu AluAdd i64T r2 [oyS, ky]
                 iy <- tAlu AluSub i64T r2 [iyRaw, cPadH]
                 oxS <- tAlu AluMul i64T r2 [ox, cStrW]
                 ixRaw <- tAlu AluAdd i64T r2 [oxS, kx]
                 ix <- tAlu AluSub i64T r2 [ixRaw, cPadW]
                 yGe0 <- tAlu AluSLe TBool r2 [cZero, iy]
                 yLtH <- tAlu AluSLt TBool r2 [iy, cH]
                 xGe0 <- tAlu AluSLe TBool r2 [cZero, ix]
                 xLtW <- tAlu AluSLt TBool r2 [ix, cW]
                 yOk <- tBoolAnd r2 yGe0 yLtH
                 xOk <- tBoolAnd r2 xGe0 xLtW
                 inBounds <- tBoolAnd r2 yOk xOk
                 iyCap <- tAlu AluMin i64T r2 [iy, cHMax]
                 safeY <- tAlu AluMax i64T r2 [cZero, iyCap]
                 ixCap <- tAlu AluMin i64T r2 [ix, cWMax]
                 safeX <- tAlu AluMax i64T r2 [cZero, ixCap]
                 yx <- tRowIdx r2 safeY cW safeX
                 safeIdx <- tRowIdx r2 yx cCin c
                 rawV <- tLoad TF32 r2 pX safeIdx
                 z0 <- tF32Bits f64ZeroBits r2
                 val <- tWhere TF32 r2 inBounds rawV z0
                 st <- tStore r2 pOut outIdx val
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
             pV <- tBlockParam i64T Borrow
             cFour <- tI64 4 0
             (_, cg) <- tDivModConst r1 tid nGroups
             cBase <- tAlu AluMul i64T r1 [cg, cFour]
             inIdx <- tRowIdx rV tid cFour pV.argId
             outIdx <- if outRowStart == 0
                         then pure inIdx
                         else do
                           cVecShift <- tI64 (cast (outRowStart * nGroups)) 0
                           outTile <- tAlu AluAdd i64T rV [tid, cVecShift]
                           tRowIdx rV outTile cFour pV.argId
             bIdx <- tAlu AluAdd i64T rV [cBase, pV.argId]
             xv <- tLoad TF32 rV pX inIdx
             bv <- tLoad TF32 rV pBias bIdx
             s <- tAlu AluFAdd TF32 rV [xv, bv]
             v <- applyActivation act rV s
             st <- tStore rV pOut outIdx v
             rVt <- tUnitRet rV
             rnV <- tRange AxisUnroll r1 cFour rV
             pure ([cBase, rnV], [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] [xv, bv, st] rVt])
    else
      buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cols $
        \[pX, pBias, pOut], _, r2, r, c, ldCols => do
          inIdx <- tRowIdx r2 r ldCols c
          outIdx <- if outRowStart == 0
                      then pure inIdx
                      else do
                        cRowOff <- tI64 (cast outRowStart) 0
                        outR <- tAlu AluAdd i64T r2 [r, cRowOff]
                        tRowIdx r2 outR ldCols c
          xv <- tLoad TF32 r2 pX inIdx
          bv <- tLoad TF32 r2 pBias c
          s <- tAlu AluFAdd TF32 r2 [xv, bv]
          v <- applyActivation act r2 s
          st <- tStore r2 pOut outIdx v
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
                pV <- tBlockParam i64T Borrow
                kArg <- tBlockParam i64T Borrow
                cFour <- tI64 4 0
                cW <- tI64 (cast w) 0
                cC <- tI64 (cast c) 0
                cKTotal <- tI64 (cast kTotal) 0
                cStrH <- tI64 (cast strideH) 0
                cStrW <- tI64 (cast strideW) 0
                (pos, cg) <- tDivModConst r1 tid nGroups
                (oy, ox) <- tDivModConst r1 pos wOut
                oyBase <- tAlu AluMul i64T r1 [oy, cStrH]
                oxBase <- tAlu AluMul i64T r1 [ox, cStrW]
                cBase <- tAlu AluMul i64T r1 [cg, cFour]
                ch <- tAlu AluAdd i64T rV [cBase, pV.argId]
                outIdx <- tRowIdx rV tid cFour pV.argId
                (ky, kx) <- tDivModConst rRed kArg.argId kw
                iy <- tAlu AluAdd i64T rRed [oyBase, ky]
                ix <- tAlu AluAdd i64T rRed [oxBase, kx]
                yx <- tRowIdx rRed iy cW ix
                inIdx <- tRowIdx rRed yx cC ch
                xv <- tLoad TF32 rRed pX inIdx
                (redStmts, rgnRed) <- case kind of
                  PoolMax => do
                    seed <- tF32Bits f64NegInfBits rV
                    (red, rgn) <- tReduce fpContractStrict AcMax TF32 {ok = ReduceFMax {flt = AFF32}}
                                          rV cKTotal seed rRed kArg [xv] xv
                    st <- tStore rV pOut outIdx red
                    pure (the (List UOpId) [red, st], rgn)
                  PoolAvg => do
                    seed <- tF32Bits f64ZeroBits rV
                    (red, rgn) <- tReduce fpContractStrict AcAdd TF32 {ok = ReduceFAdd {flt = AFF32}}
                                          rV cKTotal seed rRed kArg [xv] xv
                    denom <- tF32Bits (natToF64Bits (max 1 kTotal)) rV
                    avg <- tAlu AluFDiv TF32 rV [red, denom]
                    st <- tStore rV pOut outIdx avg
                    pure (the (List UOpId) [red, st], rgn)
                rVt <- tUnitRet rV
                rnV <- tRange AxisUnroll r1 cFour rV
                pure ([oyBase, oxBase, cBase, rnV],
                      [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] redStmts rVt, rgnRed])
       else
         buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Unique)] rows c $
           \[pX, pOut], r1, r2, pos, ch, ldC => do
             outIdx <- tRowIdx r2 pos ldC ch
             if rows == 0 || c == 0 || kTotal == 0
               then do
                 z0 <- tF32Bits f64ZeroBits r2
                 st <- tStore r2 pOut outIdx z0
                 pure ([], [st], [])
               else do
                 rRed <- freshRgn
                 cW <- tI64 (cast w) 0
                 cC <- tI64 (cast c) 0
                 cKTotal <- tI64 (cast kTotal) 0
                 cStrH <- tI64 (cast strideH) 0
                 cStrW <- tI64 (cast strideW) 0
                 (oy, ox) <- tDivModConst r1 pos wOut
                 oyBase <- tAlu AluMul i64T r1 [oy, cStrH]
                 oxBase <- tAlu AluMul i64T r1 [ox, cStrW]
                 kArg <- tBlockParam i64T Borrow
                 (ky, kx) <- tDivModConst rRed kArg.argId kw
                 iy <- tAlu AluAdd i64T rRed [oyBase, ky]
                 ix <- tAlu AluAdd i64T rRed [oxBase, kx]
                 yx <- tRowIdx rRed iy cW ix
                 inIdx <- tRowIdx rRed yx cC ch
                 xv <- tLoad TF32 rRed pX inIdx
                 case kind of
                   PoolMax => do
                     seed <- tF32Bits f64NegInfBits r2
                     (red, rgn) <- tReduce fpContractStrict AcMax TF32 {ok = ReduceFMax {flt = AFF32}}
                                           r2 cKTotal seed rRed kArg [xv] xv
                     st <- tStore r2 pOut outIdx red
                     pure ([oyBase, oxBase], [red, st], [rgn])
                   PoolAvg => do
                     seed <- tF32Bits f64ZeroBits r2
                     (red, rgn) <- tReduce fpContractStrict AcAdd TF32 {ok = ReduceFAdd {flt = AFF32}}
                                           r2 cKTotal seed rRed kArg [xv] xv
                     denom <- tF32Bits (natToF64Bits (max 1 kTotal)) r2
                     avg <- tAlu AluFDiv TF32 r2 [red, denom]
                     st <- tStore r2 pOut outIdx avg
                     pure ([oyBase, oxBase], [red, st], [rgn])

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
                    pV <- tBlockParam i64T Borrow
                    cFour <- tI64 4 0
                    cW <- tI64 (cast w) 0
                    cShSw <- tI64 (cast (sh * sw)) 0
                    cSw <- tI64 (cast sw) 0
                    cCout <- tI64 (cast cout) 0
                    (pos, cg) <- tDivModConst r1 tid nGroups
                    (oy, ox) <- tDivModConst r1 pos wOut
                    (iy, dy) <- tDivModConst r1 oy sh
                    (ix, dx) <- tDivModConst r1 ox sw
                    inPix <- tRowIdx r1 iy cW ix
                    subPix <- tRowIdx r1 dy cSw dx
                    slotBase <- tRowIdx r1 inPix cShSw subPix
                    cBase <- tAlu AluMul i64T r1 [cg, cFour]
                    xBase <- tRowIdx r1 slotBase cCout cBase
                    xIdx <- tAlu AluAdd i64T rV [xBase, pV.argId]
                    bIdx <- tAlu AluAdd i64T rV [cBase, pV.argId]
                    xv <- tLoad TF32 rV pX xIdx
                    bv <- tLoad TF32 rV pBias bIdx
                    val <- tAlu AluFAdd TF32 rV [xv, bv]
                    outIdx <- tRowIdx rV tid cFour pV.argId
                    st <- tStore rV pOut outIdx val
                    rVt <- tUnitRet rV
                    rnV <- tRange AxisUnroll r1 cFour rV
                    pure ([cBase, xBase, rnV], [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] [xv, bv, st] rVt])
           else
             buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cTotal $
               \[pX, pBias, pOut], r1, r2, pos, ch, ldCols => do
                 outIdx <- tRowIdx r2 pos ldCols ch
                 if rows == 0 || cout == 0
                   then do
                     z0 <- tF32Bits f64ZeroBits r2
                     st <- tStore r2 pOut outIdx z0
                     pure ([], [st], [])
                   else do
                     cW <- tI64 (cast w) 0
                     cShSw <- tI64 (cast (sh * sw)) 0
                     cSw <- tI64 (cast sw) 0
                     cCout <- tI64 (cast cout) 0
                     (oy, ox) <- tDivModConst r1 pos wOut
                     (iy, dy) <- tDivModConst r1 oy sh
                     (ix, dx) <- tDivModConst r1 ox sw
                     inPix <- tRowIdx r1 iy cW ix
                     subPix <- tRowIdx r1 dy cSw dx
                     slotBase <- tRowIdx r1 inPix cShSw subPix
                     xIdx <- tRowIdx r2 slotBase cCout ch
                     xv <- tLoad TF32 r2 pX xIdx
                     bv <- tLoad TF32 r2 pBias ch
                     val <- tAlu AluFAdd TF32 r2 [xv, bv]
                     st <- tStore r2 pOut outIdx val
                     pure ([slotBase], [xv, bv, st], [])
       S _ =>
         if rows > 0 && cout > 0 && modNatNZ cout 4 ItIsSucc == 0 && modNatNZ cskip 4 ItIsSucc == 0
           then
             let nGroups = divNatNZ cTotal 4 ItIsSucc
                 nTiles  = rows * nGroups
             in buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] nTiles $
                  \[pX, pBias, pSkip, pOut], r1, tid => do
                    rV <- freshRgn
                    pV <- tBlockParam i64T Borrow
                    cFour <- tI64 4 0
                    cW <- tI64 (cast w) 0
                    cShSw <- tI64 (cast (sh * sw)) 0
                    cSw <- tI64 (cast sw) 0
                    cCout <- tI64 (cast cout) 0
                    cCoutBaseMax <- tI64 (cast (minus cout 4)) 0
                    cCskip <- tI64 (cast cskip) 0
                    cZero <- tI64 0 0
                    (pos, cg) <- tDivModConst r1 tid nGroups
                    (oy, ox) <- tDivModConst r1 pos wOut
                    (iy, dy) <- tDivModConst r1 oy sh
                    (ix, dx) <- tDivModConst r1 ox sw
                    inPix <- tRowIdx r1 iy cW ix
                    subPix <- tRowIdx r1 dy cSw dx
                    slotBase <- tRowIdx r1 inPix cShSw subPix
                    cBase <- tAlu AluMul i64T r1 [cg, cFour]
                    isMain <- tAlu AluSLt TBool r1 [cBase, cCout]
                    safeCBase <- tAlu AluMin i64T r1 [cBase, cCoutBaseMax]
                    xBase <- tRowIdx r1 slotBase cCout safeCBase
                    chSub <- tAlu AluSub i64T r1 [cBase, cCout]
                    skipCBase <- tAlu AluMax i64T r1 [cZero, chSub]
                    skipBase <- tRowIdx r1 pos cCskip skipCBase
                    xIdx <- tAlu AluAdd i64T rV [xBase, pV.argId]
                    bIdx <- tAlu AluAdd i64T rV [safeCBase, pV.argId]
                    skipIdx <- tAlu AluAdd i64T rV [skipBase, pV.argId]
                    xv <- tLoad TF32 rV pX xIdx
                    bv <- tLoad TF32 rV pBias bIdx
                    mainVal <- tAlu AluFAdd TF32 rV [xv, bv]
                    sv <- tLoad TF32 rV pSkip skipIdx
                    val <- tWhere TF32 rV isMain mainVal sv
                    outIdx <- tRowIdx rV tid cFour pV.argId
                    st <- tStore rV pOut outIdx val
                    rVt <- tUnitRet rV
                    rnV <- tRange AxisUnroll r1 cFour rV
                    pure ([isMain, safeCBase, xBase, skipBase, rnV],
                          [MkRegionNode rV (Just r1) RgnRangeBody [pV] [] [xv, bv, sv, st] rVt])
           else
             buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cTotal $
               \[pX, pBias, pSkip, pOut], r1, r2, pos, ch, ldCols => do
                 outIdx <- tRowIdx r2 pos ldCols ch
                 if rows == 0
                   then do
                     z0 <- tF32Bits f64ZeroBits r2
                     st <- tStore r2 pOut outIdx z0
                     pure ([], [st], [])
                   else if cout == 0
                     then do
                       cCskip <- tI64 (cast cskip) 0
                       skipIdx <- tRowIdx r2 pos cCskip ch
                       sv <- tLoad TF32 r2 pSkip skipIdx
                       st <- tStore r2 pOut outIdx sv
                       pure ([], [sv, st], [])
                     else do
                       cW <- tI64 (cast w) 0
                       cShSw <- tI64 (cast (sh * sw)) 0
                       cSw <- tI64 (cast sw) 0
                       cCout <- tI64 (cast cout) 0
                       cCoutMax <- tI64 (cast (minus cout 1)) 0
                       cCskip <- tI64 (cast cskip) 0
                       cZero <- tI64 0 0
                       (oy, ox) <- tDivModConst r1 pos wOut
                       (iy, dy) <- tDivModConst r1 oy sh
                       (ix, dx) <- tDivModConst r1 ox sw
                       inPix <- tRowIdx r1 iy cW ix
                       subPix <- tRowIdx r1 dy cSw dx
                       slotBase <- tRowIdx r1 inPix cShSw subPix
                       isMain <- tAlu AluSLt TBool r2 [ch, cCout]
                       safeCh <- tAlu AluMin i64T r2 [ch, cCoutMax]
                       xIdx <- tRowIdx r2 slotBase cCout safeCh
                       xv <- tLoad TF32 r2 pX xIdx
                       bv <- tLoad TF32 r2 pBias safeCh
                       mainVal <- tAlu AluFAdd TF32 r2 [xv, bv]
                       chSub <- tAlu AluSub i64T r2 [ch, cCout]
                       skipCh <- tAlu AluMax i64T r2 [cZero, chSub]
                       skipIdx <- tRowIdx r2 pos cCskip skipCh
                       sv <- tLoad TF32 r2 pSkip skipIdx
                       val <- tWhere TF32 r2 isMain mainVal sv
                       st <- tStore r2 pOut outIdx val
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
         outIdx <- tRowIdx r2 pos ldC ch
         if rows == 0 || c == 0
           then do
             z0 <- tF32Bits f64ZeroBits r2
             st <- tStore r2 pOut outIdx z0
             pure ([], [st], [])
           else do
             cW <- tI64 (cast w) 0
             cC <- tI64 (cast c) 0
             cTop <- tI64 (cast cropTop) 0
             cLeft <- tI64 (cast cropLeft) 0
             (oy, ox) <- tDivModConst r1 pos wOut
             iy <- tAlu AluAdd i64T r1 [oy, cTop]
             ix <- tAlu AluAdd i64T r1 [ox, cLeft]
             yx <- tRowIdx r1 iy cW ix
             inIdx <- tRowIdx r2 yx cC ch
             xv <- tLoad TF32 r2 pX inIdx
             bv <- tLoad TF32 r2 pBias ch
             s <- tAlu AluFAdd TF32 r2 [xv, bv]
             v <- applyActivation act r2 s
             st <- tStore r2 pOut outIdx v
             pure ([yx], [xv, bv, st], [])

------------------------------------------------------------------------------
-- Register-Tiled Direct 2D Convolution + Bias + Activation (+ Optional Crop)
------------------------------------------------------------------------------

-- Load `uStep` contiguous input floats at `(pixBase + ciBase) + u` with
-- NaN-safe branchless zero-padding (`select(0.0f, x[...], inBounds)`),
-- anchoring each masked value immediately so raw loads do not stay live.
loadMaskedInVec : RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                  List Nat -> TBuildM (List UOpId, List UOpId)
loadMaskedInVec r pX pixBase ciBase inBounds z0 us = do
  tapBase <- tAlu AluAdd i64T r [pixBase, ciBase]
  (lds, vals) <- go tapBase us
  pure (tapBase :: lds, vals)
  where
    go : UOpId -> List Nat -> TBuildM (List UOpId, List UOpId)
    go _ [] = pure ([], [])
    go base (u :: rem) = do
      cU <- tI64 (cast u) 0
      xIdx <- tAlu AluAdd i64T r [base, cU]
      raw <- tLoad TF32 r pX xIdx
      val <- tWhere TF32 r inBounds raw z0
      (restLds, restVals) <- go base rem
      pure (raw :: val :: restLds, val :: restVals)

-- Update `tc` register-promoted local accumulators for one `(xVal, rowOff)` step
-- using a single shared weight base pointer `wBaseCg + (rowOff + t)` so the
-- backend emits base+immediate contiguous vector weight loads with zero inner multiplies.
accumRowTC : RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Nat ->
             List Nat -> TBuildM (List UOpId)
accumRowTC _ _ _ _ _ _ [] = pure []
accumRowTC r pW sAcc xVal wBaseCg rowOff (t :: ts) = do
  cT <- tI64 (cast t) 0
  cOff <- tI64 (cast (rowOff + t)) 0
  wIdx <- tAlu AluAdd i64T r [wBaseCg, cOff]
  wv <- tLoad TF32 r pW wIdx
  a0 <- tLoad TF32 r sAcc cT
  a1 <- tAlu AluFma TF32 r [xVal, wv, a0]
  st <- tStore r sAcc cT a1
  rest <- accumRowTC r pW sAcc xVal wBaseCg rowOff ts
  pure (wv :: a0 :: st :: rest)

-- Update `tc` register-promoted local accumulators across all `(xVal, u)` pairs (`TW = 1`).
accumChannelsTC : RegionId -> UOpId -> UOpId -> UOpId -> Nat ->
                  List (UOpId, Nat) -> List Nat -> TBuildM (List UOpId)
accumChannelsTC _ _ _ _ _ [] _ = pure []
accumChannelsTC r pW sAcc wBaseCg rowStride ((xVal, u) :: rest) ts = do
  here <- accumRowTC r pW sAcc xVal wBaseCg (u * rowStride) ts
  more <- accumChannelsTC r pW sAcc wBaseCg rowStride rest ts
  pure (here ++ more)

-- Update `2 * cout` register-promoted local accumulators for one `(xL, xR, rowOff)` step
-- using a single shared weight base pointer `wBaseCg + (rowOff + co)` so every loaded
-- weight uses a compile-time constant offset and is shared across 2 adjacent pixels.
accumRowTW2 : RegionId -> UOpId -> UOpId -> Nat -> UOpId -> UOpId -> UOpId -> Nat ->
              List Nat -> TBuildM (List UOpId)
accumRowTW2 _ _ _ _ _ _ _ _ [] = pure []
accumRowTW2 r pW sAcc cout xL xR wBaseCg rowOff (co :: cos) = do
  c0 <- tI64 (cast co) 0
  c1 <- tI64 (cast (cout + co)) 0
  cOff <- tI64 (cast (rowOff + co)) 0
  wIdx <- tAlu AluAdd i64T r [wBaseCg, cOff]
  wv <- tLoad TF32 r pW wIdx
  a0 <- tLoad TF32 r sAcc c0
  a0' <- tAlu AluFma TF32 r [xL, wv, a0]
  st0 <- tStore r sAcc c0 a0'
  a1 <- tLoad TF32 r sAcc c1
  a1' <- tAlu AluFma TF32 r [xR, wv, a1]
  st1 <- tStore r sAcc c1 a1'
  rest <- accumRowTW2 r pW sAcc cout xL xR wBaseCg rowOff cos
  pure (wv :: a0 :: st0 :: a1 :: st1 :: rest)

-- Update `2 * cout` register-promoted local accumulators across all `(xL, xR, rowOff)` triples.
accumChannelsTW2 : RegionId -> UOpId -> UOpId -> Nat -> UOpId ->
                   List (UOpId, UOpId, Nat) -> List Nat -> TBuildM (List UOpId)
accumChannelsTW2 _ _ _ _ _ [] _ = pure []
accumChannelsTW2 r pW sAcc cout wBaseCg ((xL, xR, rowOff) :: rest) cos = do
  here <- accumRowTW2 r pW sAcc cout xL xR wBaseCg rowOff cos
  more <- accumChannelsTW2 r pW sAcc cout wBaseCg rest cos
  pure (here ++ more)

-- Initialize `sAcc[t] = pBias[cBase + t]` for `t` in `ts`.
initBiasTC : RegionId -> UOpId -> UOpId -> UOpId -> List Nat -> TBuildM (List UOpId)
initBiasTC _ _ _ _ [] = pure []
initBiasTC r pBias sAcc cBase (t :: ts) = do
  cT <- tI64 (cast t) 0
  bIdx <- tAlu AluAdd i64T r [cBase, cT]
  bv <- tLoad TF32 r pBias bIdx
  st <- tStore r sAcc cT bv
  rest <- initBiasTC r pBias sAcc cBase ts
  pure (bv :: st :: rest)

-- Initialize `sAcc[co] = sAcc[cout + co] = pBias[co]` with a single bias load per channel.
initBiasTW2 : RegionId -> UOpId -> UOpId -> Nat -> List Nat -> TBuildM (List UOpId)
initBiasTW2 _ _ _ _ [] = pure []
initBiasTW2 r pBias sAcc cout (co :: cos) = do
  c0 <- tI64 (cast co) 0
  c1 <- tI64 (cast (cout + co)) 0
  bv <- tLoad TF32 r pBias c0
  st0 <- tStore r sAcc c0 bv
  st1 <- tStore r sAcc c1 bv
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
                 TBuildM (List (UOpId, UOpId))
buildHorizTaps _ _ _ _ _ _ _ _ _ _ [] = pure []
buildHorizTaps r ox0 yOk rowBase cW cWMax cCin cZero cPadW _ (j :: js) = do
  cJ <- tI64 (cast j) 0
  ixRaw <- tAlu AluAdd i64T r [ox0, cJ]
  ix <- tAlu AluSub i64T r [ixRaw, cPadW]
  xGe0 <- tAlu AluSLe TBool r [cZero, ix]
  xLtW <- tAlu AluSLt TBool r [ix, cW]
  xOk <- tBoolAnd r xGe0 xLtW
  ok <- tBoolAnd r yOk xOk
  ixCap <- tAlu AluMin i64T r [ix, cWMax]
  safeX <- tAlu AluMax i64T r [cZero, ixCap]
  yx <- tAlu AluAdd i64T r [rowBase, safeX]
  pixBase <- tAlu AluMul i64T r [yx, cCin]
  rest <- buildHorizTaps r ox0 yOk rowBase cW cWMax cCin cZero cPadW cZero js
  pure ((ok, pixBase) :: rest)

-- Load `uStep` input floats for each horizontal tap `(ok_j, pixBase_j)`.
loadAllTapVecs : RegionId -> UOpId -> UOpId -> UOpId -> List Nat ->
                 List (UOpId, UOpId) -> TBuildM (List UOpId, List (List UOpId))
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
         pT <- tBlockParam i64T Borrow
         pKy <- tBlockParam i64T Borrow
         pCg <- tBlockParam i64T Borrow
         cOutSpan <- tI64 (cast outSpan) 0
         cH <- tI64 (cast h) 0
         cW <- tI64 (cast w) 0
         cCin <- tI64 (cast cin) 0
         cKh <- tI64 (cast kh) 0
         cWKyStride <- tI64 (cast (kw * cin * cout)) 0
         cWCgStride <- tI64 (cast (uStep * cout)) 0
         cHMax <- tI64 (cast (minus h 1)) 0
         cWMax <- tI64 (cast (minus w 1)) 0
         cZero <- tI64 0 0
         cTwo <- tI64 2 0
         cUStep <- tI64 (cast uStep) 0
         cCGroups <- tI64 (cast cGroups) 0
         cPadH <- tI64 (cast padH) 0
         cPadW <- tI64 (cast padW) 0
         cStrH <- tI64 (cast strideH) 0
         cCropTop <- tI64 (cast cropTop) 0
         cCropLeft <- tI64 (cast cropLeft) 0
         -- Allocate register-promoted local accumulators `sAcc[2 * cout]`.
         sAcc <- tAllocLocal r1 cOutSpan
         -- Construct the trailing output store range BEFORE the compute loops in `fg.nodes`
         -- so `MapElement1D` output-partition verification selects `(tid, t)` directly,
         -- while scheduling `rnStore` LAST in `r1.stmts` execution order.
         accFinal <- tLoad TF32 rStore sAcc pT.argId
         outVal <- applyActivation act rStore accFinal
         outIdx <- tRowIdx rStore tid cOutSpan pT.argId
         stOut <- tStore rStore pOut outIdx outVal
         rStoreT <- tUnitRet rStore
         rnStore <- tRange AxisUnroll r1 cOutSpan rStore
         -- Initialize accumulators with broadcast bias.
         biasInitStmts <- initBiasTW2 r1 pBias sAcc cout cos
         -- Pixel coordinates anchored once per thread.
         (oy, oxTile) <- tDivModConst r1 tid wTiles
         cy <- tAlu AluAdd i64T r1 [oy, cCropTop]
         oxPair <- tAlu AluMul i64T r1 [oxTile, cTwo]
         ox0 <- tAlu AluAdd i64T r1 [oxPair, cCropLeft]
         -- Vertical kernel loop `ky = 0 .. kh - 1` (`#pragma unroll`).
         cyS <- tAlu AluMul i64T rKy [cy, cStrH]
         iyRaw <- tAlu AluAdd i64T rKy [cyS, pKy.argId]
         iy <- tAlu AluSub i64T rKy [iyRaw, cPadH]
         yGe0 <- tAlu AluSLe TBool rKy [cZero, iy]
         yLtH <- tAlu AluSLt TBool rKy [iy, cH]
         yOk <- tBoolAnd rKy yGe0 yLtH
         iyCap <- tAlu AluMin i64T rKy [iy, cHMax]
         safeY <- tAlu AluMax i64T rKy [cZero, iyCap]
         rowBase <- tAlu AluMul i64T rKy [safeY, cW]
         wBaseKy <- tAlu AluMul i64T rKy [pKy.argId, cWKyStride]
         taps <- buildHorizTaps rKy ox0 yOk rowBase cW cWMax cCin cZero cPadW cZero tapsIdx
         let tapAnchors = concatMap (\(ok, pb) => [ok, pb]) taps
         -- Input-channel loop `cg = 0 .. cGroups - 1` (unrolled by `uStep`) with a
         -- single shared weight base pointer `wBaseCg` + compile-time constant offsets.
         ciBase <- tAlu AluMul i64T rCg [pCg.argId, cUStep]
         wCgOff <- tAlu AluMul i64T rCg [pCg.argId, cWCgStride]
         wBaseCg <- tAlu AluAdd i64T rCg [wBaseKy, wCgOff]
         z0 <- tF32Bits f64ZeroBits rCg
         (xLds, tapVecs) <- loadAllTapVecs rCg pX ciBase z0 us taps
         let triples = assembleTW2Triples z0 cin cout tapVecs kxs us
         macStmts <- accumChannelsTW2 rCg pW sAcc cout wBaseCg triples cos
         rCgT <- tUnitRet rCg
         rnCg <- tRange AxisLoop rKy cCGroups rCg
         rKyT <- tUnitRet rKy
         rnKy <- tRange AxisUnroll r1 cKh rKy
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
         cTc <- tI64 (cast tc) 0
         cH <- tI64 (cast h) 0
         cW <- tI64 (cast w) 0
         cCin <- tI64 (cast cin) 0
         cKh <- tI64 (cast kh) 0
         cKw <- tI64 (cast kw) 0
         cWKyStride <- tI64 (cast (kw * cin * cout)) 0
         cWKxStride <- tI64 (cast (cin * cout)) 0
         cWCgStride <- tI64 (cast (uStep * cout)) 0
         cHMax <- tI64 (cast (minus h 1)) 0
         cWMax <- tI64 (cast (minus w 1)) 0
         cZero <- tI64 0 0
         cUStep <- tI64 (cast uStep) 0
         cCGroups <- tI64 (cast cGroups) 0
         cPadH <- tI64 (cast padH) 0
         cPadW <- tI64 (cast padW) 0
         cStrH <- tI64 (cast strideH) 0
         cStrW <- tI64 (cast strideW) 0
         cCropTop <- tI64 (cast cropTop) 0
         cCropLeft <- tI64 (cast cropLeft) 0
         -- Allocate register-promoted local accumulators `sAcc[tc]`.
         sAcc <- tAllocLocal r1 cTc
         -- When `tc > 1`, allocate `rnStore` FIRST among depth-1 ranges so `MapElement1D`
         -- output-partition verification matches `(tid, t)`, while running it LAST in `r1`.
         (storeStmts, storeRgns) <-
           if tc == 1
             then pure (the (List UOpId) [], the (List RegionNode) [])
             else do
               rStore <- freshRgn
               pT <- tBlockParam i64T Borrow
               accFinal <- tLoad TF32 rStore sAcc pT.argId
               outVal <- applyActivation act rStore accFinal
               outIdx <- tRowIdx rStore tid cTc pT.argId
               stOut <- tStore rStore pOut outIdx outVal
               rStoreT <- tUnitRet rStore
               rnStore <- tRange AxisUnroll r1 cTc rStore
               pure (the (List UOpId) [rnStore], the (List RegionNode) [MkRegionNode rStore (Just r1) RgnRangeBody [pT] [] [accFinal, stOut] rStoreT])
         -- Thread coordinates anchored once per thread.
         (pos, cgOut) <- tDivModConst r1 tid nCGroups
         (oy, ox) <- tDivModConst r1 pos wOut
         cy <- tAlu AluAdd i64T r1 [oy, cCropTop]
         cx <- tAlu AluAdd i64T r1 [ox, cCropLeft]
         cBase <- tAlu AluMul i64T r1 [cgOut, cTc]
         -- Initialize accumulators with bias slice `bias[cBase .. cBase + tc - 1]`.
         biasInitStmts <- initBiasTC r1 pBias sAcc cBase ts
         -- Compute loops: fast zero-pad-free 1x1 path vs general `(kh, kw)` path.
         (compStmts, compRgns) <-
           if noPad1x1
             then do
               rCg <- freshRgn
               pCg <- tBlockParam i64T Borrow
               iy <- tAlu AluMul i64T r1 [cy, cStrH]
               ix <- tAlu AluMul i64T r1 [cx, cStrW]
               iyCap <- tAlu AluMin i64T r1 [iy, cHMax]
               safeY <- tAlu AluMax i64T r1 [cZero, iyCap]
               ixCap <- tAlu AluMin i64T r1 [ix, cWMax]
               safeX <- tAlu AluMax i64T r1 [cZero, ixCap]
               yx <- tRowIdx r1 safeY cW safeX
               pixBase <- tAlu AluMul i64T r1 [yx, cCin]
               ciBase <- tAlu AluMul i64T rCg [pCg.argId, cUStep]
               wCgOff <- tAlu AluMul i64T rCg [pCg.argId, cWCgStride]
               wBaseCg <- tAlu AluAdd i64T rCg [cBase, wCgOff]
               bTrue <- tBool True rCg
               z0 <- tF32Bits f64ZeroBits rCg
               (xLds, xVals) <- loadMaskedInVec rCg pX pixBase ciBase bTrue z0 us
               macStmts <- accumChannelsTC rCg pW sAcc wBaseCg cout (zip xVals us) ts
               rCgT <- tUnitRet rCg
               rnCg <- tRange AxisLoop r1 cCGroups rCg
               pure (the (List UOpId) [pixBase, rnCg], the (List RegionNode) [MkRegionNode rCg (Just r1) RgnRangeBody [pCg] [] (ciBase :: wBaseCg :: xLds ++ macStmts) rCgT])
             else do
               rKy <- freshRgn
               rKx <- freshRgn
               rCg <- freshRgn
               pKy <- tBlockParam i64T Borrow
               pKx <- tBlockParam i64T Borrow
               pCg <- tBlockParam i64T Borrow
               cyS <- tAlu AluMul i64T rKy [cy, cStrH]
               iyRaw <- tAlu AluAdd i64T rKy [cyS, pKy.argId]
               iy <- tAlu AluSub i64T rKy [iyRaw, cPadH]
               yGe0 <- tAlu AluSLe TBool rKy [cZero, iy]
               yLtH <- tAlu AluSLt TBool rKy [iy, cH]
               yOk <- tBoolAnd rKy yGe0 yLtH
               iyCap <- tAlu AluMin i64T rKy [iy, cHMax]
               safeY <- tAlu AluMax i64T rKy [cZero, iyCap]
               rowBase <- tAlu AluMul i64T rKy [safeY, cW]
               wKyOff <- tAlu AluMul i64T rKy [pKy.argId, cWKyStride]
               wBaseKy <- tAlu AluAdd i64T rKy [cBase, wKyOff]
               cxS <- tAlu AluMul i64T rKx [cx, cStrW]
               ixRaw <- tAlu AluAdd i64T rKx [cxS, pKx.argId]
               ix <- tAlu AluSub i64T rKx [ixRaw, cPadW]
               xGe0 <- tAlu AluSLe TBool rKx [cZero, ix]
               xLtW <- tAlu AluSLt TBool rKx [ix, cW]
               xOk <- tBoolAnd rKx xGe0 xLtW
               inBounds <- tBoolAnd rKx yOk xOk
               ixCap <- tAlu AluMin i64T rKx [ix, cWMax]
               safeX <- tAlu AluMax i64T rKx [cZero, ixCap]
               yx <- tAlu AluAdd i64T rKx [rowBase, safeX]
               pixBase <- tAlu AluMul i64T rKx [yx, cCin]
               wKxOff <- tAlu AluMul i64T rKx [pKx.argId, cWKxStride]
               wBaseKx <- tAlu AluAdd i64T rKx [wBaseKy, wKxOff]
               ciBase <- tAlu AluMul i64T rCg [pCg.argId, cUStep]
               wCgOff <- tAlu AluMul i64T rCg [pCg.argId, cWCgStride]
               wBaseCg <- tAlu AluAdd i64T rCg [wBaseKx, wCgOff]
               z0 <- tF32Bits f64ZeroBits rCg
               (xLds, xVals) <- loadMaskedInVec rCg pX pixBase ciBase inBounds z0 us
               macStmts <- accumChannelsTC rCg pW sAcc wBaseCg cout (zip xVals us) ts
               rCgT <- tUnitRet rCg
               rnCg <- tRange AxisLoop rKx cCGroups rCg
               rKxT <- tUnitRet rKx
               rnKx <- tRange AxisUnroll rKy cKw rKx
               rKyT <- tUnitRet rKy
               rnKy <- tRange AxisUnroll r1 cKh rKy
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
               acc0 <- tLoad TF32 r1 sAcc cZero
               outVal <- applyActivation act r1 acc0
               stOut <- tStore r1 pOut tid outVal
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
             outIdx <- tRowIdx r2 r ldCols c
             z0 <- tF32Bits f64ZeroBits r2
             st <- tStore r2 pOut outIdx z0
             pure ([], [st], [])
       else if h == 0 || w == 0 || cin == 0 || kh == 0 || kw == 0
         then
           buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] outRows cout $
             \[_, _, pBias, pOut], _, r2, r, c, ldCols => do
               outIdx <- tRowIdx r2 r ldCols c
               bv <- tLoad TF32 r2 pBias c
               v <- applyActivation act r2 bv
               st <- tStore r2 pOut outIdx v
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
loadInVec : RegionId -> UOpId -> UOpId -> UOpId -> List Nat -> TBuildM (List UOpId, List UOpId)
loadInVec r pX inBase ciBase us = do
  tapBase <- tAlu AluAdd i64T r [inBase, ciBase]
  (lds, vals) <- go tapBase us
  pure (tapBase :: lds, vals)
  where
    go : UOpId -> List Nat -> TBuildM (List UOpId, List UOpId)
    go _ [] = pure ([], [])
    go base (u :: rem) = do
      cU <- tI64 (cast u) 0
      xIdx <- tAlu AluAdd i64T r [base, cU]
      xv <- tLoad TF32 r pX xIdx
      (restLds, restVals) <- go base rem
      pure (xv :: restLds, xv :: restVals)

-- Copy `cskip` skip channels from `pSkip[skipBase + c]` into `sAcc[cout + c]`.
copySkipToAcc : RegionId -> UOpId -> UOpId -> UOpId -> Nat -> List Nat -> TBuildM (List UOpId)
copySkipToAcc _ _ _ _ _ [] = pure []
copySkipToAcc r pSkip sAcc skipBase cout (c :: cs) = do
  cC <- tI64 (cast c) 0
  cDst <- tI64 (cast (cout + c)) 0
  sIdx <- tAlu AluAdd i64T r [skipBase, cC]
  sv <- tLoad TF32 r pSkip sIdx
  st <- tStore r sAcc cDst sv
  rest <- copySkipToAcc r pSkip sAcc skipBase cout cs
  pure (sv :: st :: rest)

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
                 pT <- tBlockParam i64T Borrow
                 pCg <- tBlockParam i64T Borrow
                 cW <- tI64 (cast w) 0
                 cSw <- tI64 (cast sw) 0
                 cCin <- tI64 (cast cin) 0
                 cCout <- tI64 (cast cout) 0
                 cColsS <- tI64 (cast colsS) 0
                 cWCgStride <- tI64 (cast (uStep * colsS)) 0
                 cZero <- tI64 0 0
                 cUStep <- tI64 (cast uStep) 0
                 cCGroups <- tI64 (cast cGroups) 0
                 sAcc <- tAllocLocal r1 cCout
                 accFinal <- tLoad TF32 rStore sAcc pT.argId
                 outIdx <- tRowIdx rStore tid cCout pT.argId
                 stOut <- tStore rStore pOut outIdx accFinal
                 rStoreT <- tUnitRet rStore
                 rnStore <- tRange AxisUnroll r1 cCout rStore
                 biasInitStmts <- initBiasTC r1 pBias sAcc cZero cos
                 (oy, ox) <- tDivModConst r1 tid wOut
                 (iy, dy) <- tDivModConst r1 oy sh
                 (ix, dx) <- tDivModConst r1 ox sw
                 inPix <- tRowIdx r1 iy cW ix
                 inBase <- tAlu AluMul i64T r1 [inPix, cCin]
                 subPix <- tRowIdx r1 dy cSw dx
                 subOff <- tAlu AluMul i64T r1 [subPix, cCout]
                 ciBase <- tAlu AluMul i64T rCg [pCg.argId, cUStep]
                 wCgOff <- tAlu AluMul i64T rCg [pCg.argId, cWCgStride]
                 wBaseCg <- tAlu AluAdd i64T rCg [subOff, wCgOff]
                 (xLds, xVals) <- loadInVec rCg pX inBase ciBase us
                 macStmts <- accumChannelsTC rCg pW sAcc wBaseCg colsS (zip xVals us) cos
                 rCgT <- tUnitRet rCg
                 rnCg <- tRange AxisLoop r1 cCGroups rCg
                 pure (sAcc :: biasInitStmts ++ [inBase, subOff, rnCg, rnStore],
                       [ MkRegionNode rStore (Just r1) RgnRangeBody [pT] [] [accFinal, stOut] rStoreT
                       , MkRegionNode rCg (Just r1) RgnRangeBody [pCg] [] (ciBase :: wBaseCg :: xLds ++ macStmts) rCgT
                       ])
           else
             buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cTotal $
               \[pX, pW, pBias, pOut], r1, r2, pos, ch, ldCols => do
                 outIdx <- tRowIdx r2 pos ldCols ch
                 if rows == 0 || cout == 0
                   then do
                     z0 <- tF32Bits f64ZeroBits r2
                     st <- tStore r2 pOut outIdx z0
                     pure ([], [st], [])
                   else do
                     rRed <- freshRgn
                     cW <- tI64 (cast w) 0
                     cSw <- tI64 (cast sw) 0
                     cCin <- tI64 (cast cin) 0
                     cCout <- tI64 (cast cout) 0
                     cColsS <- tI64 (cast colsS) 0
                     (oy, ox) <- tDivModConst r1 pos wOut
                     (iy, dy) <- tDivModConst r1 oy sh
                     (ix, dx) <- tDivModConst r1 ox sw
                     inPix <- tRowIdx r1 iy cW ix
                     inBase <- tAlu AluMul i64T r1 [inPix, cCin]
                     subPix <- tRowIdx r1 dy cSw dx
                     subOff <- tAlu AluMul i64T r1 [subPix, cCout]
                     bv <- tLoad TF32 r2 pBias ch
                     kArg <- tBlockParam i64T Borrow
                     xIdx <- tAlu AluAdd i64T rRed [inBase, kArg.argId]
                     xv <- tLoad TF32 rRed pX xIdx
                     wCol <- tAlu AluAdd i64T rRed [subOff, ch]
                     wIdx <- tRowIdx rRed kArg.argId cColsS wCol
                     wv <- tLoad TF32 rRed pW wIdx
                     pr <- tAlu AluFMul TF32 rRed [xv, wv]
                     (red, rgn) <- tReduce fpContractStrict AcAdd TF32 {ok = ReduceFAdd {flt = AFF32}}
                                           r2 cCin bv rRed kArg [xv, wv] pr
                     st <- tStore r2 pOut outIdx red
                     pure ([inBase, subOff], [bv, red, st], [rgn])
       S _ =>
         if rows > 0 && cin > 0 && cout > 0 && cTotal <= 32
           then
             buildGrid1DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows $
               \[pX, pW, pBias, pSkip, pOut], r1, tid => do
                 rStore <- freshRgn
                 rCg <- freshRgn
                 pT <- tBlockParam i64T Borrow
                 pCg <- tBlockParam i64T Borrow
                 cW <- tI64 (cast w) 0
                 cSw <- tI64 (cast sw) 0
                 cCin <- tI64 (cast cin) 0
                 cCout <- tI64 (cast cout) 0
                 cCskip <- tI64 (cast cskip) 0
                 cCTotal <- tI64 (cast cTotal) 0
                 cColsS <- tI64 (cast colsS) 0
                 cWCgStride <- tI64 (cast (uStep * colsS)) 0
                 cZero <- tI64 0 0
                 cUStep <- tI64 (cast uStep) 0
                 cCGroups <- tI64 (cast cGroups) 0
                 sAcc <- tAllocLocal r1 cCTotal
                 accFinal <- tLoad TF32 rStore sAcc pT.argId
                 outIdx <- tRowIdx rStore tid cCTotal pT.argId
                 stOut <- tStore rStore pOut outIdx accFinal
                 rStoreT <- tUnitRet rStore
                 rnStore <- tRange AxisUnroll r1 cCTotal rStore
                 biasInitStmts <- initBiasTC r1 pBias sAcc cZero cos
                 (oy, ox) <- tDivModConst r1 tid wOut
                 (iy, dy) <- tDivModConst r1 oy sh
                 (ix, dx) <- tDivModConst r1 ox sw
                 inPix <- tRowIdx r1 iy cW ix
                 inBase <- tAlu AluMul i64T r1 [inPix, cCin]
                 subPix <- tRowIdx r1 dy cSw dx
                 subOff <- tAlu AluMul i64T r1 [subPix, cCout]
                 ciBase <- tAlu AluMul i64T rCg [pCg.argId, cUStep]
                 wCgOff <- tAlu AluMul i64T rCg [pCg.argId, cWCgStride]
                 wBaseCg <- tAlu AluAdd i64T rCg [subOff, wCgOff]
                 (xLds, xVals) <- loadInVec rCg pX inBase ciBase us
                 macStmts <- accumChannelsTC rCg pW sAcc wBaseCg colsS (zip xVals us) cos
                 rCgT <- tUnitRet rCg
                 rnCg <- tRange AxisLoop r1 cCGroups rCg
                 skipBase <- tAlu AluMul i64T r1 [tid, cCskip]
                 skipCopyStmts <- copySkipToAcc r1 pSkip sAcc skipBase cout skips
                 pure (sAcc :: biasInitStmts ++ [inBase, subOff, rnCg, skipBase] ++ skipCopyStmts ++ [rnStore],
                       [ MkRegionNode rStore (Just r1) RgnRangeBody [pT] [] [accFinal, stOut] rStoreT
                       , MkRegionNode rCg (Just r1) RgnRangeBody [pCg] [] (ciBase :: wBaseCg :: xLds ++ macStmts) rCgT
                       ])
           else
             buildGrid2DKernel name [(bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Borrow), (bufF32, Unique)] rows cTotal $
               \[pX, pW, pBias, pSkip, pOut], r1, r2, pos, ch, ldCols => do
                 outIdx <- tRowIdx r2 pos ldCols ch
                 if rows == 0
                   then do
                     z0 <- tF32Bits f64ZeroBits r2
                     st <- tStore r2 pOut outIdx z0
                     pure ([], [st], [])
                   else if cout == 0
                     then do
                       cCskip <- tI64 (cast cskip) 0
                       skipIdx <- tRowIdx r2 pos cCskip ch
                       sv <- tLoad TF32 r2 pSkip skipIdx
                       st <- tStore r2 pOut outIdx sv
                       pure ([], [sv, st], [])
                     else do
                       rRed <- freshRgn
                       cW <- tI64 (cast w) 0
                       cSw <- tI64 (cast sw) 0
                       cCin <- tI64 (cast cin) 0
                       cCout <- tI64 (cast cout) 0
                       cCoutMax <- tI64 (cast (minus cout 1)) 0
                       cCskip <- tI64 (cast cskip) 0
                       cColsS <- tI64 (cast colsS) 0
                       cZero <- tI64 0 0
                       (oy, ox) <- tDivModConst r1 pos wOut
                       (iy, dy) <- tDivModConst r1 oy sh
                       (ix, dx) <- tDivModConst r1 ox sw
                       inPix <- tRowIdx r1 iy cW ix
                       inBase <- tAlu AluMul i64T r1 [inPix, cCin]
                       subPix <- tRowIdx r1 dy cSw dx
                       subOff <- tAlu AluMul i64T r1 [subPix, cCout]
                       isMain <- tAlu AluSLt TBool r2 [ch, cCout]
                       safeCh <- tAlu AluMin i64T r2 [ch, cCoutMax]
                       bv <- tLoad TF32 r2 pBias safeCh
                       kArg <- tBlockParam i64T Borrow
                       xIdx <- tAlu AluAdd i64T rRed [inBase, kArg.argId]
                       xv <- tLoad TF32 rRed pX xIdx
                       wCol <- tAlu AluAdd i64T rRed [subOff, safeCh]
                       wIdx <- tRowIdx rRed kArg.argId cColsS wCol
                       wv <- tLoad TF32 rRed pW wIdx
                       pr <- tAlu AluFMul TF32 rRed [xv, wv]
                       (red, rgn) <- tReduce fpContractStrict AcAdd TF32 {ok = ReduceFAdd {flt = AFF32}}
                                             r2 cCin bv rRed kArg [xv, wv] pr
                       chSub <- tAlu AluSub i64T r2 [ch, cCout]
                       skipCh <- tAlu AluMax i64T r2 [cZero, chSub]
                       skipIdx <- tRowIdx r2 pos cCskip skipCh
                       sv <- tLoad TF32 r2 pSkip skipIdx
                       val <- tWhere TF32 r2 isMain red sv
                       st <- tStore r2 pOut outIdx val
                       pure ([inBase, subOff], [bv, red, sv, st], [rgn])
