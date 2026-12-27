-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Representation-first verified 2D NHWC tensor `FnGraph` builders.
||| One canonical lowering per operation; zero hardcoded vec4/TW2/TC heuristics
||| or node-insertion-order tricks.
module Array.Device.TensorOps

import Array.Device.Graph
import Data.Bits
import Data.List
import Data.Nat
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Spec
import UOp.Types

%default total

public export
data Activation = ActLinear | ActRelu | ActReluClamp01

public export
Eq Activation where
  ActLinear == ActLinear = True; ActRelu == ActRelu = True
  ActReluClamp01 == ActReluClamp01 = True; _ == _ = False

public export
Show Activation where
  show ActLinear = "linear"; show ActRelu = "relu"; show ActReluClamp01 = "relu_clamp01"

public export
data PoolKind = PoolMax | PoolAvg

public export
Eq PoolKind where
  PoolMax == PoolMax = True; PoolAvg == PoolAvg = True; _ == _ = False

public export
Show PoolKind where
  show PoolMax = "max"; show PoolAvg = "avg"

public export
im2colOutDim : (dim, k, pad, stride : Nat) -> Nat
im2colOutDim dim k pad stride =
  let padded = dim + 2 * pad
  in if k == 0 || stride == 0 || padded < k then 0 else S (natDiv (minus padded k) stride)

public export
poolOutDim : (dim, k, stride : Nat) -> Nat
poolOutDim dim k stride =
  if k == 0 || stride == 0 || dim < k then 0 else S (natDiv (minus dim k) stride)

-- Shared helpers

bufF32 : Ty
bufF32 = TLArray 1 TF32

inBuf, outBuf : (Ty, OwnershipMode)
inBuf  = (bufF32, Borrow)
outBuf = (bufF32, Unique)

cropDim : Nat -> Nat -> Nat -> Nat
cropDim d a b = if d < a + b then 0 else minus d (a + b)

snocV : {0 len : Nat} -> Vect len a -> a -> Vect (S len) a
snocV [] x = [x]
snocV (y :: ys) x = y :: snocV ys x

splitLastV : {0 len : Nat} -> Vect (S len) a -> (Vect len a, a)
splitLastV [x] = ([], x)
splitLastV (x :: y :: ys) = let (init, last) = splitLastV (y :: ys) in (x :: init, last)

-- Exact IEEE-754 binary64 bits for nonnegative integer counts (clamped safely at 2^53).
natToF64Bits : Nat -> Bits64
natToF64Bits Z = f64PosZeroBits
natToF64Bits n =
  let v : Bits64 = cast n
      e : Nat = hb 64 0 v
      rem = v `xor` shiftL 1 (restrict 63 (cast e))
      frac = if e <= 52 then shiftL rem (restrict 63 (cast (minus 52 e)))
             else shiftR rem (restrict 63 (cast (minus e 52)))
  in shiftL (cast (1023 + e)) 52 .|. (frac .&. 0x000FFFFFFFFFFFFF)
  where
    hb : Nat -> Nat -> Bits64 -> Nat
    hb Z acc _ = acc
    hb (S f) acc x = let y = shiftR x 1 in if y == 0 then acc else hb f (S acc) y

divModConst : RegionId -> UOpId -> Nat -> BuildM (UOpId, UOpId)
divModConst r x d =
  if d <= 1 then pure (x, !(emitI64 0 r))
  else do
    c0 <- emitI64 0 r; cD <- emitI64 (cast d) r; cM <- emitI64 (cast (minus d 1)) r
    q <- emitAlu AluEuclidDiv i64T r [x, cD]
    remRaw <- emitAlu AluSub i64T r [x, !(emitAlu AluMul i64T r [q, cD])]
    rem <- emitAlu AluMax i64T r [c0, !(emitAlu AluMin i64T r [remRaw, cM])]
    pure (q, rem)

applyRelu : RegionId -> UOpId -> BuildM UOpId
applyRelu r v = do
  z <- emitFloatBits TF32 f64PosZeroBits r
  emitWhere TF32 r !(emitAlu AluFLe TBool r [v, z]) z v

applyAct : Activation -> RegionId -> UOpId -> BuildM UOpId
applyAct ActLinear _ v = pure v
applyAct ActRelu r v = applyRelu r v
applyAct ActReluClamp01 r v = do
  rl <- applyRelu r v
  one <- emitFloatBits TF32 0x3FF0000000000000 r
  emitWhere TF32 r !(emitAlu AluFLt TBool r [one, rl]) one rl

grid2D : {0 arity : Nat} -> String -> Vect arity (Ty, OwnershipMode) -> Nat -> Nat ->
         (Vect arity UOpId -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId ->
          BuildM (List UOpId, List UOpId, List RegionNode)) -> FnGraph
grid2D nm params rows cols body =
  arrayKernel nm (FixedRows rows) params $ \ps, cRows => do
    cCols <- rootNat cols
    ldC <- pitch cols cCols
    (r1 ** pR) <- gridAxis
    (r2 ** pC) <- gridAxis
    (pre, inner, extra) <- body ps r1 r2 pR.counter pC.counter ldC
    (rnC, ch) <- globalRange r1 r2 cCols pC inner extra
    globalRange rootId r1 cRows pR (pre ++ [rnC]) ch

checkedCoord : RegionId -> (dim, pad, stride, offset : Nat) -> (outCoord, kc : UOpId) ->
               BuildM (UOpId, UOpId)
checkedCoord r dim pad stride offset oc kc = do
  [cStride, cOff, cPad, cZero, cLast] <- rootDims [stride, offset, pad, 0, minus dim 1]
  base <- emitAlu AluMul i64T r [!(emitAlu AluAdd i64T r [oc, cOff]), cStride]
  raw <- emitAlu AluSub i64T r [!(emitAlu AluAdd i64T r [base, kc]), cPad]
  ge <- emitAlu AluSLe TBool r [cZero, raw]
  le <- emitAlu AluSLe TBool r [raw, cLast]
  ok <- emitBoolAnd r ge le
  clamped <- emitAlu AluMin i64T r [!(emitAlu AluMax i64T r [raw, cZero]), cLast]
  pure (ok, clamped)

checkedCoord2D : RegionId -> (h, w, padH, padW, strideH, strideW, offY, offX : Nat) ->
                 (oy, ox, ky, kx : UOpId) -> BuildM (UOpId, UOpId, UOpId)
checkedCoord2D r h w padH padW strideH strideW offY offX oy ox ky kx = do
  (okY, iy) <- checkedCoord r h padH strideH offY oy ky
  (okX, ix) <- checkedCoord r w padW strideW offX ox kx
  pure (!(emitBoolAnd r okY okX), iy, ix)

-- Returns `(rawLoadId, paddedValueId)` so callers anchor `rawLoadId` in `stmts`.
loadPadded : RegionId -> UOpId -> UOpId -> UOpId -> BuildM (UOpId, UOpId)
loadPadded r ok buf idx = do
  raw <- emitLoad TF32 r buf idx
  z <- emitFloatBits TF32 f64PosZeroBits r
  val <- emitWhere TF32 r ok raw z
  pure (raw, val)

zeroGrid2D : {0 arity : Nat} -> String -> Vect arity (Ty, OwnershipMode) -> Nat -> Nat ->
             (Vect arity UOpId -> UOpId) -> FnGraph
zeroGrid2D nm params rows cols pickOut =
  grid2D nm params rows cols $ \ps, _, r2, r, c, ldC => do
    st <- emitStore r2 (pickOut ps) !(rowIndex r2 r ldC c) !(emitFloatBits TF32 f64PosZeroBits r2)
    pure ([], [st], [])

subPixelCoords : RegionId -> (pos : UOpId) -> (w, outW, sh, sw : Nat) ->
                 BuildM (UOpId, UOpId)
subPixelCoords r1 pos w outW sh sw = do
  [cW, cSw] <- rootDims [w, sw]
  (oy, ox) <- divModConst r1 pos outW
  (iy, ry) <- divModConst r1 oy sh
  (ix, rx) <- divModConst r1 ox sw
  pure (!(rowIndex r1 iy cW ix), !(rowIndex r1 ry cSw rx))

-- Shared `cskip == 0` vs `cskip > 0` ABI dispatch preserving exact buffer slot counts.
emitSubPixelWithSkip : {0 arity : Nat} -> String -> Vect arity (Ty, OwnershipMode) ->
                       (rows, cout, cskip, sh, sw : Nat) ->
                       (RegionId -> RegionId -> Vect arity UOpId -> UOpId ->
                        BuildM (List UOpId, UOpId -> BuildM (UOpId, List UOpId, List RegionNode))) ->
                       FnGraph
emitSubPixelWithSkip name baseParams rows cout cskip sh sw mkMain =
  let cTotal = cout + cskip
      badDims = rows == 0 || sh == 0 || sw == 0
  in case cskip of
       Z =>
         let params = snocV baseParams outBuf
         in if badDims || cout == 0
              then zeroGrid2D name params rows cTotal (snd . splitLastV)
              else grid2D name params rows cTotal $ \ps, r1, r2, pos, ch, ldC => do
                let (basePs, pOut) = splitLastV ps
                outIdx <- rowIndex r2 pos ldC ch
                (pre, chFn) <- mkMain r1 r2 basePs pos
                (val, stmts, extra) <- chFn ch
                st <- emitStore r2 pOut outIdx val
                pure (pre, stmts ++ [st], extra)
       S _ =>
         let params = snocV (snocV baseParams inBuf) outBuf
         in if badDims
              then zeroGrid2D name params rows cTotal (snd . splitLastV)
              else grid2D name params rows cTotal $ \ps, r1, r2, pos, ch, ldC => do
                let (restPs, pOut) = splitLastV ps
                    (basePs, pSkip) = splitLastV restPs
                outIdx <- rowIndex r2 pos ldC ch
                if cout == 0
                  then do
                    sv <- emitLoad TF32 r2 pSkip !(rowIndex r2 pos !(rootNat cskip) ch)
                    st <- emitStore r2 pOut outIdx sv
                    pure ([], [sv, st], [])
                  else do
                    [cCout, cCoutMax, cCskip, cZero] <- rootDims [cout, minus cout 1, cskip, 0]
                    isMain <- emitAlu AluSLt TBool r2 [ch, cCout]
                    safeCh <- emitAlu AluMin i64T r2 [ch, cCoutMax]
                    (pre, chFn) <- mkMain r1 r2 basePs pos
                    (mainV, mainStmts, extra) <- chFn safeCh
                    skipCh <- emitAlu AluMax i64T r2 [cZero, !(emitAlu AluSub i64T r2 [ch, cCout])]
                    sv <- emitLoad TF32 r2 pSkip !(rowIndex r2 pos cCskip skipCh)
                    val <- emitWhere TF32 r2 isMain mainV sv
                    st <- emitStore r2 pOut outIdx val
                    pure (pre, mainStmts ++ [sv, st], extra)

projectChannel : RegionId -> Operand (TInt W64 Signed) ->
                 (pX, pW, pBias, inBase, subOff, cColsS, ch : UOpId) ->
                 BuildM (UOpId, UOpId, UOpId, RegionNode)
projectChannel r2 cCin pX pW pBias inBase subOff cColsS ch = do
  rRed <- freshRgn
  pIc <- reductionIndex rRed
  bv <- emitLoad TF32 r2 pBias ch
  seed <- floatValue TF32 f64PosZeroBits r2
  xv <- emitLoad TF32 rRed pX !(emitAlu AluAdd i64T rRed [inBase, pIc.counter])
  wc <- emitAlu AluAdd i64T rRed [subOff, ch]
  wv <- emitLoad TF32 rRed pW !(rowIndex rRed pIc.counter cColsS wc)
  prod <- aluValue AluFMul TF32 rRed [xv, wv]
  (acc, rgn) <- emitReduce fpContractStrict AcAdd {ok = ReduceFAdd} r2 cCin seed rRed pIc [xv, wv] prod
  sumV <- emitAlu AluFAdd TF32 r2 [acc.ref, bv]
  pure (bv, acc.ref, sumV, rgn)

-- Public canonical builders (one implementation per op; exact cskip==0 vs cskip>0 ABI)

export
im2col2dSliceGraph : (name : String) ->
                     (h, w, cin, kh, kw, padH, padW, strideH, strideW, oyStart, hSlice : Nat) -> FnGraph
im2col2dSliceGraph name h w cin kh kw padH padW strideH strideW oyStart hSlice =
  let hFull = im2colOutDim h kh padH strideH
      wOut  = im2colOutDim w kw padW strideW
      hOut  = min hSlice (minus hFull oyStart)
      rows  = hOut * wOut
      cols  = kh * kw * cin
  in if rows == 0 || cols == 0 || h == 0 || w == 0 || cin == 0
       then zeroGrid2D name [inBuf, outBuf] rows cols (\[_, o] => o)
       else grid2D name [inBuf, outBuf] rows cols $ \[pX, pOut], r1, r2, pos, col, ldC => do
         [cW, cCin] <- rootDims [w, cin]
         (oy, ox) <- divModConst r1 pos wOut
         (kIdx, ch) <- divModConst r2 col cin
         (ky, kx) <- divModConst r2 kIdx kw
         (ok, iy, ix) <- checkedCoord2D r2 h w padH padW strideH strideW oyStart 0 oy ox ky kx
         inIdx <- rowIndex r2 !(rowIndex r2 iy cW ix) cCin ch
         (rawV, val) <- loadPadded r2 ok pX inIdx
         st <- emitStore r2 pOut !(rowIndex r2 pos ldC col) val
         pure ([], [rawV, st], [])

export
im2col2dGraph : (name : String) ->
                (h, w, cin, kh, kw, padH, padW, strideH, strideW : Nat) -> FnGraph
im2col2dGraph name h w cin kh kw padH padW strideH strideW =
  im2col2dSliceGraph name h w cin kh kw padH padW strideH strideW 0 (im2colOutDim h kh padH strideH)

export
biasActSliceGraph : (name : String) -> (rows, cols, outRowStart : Nat) -> Activation -> FnGraph
biasActSliceGraph name rows cols outRowStart act =
  grid2D name [inBuf, inBuf, outBuf] rows cols $
    \[pX, pB, pOut], _, r2, r, c, ldC => do
      inIdx <- rowIndex r2 r ldC c
      outIdx <- if outRowStart == 0 then pure inIdx
                else rowIndex r2 !(emitAlu AluAdd i64T r2 [r, !(rootNat outRowStart)]) ldC c
      xv <- emitLoad TF32 r2 pX inIdx
      bv <- emitLoad TF32 r2 pB c
      s <- emitAlu AluFAdd TF32 r2 [xv, bv]
      st <- emitStore r2 pOut outIdx !(applyAct act r2 s)
      pure ([], [xv, bv, st], [])

export
biasActGraph : (name : String) -> (rows, cols : Nat) -> Activation -> FnGraph
biasActGraph name rows cols act = biasActSliceGraph name rows cols 0 act

export
pool2dGraph : (name : String) -> PoolKind ->
              (h, w, c, kh, kw, strideH, strideW : Nat) -> FnGraph
pool2dGraph name kind h w c kh kw strideH strideW =
  let hOut = poolOutDim h kh strideH
      wOut = poolOutDim w kw strideW
      rows = hOut * wOut
      kTot = kh * kw
  in if rows == 0 || c == 0 || kTot == 0
       then zeroGrid2D name [inBuf, outBuf] rows c (\[_, o] => o)
       else grid2D name [inBuf, outBuf] rows c $ \[pX, pOut], r1, r2, pos, ch, ldC => do
         [cW, cC, cSH, cSW] <- rootDims [w, c, strideH, strideW]
         (oy, ox) <- divModConst r1 pos wOut
         by <- emitAlu AluMul i64T r1 [oy, cSH]
         bx <- emitAlu AluMul i64T r1 [ox, cSW]
         rRed <- freshRgn
         pK <- reductionIndex rRed
         (ky, kx) <- divModConst rRed pK.counter kw
         iy <- emitAlu AluAdd i64T rRed [by, ky]
         ix <- emitAlu AluAdd i64T rRed [bx, kx]
         val <- loadValue TF32 rRed pX !(rowIndex rRed !(rowIndex rRed iy cW ix) cC ch)
         n <- extent kTot rootId
         (acc, rgn) <- case kind of
           PoolMax => emitReduce fpContractStrict AcMax {ok = ReduceFMax} r2 n !(floatValue TF32 f64NegInfBits r2) rRed pK [val.ref] val
           PoolAvg => emitReduce fpContractStrict AcAdd {ok = ReduceFAdd} r2 n !(floatValue TF32 f64PosZeroBits r2) rRed pK [val.ref] val
         outVal <- case kind of
           PoolMax => pure acc.ref
           PoolAvg => emitAlu AluFDiv TF32 r2 [acc.ref, !(emitFloatBits TF32 (natToF64Bits kTot) r2)]
         st <- emitStore r2 pOut !(rowIndex r2 pos ldC ch) outVal
         pure ([by, bx], [acc.ref, st], [rgn])

export
pixelShuffleBiasConcatGraph : (name : String) -> (h, w, sh, sw, cout, cskip : Nat) -> FnGraph
pixelShuffleBiasConcatGraph name h w sh sw cout cskip =
  let outW = w * sw
      rows = (h * sh) * outW
      shSw = sh * sw
  in emitSubPixelWithSkip name [inBuf, inBuf] rows cout cskip sh sw $ \r1, r2, [pX, pB], pos => do
       (inPix, subPix) <- subPixelCoords r1 pos w outW sh sw
       slotBase <- rowIndex r1 inPix !(rootNat shSw) subPix
       cCout <- rootNat cout
       pure ([slotBase], \ch => do
         xv <- emitLoad TF32 r2 pX !(rowIndex r2 slotBase cCout ch)
         bv <- emitLoad TF32 r2 pB ch
         pure (!(emitAlu AluFAdd TF32 r2 [xv, bv]), [xv, bv], []))

export
crop2dBiasActGraph : (name : String) ->
                     (h, w, c, cropTop, cropBottom, cropLeft, cropRight : Nat) ->
                     Activation -> FnGraph
crop2dBiasActGraph name h w c cropTop cropBottom cropLeft cropRight act =
  let hOut : Nat = cropDim h cropTop cropBottom
      wOut : Nat = cropDim w cropLeft cropRight
      rows : Nat = hOut * wOut
  in if rows == 0 || c == 0
       then zeroGrid2D name [inBuf, inBuf, outBuf] rows c (\[_, _, o] => o)
       else grid2D name [inBuf, inBuf, outBuf] rows c $
         \[pX, pB, pOut], r1, r2, pos, ch, ldC => do
           [cW, cC, cTop, cLeft] <- rootDims [w, c, cropTop, cropLeft]
           (oy, ox) <- divModConst r1 pos wOut
           inPos <- rowIndex r1 !(emitAlu AluAdd i64T r1 [oy, cTop]) cW !(emitAlu AluAdd i64T r1 [ox, cLeft])
           xv <- emitLoad TF32 r2 pX !(rowIndex r2 inPos cC ch)
           bv <- emitLoad TF32 r2 pB ch
           st <- emitStore r2 pOut !(rowIndex r2 pos ldC ch) !(applyAct act r2 !(emitAlu AluFAdd TF32 r2 [xv, bv]))
           pure ([inPos], [xv, bv, st], [])

export
directConv2dCropBiasActGraph :
  (name : String) ->
  (h, w, cin, cout, kh, kw, padH, padW, strideH, strideW : Nat) ->
  (cropTop, cropBottom, cropLeft, cropRight : Nat) ->
  Activation -> FnGraph
directConv2dCropBiasActGraph name h w cin cout kh kw padH padW strideH strideW cropTop cropBottom cropLeft cropRight act =
  let hConv : Nat = im2colOutDim h kh padH strideH
      wConv : Nat = im2colOutDim w kw padW strideW
      hOut  : Nat = cropDim hConv cropTop cropBottom
      wOut  : Nat = cropDim wConv cropLeft cropRight
      rows  : Nat = hOut * wOut
      kTot  : Nat = kh * kw * cin
  in if rows == 0 || cout == 0 || kTot == 0 || h == 0 || w == 0 || cin == 0
       then zeroGrid2D name [inBuf, inBuf, inBuf, outBuf] rows cout (\[_, _, _, o] => o)
       else grid2D name [inBuf, inBuf, inBuf, outBuf] rows cout $
         \[pX, pW, pB, pOut], r1, r2, pos, oc, ldC => do
           [cW, cCin, cCout] <- rootDims [w, cin, cout]
           (oy, ox) <- divModConst r1 pos wOut
           rRed <- freshRgn
           pK <- reductionIndex rRed
           (spatial, ic) <- divModConst rRed pK.counter cin
           (ky, kx) <- divModConst rRed spatial kw
           (ok, iy, ix) <- checkedCoord2D rRed h w padH padW strideH strideW cropTop cropLeft oy ox ky kx
           (rawV, xv) <- loadPadded rRed ok pX !(rowIndex rRed !(rowIndex rRed iy cW ix) cCin ic)
           wv <- emitLoad TF32 rRed pW !(rowIndex rRed pK.counter cCout oc)
           prod <- aluValue AluFMul TF32 rRed [xv, wv]
           n <- extent kTot rootId
           seed <- floatValue TF32 f64PosZeroBits r2
           (acc, rgn) <- emitReduce fpContractStrict AcAdd {ok = ReduceFAdd} r2 n seed rRed pK [rawV, wv] prod
           bv <- emitLoad TF32 r2 pB oc
           val <- applyAct act r2 !(emitAlu AluFAdd TF32 r2 [acc.ref, bv])
           st <- emitStore r2 pOut !(rowIndex r2 pos ldC oc) val
           pure ([], [bv, acc.ref, st], [rgn])

export
directConv2dBiasActGraph :
  (name : String) ->
  (h, w, cin, cout, kh, kw, padH, padW, strideH, strideW : Nat) ->
  Activation -> FnGraph
directConv2dBiasActGraph name h w cin cout kh kw padH padW strideH strideW act =
  directConv2dCropBiasActGraph name h w cin cout kh kw padH padW strideH strideW 0 0 0 0 act

export
directConvTranspose2dBiasConcatGraph :
  (name : String) -> (h, w, sh, sw, cin, cout, cskip : Nat) -> FnGraph
directConvTranspose2dBiasConcatGraph name h w sh sw cin cout cskip =
  let outW  = w * sw
      rows  = (h * sh) * outW
      colsS = sh * sw * cout
  in if cskip == 0 && cin == 0
       then zeroGrid2D name [inBuf, inBuf, inBuf, outBuf] rows cout (\[_, _, _, o] => o)
       else emitSubPixelWithSkip name [inBuf, inBuf, inBuf] rows cout cskip sh sw $ \r1, r2, [pX, pW, pB], pos => do
         (inPix, subPix) <- subPixelCoords r1 pos w outW sh sw
         [cCin, cCout] <- rootDims [cin, cout]
         inBase <- emitAlu AluMul i64T r1 [inPix, cCin]
         subOff <- emitAlu AluMul i64T r1 [subPix, cCout]
         cCinExt <- extent cin rootId
         cColsS <- rootNat colsS
         pure ([inBase, subOff], \ch => do
           (bv, acc, val, rgn) <- projectChannel r2 cCinExt pX pW pB inBase subOff cColsS ch
           pure (val, [bv, acc], [rgn]))
