-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris CPU reference forward pass for the ETH Zurich 51-layer Swiss
||| Neural Relief Shading U-Net (`ML.UNet`).
|||
||| All operators run over flat row-major `channels_last` (`[H, W, C]`) arrays
||| using first-order linear array (`LArray`) loops with zero-copy `freeze`,
||| erased in-bounds proofs, and strict left-to-right GEMM summation order,
||| serving as the independent CPU reference for Apple Metal / GPU verification.
module ML.UNet.Reference

import Array
import Data.List
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality
import ML.Safetensors
import ML.UNet
import Linear.Notation

%default total

------------------------------------------------------------------------------
-- Erased indexing lemmas and tail-recursive ST loops
------------------------------------------------------------------------------

0 inGrid : {a, b : Nat} -> LT i a -> LT j b -> LT (i * b + j) (a * b)
inGrid {i} {a} {j} {b} ltI ltJ =
  transitive
    (rewrite plusSuccRightSucc (i * b) j in
      transitive (plusLteMonotoneLeft (i * b) (S j) b ltJ)
                 (rewrite plusCommutative (i * b) b in reflexive))
    (multLteMonotoneLeft (S i) a b ltI)

0 inDouble : {n : Nat} -> LT i n -> LT d 2 -> LT (2 * i + d) (2 * n)
inDouble {i} {n} {d} ltI ltD =
  rewrite multCommutative 2 i in
  rewrite multCommutative 2 n in
  inGrid ltI ltD

0 inSumLeft : {a, b : Nat} -> LT i a -> LT i (a + b)
inSumLeft {a} {b} ltI = transitive ltI (lteAddRight a)

0 inSumRight : {a, b : Nat} -> LT j b -> LT (a + j) (a + b)
inSumRight {a} {j} {b} ltJ =
  rewrite plusSuccRightSucc a j in plusLteMonotoneLeft a (S j) b ltJ

0 plusLteCancelRight : {a, b : Nat} -> (c : Nat) -> LTE (a + c) (b + c) -> LTE a b
plusLteCancelRight Z prf =
  rewrite sym (plusZeroRightNeutral a) in
  rewrite sym (plusZeroRightNeutral b) in prf
plusLteCancelRight (S c) prf =
  let 0 prf' : LTE (S (a + c)) (S (b + c))
      prf' = rewrite plusSuccRightSucc a c in rewrite plusSuccRightSucc b c in prf
  in plusLteCancelRight c (fromLteSucc prf')

0 strideHeadLt : {idx, left, stride, bound, rem : Nat} ->
                 LT rem stride ->
                 LTE (idx + S left * stride) (bound + rem) ->
                 LT idx bound
strideHeadLt {idx} {left} {stride} {bound} {rem} ltRem fits =
  let 0 step1 : LTE (S idx + rem) (idx + stride)
      step1 = rewrite plusSuccRightSucc idx rem in plusLteMonotoneLeft idx (S rem) stride ltRem
      0 step2 : LTE (idx + stride) (idx + (stride + left * stride))
      step2 = plusLteMonotoneLeft idx stride (stride + left * stride) (lteAddRight stride)
      0 combined : LTE (S idx + rem) (bound + rem)
      combined = transitive step1 (transitive step2 fits)
  in plusLteCancelRight rem combined

0 strideTailLte : {idx, left, stride, bound : Nat} ->
                  LTE (idx + S left * stride) bound ->
                  LTE ((idx + stride) + left * stride) bound
strideTailLte {idx} {left} {stride} fits =
  rewrite sym (plusAssociative idx stride (left * stride)) in fits

0 unitHeadLt : {idx, left, bound : Nat} -> LTE (idx + S left) bound -> LT idx bound
unitHeadLt {idx} {left} fits =
  let 0 step : LTE (S idx) (idx + S left)
      step = rewrite sym (plusSuccRightSucc idx left) in lteAddRight (S idx)
  in transitive step fits

0 unitTailLte : {idx, left, bound : Nat} -> LTE (idx + S left) bound -> LTE (S idx + left) bound
unitTailLte {idx} {left} fits =
  rewrite plusSuccRightSucc idx left in fits

0 commLte : {a, b : Nat} -> LTE (a + b) (b + a)
commLte {a} {b} = rewrite plusCommutative a b in reflexive

0 initUnitLte : {a, b : Nat} -> LT i a -> LTE (i * b + b) (a * b)
initUnitLte {i} {a} {b} ltI =
  rewrite plusCommutative (i * b) b in multLteMonotoneLeft (S i) a b ltI

0 initStrideLte : {kPos, cin, cout, co : Nat} ->
                  LT kPos 9 ->
                  LTE ((kPos * cin * cout + co) + cin * cout) (9 * cin * cout + co)
initStrideLte {kPos} {cin} {cout} {co} ltKPos =
  let 0 lhsEq : (((kPos * cin * cout + co) + cin * cout) = ((S kPos * cin) * cout + co))
      lhsEq =
        trans (sym (plusAssociative (kPos * cin * cout) co (cin * cout)))
          (trans (cong (kPos * cin * cout +) (plusCommutative co (cin * cout)))
            (trans (plusAssociative (kPos * cin * cout) (cin * cout) co)
              (cong (+ co)
                (trans (plusCommutative (kPos * cin * cout) (cin * cout))
                  (sym (multDistributesOverPlusLeft cin (kPos * cin) cout))))))
      0 scaled : LTE ((S kPos * cin) * cout) ((9 * cin) * cout)
      scaled = multLteMonotoneLeft (S kPos * cin) (9 * cin) cout
                 (multLteMonotoneLeft (S kPos) 9 cin ltKPos)
  in rewrite lhsEq in plusLteMonotoneRight co ((S kPos * cin) * cout) ((9 * cin) * cout) scaled

0 inCrop : {h, crop : Nat} -> LTE (2 * crop) h -> LT oy (minus h (2 * crop)) -> LT (oy + crop) h
inCrop {h} {crop} {oy} fits ltOy =
  let 0 step1 : LTE (S (oy + crop)) (S (oy + (crop + (crop + 0))))
      step1 = LTESucc (plusLteMonotoneLeft oy crop (crop + (crop + 0)) (lteAddRight crop))
      0 step2 : LTE (S oy + (crop + (crop + 0))) (minus h (crop + (crop + 0)) + (crop + (crop + 0)))
      step2 = plusLteMonotoneRight (crop + (crop + 0)) (S oy) (minus h (crop + (crop + 0))) ltOy
      0 step3 : LTE (minus h (crop + (crop + 0)) + (crop + (crop + 0))) h
      step3 = rewrite plusMinusLte (crop + (crop + 0)) h fits in reflexive
  in transitive step1 (transitive step2 step3)

||| Erased-proof bounded natural index.
data InBound : Nat -> Type where
  MkInBound : (idx : Nat) -> (0 ok : LT idx bound) -> InBound bound

neighborCoord : (pos, k, bound : Nat) -> Maybe (InBound bound)
neighborCoord pos k bound = case pos + k of
  Z => Nothing
  S prev => case isLT prev bound of
    Yes lt => Just (MkInBound prev lt)
    No  _  => Nothing

vget : Vector n Double -> (i : Nat) -> (0 _ : LT i n) -> Double
vget v i ok = index1 v (natToFinLT i {prf = ok})

wput : (1 _ : LArray [<n] Double) -> (i : Nat) -> (0 _ : LT i n) -> Double -> LArray [<n] Double
wput arr i ok val = LArray.write1 arr (natToFinLT i {prf = ok}) val

relu : Double -> Double
relu x = if x > 0.0 then x else 0.0

clamp01 : Double -> Double
clamp01 x = if x < 0.0 then 0.0 else if x > 1.0 then 1.0 else x

max2 : Double -> Double -> Double
max2 a b = if b > a then b else a

max4 : Double -> Double -> Double -> Double -> Double
max4 a b c d = max2 (max2 a b) (max2 c d)

------------------------------------------------------------------------------
-- Core primitive operators (first-order linear-array CPU reference oracle)
------------------------------------------------------------------------------

-- Zero-multiply strided inner dot product:
-- `inIdx` steps by +1, `kIdx` steps by +cout (zero BigInt multiplies per MAC!).
conv3x3DotStrided :
  {inLen, kLen : Nat} ->
  (cout : Nat) ->
  Vector inLen Double -> Vector kLen Double ->
  (co : Nat) -> (0 _ : LT co cout) ->
  (inIdx, kIdx, left : Nat) ->
  (0 _ : LTE (inIdx + left) inLen) ->
  (0 _ : LTE (kIdx + left * cout) (kLen + co)) ->
  Double -> Double
conv3x3DotStrided _ _ _ _ _ _ _ Z _ _ acc = acc
conv3x3DotStrided cout input kernel co ltCo inIdx kIdx (S left) inFits kFits acc =
  let xVal = vget input inIdx (unitHeadLt inFits)
      wVal = vget kernel kIdx (strideHeadLt ltCo kFits)
  in conv3x3DotStrided cout input kernel co ltCo
       (S inIdx) (kIdx + cout) left (unitTailLte inFits) (strideTailLte kFits)
       (acc + xVal * wVal)

conv3x3Tap :
  {h, w : Nat} ->
  (cin, cout : Nat) ->
  Vector (h * w * cin) Double -> Vector (9 * cin * cout) Double ->
  (iy : Nat) -> (0 _ : LT iy h) ->
  (mx : Maybe (InBound w)) ->
  (kPos : Nat) -> (0 _ : LT kPos 9) ->
  (co : Nat) -> (0 _ : LT co cout) ->
  Double -> Double
conv3x3Tap _ _ _ _ _ _ Nothing _ _ _ _ acc = acc
conv3x3Tap cin cout input kernel iy ltIy (Just (MkInBound ix ltIx)) kPos ltKPos co ltCo acc =
  let 0 ltPix : LT (iy * w + ix) (h * w) = inGrid ltIy ltIx
  in conv3x3DotStrided cout input kernel co ltCo
       ((iy * w + ix) * cin) (kPos * cin * cout + co) cin
       (initUnitLte ltPix) (initStrideLte ltKPos) acc

conv3x3Row3 :
  {h, w : Nat} ->
  (cin, cout : Nat) ->
  Vector (h * w * cin) Double -> Vector (9 * cin * cout) Double ->
  (my : Maybe (InBound h)) ->
  (mx0 : Maybe (InBound w)) -> (x : Nat) -> (0 _ : LT x w) -> (mx2 : Maybe (InBound w)) ->
  (k0 : Nat) -> (0 _ : LT k0 9) ->
  (k1 : Nat) -> (0 _ : LT k1 9) ->
  (k2 : Nat) -> (0 _ : LT k2 9) ->
  (co : Nat) -> (0 _ : LT co cout) ->
  Double -> Double
conv3x3Row3 _ _ _ _ Nothing _ _ _ _ _ _ _ _ _ _ _ _ acc = acc
conv3x3Row3 cin cout input kernel (Just (MkInBound iy ltIy)) mx0 x ltX mx2 k0 lt0 k1 lt1 k2 lt2 co ltCo acc =
  let a1 = conv3x3Tap cin cout input kernel iy ltIy mx0 k0 lt0 co ltCo acc
      a2 = conv3x3Tap cin cout input kernel iy ltIy (Just (MkInBound x ltX)) k1 lt1 co ltCo a1
  in conv3x3Tap cin cout input kernel iy ltIy mx2 k2 lt2 co ltCo a2

conv3x3LoopCo :
  (h, w, cin, cout : Nat) ->
  Vector (h * w * cin) Double -> Vector (9 * cin * cout) Double -> Vector cout Double ->
  (my0 : Maybe (InBound h)) -> (y : Nat) -> (0 _ : LT y h) -> (my2 : Maybe (InBound h)) ->
  (mx0 : Maybe (InBound w)) -> (x : Nat) -> (0 _ : LT x w) -> (mx2 : Maybe (InBound w)) ->
  (0 _ : LT (y * w + x) (h * w)) ->
  (outBase : Nat) -> (0 _ : LTE (outBase + cout) (h * w * cout)) ->
  (co, left : Nat) -> (0 _ : co + left = cout) ->
  (1 _ : LArray [<h * w * cout] Double) -> LArray [<h * w * cout] Double
conv3x3LoopCo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z _ out = out
conv3x3LoopCo h w cin cout input kernel bias my0 y ltY my2 mx0 x ltX mx2 ltPix outBase outFits co (S left) fits out =
  let 0 next = trans (plusSuccRightSucc co left) fits
      0 ltCo : LT co cout = replace {p = LTE (S co)} next (lteAddRight (S co))
      0 lt0 : LT 0 9 = lteAddRight {m = 8} 1
      0 lt1 : LT 1 9 = lteAddRight {m = 7} 2
      0 lt2 : LT 2 9 = lteAddRight {m = 6} 3
      0 lt3 : LT 3 9 = lteAddRight {m = 5} 4
      0 lt4 : LT 4 9 = lteAddRight {m = 4} 5
      0 lt5 : LT 5 9 = lteAddRight {m = 3} 6
      0 lt6 : LT 6 9 = lteAddRight {m = 2} 7
      0 lt7 : LT 7 9 = lteAddRight {m = 1} 8
      0 lt8 : LT 8 9 = reflexive
      a1 = conv3x3Row3 cin cout input kernel my0 mx0 x ltX mx2 0 lt0 1 lt1 2 lt2 co ltCo 0.0
      a2 = conv3x3Row3 cin cout input kernel (Just (MkInBound y ltY)) mx0 x ltX mx2 3 lt3 4 lt4 5 lt5 co ltCo a1
      acc = conv3x3Row3 cin cout input kernel my2 mx0 x ltX mx2 6 lt6 7 lt7 8 lt8 co ltCo a2
      b = vget bias co ltCo
      0 ltOut : LT (outBase + co) (h * w * cout)
      ltOut = transitive (rewrite plusSuccRightSucc outBase co in plusLteMonotoneLeft outBase (S co) cout ltCo) outFits
  in conv3x3LoopCo h w cin cout input kernel bias my0 y ltY my2 mx0 x ltX mx2 ltPix outBase outFits (S co) left next
       (wput out (outBase + co) ltOut (relu (acc + b)))

conv3x3LoopX :
  (h, w, cin, cout : Nat) ->
  Vector (h * w * cin) Double -> Vector (9 * cin * cout) Double -> Vector cout Double ->
  (my0 : Maybe (InBound h)) -> (y : Nat) -> (0 _ : LT y h) -> (my2 : Maybe (InBound h)) ->
  (x, left : Nat) -> (0 _ : x + left = w) ->
  (1 _ : LArray [<h * w * cout] Double) -> LArray [<h * w * cout] Double
conv3x3LoopX _ _ _ _ _ _ _ _ _ _ _ _ Z _ out = out
conv3x3LoopX h w cin cout input kernel bias my0 y ltY my2 x (S left) fits out =
  let 0 next = trans (plusSuccRightSucc x left) fits
      0 ltX : LT x w = replace {p = LTE (S x)} next (lteAddRight (S x))
      mx0 = neighborCoord x 0 w
      mx2 = neighborCoord x 2 w
      0 ltPix : LT (y * w + x) (h * w) = inGrid ltY ltX
  in conv3x3LoopX h w cin cout input kernel bias my0 y ltY my2 (S x) left next
       (conv3x3LoopCo h w cin cout input kernel bias my0 y ltY my2 mx0 x ltX mx2 ltPix
          ((y * w + x) * cout) (initUnitLte ltPix) 0 cout Refl out)

conv3x3LoopY :
  (h, w, cin, cout : Nat) ->
  Vector (h * w * cin) Double -> Vector (9 * cin * cout) Double -> Vector cout Double ->
  (y, left : Nat) -> (0 _ : y + left = h) ->
  (1 _ : LArray [<h * w * cout] Double) -> LArray [<h * w * cout] Double
conv3x3LoopY _ _ _ _ _ _ _ _ Z _ out = out
conv3x3LoopY h w cin cout input kernel bias y (S left) fits out =
  let 0 next = trans (plusSuccRightSucc y left) fits
      0 ltY : LT y h = replace {p = LTE (S y)} next (lteAddRight (S y))
      my0 = neighborCoord y 0 h
      my2 = neighborCoord y 2 h
      out' = conv3x3LoopX h w cin cout input kernel bias my0 y ltY my2 0 w Refl out
  in conv3x3LoopY h w cin cout input kernel bias (S y) left next out'

||| 3x3 same-padded stride-1 convolution followed by bias addition and ReLU.
|||
||| - `input`  has layout `[h, w, cin]`.
||| - `kernel` has GEMM layout `[9 * cin, cout]` with row
|||   `col = (ky * 3 + kx) * cin + ci` and column `co`.
||| - `bias`   has layout `[cout]`.
||| - Output   has layout `[h, w, cout]`.
export
conv2d3x3SameRelu :
  (h, w, cin, cout : Nat) ->
  (input  : Vector (h * w * cin) Double) ->
  (kernel : Vector (9 * cin * cout) Double) ->
  (bias   : Vector cout Double) ->
  Vector (h * w * cout) Double
conv2d3x3SameRelu h w cin cout input kernel bias =
  unrestricted $ withArray [<h * w * cout] 0.0 $ \out =>
    freeze (conv3x3LoopY h w cin cout input kernel bias 0 h Refl out)

conv1x1LoopCo :
  {h, w : Nat} ->
  (cin, cout : Nat) ->
  Vector (h * w * cin) Double -> Vector (cin * cout) Double -> Vector cout Double ->
  (pix : Nat) -> (0 _ : LT pix (h * w)) ->
  (co, left : Nat) -> (0 _ : co + left = cout) ->
  (1 _ : LArray [<h * w * cout] Double) -> LArray [<h * w * cout] Double
conv1x1LoopCo _ _ _ _ _ _ _ _ Z _ out = out
conv1x1LoopCo cin cout input kernel bias pix ltPix co (S left) fits out =
  let 0 next = trans (plusSuccRightSucc co left) fits
      0 ltCo : LT co cout = replace {p = LTE (S co)} next (lteAddRight (S co))
      acc = conv3x3DotStrided cout input kernel co ltCo (pix * cin) co cin (initUnitLte ltPix) commLte 0.0
      b   = vget bias co ltCo
  in conv1x1LoopCo cin cout input kernel bias pix ltPix (S co) left next
       (wput out (pix * cout + co) (inGrid ltPix ltCo) (relu (acc + b)))

conv1x1LoopPix :
  {h, w : Nat} ->
  (cin, cout : Nat) ->
  Vector (h * w * cin) Double -> Vector (cin * cout) Double -> Vector cout Double ->
  (pix, left : Nat) -> (0 _ : pix + left = h * w) ->
  (1 _ : LArray [<h * w * cout] Double) -> LArray [<h * w * cout] Double
conv1x1LoopPix _ _ _ _ _ _ Z _ out = out
conv1x1LoopPix {h} {w} cin cout input kernel bias pix (S left) fits out =
  let 0 next = trans (plusSuccRightSucc pix left) fits
      0 ltPix : LT pix (h * w) = replace {p = LTE (S pix)} next (lteAddRight (S pix))
      out' = conv1x1LoopCo cin cout input kernel bias pix ltPix 0 cout Refl out
  in conv1x1LoopPix cin cout input kernel bias (S pix) left next out'

||| 1x1 stride-1 convolution followed by bias addition and ReLU.
|||
||| - `input`  has layout `[h, w, cin]`.
||| - `kernel` has GEMM layout `[cin, cout]`.
||| - `bias`   has layout `[cout]`.
||| - Output   has layout `[h, w, cout]`.
export
conv2d1x1Relu :
  (h, w, cin, cout : Nat) ->
  (input  : Vector (h * w * cin) Double) ->
  (kernel : Vector (cin * cout) Double) ->
  (bias   : Vector cout Double) ->
  Vector (h * w * cout) Double
conv2d1x1Relu h w cin cout input kernel bias =
  unrestricted $ withArray [<h * w * cout] 0.0 $ \out =>
    freeze (conv1x1LoopPix {h} {w} cin cout input kernel bias 0 (h * w) Refl out)

maxPoolLoopCh :
  (oh, ow, c : Nat) ->
  Vector ((2 * oh) * (2 * ow) * c) Double ->
  (oy, ox : Nat) ->
  (0 _ : LT ((2 * oy + 0) * (2 * ow) + (2 * ox + 0)) ((2 * oh) * (2 * ow))) ->
  (0 _ : LT ((2 * oy + 0) * (2 * ow) + (2 * ox + 1)) ((2 * oh) * (2 * ow))) ->
  (0 _ : LT ((2 * oy + 1) * (2 * ow) + (2 * ox + 0)) ((2 * oh) * (2 * ow))) ->
  (0 _ : LT ((2 * oy + 1) * (2 * ow) + (2 * ox + 1)) ((2 * oh) * (2 * ow))) ->
  (0 _ : LT (oy * ow + ox) (oh * ow)) ->
  (ch, left : Nat) -> (0 _ : ch + left = c) ->
  (1 _ : LArray [<oh * ow * c] Double) -> LArray [<oh * ow * c] Double
maxPoolLoopCh _ _ _ _ _ _ _ _ _ _ _ _ Z _ out = out
maxPoolLoopCh oh ow c input oy ox ltP00 ltP01 ltP10 ltP11 ltOP ch (S left) fits out =
  let 0 next = trans (plusSuccRightSucc ch left) fits
      0 ltCh : LT ch c = replace {p = LTE (S ch)} next (lteAddRight (S ch))
      v00 = vget input (((2 * oy + 0) * (2 * ow) + (2 * ox + 0)) * c + ch) (inGrid ltP00 ltCh)
      v01 = vget input (((2 * oy + 0) * (2 * ow) + (2 * ox + 1)) * c + ch) (inGrid ltP01 ltCh)
      v10 = vget input (((2 * oy + 1) * (2 * ow) + (2 * ox + 0)) * c + ch) (inGrid ltP10 ltCh)
      v11 = vget input (((2 * oy + 1) * (2 * ow) + (2 * ox + 1)) * c + ch) (inGrid ltP11 ltCh)
      out' = wput out ((oy * ow + ox) * c + ch) (inGrid ltOP ltCh) (max4 v00 v01 v10 v11)
  in maxPoolLoopCh oh ow c input oy ox ltP00 ltP01 ltP10 ltP11 ltOP (S ch) left next out'

maxPoolLoopX :
  (oh, ow, c : Nat) ->
  Vector ((2 * oh) * (2 * ow) * c) Double ->
  (oy : Nat) -> (0 _ : LT oy oh) ->
  (ox, left : Nat) -> (0 _ : ox + left = ow) ->
  (1 _ : LArray [<oh * ow * c] Double) -> LArray [<oh * ow * c] Double
maxPoolLoopX _ _ _ _ _ _ _ Z _ out = out
maxPoolLoopX oh ow c input oy ltOy ox (S left) fits out =
  let 0 next = trans (plusSuccRightSucc ox left) fits
      0 ltOx : LT ox ow = replace {p = LTE (S ox)} next (lteAddRight (S ox))
      0 lt0 : LT 0 2 = LTESucc LTEZero
      0 lt1 : LT 1 2 = LTESucc (LTESucc LTEZero)
      0 ltY0 : LT (2 * oy + 0) (2 * oh) = inDouble ltOy lt0
      0 ltY1 : LT (2 * oy + 1) (2 * oh) = inDouble ltOy lt1
      0 ltX0 : LT (2 * ox + 0) (2 * ow) = inDouble ltOx lt0
      0 ltX1 : LT (2 * ox + 1) (2 * ow) = inDouble ltOx lt1
      out' = maxPoolLoopCh oh ow c input oy ox
               (inGrid ltY0 ltX0) (inGrid ltY0 ltX1)
               (inGrid ltY1 ltX0) (inGrid ltY1 ltX1)
               (inGrid ltOy ltOx) 0 c Refl out
  in maxPoolLoopX oh ow c input oy ltOy (S ox) left next out'

maxPoolLoopY :
  (oh, ow, c : Nat) ->
  Vector ((2 * oh) * (2 * ow) * c) Double ->
  (oy, left : Nat) -> (0 _ : oy + left = oh) ->
  (1 _ : LArray [<oh * ow * c] Double) -> LArray [<oh * ow * c] Double
maxPoolLoopY _ _ _ _ _ Z _ out = out
maxPoolLoopY oh ow c input oy (S left) fits out =
  let 0 next = trans (plusSuccRightSucc oy left) fits
      0 ltOy : LT oy oh = replace {p = LTE (S oy)} next (lteAddRight (S oy))
      out' = maxPoolLoopX oh ow c input oy ltOy 0 ow Refl out
  in maxPoolLoopY oh ow c input (S oy) left next out'

||| 2x2 stride-2 max pooling: `[2*oh, 2*ow, c] -> [oh, ow, c]`.
export
maxPool2x2 :
  (oh, ow, c : Nat) ->
  (input : Vector ((2 * oh) * (2 * ow) * c) Double) ->
  Vector (oh * ow * c) Double
maxPool2x2 oh ow c input =
  unrestricted $ withArray [<oh * ow * c] 0.0 $ \out =>
    freeze (maxPoolLoopY oh ow c input 0 oh Refl out)

convTransLoopCo :
  {ih, iw : Nat} ->
  (cin, cout, cskip : Nat) ->
  Vector (ih * iw * cin) Double -> Vector (cin * (4 * cout)) Double -> Vector cout Double ->
  (inPix : Nat) -> (0 _ : LT inPix (ih * iw)) ->
  (outPix : Nat) -> (0 _ : LT outPix ((2 * ih) * (2 * iw))) ->
  (quad : Nat) -> (0 _ : LT quad 4) ->
  (co, left : Nat) -> (0 _ : co + left = cout) ->
  (1 _ : LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double) ->
  LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double
convTransLoopCo _ _ _ _ _ _ _ _ _ _ _ _ _ Z _ out = out
convTransLoopCo cin cout cskip input kernel bias inPix ltInPix outPix ltOutPix quad ltQuad co (S left) fits out =
  let 0 next = trans (plusSuccRightSucc co left) fits
      0 ltCo : LT co cout = replace {p = LTE (S co)} next (lteAddRight (S co))
      0 ltSlot : LT (quad * cout + co) (4 * cout) = inGrid ltQuad ltCo
      acc = conv3x3DotStrided (4 * cout) input kernel (quad * cout + co) ltSlot
              (inPix * cin) (quad * cout + co) cin (initUnitLte ltInPix) commLte 0.0
      b   = vget bias co ltCo
  in convTransLoopCo cin cout cskip input kernel bias inPix ltInPix outPix ltOutPix quad ltQuad (S co) left next
       (wput out (outPix * (cout + cskip) + co) (inGrid ltOutPix (inSumLeft {b = cskip} ltCo)) (acc + b))

convTransLoopSkip :
  {ih, iw : Nat} ->
  (cout, cskip : Nat) ->
  Vector ((2 * ih) * (2 * iw) * cskip) Double ->
  (outPix : Nat) -> (0 _ : LT outPix ((2 * ih) * (2 * iw))) ->
  (cs, left : Nat) -> (0 _ : cs + left = cskip) ->
  (1 _ : LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double) ->
  LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double
convTransLoopSkip _ _ _ _ _ _ Z _ out = out
convTransLoopSkip cout cskip skip outPix ltOutPix cs (S left) fits out =
  let 0 next = trans (plusSuccRightSucc cs left) fits
      0 ltCs : LT cs cskip = replace {p = LTE (S cs)} next (lteAddRight (S cs))
      sv   = vget skip (outPix * cskip + cs) (inGrid ltOutPix ltCs)
      out' = wput out (outPix * (cout + cskip) + (cout + cs)) (inGrid ltOutPix (inSumRight {a = cout} ltCs)) sv
  in convTransLoopSkip cout cskip skip outPix ltOutPix (S cs) left next out'

convTransQuad :
  (ih, iw, cin, cout, cskip : Nat) ->
  Vector (ih * iw * cin) Double -> Vector (cin * (4 * cout)) Double ->
  Vector cout Double -> Vector ((2 * ih) * (2 * iw) * cskip) Double ->
  (iy, ix : Nat) -> (0 _ : LT iy ih) -> (0 _ : LT ix iw) ->
  (dy, dx : Nat) -> (0 _ : LT dy 2) -> (0 _ : LT dx 2) ->
  (1 _ : LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double) ->
  LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double
convTransQuad ih iw cin cout cskip input kernel bias skip iy ix ltIy ltIx dy dx ltDy ltDx out =
  let 0 ltInPix : LT (iy * iw + ix) (ih * iw) = inGrid ltIy ltIx
      0 ltOy : LT (2 * iy + dy) (2 * ih) = inDouble ltIy ltDy
      0 ltOx : LT (2 * ix + dx) (2 * iw) = inDouble ltIx ltDx
      0 ltOutPix : LT ((2 * iy + dy) * (2 * iw) + (2 * ix + dx)) ((2 * ih) * (2 * iw)) = inGrid ltOy ltOx
      0 ltQuad : LT (dy * 2 + dx) 4 = inGrid ltDy ltDx
      out1 = convTransLoopCo {ih} {iw} cin cout cskip input kernel bias (iy * iw + ix) ltInPix
               ((2 * iy + dy) * (2 * iw) + (2 * ix + dx)) ltOutPix (dy * 2 + dx) ltQuad 0 cout Refl out
  in convTransLoopSkip {ih} {iw} cout cskip skip ((2 * iy + dy) * (2 * iw) + (2 * ix + dx)) ltOutPix 0 cskip Refl out1

convTransLoopX :
  (ih, iw, cin, cout, cskip : Nat) ->
  Vector (ih * iw * cin) Double -> Vector (cin * (4 * cout)) Double ->
  Vector cout Double -> Vector ((2 * ih) * (2 * iw) * cskip) Double ->
  (iy : Nat) -> (0 _ : LT iy ih) ->
  (ix, left : Nat) -> (0 _ : ix + left = iw) ->
  (1 _ : LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double) ->
  LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double
convTransLoopX _ _ _ _ _ _ _ _ _ _ _ _ Z _ out = out
convTransLoopX ih iw cin cout cskip input kernel bias skip iy ltIy ix (S left) fits out =
  let 0 next = trans (plusSuccRightSucc ix left) fits
      0 ltIx : LT ix iw = replace {p = LTE (S ix)} next (lteAddRight (S ix))
      0 lt0 : LT 0 2 = LTESucc LTEZero
      0 lt1 : LT 1 2 = LTESucc (LTESucc LTEZero)
      out1 = convTransQuad ih iw cin cout cskip input kernel bias skip iy ix ltIy ltIx 0 0 lt0 lt0 out
      out2 = convTransQuad ih iw cin cout cskip input kernel bias skip iy ix ltIy ltIx 0 1 lt0 lt1 out1
      out3 = convTransQuad ih iw cin cout cskip input kernel bias skip iy ix ltIy ltIx 1 0 lt1 lt0 out2
      out4 = convTransQuad ih iw cin cout cskip input kernel bias skip iy ix ltIy ltIx 1 1 lt1 lt1 out3
  in convTransLoopX ih iw cin cout cskip input kernel bias skip iy ltIy (S ix) left next out4

convTransLoopY :
  (ih, iw, cin, cout, cskip : Nat) ->
  Vector (ih * iw * cin) Double -> Vector (cin * (4 * cout)) Double ->
  Vector cout Double -> Vector ((2 * ih) * (2 * iw) * cskip) Double ->
  (iy, left : Nat) -> (0 _ : iy + left = ih) ->
  (1 _ : LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double) ->
  LArray [<(2 * ih) * (2 * iw) * (cout + cskip)] Double
convTransLoopY _ _ _ _ _ _ _ _ _ _ Z _ out = out
convTransLoopY ih iw cin cout cskip input kernel bias skip iy (S left) fits out =
  let 0 next = trans (plusSuccRightSucc iy left) fits
      0 ltIy : LT iy ih = replace {p = LTE (S iy)} next (lteAddRight (S iy))
      out' = convTransLoopX ih iw cin cout cskip input kernel bias skip iy ltIy 0 iw Refl out
  in convTransLoopY ih iw cin cout cskip input kernel bias skip (S iy) left next out'

||| 2x2 stride-2 transposed convolution (linear activation + bias) fused with
||| channel-last concatenation `[upsampled, skip]`:
||| `[ih, iw, cin] + skip [2*ih, 2*iw, cskip] -> [2*ih, 2*iw, cout + cskip]`.
|||
||| - `kernel` has GEMM layout `[cin, 4 * cout]` where output slot is
|||   `(dy * 2 + dx) * cout + co` (for `dy, dx in {0, 1}`).
||| - `bias`   has layout `[cout]`.
export
convTranspose2x2BiasConcat :
  (ih, iw, cin, cout, cskip : Nat) ->
  (input  : Vector (ih * iw * cin) Double) ->
  (kernel : Vector (cin * (4 * cout)) Double) ->
  (bias   : Vector cout Double) ->
  (skip   : Vector ((2 * ih) * (2 * iw) * cskip) Double) ->
  Vector ((2 * ih) * (2 * iw) * (cout + cskip)) Double
convTranspose2x2BiasConcat ih iw cin cout cskip input kernel bias skip =
  unrestricted $ withArray [<(2 * ih) * (2 * iw) * (cout + cskip)] 0.0 $ \out =>
    freeze (convTransLoopY ih iw cin cout cskip input kernel bias skip 0 ih Refl out)

cropLoopX :
  (h, w, crop : Nat) ->
  (0 _ : LTE (2 * crop) h) -> (0 _ : LTE (2 * crop) w) ->
  Vector (h * w) Double ->
  (oy : Nat) -> (0 _ : LT oy (minus h (2 * crop))) ->
  (ox, left : Nat) -> (0 _ : ox + left = minus w (2 * crop)) ->
  (1 _ : LArray [<minus h (2 * crop) * minus w (2 * crop)] Double) ->
  LArray [<minus h (2 * crop) * minus w (2 * crop)] Double
cropLoopX _ _ _ _ _ _ _ _ _ Z _ out = out
cropLoopX h w crop fitsH fitsW input oy ltOy ox (S left) fits out =
  let 0 next = trans (plusSuccRightSucc ox left) fits
      0 ltOx : LT ox (minus w (2 * crop)) = replace {p = LTE (S ox)} next (lteAddRight (S ox))
      0 ltIy : LT (oy + crop) h = inCrop fitsH ltOy
      0 ltIx : LT (ox + crop) w = inCrop fitsW ltOx
      v    = vget input ((oy + crop) * w + (ox + crop)) (inGrid ltIy ltIx)
      out' = wput out (oy * minus w (2 * crop) + ox) (inGrid ltOy ltOx) (clamp01 v)
  in cropLoopX h w crop fitsH fitsW input oy ltOy (S ox) left next out'

cropLoopY :
  (h, w, crop : Nat) ->
  (0 _ : LTE (2 * crop) h) -> (0 _ : LTE (2 * crop) w) ->
  Vector (h * w) Double ->
  (oy, left : Nat) -> (0 _ : oy + left = minus h (2 * crop)) ->
  (1 _ : LArray [<minus h (2 * crop) * minus w (2 * crop)] Double) ->
  LArray [<minus h (2 * crop) * minus w (2 * crop)] Double
cropLoopY _ _ _ _ _ _ _ Z _ out = out
cropLoopY h w crop fitsH fitsW input oy (S left) fits out =
  let 0 next = trans (plusSuccRightSucc oy left) fits
      0 ltOy : LT oy (minus h (2 * crop)) = replace {p = LTE (S oy)} next (lteAddRight (S oy))
      out' = cropLoopX h w crop fitsH fitsW input oy ltOy 0 (minus w (2 * crop)) Refl out
  in cropLoopY h w crop fitsH fitsW input (S oy) left next out'

||| Center-crop `crop` pixels from every border and clamp output into `[0, 1]`.
export
crop2dClamp01 :
  (h, w, crop : Nat) ->
  (input : Vector (h * w) Double) ->
  Vector (minus h (2 * crop) * minus w (2 * crop)) Double
crop2dClamp01 h w crop input =
  case (isLTE (2 * crop) h, isLTE (2 * crop) w) of
    (Yes fitsH, Yes fitsW) =>
      unrestricted $ withArray [<minus h (2 * crop) * minus w (2 * crop)] 0.0 $ \out =>
        freeze (cropLoopY h w crop fitsH fitsW input 0 (minus h (2 * crop)) Refl out)
    _ => fill [<minus h (2 * crop) * minus w (2 * crop)] 0.0

------------------------------------------------------------------------------
-- Loaded U-Net weights and safetensors validation
------------------------------------------------------------------------------

||| All 56 decoded weight vectors for the ETH Zurich 51-layer Swiss U-Net,
||| statically typed to their exact `.safetensors` shapes.
public export
record UnetWeights where
  constructor MkUnetWeights
  -- Enc1
  c1k  : Vector (9 * 1 * 16) Double;    c1b  : Vector 16 Double
  c2k  : Vector (9 * 16 * 16) Double;   c2b  : Vector 16 Double
  -- Enc2
  c3k  : Vector (9 * 16 * 32) Double;   c3b  : Vector 32 Double
  c4k  : Vector (9 * 32 * 32) Double;   c4b  : Vector 32 Double
  -- Enc3
  c5k  : Vector (9 * 32 * 64) Double;   c5b  : Vector 64 Double
  c6k  : Vector (9 * 64 * 64) Double;   c6b  : Vector 64 Double
  -- Enc4
  c7k  : Vector (9 * 64 * 128) Double;  c7b  : Vector 128 Double
  c8k  : Vector (9 * 128 * 128) Double; c8b  : Vector 128 Double
  -- Enc5
  c9k  : Vector (9 * 128 * 128) Double; c9b  : Vector 128 Double
  c10k : Vector (9 * 128 * 128) Double; c10b : Vector 128 Double
  -- Bottleneck
  c11k : Vector (9 * 128 * 256) Double; c11b : Vector 256 Double
  c12k : Vector (9 * 256 * 256) Double; c12b : Vector 256 Double
  -- Dec5
  t1k  : Vector (256 * (4 * 128)) Double; t1b : Vector 128 Double
  c13k : Vector (9 * 256 * 128) Double; c13b : Vector 128 Double
  c14k : Vector (9 * 128 * 128) Double; c14b : Vector 128 Double
  -- Dec4
  t2k  : Vector (128 * (4 * 128)) Double; t2b : Vector 128 Double
  c15k : Vector (9 * 256 * 64) Double;  c15b : Vector 64 Double
  c16k : Vector (9 * 64 * 64) Double;   c16b : Vector 64 Double
  -- Dec3
  t3k  : Vector (64 * (4 * 64)) Double; t3b  : Vector 64 Double
  c17k : Vector (9 * 128 * 32) Double;  c17b : Vector 32 Double
  c18k : Vector (9 * 32 * 32) Double;   c18b : Vector 32 Double
  -- Dec2
  t4k  : Vector (32 * (4 * 32)) Double; t4b  : Vector 32 Double
  c19k : Vector (9 * 64 * 16) Double;   c19b : Vector 16 Double
  c20k : Vector (9 * 16 * 16) Double;   c20b : Vector 16 Double
  -- Dec1
  t5k  : Vector (16 * (4 * 16)) Double; t5b  : Vector 16 Double
  c21k : Vector (9 * 32 * 16) Double;   c21b : Vector 16 Double
  c22k : Vector (9 * 16 * 16) Double;   c22b : Vector 16 Double
  -- Head
  c23k : Vector (16 * 1) Double;        c23b : Vector 1 Double

||| Validate that a `.safetensors` file contains all 56 required Swiss U-Net
||| tensors with dtype `"F32"` and exact expected shapes.
export
validateUnetSafetensors : SafetensorsFile -> Either String ()
validateUnetSafetensors st = go allWeightSpecs
  where
    go : List WeightTensorSpec -> Either String ()
    go [] = Right ()
    go (spec :: rest) = case findTensor st spec.tensorName of
      Nothing => Left ("missing U-Net weight tensor: " ++ spec.tensorName)
      Just meta =>
        if meta.dtype /= "F32"
          then Left (spec.tensorName ++ ": expected dtype F32, got " ++ meta.dtype)
          else if meta.shape /= spec.shape
            then Left (spec.tensorName ++ ": expected shape " ++ show spec.shape ++
                       ", got " ++ show meta.shape)
            else go rest

loadExact2D : SafetensorsFile -> String -> (r, c : Nat) -> Either String (Vector (r * c) Double)
loadExact2D st name r c = do
  (shp, vec) <- loadF32TensorSized st name (r * c)
  if shp == [r, c]
    then Right vec
    else Left (name ++ ": expected shape " ++ show [r, c] ++ ", got " ++ show shp)

loadExact1D : SafetensorsFile -> String -> (n : Nat) -> Either String (Vector n Double)
loadExact1D st name n = do
  (shp, vec) <- loadF32TensorSized st name n
  if shp == [n]
    then Right vec
    else Left (name ++ ": expected shape " ++ show [n] ++ ", got " ++ show shp)

loadConv3x3 : SafetensorsFile -> String -> (cin, cout : Nat) ->
              Either String (Vector (9 * cin * cout) Double, Vector cout Double)
loadConv3x3 st layer cin cout = do
  k <- loadExact2D st (kernelTensorName layer) (9 * cin) cout
  b <- loadExact1D st (biasTensorName layer) cout
  Right (k, b)

loadConv1x1 : SafetensorsFile -> String -> (cin, cout : Nat) ->
              Either String (Vector (cin * cout) Double, Vector cout Double)
loadConv1x1 st layer cin cout = do
  k <- loadExact2D st (kernelTensorName layer) cin cout
  b <- loadExact1D st (biasTensorName layer) cout
  Right (k, b)

loadConvT2x2 : SafetensorsFile -> String -> (cin, cout : Nat) ->
               Either String (Vector (cin * (4 * cout)) Double, Vector cout Double)
loadConvT2x2 st layer cin cout = do
  k <- loadExact2D st (kernelTensorName layer) cin (4 * cout)
  b <- loadExact1D st (biasTensorName layer) cout
  Right (k, b)

||| Load and decode all 2,383,857 FP32 weights of the Swiss U-Net once into a
||| reusable `UnetWeights` structure.
export
loadUnetWeights : SafetensorsFile -> Either String UnetWeights
loadUnetWeights st = do
  (c1k, c1b)   <- loadConv3x3 st "conv2d_1"  1   16
  (c2k, c2b)   <- loadConv3x3 st "conv2d_2"  16  16
  (c3k, c3b)   <- loadConv3x3 st "conv2d_3"  16  32
  (c4k, c4b)   <- loadConv3x3 st "conv2d_4"  32  32
  (c5k, c5b)   <- loadConv3x3 st "conv2d_5"  32  64
  (c6k, c6b)   <- loadConv3x3 st "conv2d_6"  64  64
  (c7k, c7b)   <- loadConv3x3 st "conv2d_7"  64  128
  (c8k, c8b)   <- loadConv3x3 st "conv2d_8"  128 128
  (c9k, c9b)   <- loadConv3x3 st "conv2d_9"  128 128
  (c10k, c10b) <- loadConv3x3 st "conv2d_10" 128 128
  (c11k, c11b) <- loadConv3x3 st "conv2d_11" 128 256
  (c12k, c12b) <- loadConv3x3 st "conv2d_12" 256 256
  (t1k, t1b)   <- loadConvT2x2 st "conv2d_transpose_1" 256 128
  (c13k, c13b) <- loadConv3x3 st "conv2d_13" 256 128
  (c14k, c14b) <- loadConv3x3 st "conv2d_14" 128 128
  (t2k, t2b)   <- loadConvT2x2 st "conv2d_transpose_2" 128 128
  (c15k, c15b) <- loadConv3x3 st "conv2d_15" 256 64
  (c16k, c16b) <- loadConv3x3 st "conv2d_16" 64  64
  (t3k, t3b)   <- loadConvT2x2 st "conv2d_transpose_3" 64  64
  (c17k, c17b) <- loadConv3x3 st "conv2d_17" 128 32
  (c18k, c18b) <- loadConv3x3 st "conv2d_18" 32  32
  (t4k, t4b)   <- loadConvT2x2 st "conv2d_transpose_4" 32  32
  (c19k, c19b) <- loadConv3x3 st "conv2d_19" 64  16
  (c20k, c20b) <- loadConv3x3 st "conv2d_20" 16  16
  (t5k, t5b)   <- loadConvT2x2 st "conv2d_transpose_5" 16  16
  (c21k, c21b) <- loadConv3x3 st "conv2d_21" 32  16
  (c22k, c22b) <- loadConv3x3 st "conv2d_22" 16  16
  (c23k, c23b) <- loadConv1x1 st "conv2d_23" 16  1
  Right (MkUnetWeights
    c1k c1b c2k c2b c3k c3b c4k c4b c5k c5b c6k c6b
    c7k c7b c8k c8b c9k c9b c10k c10b c11k c11b c12k c12b
    t1k t1b c13k c13b c14k c14b
    t2k t2b c15k c15b c16k c16b
    t3k t3b c17k c17b c18k c18b
    t4k t4b c19k c19b c20k c20b
    t5k t5b c21k c21b c22k c22b
    c23k c23b)

------------------------------------------------------------------------------
-- Intermediate activation statistics & debugging tap
------------------------------------------------------------------------------

||| Summary statistics of one intermediate or final activation tensor.
public export
record TensorStats where
  constructor MkTensorStats
  layerName : String
  height    : Nat
  width     : Nat
  channels  : Nat
  minVal    : Double
  maxVal    : Double
  meanVal   : Double
  l2Norm    : Double
  first4    : List Double

public export
Show TensorStats where
  show s = s.layerName ++ " [" ++ show s.height ++ "," ++ show s.width ++ "," ++ show s.channels ++ "]" ++
           " min=" ++ show s.minVal ++ " max=" ++ show s.maxVal ++
           " mean=" ++ show s.meanVal ++ " l2=" ++ show s.l2Norm

record StatsAcc where
  constructor MkStatsAcc
  mn, mx, sm, sq : Double

takeFirst4 : (m : Nat) -> Vector m Double -> List Double
takeFirst4 m arr = go 4 0 []
  where
    go : (left, k : Nat) -> List Double -> List Double
    go Z _ acc = reverse acc
    go (S left) k acc = case checkIndex m k of
      Just fi => go left (S k) (index1 arr fi :: acc)
      Nothing => reverse acc

||| Compute summary statistics (`min`, `max`, `mean`, `l2`, first 4 elements)
||| over any flat `Double` vector.
export
vectorStats : String -> (h, w, c : Nat) -> Vector n Double -> TensorStats
vectorStats name h w c v = case shape v of
  [<Z] => MkTensorStats name h w c 0.0 0.0 0.0 0.0 []
  [<S m] =>
    let v0 = index1 v FZ
        acc = foldlArray step (MkStatsAcc v0 v0 0.0 0.0) v
        mean = acc.sm / cast {to = Double} (the Int (cast (S m)))
        f4 = takeFirst4 (S m) v
    in MkTensorStats name h w c acc.mn acc.mx mean (sqrt acc.sq) f4
  where
    step : StatsAcc -> Double -> StatsAcc
    step a x = MkStatsAcc
      (if x < a.mn then x else a.mn)
      (if x > a.mx then x else a.mx)
      (a.sm + x)
      (a.sq + x * x)

||| Result of a tapped U-Net forward pass, returning the final cropped output,
||| per-layer summary statistics, and the full activation tensor of `tapLayer`
||| if requested and matched.
public export
record TapResult (oh, ow : Nat) where
  constructor MkTapResult
  output     : Vector (oh * ow) Double
  layerStats : List TensorStats
  tapped     : Maybe (List Nat, DPair Nat (\n => Vector n Double))

------------------------------------------------------------------------------
-- Full 51-layer Swiss U-Net CPU forward pass
------------------------------------------------------------------------------

mul2 : Nat -> Nat
mul2 n = 2 * n

mul4 : Nat -> Nat
mul4 n = 2 * mul2 n

mul8 : Nat -> Nat
mul8 n = 2 * mul4 n

mul16 : Nat -> Nat
mul16 n = 2 * mul8 n

mul32 : Nat -> Nat
mul32 n = 2 * mul16 n

record TapAcc where
  constructor MkTapAcc
  wantStats : Bool
  tapName   : Maybe String
  statsRev  : List TensorStats
  captured  : Maybe (List Nat, DPair Nat (\n => Vector n Double))

recordTap : {n : Nat} -> String -> (h, w, c : Nat) -> Vector n Double -> TapAcc -> TapAcc
recordTap {n} name h w c vec st =
  let stats' = if st.wantStats then vectorStats name h w c vec :: st.statsRev else st.statsRev
      cap'   = case st.tapName of
                 Just target => if target == name then Just ([h, w, c], (n ** vec)) else st.captured
                 Nothing     => st.captured
  in MkTapAcc st.wantStats st.tapName stats' cap'

runBase :
  UnetWeights ->
  (bh, bw, crop : Nat) ->
  (wantStats : Bool) ->
  (tapLayer : Maybe String) ->
  Vector (mul32 bh * mul32 bw) Double ->
  TapResult (minus (mul32 bh) (2 * crop)) (minus (mul32 bw) (2 * crop))
runBase w bh bw crop wantStats tapLayer input =
  let inp1 : Vector (mul32 bh * mul32 bw * 1) Double
      inp1 = rewrite multOneRightNeutral (mul32 bh * mul32 bw) in input
      st0 = MkTapAcc wantStats tapLayer [] Nothing

      -- Encoder 1 (h, w)
      x1   = conv2d3x3SameRelu (mul32 bh) (mul32 bw) 1 16 inp1 w.c1k w.c1b
      st1  = recordTap "conv2d_1" (mul32 bh) (mul32 bw) 16 x1 st0
      sk1  = conv2d3x3SameRelu (mul32 bh) (mul32 bw) 16 16 x1 w.c2k w.c2b
      st2  = recordTap "conv2d_2" (mul32 bh) (mul32 bw) 16 sk1 st1
      p1   = maxPool2x2 (mul16 bh) (mul16 bw) 16 sk1
      st3  = recordTap "max_pooling2d_1" (mul16 bh) (mul16 bw) 16 p1 st2

      -- Encoder 2 (h/2, w/2)
      x3   = conv2d3x3SameRelu (mul16 bh) (mul16 bw) 16 32 p1 w.c3k w.c3b
      st4  = recordTap "conv2d_3" (mul16 bh) (mul16 bw) 32 x3 st3
      sk2  = conv2d3x3SameRelu (mul16 bh) (mul16 bw) 32 32 x3 w.c4k w.c4b
      st5  = recordTap "conv2d_4" (mul16 bh) (mul16 bw) 32 sk2 st4
      p2   = maxPool2x2 (mul8 bh) (mul8 bw) 32 sk2
      st6  = recordTap "max_pooling2d_2" (mul8 bh) (mul8 bw) 32 p2 st5

      -- Encoder 3 (h/4, w/4)
      x5   = conv2d3x3SameRelu (mul8 bh) (mul8 bw) 32 64 p2 w.c5k w.c5b
      st7  = recordTap "conv2d_5" (mul8 bh) (mul8 bw) 64 x5 st6
      sk3  = conv2d3x3SameRelu (mul8 bh) (mul8 bw) 64 64 x5 w.c6k w.c6b
      st8  = recordTap "conv2d_6" (mul8 bh) (mul8 bw) 64 sk3 st7
      p3   = maxPool2x2 (mul4 bh) (mul4 bw) 64 sk3
      st9  = recordTap "max_pooling2d_3" (mul4 bh) (mul4 bw) 64 p3 st8

      -- Encoder 4 (h/8, w/8)
      x7   = conv2d3x3SameRelu (mul4 bh) (mul4 bw) 64 128 p3 w.c7k w.c7b
      st10 = recordTap "conv2d_7" (mul4 bh) (mul4 bw) 128 x7 st9
      sk4  = conv2d3x3SameRelu (mul4 bh) (mul4 bw) 128 128 x7 w.c8k w.c8b
      st11 = recordTap "conv2d_8" (mul4 bh) (mul4 bw) 128 sk4 st10
      p4   = maxPool2x2 (mul2 bh) (mul2 bw) 128 sk4
      st12 = recordTap "max_pooling2d_4" (mul2 bh) (mul2 bw) 128 p4 st11

      -- Encoder 5 (h/16, w/16)
      x9   = conv2d3x3SameRelu (mul2 bh) (mul2 bw) 128 128 p4 w.c9k w.c9b
      st13 = recordTap "conv2d_9" (mul2 bh) (mul2 bw) 128 x9 st12
      sk5  = conv2d3x3SameRelu (mul2 bh) (mul2 bw) 128 128 x9 w.c10k w.c10b
      st14 = recordTap "conv2d_10" (mul2 bh) (mul2 bw) 128 sk5 st13
      p5   = maxPool2x2 bh bw 128 sk5
      st15 = recordTap "max_pooling2d_5" bh bw 128 p5 st14

      -- Bottleneck (h/32, w/32)
      x11  = conv2d3x3SameRelu bh bw 128 256 p5 w.c11k w.c11b
      st16 = recordTap "conv2d_11" bh bw 256 x11 st15
      x12  = conv2d3x3SameRelu bh bw 256 256 x11 w.c12k w.c12b
      st17 = recordTap "conv2d_12" bh bw 256 x12 st16

      -- Decoder 5 (h/16, w/16)
      u5   = convTranspose2x2BiasConcat bh bw 256 128 128 x12 w.t1k w.t1b sk5
      st18 = recordTap "concatenate_1" (mul2 bh) (mul2 bw) 256 u5 st17
      x13  = conv2d3x3SameRelu (mul2 bh) (mul2 bw) 256 128 u5 w.c13k w.c13b
      st19 = recordTap "conv2d_13" (mul2 bh) (mul2 bw) 128 x13 st18
      x14  = conv2d3x3SameRelu (mul2 bh) (mul2 bw) 128 128 x13 w.c14k w.c14b
      st20 = recordTap "conv2d_14" (mul2 bh) (mul2 bw) 128 x14 st19

      -- Decoder 4 (h/8, w/8)
      u4   = convTranspose2x2BiasConcat (mul2 bh) (mul2 bw) 128 128 128 x14 w.t2k w.t2b sk4
      st21 = recordTap "concatenate_2" (mul4 bh) (mul4 bw) 256 u4 st20
      x15  = conv2d3x3SameRelu (mul4 bh) (mul4 bw) 256 64 u4 w.c15k w.c15b
      st22 = recordTap "conv2d_15" (mul4 bh) (mul4 bw) 64 x15 st21
      x16  = conv2d3x3SameRelu (mul4 bh) (mul4 bw) 64 64 x15 w.c16k w.c16b
      st23 = recordTap "conv2d_16" (mul4 bh) (mul4 bw) 64 x16 st22

      -- Decoder 3 (h/4, w/4)
      u3   = convTranspose2x2BiasConcat (mul4 bh) (mul4 bw) 64 64 64 x16 w.t3k w.t3b sk3
      st24 = recordTap "concatenate_3" (mul8 bh) (mul8 bw) 128 u3 st23
      x17  = conv2d3x3SameRelu (mul8 bh) (mul8 bw) 128 32 u3 w.c17k w.c17b
      st25 = recordTap "conv2d_17" (mul8 bh) (mul8 bw) 32 x17 st24
      x18  = conv2d3x3SameRelu (mul8 bh) (mul8 bw) 32 32 x17 w.c18k w.c18b
      st26 = recordTap "conv2d_18" (mul8 bh) (mul8 bw) 32 x18 st25

      -- Decoder 2 (h/2, w/2)
      u2   = convTranspose2x2BiasConcat (mul8 bh) (mul8 bw) 32 32 32 x18 w.t4k w.t4b sk2
      st27 = recordTap "concatenate_4" (mul16 bh) (mul16 bw) 64 u2 st26
      x19  = conv2d3x3SameRelu (mul16 bh) (mul16 bw) 64 16 u2 w.c19k w.c19b
      st28 = recordTap "conv2d_19" (mul16 bh) (mul16 bw) 16 x19 st27
      x20  = conv2d3x3SameRelu (mul16 bh) (mul16 bw) 16 16 x19 w.c20k w.c20b
      st29 = recordTap "conv2d_20" (mul16 bh) (mul16 bw) 16 x20 st28

      -- Decoder 1 (h, w)
      u1   = convTranspose2x2BiasConcat (mul16 bh) (mul16 bw) 16 16 16 x20 w.t5k w.t5b sk1
      st30 = recordTap "concatenate_5" (mul32 bh) (mul32 bw) 32 u1 st29
      x21  = conv2d3x3SameRelu (mul32 bh) (mul32 bw) 32 16 u1 w.c21k w.c21b
      st31 = recordTap "conv2d_21" (mul32 bh) (mul32 bw) 16 x21 st30
      x22  = conv2d3x3SameRelu (mul32 bh) (mul32 bw) 16 16 x21 w.c22k w.c22b
      st32 = recordTap "conv2d_22" (mul32 bh) (mul32 bw) 16 x22 st31

      -- Head: 1x1 Conv2D (16->1, ReLU) + Cropping2D(crop) + clamp [0, 1]
      x23Raw = conv2d1x1Relu (mul32 bh) (mul32 bw) 16 1 x22 w.c23k w.c23b
      x23 : Vector (mul32 bh * mul32 bw) Double
      x23 = rewrite sym (multOneRightNeutral (mul32 bh * mul32 bw)) in x23Raw
      st33 = recordTap "conv2d_23" (mul32 bh) (mul32 bw) 1 x23 st32
      out  = crop2dClamp01 (mul32 bh) (mul32 bw) crop x23
      oh   = minus (mul32 bh) (2 * crop)
      ow   = minus (mul32 bw) (2 * crop)
      st34 = recordTap "cropping2d_1" oh ow 1 out st33
  in MkTapResult out (reverse st34.statsRev) st34.captured

||| Execute the Swiss U-Net forward pass using pre-loaded `UnetWeights`,
||| optionally collecting per-layer statistics and tapping one intermediate
||| activation tensor by name (e.g., `"conv2d_1"`, `"conv2d_12"`, `"concatenate_1"`,
||| `"conv2d_23"`, `"cropping2d_1"`).
export
runUnetCpuLoadedWithTap :
  UnetWeights ->
  (h, w, crop : Nat) ->
  (wantStats : Bool) ->
  (tapLayer : Maybe String) ->
  Vector (h * w) Double ->
  Either String (TapResult (minus h (2 * crop)) (minus w (2 * crop)))
runUnetCpuLoadedWithTap weights h w crop wantStats tapLayer input =
  let bh = divNatNZ h 32 ItIsSucc
      bw = divNatNZ w 32 ItIsSucc
  in if h == 0 || w == 0
       then Left ("U-Net input dimensions must be positive, got " ++ show h ++ "x" ++ show w)
       else if 2 * crop >= h || 2 * crop >= w
         then Left ("U-Net crop " ++ show crop ++ " leaves empty output for " ++ show h ++ "x" ++ show w)
         else case (decEq h (mul32 bh), decEq w (mul32 bw)) of
                (Yes prfH, Yes prfW) =>
                  let inp' : Vector (mul32 bh * mul32 bw) Double
                      inp' = rewrite sym prfH in rewrite sym prfW in input
                      res  = runBase weights bh bw crop wantStats tapLayer inp'
                  in Right (rewrite prfH in rewrite prfW in res)
                _ => Left ("U-Net input dimensions must be multiples of 32, got " ++ show h ++ "x" ++ show w)

||| Execute the Swiss U-Net forward pass using pre-loaded `UnetWeights`.
export
runUnetCpuLoaded :
  UnetWeights ->
  (h, w, crop : Nat) ->
  Vector (h * w) Double ->
  Either String (Vector (minus h (2 * crop) * minus w (2 * crop)) Double)
runUnetCpuLoaded weights h w crop input =
  map (.output) (runUnetCpuLoadedWithTap weights h w crop False Nothing input)

||| Execute the Swiss U-Net forward pass directly from a `.safetensors` file
||| with optional layer statistics and intermediate activation tap.
export
runUnetCpuWithTap :
  SafetensorsFile ->
  (h, w, crop : Nat) ->
  (tapLayer : Maybe String) ->
  Vector (h * w) Double ->
  Either String (TapResult (minus h (2 * crop)) (minus w (2 * crop)))
runUnetCpuWithTap st h w crop tapLayer input = do
  weights <- loadUnetWeights st
  runUnetCpuLoadedWithTap weights h w crop True tapLayer input

||| Execute the full 51-layer ETH Zurich Swiss Neural Relief Shading U-Net on
||| CPU directly from a `.safetensors` file.
export
runUnetCpu :
  SafetensorsFile ->
  (h, w, crop : Nat) ->
  Vector (h * w) Double ->
  Either String (Vector (minus h (2 * crop) * minus w (2 * crop)) Double)
runUnetCpu st h w crop input = do
  weights <- loadUnetWeights st
  runUnetCpuLoaded weights h w crop input
