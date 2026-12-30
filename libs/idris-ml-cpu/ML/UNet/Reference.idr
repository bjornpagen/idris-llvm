-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris CPU reference forward pass for the ETH Zurich 51-layer Swiss
||| Neural Relief Shading U-Net (`ML.UNet`).
module ML.UNet.Reference

import Array
import Array.Core
import Data.List
import Data.Nat
import Data.Nat.Order.Properties
import Data.Singleton
import Decidable.Equality
import ML.Safetensors
import ML.UNet
import Linear.Notation

%default total

0 inGrid : {a, b : Nat} -> LT i a -> LT j b -> LT (i * b + j) (a * b)
inGrid {i} {a} {j} {b} ltI ltJ =
  transitive (rewrite plusSuccRightSucc (i * b) j in
    transitive (plusLteMonotoneLeft (i * b) (S j) b ltJ) (rewrite plusCommutative (i * b) b in reflexive))
    (multLteMonotoneLeft (S i) a b ltI)

0 inDouble : {n : Nat} -> LT i n -> LT d 2 -> LT (2 * i + d) (2 * n)
inDouble {i} {n} {d} ltI ltD = rewrite multCommutative 2 i in rewrite multCommutative 2 n in inGrid ltI ltD

0 inSumLeft : {a, b : Nat} -> LT i a -> LT i (a + b)
inSumLeft {a} ltI = transitive ltI (lteAddRight a)

0 inSumRight : {a, b : Nat} -> LT j b -> LT (a + j) (a + b)
inSumRight {a} {j} {b} ltJ = rewrite plusSuccRightSucc a j in plusLteMonotoneLeft a (S j) b ltJ

0 plusLteCancelRight : {a, b : Nat} -> (c : Nat) -> LTE (a + c) (b + c) -> LTE a b
plusLteCancelRight Z prf = rewrite sym (plusZeroRightNeutral a) in rewrite sym (plusZeroRightNeutral b) in prf
plusLteCancelRight (S c) prf = plusLteCancelRight c (fromLteSucc (rewrite plusSuccRightSucc a c in rewrite plusSuccRightSucc b c in prf))

0 strideHeadLt : {idx, left, stride, bound, rem : Nat} -> LT rem stride -> LTE (idx + S left * stride) (bound + rem) -> LT idx bound
strideHeadLt {idx} {left} {stride} {bound} {rem} ltRem fits =
  let 0 s1 = rewrite plusSuccRightSucc idx rem in plusLteMonotoneLeft idx (S rem) stride ltRem
      0 s2 = plusLteMonotoneLeft idx stride (stride + left * stride) (lteAddRight stride)
  in plusLteCancelRight rem (transitive s1 (transitive s2 fits))

0 strideTailLte : {idx, left, stride, bound : Nat} -> LTE (idx + S left * stride) bound -> LTE ((idx + stride) + left * stride) bound
strideTailLte {idx} {left} {stride} fits = rewrite sym (plusAssociative idx stride (left * stride)) in fits

0 unitHeadLt : {idx, left, bound : Nat} -> LTE (idx + S left) bound -> LT idx bound
unitHeadLt {idx} {left} fits = transitive (rewrite sym (plusSuccRightSucc idx left) in lteAddRight (S idx)) fits

0 unitTailLte : {idx, left, bound : Nat} -> LTE (idx + S left) bound -> LTE (S idx + left) bound
unitTailLte {idx} {left} fits = rewrite plusSuccRightSucc idx left in fits

0 commLte : {a, b : Nat} -> LTE (a + b) (b + a)
commLte {a} {b} = rewrite plusCommutative a b in reflexive

0 initUnitLte : {a, b : Nat} -> LT i a -> LTE (i * b + b) (a * b)
initUnitLte {i} {a} {b} ltI = rewrite plusCommutative (i * b) b in multLteMonotoneLeft (S i) a b ltI

0 initStrideLte : {kPos, cin, cout, co : Nat} -> LT kPos 9 -> LTE ((kPos * cin * cout + co) + cin * cout) (9 * cin * cout + co)
initStrideLte {kPos} {cin} {cout} {co} ltKPos =
  let 0 lhsEq : (((kPos * cin * cout + co) + cin * cout) = ((S kPos * cin) * cout + co))
      lhsEq = trans (sym (plusAssociative (kPos * cin * cout) co (cin * cout)))
                (trans (cong (kPos * cin * cout +) (plusCommutative co (cin * cout)))
                  (trans (plusAssociative (kPos * cin * cout) (cin * cout) co)
                    (cong (+ co) (trans (plusCommutative (kPos * cin * cout) (cin * cout))
                      (sym (multDistributesOverPlusLeft cin (kPos * cin) cout))))))
      0 scaled : LTE ((S kPos * cin) * cout) ((9 * cin) * cout)
      scaled = multLteMonotoneLeft (S kPos * cin) (9 * cin) cout (multLteMonotoneLeft (S kPos) 9 cin ltKPos)
  in rewrite lhsEq in plusLteMonotoneRight co ((S kPos * cin) * cout) ((9 * cin) * cout) scaled

0 inCrop : {h, crop : Nat} -> LTE (2 * crop) h -> LT oy (minus h (2 * crop)) -> LT (oy + crop) h
inCrop {h} {crop} {oy} fits ltOy =
  let 0 s1 = LTESucc (plusLteMonotoneLeft oy crop (crop + (crop + 0)) (lteAddRight crop))
      0 s2 = plusLteMonotoneRight (crop + (crop + 0)) (S oy) (minus h (crop + (crop + 0))) ltOy
      0 s3 : LTE (minus h (crop + (crop + 0)) + (crop + (crop + 0))) h = rewrite plusMinusLte (crop + (crop + 0)) h fits in reflexive
  in transitive s1 (transitive s2 s3)

%inline
forBounded : (n : Nat) -> ((i : Nat) -> (0 _ : LT i n) -> (1 _ : s) -> s) -> (1 _ : s) -> s
forBounded n step acc = go 0 n Refl acc
  where
    go : (i, left : Nat) -> (0 _ : i + left = n) -> (1 _ : s) -> s
    go _ Z _ st = st
    go i (S left) fits st =
      let 0 next = trans (plusSuccRightSucc i left) fits
          0 ltI : LT i n = replace {p = LTE (S i)} next (lteAddRight (S i))
      in go (S i) left next (step i ltI st)

data InBound : Nat -> Type where MkInBound : (idx : Nat) -> (0 ok : LT idx bound) -> InBound bound

neighborCoord : (pos, k, bound : Nat) -> Maybe (InBound bound)
neighborCoord pos k bound = case pos + k of
  Z      => Nothing
  S prev => case isLT prev bound of Yes lt => Just (MkInBound prev lt); No _ => Nothing

vget : Vector n Double -> (i : Nat) -> (0 _ : LT i n) -> Double
vget v i ok = index1 v (natToFinLT i {prf = ok})

wput : (1 _ : LArray [<n] Double) -> (i : Nat) -> (0 _ : LT i n) -> Double -> LArray [<n] Double
wput arr i ok val = LArray.write1 arr (natToFinLT i {prf = ok}) val

relu : Double -> Double; relu x = if x <= 0.0 then 0.0 else x
clamp01 : Double -> Double; clamp01 x = if x < 0.0 then 0.0 else if x > 1.0 then 1.0 else x

max4 : Double -> Double -> Double -> Double -> Double
max4 a b c d = step (step (step (step (-1.0 / 0.0) a) b) c) d
  where step : Double -> Double -> Double
        step acc v = if v > acc then v else if acc == 0.0 && v == 0.0 then acc + v else acc

dotStrided : {0 inLen, kLen : Nat} -> (cout : Nat) -> Vector inLen Double -> Vector kLen Double
          -> (co : Nat) -> (0 _ : LT co cout) -> (inIdx, kIdx, left : Nat)
          -> (0 _ : LTE (inIdx + left) inLen) -> (0 _ : LTE (kIdx + left * cout) (kLen + co)) -> Double -> Double
dotStrided _ _ _ _ _ _ _ Z _ _ acc = acc
dotStrided cout input kernel co ltCo inIdx kIdx (S left) inFits kFits acc =
  dotStrided cout input kernel co ltCo (S inIdx) (kIdx + cout) left (unitTailLte inFits) (strideTailLte kFits)
    (acc + vget input inIdx (unitHeadLt inFits) * vget kernel kIdx (strideHeadLt ltCo kFits))

data Taps : Nat -> Nat -> Nat -> Type where
  NoTaps : Taps k cin cout
  Tap : Vector n Double -> (src, base : Nat) -> (0 _ : LTE (src + cin) n)
     -> (0 _ : (co : Nat) -> LTE ((base + co) + cin * cout) (k + co)) -> Taps k cin cout -> Taps k cin cout

rowTaps : (w, cin, cout : Nat) -> Vector (h * w * cin) Double -> Vector cin Double
       -> (ky : Nat) -> (0 _ : LT ky 3) -> Maybe (InBound h) -> (a, b, c : Maybe (InBound w))
       -> Taps (9 * cin * cout) cin cout -> Taps (9 * cin * cout) cin cout
rowTaps w cin cout input pad ky ltKy y a b c rest =
  add 0 (LTESucc LTEZero) a (add 1 (LTESucc (LTESucc LTEZero)) b (add 2 reflexive c rest))
  where
    add : (kx : Nat) -> (0 _ : LT kx 3) -> Maybe (InBound w) -> Taps (9 * cin * cout) cin cout -> Taps (9 * cin * cout) cin cout
    add kx ltKx x tail =
      let 0 fits = \co => initStrideLte {kPos = ky * 3 + kx} {cin} {cout} {co} (inGrid ltKy ltKx)
      in case (y, x) of
           (Just (MkInBound iy ltIy), Just (MkInBound ix ltIx)) =>
             Tap input ((iy * w + ix) * cin) ((ky * 3 + kx) * cin * cout) (initUnitLte {b = cin} (inGrid ltIy ltIx)) fits tail
           _ => Tap pad 0 ((ky * 3 + kx) * cin * cout) reflexive fits tail

sumTaps : (cin, cout : Nat) -> Vector k Double -> (co : Nat) -> (0 _ : LT co cout) -> Taps k cin cout -> Double -> Double
sumTaps _ _ _ _ _ NoTaps acc = acc
sumTaps cin cout kernel co ltCo (Tap input src base srcFits baseFits rest) acc =
  sumTaps cin cout kernel co ltCo rest (dotStrided cout input kernel co ltCo src (base + co) cin srcFits (baseFits co) acc)

convReluChannels : (cin, cout : Nat) -> Vector k Double -> Vector cout Double -> Taps k cin cout
                -> (outBase : Nat) -> (0 _ : LTE (outBase + cout) outputSize)
                -> (1 _ : LArray [<outputSize] Double) -> LArray [<outputSize] Double
convReluChannels {outputSize} cin cout kernel bias taps outBase outFits =
  forBounded cout $ \co, ltCo, out =>
    let 0 ltOut : LT (outBase + co) outputSize = transitive (rewrite plusSuccRightSucc outBase co in plusLteMonotoneLeft outBase (S co) cout ltCo) outFits
    in wput out (outBase + co) ltOut (relu (sumTaps cin cout kernel co ltCo taps 0.0 + vget bias co ltCo))

export
conv2d3x3SameRelu : (h, w, cin, cout : Nat) -> Vector (h * w * cin) Double -> Vector (9 * cin * cout) Double
                 -> Vector cout Double -> Vector (h * w * cout) Double
conv2d3x3SameRelu h w cin cout input kernel bias =
  let pad = fill [<cin] 0.0 in
  unrestricted $ withArray [<h * w * cout] 0.0 $ \out0 => freeze $
    forBounded h (\y, ltY, outY =>
      let my0 = neighborCoord y 0 h; my2 = neighborCoord y 2 h in
      forBounded w (\x, ltX, outX =>
        let mx0 = neighborCoord x 0 w; mx1 = Just (MkInBound x ltX); mx2 = neighborCoord x 2 w
            taps = rowTaps w cin cout input pad 0 (LTESucc LTEZero) my0 mx0 mx1 mx2
                 $ rowTaps w cin cout input pad 1 (LTESucc (LTESucc LTEZero)) (Just (MkInBound y ltY)) mx0 mx1 mx2
                 $ rowTaps w cin cout input pad 2 reflexive my2 mx0 mx1 mx2 NoTaps
        in convReluChannels cin cout kernel bias taps ((y * w + x) * cout) (initUnitLte (inGrid ltY ltX)) outX) outY) out0

export
conv2d1x1Relu : (h, w, cin, cout : Nat) -> Vector (h * w * cin) Double -> Vector (cin * cout) Double
             -> Vector cout Double -> Vector (h * w * cout) Double
conv2d1x1Relu h w cin cout input kernel bias =
  unrestricted $ withArray [<h * w * cout] 0.0 $ \out0 => freeze $
    forBounded (h * w) (\pix, ltPix, out =>
      convReluChannels cin cout kernel bias (Tap input (pix * cin) 0 (initUnitLte ltPix) (\_ => commLte) NoTaps)
        (pix * cout) (initUnitLte ltPix) out) out0

export
maxPool2x2 : (oh, ow, c : Nat) -> Vector ((2 * oh) * (2 * ow) * c) Double -> Vector (oh * ow * c) Double
maxPool2x2 oh ow c input =
  let 0 lt0 : LT 0 2 = LTESucc LTEZero; 0 lt1 : LT 1 2 = LTESucc (LTESucc LTEZero) in
  unrestricted $ withArray [<oh * ow * c] 0.0 $ \out0 => freeze $
    forBounded oh (\oy, ltOy, outY =>
      forBounded ow (\ox, ltOx, outX =>
        let 0 ltP00 = inGrid (inDouble ltOy lt0) (inDouble ltOx lt0); 0 ltP01 = inGrid (inDouble ltOy lt0) (inDouble ltOx lt1)
            0 ltP10 = inGrid (inDouble ltOy lt1) (inDouble ltOx lt0); 0 ltP11 = inGrid (inDouble ltOy lt1) (inDouble ltOx lt1)
            0 ltOP = inGrid ltOy ltOx
        in forBounded c (\ch, ltCh, out =>
          wput out ((oy * ow + ox) * c + ch) (inGrid ltOP ltCh) $ max4
            (vget input (((2 * oy + 0) * (2 * ow) + (2 * ox + 0)) * c + ch) (inGrid ltP00 ltCh))
            (vget input (((2 * oy + 0) * (2 * ow) + (2 * ox + 1)) * c + ch) (inGrid ltP01 ltCh))
            (vget input (((2 * oy + 1) * (2 * ow) + (2 * ox + 0)) * c + ch) (inGrid ltP10 ltCh))
            (vget input (((2 * oy + 1) * (2 * ow) + (2 * ox + 1)) * c + ch) (inGrid ltP11 ltCh))) outX) outY) out0

export
convTranspose2x2BiasConcat : (ih, iw, cin, cout, cskip : Nat) -> Vector (ih * iw * cin) Double
                          -> Vector (cin * (4 * cout)) Double -> Vector cout Double
                          -> Vector ((2 * ih) * (2 * iw) * cskip) Double
                          -> Vector ((2 * ih) * (2 * iw) * (cout + cskip)) Double
convTranspose2x2BiasConcat ih iw cin cout cskip input kernel bias skip =
  unrestricted $ withArray [<(2 * ih) * (2 * iw) * (cout + cskip)] 0.0 $ \out0 => freeze $
    forBounded ih (\iy, ltIy, outY =>
      forBounded iw (\ix, ltIx, outX =>
        let 0 ltInPix = inGrid ltIy ltIx in
        forBounded 2 (\dy, ltDy, outDy =>
          forBounded 2 (\dx, ltDx, outDx =>
            let 0 ltOutPix = inGrid (inDouble ltIy ltDy) (inDouble ltIx ltDx)
                0 ltQuad = inGrid ltDy ltDx
                outPix = (2 * iy + dy) * (2 * iw) + (2 * ix + dx)
                quad = dy * 2 + dx
                out1 = forBounded cout (\co, ltCo, o =>
                  let 0 ltSlot : LT ((dy * 2 + dx) * cout + co) (4 * cout) = inGrid ltQuad ltCo
                      acc = dotStrided (4 * cout) input kernel ((dy * 2 + dx) * cout + co) ltSlot
                              ((iy * iw + ix) * cin) ((dy * 2 + dx) * cout + co) cin (initUnitLte ltInPix) commLte 0.0
                  in wput o (((2 * iy + dy) * (2 * iw) + (2 * ix + dx)) * (cout + cskip) + co) (inGrid ltOutPix (inSumLeft {b = cskip} ltCo)) (acc + vget bias co ltCo)) outDx
            in forBounded cskip (\cs, ltCs, o =>
                 wput o (((2 * iy + dy) * (2 * iw) + (2 * ix + dx)) * (cout + cskip) + (cout + cs)) (inGrid ltOutPix (inSumRight {a = cout} ltCs))
                   (vget skip (((2 * iy + dy) * (2 * iw) + (2 * ix + dx)) * cskip + cs) (inGrid ltOutPix ltCs))) out1) outDy) outX) outY) out0

export
crop2dClamp01 : (h, w, crop : Nat) -> Vector (h * w) Double -> Vector (minus h (2 * crop) * minus w (2 * crop)) Double
crop2dClamp01 h w crop input = case (isLTE (2 * crop) h, isLTE (2 * crop) w) of
  (Yes fitsH, Yes fitsW) =>
    unrestricted $ withArray [<minus h (2 * crop) * minus w (2 * crop)] 0.0 $ \out0 => freeze $
      forBounded (minus h (2 * crop)) (\oy, ltOy, outY =>
        forBounded (minus w (2 * crop)) (\ox, ltOx, out =>
          wput out (oy * minus w (2 * crop) + ox) (inGrid ltOy ltOx)
            (clamp01 (vget input ((oy + crop) * w + (ox + crop)) (inGrid (inCrop fitsH ltOy) (inCrop fitsW ltOx))))) outY) out0
  _ => fill [<minus h (2 * crop) * minus w (2 * crop)] 0.0

public export
data KernelMatrix : (0 rows, cols : Nat) -> Type where
  MkKernelMatrix : Vector (rows * cols) Double -> KernelMatrix rows cols

kernelVec : {0 r, c : Nat} -> KernelMatrix r c -> Vector (r * c) Double
kernelVec (MkKernelMatrix v) = v

public export
record UnetWeights where
  constructor MkUnetWeights
  c1k : KernelMatrix (9 * 1) 16; c1b : Vector 16 Double; c2k : KernelMatrix (9 * 16) 16; c2b : Vector 16 Double
  c3k : KernelMatrix (9 * 16) 32; c3b : Vector 32 Double; c4k : KernelMatrix (9 * 32) 32; c4b : Vector 32 Double
  c5k : KernelMatrix (9 * 32) 64; c5b : Vector 64 Double; c6k : KernelMatrix (9 * 64) 64; c6b : Vector 64 Double
  c7k : KernelMatrix (9 * 64) 128; c7b : Vector 128 Double; c8k : KernelMatrix (9 * 128) 128; c8b : Vector 128 Double
  c9k : KernelMatrix (9 * 128) 128; c9b : Vector 128 Double; c10k : KernelMatrix (9 * 128) 128; c10b : Vector 128 Double
  c11k : KernelMatrix (9 * 128) 256; c11b : Vector 256 Double; c12k : KernelMatrix (9 * 256) 256; c12b : Vector 256 Double
  t1k : KernelMatrix 256 (4 * 128); t1b : Vector 128 Double; c13k : KernelMatrix (9 * 256) 128; c13b : Vector 128 Double
  c14k : KernelMatrix (9 * 128) 128; c14b : Vector 128 Double; t2k : KernelMatrix 128 (4 * 128); t2b : Vector 128 Double
  c15k : KernelMatrix (9 * 256) 64; c15b : Vector 64 Double; c16k : KernelMatrix (9 * 64) 64; c16b : Vector 64 Double
  t3k : KernelMatrix 64 (4 * 64); t3b : Vector 64 Double; c17k : KernelMatrix (9 * 128) 32; c17b : Vector 32 Double
  c18k : KernelMatrix (9 * 32) 32; c18b : Vector 32 Double; t4k : KernelMatrix 32 (4 * 32); t4b : Vector 32 Double
  c19k : KernelMatrix (9 * 64) 16; c19b : Vector 16 Double; c20k : KernelMatrix (9 * 16) 16; c20b : Vector 16 Double
  t5k : KernelMatrix 16 (4 * 16); t5b : Vector 16 Double; c21k : KernelMatrix (9 * 32) 16; c21b : Vector 16 Double
  c22k : KernelMatrix (9 * 16) 16; c22b : Vector 16 Double; c23k : KernelMatrix 16 1; c23b : Vector 1 Double

export
validateUnetSafetensors : SafetensorsFile -> Either String ()
validateUnetSafetensors st = traverse_ (\spec => case findTensor st spec.tensorName of
  Nothing   => Left ("missing U-Net weight tensor: " ++ spec.tensorName)
  Just meta => if meta.dtype /= "F32" then Left (spec.tensorName ++ ": expected dtype F32, got " ++ meta.dtype)
               else if meta.shape /= spec.shape then Left (spec.tensorName ++ ": expected shape " ++ show spec.shape ++ ", got " ++ show meta.shape)
               else Right ()) allWeightSpecs

loadExact : SafetensorsFile -> String -> List Nat -> (len : Nat) -> Either String (Vector len Double)
loadExact st name expected len = loadF32TensorSized st name len >>= \(shp, vec) =>
  if shp == expected then Right vec else Left (name ++ ": expected shape " ++ show expected ++ ", got " ++ show shp)

record LayerWeights (0 rows, cols, biases : Nat) where
  constructor Layer
  kernel : KernelMatrix rows cols
  bias : Vector biases Double

loadLayer : SafetensorsFile -> String -> (rows, cols, biases : Nat) -> Either String (LayerWeights rows cols biases)
loadLayer st layer r c b = do
  kernel <- loadExact st (kernelTensorName layer) [r, c] (r * c)
  bias <- loadExact st (biasTensorName layer) [b] b
  pure (Layer (MkKernelMatrix kernel) bias)

export
loadUnetWeights : SafetensorsFile -> Either String UnetWeights
loadUnetWeights st = do
  c1 <- loadLayer st "conv2d_1" (9*1) 16 16
  c2 <- loadLayer st "conv2d_2" (9*16) 16 16
  c3 <- loadLayer st "conv2d_3" (9*16) 32 32
  c4 <- loadLayer st "conv2d_4" (9*32) 32 32
  c5 <- loadLayer st "conv2d_5" (9*32) 64 64
  c6 <- loadLayer st "conv2d_6" (9*64) 64 64
  c7 <- loadLayer st "conv2d_7" (9*64) 128 128
  c8 <- loadLayer st "conv2d_8" (9*128) 128 128
  c9 <- loadLayer st "conv2d_9" (9*128) 128 128
  c10 <- loadLayer st "conv2d_10" (9*128) 128 128
  c11 <- loadLayer st "conv2d_11" (9*128) 256 256
  c12 <- loadLayer st "conv2d_12" (9*256) 256 256
  t1 <- loadLayer st "conv2d_transpose_1" 256 (4*128) 128
  c13 <- loadLayer st "conv2d_13" (9*256) 128 128
  c14 <- loadLayer st "conv2d_14" (9*128) 128 128
  t2 <- loadLayer st "conv2d_transpose_2" 128 (4*128) 128
  c15 <- loadLayer st "conv2d_15" (9*256) 64 64
  c16 <- loadLayer st "conv2d_16" (9*64) 64 64
  t3 <- loadLayer st "conv2d_transpose_3" 64 (4*64) 64
  c17 <- loadLayer st "conv2d_17" (9*128) 32 32
  c18 <- loadLayer st "conv2d_18" (9*32) 32 32
  t4 <- loadLayer st "conv2d_transpose_4" 32 (4*32) 32
  c19 <- loadLayer st "conv2d_19" (9*64) 16 16
  c20 <- loadLayer st "conv2d_20" (9*16) 16 16
  t5 <- loadLayer st "conv2d_transpose_5" 16 (4*16) 16
  c21 <- loadLayer st "conv2d_21" (9*32) 16 16
  c22 <- loadLayer st "conv2d_22" (9*16) 16 16
  c23 <- loadLayer st "conv2d_23" 16 1 1
  pure (MkUnetWeights
    c1.kernel c1.bias c2.kernel c2.bias c3.kernel c3.bias c4.kernel c4.bias
    c5.kernel c5.bias c6.kernel c6.bias c7.kernel c7.bias c8.kernel c8.bias
    c9.kernel c9.bias c10.kernel c10.bias c11.kernel c11.bias c12.kernel c12.bias
    t1.kernel t1.bias c13.kernel c13.bias c14.kernel c14.bias
    t2.kernel t2.bias c15.kernel c15.bias c16.kernel c16.bias
    t3.kernel t3.bias c17.kernel c17.bias c18.kernel c18.bias
    t4.kernel t4.bias c19.kernel c19.bias c20.kernel c20.bias
    t5.kernel t5.bias c21.kernel c21.bias c22.kernel c22.bias
    c23.kernel c23.bias)

public export
record TensorStats where
  constructor MkTensorStats
  layerName : String
  height, width, channels : Nat
  minVal, maxVal, meanVal, l2Norm : Double
  first4 : List Double

public export
Show TensorStats where
  show s = s.layerName ++ " [" ++ show s.height ++ "," ++ show s.width ++ "," ++ show s.channels ++ "]"
        ++ " min=" ++ show s.minVal ++ " max=" ++ show s.maxVal ++ " mean=" ++ show s.meanVal ++ " l2=" ++ show s.l2Norm

export
vectorStats : String -> (h, w, c : Nat) -> Vector n Double -> TensorStats
vectorStats name h w c v = case extLenS (shape v) of
  Val Z => MkTensorStats name h w c 0.0 0.0 0.0 0.0 []
  Val (S m) =>
    let v0 = index1 v FZ
        step : (Double, Double, Double, Double) -> Double -> (Double, Double, Double, Double)
        step (a, b, s, q) x = (if x < a then x else a, if x > b then x else b, s + x, q + x * x)
        acc = foldlArray step (v0, v0, 0.0, 0.0) v
        f4 = mapMaybe (\k => map (index1 v) (checkIndex (S m) k)) (take (S m) [0, 1, 2, 3])
    in case acc of
      (mn, mx, sm, sq) => MkTensorStats name h w c mn mx (sm / cast {to = Double} (the Int (cast (S m)))) (sqrt sq) f4

public export
record TapResult (oh, ow : Nat) where
  constructor MkTapResult
  output : Vector (oh * ow) Double
  layerStats : List TensorStats
  tapped : Maybe (List Nat, DPair Nat (\n => Vector n Double))

mul2, mul4, mul8, mul16, mul32 : Nat -> Nat
mul2 n = 2 * n
mul4 n = 2 * mul2 n
mul8 n = 2 * mul4 n
mul16 n = 2 * mul8 n
mul32 n = 2 * mul16 n

record TapAcc where
  constructor MkTapAcc
  wantStats : Bool
  tapName : Maybe String
  statsRev : List TensorStats
  captured : Maybe (List Nat, DPair Nat (\n => Vector n Double))

recordTap : {n : Nat} -> String -> (h, w, c : Nat) -> Vector n Double -> TapAcc -> TapAcc
recordTap {n} name h w c vec st = MkTapAcc st.wantStats st.tapName
  (if st.wantStats then vectorStats name h w c vec :: st.statsRev else st.statsRev)
  (case st.tapName of Just target => if target == name then Just ([h, w, c], (n ** vec)) else st.captured; Nothing => st.captured)

convPair : {h, pw, cin, cout : Nat} -> (String, String) -> Vector (h * pw * cin) Double
        -> KernelMatrix (9 * cin) cout -> Vector cout Double -> KernelMatrix (9 * cout) cout -> Vector cout Double
        -> TapAcc -> (Vector (h * pw * cout) Double, TapAcc)
convPair {h} {pw} {cin} {cout} (n1, n2) x k1 b1 k2 b2 st =
  let y1 = conv2d3x3SameRelu h pw cin cout x (kernelVec k1) b1
      y2 = conv2d3x3SameRelu h pw cout cout y1 (kernelVec k2) b2
  in (y2, recordTap n2 h pw cout y2 (recordTap n1 h pw cout y1 st))

encStage : {oh, ow, cin, cout : Nat} -> (String, String, String) -> Vector ((2*oh) * (2*ow) * cin) Double
        -> KernelMatrix (9 * cin) cout -> Vector cout Double -> KernelMatrix (9 * cout) cout -> Vector cout Double
        -> TapAcc -> (Vector ((2*oh) * (2*ow) * cout) Double, Vector (oh * ow * cout) Double, TapAcc)
encStage {oh} {ow} {cin} {cout} (n1, n2, np) x k1 b1 k2 b2 st =
  let (sk, st1) = convPair {h = 2*oh} {pw = 2*ow} (n1, n2) x k1 b1 k2 b2 st
      pl = maxPool2x2 oh ow cout sk
  in (sk, pl, recordTap np oh ow cout pl st1)

decStage : {ih, iw, cin, coutUp, coutConv, cskip : Nat} -> (String, String, String)
        -> Vector (ih * iw * cin) Double -> KernelMatrix cin (4 * coutUp) -> Vector coutUp Double -> Vector ((2*ih)*(2*iw)*cskip) Double
        -> KernelMatrix (9 * (coutUp + cskip)) coutConv -> Vector coutConv Double -> KernelMatrix (9 * coutConv) coutConv -> Vector coutConv Double
        -> TapAcc -> (Vector ((2*ih)*(2*iw)*coutConv) Double, TapAcc)
decStage {ih} {iw} {cin} {coutUp} {coutConv} {cskip} (nc, n1, n2) x tk tb sk k1 b1 k2 b2 st =
  let u = convTranspose2x2BiasConcat ih iw cin coutUp cskip x (kernelVec tk) tb sk
  in convPair {h = 2*ih} {pw = 2*iw} {cin = coutUp + cskip} {cout = coutConv} (n1, n2) u k1 b1 k2 b2
       (recordTap nc (2*ih) (2*iw) (coutUp + cskip) u st)

runBase : UnetWeights -> (bh, bw, crop : Nat) -> Bool -> Maybe String -> Vector (mul32 bh * mul32 bw) Double
       -> TapResult (minus (mul32 bh) (2 * crop)) (minus (mul32 bw) (2 * crop))
runBase w bh bw crop wantStats tapLayer input =
  let inp1 : Vector (mul32 bh * mul32 bw * 1) Double
      inp1 = rewrite multOneRightNeutral (mul32 bh * mul32 bw) in input
      st0 = MkTapAcc wantStats tapLayer [] Nothing
      e1  = encStage {oh = mul16 bh} {ow = mul16 bw} {cin = 1}   {cout = 16}  ("conv2d_1", "conv2d_2", "max_pooling2d_1") inp1 w.c1k w.c1b w.c2k w.c2b st0
      e2  = encStage {oh = mul8 bh}  {ow = mul8 bw}  {cin = 16}  {cout = 32}  ("conv2d_3", "conv2d_4", "max_pooling2d_2") (Builtin.fst (Builtin.snd e1)) w.c3k w.c3b w.c4k w.c4b (Builtin.snd (Builtin.snd e1))
      e3  = encStage {oh = mul4 bh}  {ow = mul4 bw}  {cin = 32}  {cout = 64}  ("conv2d_5", "conv2d_6", "max_pooling2d_3") (Builtin.fst (Builtin.snd e2)) w.c5k w.c5b w.c6k w.c6b (Builtin.snd (Builtin.snd e2))
      e4  = encStage {oh = mul2 bh}  {ow = mul2 bw}  {cin = 64}  {cout = 128} ("conv2d_7", "conv2d_8", "max_pooling2d_4") (Builtin.fst (Builtin.snd e3)) w.c7k w.c7b w.c8k w.c8b (Builtin.snd (Builtin.snd e3))
      e5  = encStage {oh = bh}       {ow = bw}       {cin = 128} {cout = 128} ("conv2d_9", "conv2d_10", "max_pooling2d_5") (Builtin.fst (Builtin.snd e4)) w.c9k w.c9b w.c10k w.c10b (Builtin.snd (Builtin.snd e4))
      e6  = convPair {h = bh}        {pw = bw}       {cin = 128} {cout = 256} ("conv2d_11", "conv2d_12") (Builtin.fst (Builtin.snd e5)) w.c11k w.c11b w.c12k w.c12b (Builtin.snd (Builtin.snd e5))
      e7  = decStage {ih = bh}       {iw = bw}       {cin = 256} {coutUp = 128} {coutConv = 128} {cskip = 128} ("concatenate_1", "conv2d_13", "conv2d_14") (Builtin.fst e6) w.t1k w.t1b (Builtin.fst e5) w.c13k w.c13b w.c14k w.c14b (Builtin.snd e6)
      e8  = decStage {ih = mul2 bh}  {iw = mul2 bw}  {cin = 128} {coutUp = 128} {coutConv = 64}  {cskip = 128} ("concatenate_2", "conv2d_15", "conv2d_16") (Builtin.fst e7) w.t2k w.t2b (Builtin.fst e4) w.c15k w.c15b w.c16k w.c16b (Builtin.snd e7)
      e9  = decStage {ih = mul4 bh}  {iw = mul4 bw}  {cin = 64}  {coutUp = 64}  {coutConv = 32}  {cskip = 64}  ("concatenate_3", "conv2d_17", "conv2d_18") (Builtin.fst e8) w.t3k w.t3b (Builtin.fst e3) w.c17k w.c17b w.c18k w.c18b (Builtin.snd e8)
      e10 = decStage {ih = mul8 bh}  {iw = mul8 bw}  {cin = 32}  {coutUp = 32}  {coutConv = 16}  {cskip = 32}  ("concatenate_4", "conv2d_19", "conv2d_20") (Builtin.fst e9) w.t4k w.t4b (Builtin.fst e2) w.c19k w.c19b w.c20k w.c20b (Builtin.snd e9)
      e11 = decStage {ih = mul16 bh} {iw = mul16 bw} {cin = 16}  {coutUp = 16}  {coutConv = 16}  {cskip = 16}  ("concatenate_5", "conv2d_21", "conv2d_22") (Builtin.fst e10) w.t5k w.t5b (Builtin.fst e1) w.c21k w.c21b w.c22k w.c22b (Builtin.snd e10)
      x22 = Builtin.fst e11
      st11 = Builtin.snd e11
      x23 : Vector (mul32 bh * mul32 bw) Double
      x23 = rewrite sym (multOneRightNeutral (mul32 bh * mul32 bw)) in conv2d1x1Relu (mul32 bh) (mul32 bw) 16 1 x22 (kernelVec w.c23k) w.c23b
      out = crop2dClamp01 (mul32 bh) (mul32 bw) crop x23
      st12 = recordTap "cropping2d_1" (minus (mul32 bh) (2*crop)) (minus (mul32 bw) (2*crop)) 1 out (recordTap "conv2d_23" (mul32 bh) (mul32 bw) 1 x23 st11)
  in MkTapResult out (reverse st12.statsRev) st12.captured

export
runUnetCpuLoadedWithTap : UnetWeights -> (h, w, crop : Nat) -> Bool -> Maybe String -> Vector (h * w) Double
                       -> Either String (TapResult (minus h (2 * crop)) (minus w (2 * crop)))
runUnetCpuLoadedWithTap weights h w crop wantStats tapLayer input =
  let bh = divNatNZ h 32 ItIsSucc; bw = divNatNZ w 32 ItIsSucc in
  if h == 0 || w == 0 then Left ("U-Net input dimensions must be positive, got " ++ show h ++ "x" ++ show w)
  else if 2 * crop >= h || 2 * crop >= w then Left ("U-Net crop " ++ show crop ++ " leaves empty output for " ++ show h ++ "x" ++ show w)
  else case (decEq h (mul32 bh), decEq w (mul32 bw)) of
    (Yes prfH, Yes prfW) =>
      let res = runBase weights bh bw crop wantStats tapLayer (rewrite sym prfH in rewrite sym prfW in input)
      in Right (rewrite prfH in rewrite prfW in res)
    _ => Left ("U-Net input dimensions must be multiples of 32, got " ++ show h ++ "x" ++ show w)

export runUnetCpuLoaded : UnetWeights -> (h, w, crop : Nat) -> Vector (h * w) Double
                       -> Either String (Vector (minus h (2 * crop) * minus w (2 * crop)) Double)
runUnetCpuLoaded weights h w crop input = map (.output) (runUnetCpuLoadedWithTap weights h w crop False Nothing input)

export runUnetCpuWithTap : SafetensorsFile -> (h, w, crop : Nat) -> Maybe String -> Vector (h * w) Double
                        -> Either String (TapResult (minus h (2 * crop)) (minus w (2 * crop)))
runUnetCpuWithTap st h w crop tapLayer input = loadUnetWeights st >>= \weights => runUnetCpuLoadedWithTap weights h w crop True tapLayer input

export runUnetCpu : SafetensorsFile -> (h, w, crop : Nat) -> Vector (h * w) Double
                 -> Either String (Vector (minus h (2 * crop) * minus w (2 * crop)) Double)
runUnetCpu st h w crop input = loadUnetWeights st >>= \weights => runUnetCpuLoaded weights h w crop input
