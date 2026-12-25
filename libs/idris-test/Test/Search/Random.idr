-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased range witnesses, dependent weight draws, SplitMix64 PRNG, and
||| provenance-typed stream seeds (`LabelStream` vs `RunStream`).
module Test.Search.Random

import Data.Bits
import Data.Fin
import Data.Fin.Properties
import Data.Nat
import Data.So
import Data.Vect

%default total

------------------------------------------------------------------------------
-- Erased Range Witnesses
------------------------------------------------------------------------------

||| Inclusive `Bits64` interval `[lo, hi]` with erased proof `lo <= hi`.
public export
record Range where
  constructor MkRange
  lo : Bits64
  hi : Bits64
  0 ok : So (lo <= hi)

public export
mkRange : (lo, hi : Bits64) -> {auto 0 ok : So (lo <= hi)} -> Range
mkRange lo hi @{ok} = MkRange lo hi ok

public export
parseRange : Bits64 -> Bits64 -> Maybe Range
parseRange lo hi = case choose (lo <= hi) of
  Left ok => Just (MkRange lo hi ok)
  Right _ => Nothing

public export
rangeZeroTo : Bits64 -> Range
rangeZeroTo hi = case choose (0 <= hi) of
  Left ok => MkRange 0 hi ok
  Right _ => MkRange 0 0 Oh

------------------------------------------------------------------------------
-- Dependent Weight Vectors
------------------------------------------------------------------------------

public export
sumWeights : Vect n Nat -> Nat
sumWeights []        = 0
sumWeights (w :: ws) = w + sumWeights ws

0 subFromBound : (k, w, rest : Nat) -> LT k (w + rest) -> So (not (k < w)) -> LT (minus k w) rest
subFromBound k     Z     rest lt           _     = rewrite minusZeroRight k in lt
subFromBound Z     (S w) rest _            notLt = absurd notLt
subFromBound (S k) (S w) rest (LTESucc lt) notLt = subFromBound k w rest lt notLt

weightedNat : (ws : Vect (S n) Nat) -> (k : Nat) -> (0 lt : LT k (sumWeights ws)) -> Fin (S n)
weightedNat [w] _ _ = FZ
weightedNat (w :: w' :: ws) k lt = case choose (k < w) of
  Left _     => FZ
  Right notL => FS (weightedNat (w' :: ws) (minus k w) (subFromBound k w (sumWeights (w' :: ws)) lt notL))

||| Map a draw unit in `Fin (sumWeights ws)` to its owning arm in O(length ws).
||| An all-zero weight vector yields `Fin 0`, making zero-weight draws impossible.
public export
weighted : (ws : Vect (S n) Nat) -> Fin (sumWeights ws) -> Fin (S n)
weighted ws i = weightedNat ws (finToNat i) (elemSmallerThanBound i)

------------------------------------------------------------------------------
-- SplitMix64 PRNG and Typed Stream Seeds
------------------------------------------------------------------------------

public export
record Words where
  constructor MkWords
  state : Bits64

public export
Eq Words where a == b = a.state == b.state

public export
Show Words where show w = "Words(" ++ show w.state ++ ")"

public export
mix64 : Bits64 -> Bits64
mix64 z0 =
  let z1 = xor z0 (shiftR z0 30) * 0xBF58476D1CE4E5B9
      z2 = xor z1 (shiftR z1 27) * 0x94D049BB133111EB
  in xor z2 (shiftR z2 31)

public export
nextWord : Words -> (Bits64, Words)
nextWord (MkWords s) =
  let s1 = s + 0x9E3779B97F4A7C15
  in (mix64 s1, MkWords s1)

||| Provenance of a stream: label-fixed (`LabelStream`) or run-seeded (`RunStream`).
public export
data StreamKind = LabelStream | RunStream

public export
record Seed (0 k : StreamKind) where
  constructor MkSeed
  raw : Bits64

||| Search labels are sequences of Unicode scalars. Keep the mixing order
||| stable so a recorded label and case number replay the original sample.
export
labelHash : String -> Bits64
labelHash s =
  let seed = xor (cast (prim__strLength s) * 11400714785074694791) 2870177450012600261
      h = foldl step seed (unpack s)
      x = xor h (shiftR h 37) * 0x165667919E3779F9
  in xor x (shiftR x 32)
  where
    step : Bits64 -> Char -> Bits64
    step acc c = xor (acc + cast (ord c) + 2870177450012600261) (shiftR acc 31) * 11400714785074694791

public export
floorSeed : String -> Seed LabelStream
floorSeed label = MkSeed (mix64 (labelHash label))

public export
steeredSeed : Seed LabelStream -> Seed LabelStream
steeredSeed (MkSeed s) = MkSeed (mix64 (xor s 0x5BD1E99527D4EB2F))

public export
rotatingSeed : Bits64 -> Seed LabelStream -> Seed RunStream
rotatingSeed run (MkSeed fl) = MkSeed (mix64 (xor (mix64 run) (fl * 0x9E3779B185EBCA87)))

public export
fuzzSeed : Seed RunStream -> Seed RunStream
fuzzSeed (MkSeed s) = MkSeed (mix64 (xor s 0x27D4EB2F165667B1))

public export
caseSeed : Seed k -> Nat -> Words
caseSeed (MkSeed s) idx = MkWords (mix64 (xor s ((cast idx + 1) * 0x9E3779B97F4A7C15)))

rejectUniform : Nat -> Bits64 -> Bits64 -> Words -> (Bits64, Words)
rejectUniform Z range _ w = let (x, w1) = nextWord w in (x `mod` range, w1)
rejectUniform (S left) range limit w =
  let (x, w1) = nextWord w
  in if x < limit then (x `mod` range, w1) else rejectUniform left range limit w1

||| Uniform draw from inclusive `Range`. Singleton ranges draw no word.
public export
betweenRange : Words -> Range -> (Bits64, Words)
betweenRange w (MkRange lo hi _) =
  if lo == hi then (lo, w)
  else
    let span = hi - lo
    in if span == 0xFFFFFFFFFFFFFFFF then nextWord w
       else
         let range = span + 1
             rem = (0 - range) `mod` range
             limit = 0 - rem
             (off, w1) = if rem == 0
                           then let (x, w') = nextWord w in (x `mod` range, w')
                           else rejectUniform 64 range limit w
         in (lo + off, w1)

bitWidth64 : Nat -> Bits64 -> Nat
bitWidth64 Z _ = 0
bitWidth64 (S k) x = if x == 0 then 0 else S (bitWidth64 k (shiftR x 1))

pow2Mask : Nat -> Bits64
pow2Mask n = go n 1
  where
    go : Nat -> Bits64 -> Bits64
    go Z acc = acc - 1
    go (S k) acc = if acc >= 0x8000000000000000 then 0xFFFFFFFFFFFFFFFF else go k (acc + acc)

||| End-leaning draw on ranges wider than 256 (1-in-8 toward `lo` or `hi`).
public export
biasedRange : Words -> Range -> (Bits64, Words)
biasedRange w r@(MkRange lo hi _) =
  let span = hi - lo
  in if span <= 255 then betweenRange w r
     else
       let (tag, w1) = nextWord w
       in if (tag .&. 7) /= 0 then betweenRange w1 r
          else
            let bits = bitWidth64 64 span
                (fromHi, w2) = nextWord w1
                (expW, w3) = betweenRange w2 (rangeZeroTo (cast bits))
                maxDist = min span (pow2Mask (cast expW))
                (dist, w4) = betweenRange w3 (rangeZeroTo maxDist)
            in if (fromHi .&. 1) == 1 then (hi - dist, w4) else (lo + dist, w4)
