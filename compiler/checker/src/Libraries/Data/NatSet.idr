-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.NatSet

import Array
import Data.Bits
import Data.DPair
import Data.Nat
import Data.So
import Decidable.Equality
import Linear.Notation

%default total

||| A finite set of naturals: a single 64-bit word when all members lie below
||| 64 (`Small`, with `Small 0` the empty set), or a flat word vector of length
||| at least 2 (`Wide`) whose last word is non-zero. Every set therefore has a
||| single canonical representation, and small sets perform zero heap
||| allocations and zero arbitrary-precision arithmetic.
export
data NatSet : Type where
  Small : Bits64 -> NatSet
  Wide  : (len : Nat) -> (0 _ : LTE 2 len) -> Vector len Bits64 -> NatSet

-- The word with only bit `b` set, for `b` below 64.
%inline
bitAt : Bits64 -> Bits64
bitAt b = prim__shl_Bits64 1 b

-- Fast 64-bit SWAR population count without dictionary dispatch.
%inline
popCount64 : Bits64 -> Nat
popCount64 x0 =
  let x1 = prim__and_Bits64 x0 0x5555555555555555 + prim__and_Bits64 (prim__shr_Bits64 x0 1) 0x5555555555555555
      x2 = prim__and_Bits64 x1 0x3333333333333333 + prim__and_Bits64 (prim__shr_Bits64 x1 2) 0x3333333333333333
      x3 = prim__and_Bits64 (x2 + prim__shr_Bits64 x2 4) 0x0F0F0F0F0F0F0F0F
      x4 = prim__shr_Bits64 (x3 * 0x0101010101010101) 56
  in cast x4

-- Highest set bit of a non-zero 64-bit word (branchless SWAR).
%inline
msbBit64 : Bits64 -> Bits64
msbBit64 x0 =
  let x1 = prim__or_Bits64 x0 (prim__shr_Bits64 x0 1)
      x2 = prim__or_Bits64 x1 (prim__shr_Bits64 x1 2)
      x3 = prim__or_Bits64 x2 (prim__shr_Bits64 x2 4)
      x4 = prim__or_Bits64 x3 (prim__shr_Bits64 x3 8)
      x5 = prim__or_Bits64 x4 (prim__shr_Bits64 x4 16)
      x6 = prim__or_Bits64 x5 (prim__shr_Bits64 x5 32)
  in prim__xor_Bits64 x6 (prim__shr_Bits64 x6 1)

-- De Bruijn bit index for an isolated single bit (`0 .. 63`).
ctz64 : Bits64 -> Int
ctz64 lsb = case prim__shr_Bits64 (lsb * 0x03f79d71b4cb0a89) 58 of
  0  => 0;  1  => 1;  2  => 48; 3  => 2;  4  => 57; 5  => 49; 6  => 28; 7  => 3
  8  => 61; 9  => 58; 10 => 50; 11 => 42; 12 => 38; 13 => 29; 14 => 17; 15 => 4
  16 => 62; 17 => 55; 18 => 59; 19 => 36; 20 => 53; 21 => 51; 22 => 43; 23 => 22
  24 => 45; 25 => 39; 26 => 33; 27 => 30; 28 => 24; 29 => 18; 30 => 12; 31 => 5
  32 => 63; 33 => 47; 34 => 56; 35 => 27; 36 => 60; 37 => 41; 38 => 37; 39 => 16
  40 => 54; 41 => 35; 42 => 52; 43 => 21; 44 => 44; 45 => 32; 46 => 23; 47 => 11
  48 => 46; 49 => 26; 50 => 40; 51 => 15; 52 => 34; 53 => 20; 54 => 31; 55 => 10
  56 => 25; 57 => 14; 58 => 19; 59 => 9;  60 => 13; 61 => 8;  62 => 7;  _  => 6

-- Erased arithmetic helpers: zero run-time cost.
0 notLtToLte : (a, b : Nat) -> So (not (a < b)) -> LTE b a
notLtToLte _     Z     _   = LTEZero
notLtToLte Z     (S _) prf = absurd prf
notLtToLte (S a) (S b) prf = LTESucc (notLtToLte a b prf)

0 ge2ToPos : LTE 2 n -> LT 0 n
ge2ToPos = lteSuccLeft

0 predLtOfGe2 : (n : Nat) -> LTE 2 n -> LT (pred n) n
predLtOfGe2 (S (S _)) _ = reflexive

0 lteAddLeft : (a, b : Nat) -> LTE b (a + b)
lteAddLeft a b = replace {p = LTE b} (plusCommutative b a) (lteAddRight b)

pairVec : Bits64 -> Bits64 -> Vector 2 Bits64
pairVec w0 w1 = unrestricted $ LArray.withArray [<2] w0 $ \arr =>
  LArray.freeze (LArray.write1 arr (FS FZ) w1)

-- Copy `left` words from `src[si..]` into `dst[di..]`.
copyWords : Vector m Bits64 -> (si : Nat) -> (1 _ : LArray [<n] Bits64) -> (di, left : Nat) ->
            (0 _ : LTE (si + left) m) -> (0 _ : LTE (di + left) n) -> LArray [<n] Bits64
copyWords _ _ dst _ Z _ _ = dst
copyWords src si dst di (S left) fm fn =
  let 0 nextM = replace {p = \x => LTE x m} (sym (plusSuccRightSucc si left)) fm
      0 nextN = replace {p = \x => LTE x n} (sym (plusSuccRightSucc di left)) fn
      0 ltM   = transitive (lteAddRight (S si)) nextM
      0 ltN   = transitive (lteAddRight (S di)) nextN
      w       = index1 src (natToFinLT si {prf = ltM})
  in copyWords src (S si) (LArray.write1 dst (natToFinLT di {prf = ltN}) w) (S di) left nextM nextN

-- Return a fresh copy of `v` with slot `idx` overwritten by `w`.
updateWord : (len : Nat) -> Vector len Bits64 -> Fin len -> Bits64 -> Vector len Bits64
updateWord len v idx w = unrestricted $ LArray.withArray [<len] 0 $ \arr =>
  LArray.freeze (LArray.write1 (copyWords v 0 arr 0 len reflexive reflexive) idx w)

-- Highest index below `k` holding a non-zero word, if any.
findLastNonZero : (v : Vector len Bits64) -> (k : Nat) -> (0 _ : LTE k len) ->
                  Maybe (Subset Nat (\i => LT i len))
findLastNonZero _ Z _ = Nothing
findLastNonZero v (S j) fits =
  if index1 v (natToFinLT j {prf = fits}) /= 0
    then Just (Element j fits)
    else findLastNonZero v j (lteSuccLeft fits)

-- Canonicalize a word vector: trim trailing zero words and collapse widths < 2
-- to `Small`, keeping `v` without copying when it is already canonical.
normalize : (len : Nat) -> Vector len Bits64 -> NatSet
normalize len v = case findLastNonZero v len reflexive of
  Nothing => Small 0
  Just (Element Z lt0) => Small (index1 v (natToFinLT 0 {prf = lt0}))
  Just (Element (S hi) ltHi) =>
    case decEq (S (S hi)) len of
      Yes Refl => Wide (S (S hi)) (LTESucc (LTESucc LTEZero)) v
      No _ =>
        Wide (S (S hi)) (LTESucc (LTESucc LTEZero)) $
          unrestricted $ LArray.withArray [<S (S hi)] 0 $ \arr =>
            LArray.freeze (copyWords v 0 arr 0 (S (S hi)) ltHi reflexive)

-- Shift `left` words from `src[si..]` up by `b` (`1 <= b <= 63`), writing to
-- `dst[di..]` and carrying overflow bits into the next word.
shiftUpCopy : (b : Bits64) -> Vector m Bits64 -> (si, left : Nat) ->
              (1 _ : LArray [<n] Bits64) -> (di : Nat) -> (carry : Bits64) ->
              (0 _ : LTE (si + left) m) -> (0 _ : LTE (di + left) n) -> LArray [<n] Bits64
shiftUpCopy _ _ _ Z dst _ _ _ _ = dst
shiftUpCopy b src si (S left) dst di carry fm fn =
  let 0 nextM = replace {p = \x => LTE x m} (sym (plusSuccRightSucc si left)) fm
      0 nextN = replace {p = \x => LTE x n} (sym (plusSuccRightSucc di left)) fn
      0 ltM   = transitive (lteAddRight (S si)) nextM
      0 ltN   = transitive (lteAddRight (S di)) nextN
      w       = index1 src (natToFinLT si {prf = ltM})
      out     = prim__or_Bits64 (prim__shl_Bits64 w b) carry
      carry'  = prim__shr_Bits64 w (64 - b)
  in shiftUpCopy b src (S si) left (LArray.write1 dst (natToFinLT di {prf = ltN}) out) (S di) carry' nextM nextN

-- First-order pairwise bitwise AND / OR into `dst[done..]` (no closure dispatch).
zipAndWords : Vector m1 Bits64 -> Vector m2 Bits64 ->
              (1 _ : LArray [<n] Bits64) -> (done, left : Nat) ->
              (0 _ : LTE (done + left) m1) -> (0 _ : LTE (done + left) m2) ->
              (0 _ : LTE (done + left) n) -> LArray [<n] Bits64
zipAndWords _ _ dst _ Z _ _ _ = dst
zipAndWords v1 v2 dst done (S left) f1 f2 fn =
  let 0 n1  = replace {p = \x => LTE x m1} (sym (plusSuccRightSucc done left)) f1
      0 n2  = replace {p = \x => LTE x m2} (sym (plusSuccRightSucc done left)) f2
      0 nn  = replace {p = \x => LTE x n}  (sym (plusSuccRightSucc done left)) fn
      0 lt1 = transitive (lteAddRight (S done)) n1
      0 lt2 = transitive (lteAddRight (S done)) n2
      0 ltn = transitive (lteAddRight (S done)) nn
      w     = prim__and_Bits64 (index1 v1 (natToFinLT done {prf = lt1}))
                               (index1 v2 (natToFinLT done {prf = lt2}))
  in zipAndWords v1 v2 (LArray.write1 dst (natToFinLT done {prf = ltn}) w) (S done) left n1 n2 nn

zipOrWords : Vector m1 Bits64 -> Vector m2 Bits64 ->
             (1 _ : LArray [<n] Bits64) -> (done, left : Nat) ->
             (0 _ : LTE (done + left) m1) -> (0 _ : LTE (done + left) m2) ->
             (0 _ : LTE (done + left) n) -> LArray [<n] Bits64
zipOrWords _ _ dst _ Z _ _ _ = dst
zipOrWords v1 v2 dst done (S left) f1 f2 fn =
  let 0 n1  = replace {p = \x => LTE x m1} (sym (plusSuccRightSucc done left)) f1
      0 n2  = replace {p = \x => LTE x m2} (sym (plusSuccRightSucc done left)) f2
      0 nn  = replace {p = \x => LTE x n}  (sym (plusSuccRightSucc done left)) fn
      0 lt1 = transitive (lteAddRight (S done)) n1
      0 lt2 = transitive (lteAddRight (S done)) n2
      0 ltn = transitive (lteAddRight (S done)) nn
      w     = prim__or_Bits64 (index1 v1 (natToFinLT done {prf = lt1}))
                              (index1 v2 (natToFinLT done {prf = lt2}))
  in zipOrWords v1 v2 (LArray.write1 dst (natToFinLT done {prf = ltn}) w) (S done) left n1 n2 nn

export %inline
empty : NatSet
empty = Small 0

export
elem : Nat -> NatSet -> Bool
elem n (Small w) =
  let k : Int = cast n in
  if prim__shr_Int k 6 == 0
    then prim__and_Bits64 w (bitAt (cast (prim__and_Int k 63))) /= 0
    else False
elem n (Wide len _ v) =
  let k : Int = cast n
      q : Int = prim__shr_Int k 6
      b : Bits64 = cast (prim__and_Int k 63) in
  if q < 0
    then False
    else case checkIndex len (cast q) of
           Nothing => False
           Just i  => prim__and_Bits64 (index1 v i) (bitAt b) /= 0

export
drop : NatSet -> List a -> List a
drop (Small w) xs = goSmall w xs
  where
    goSmall : Bits64 -> List a -> List a
    goSmall 0 xs = xs
    goSmall _ [] = []
    goSmall bits (x :: xs) =
      if prim__and_Bits64 bits 1 /= 0
        then goSmall (prim__shr_Bits64 bits 1) xs
        else x :: goSmall (prim__shr_Bits64 bits 1) xs
drop ds xs = go 0 xs
  where
    go : Nat -> List a -> List a
    go _ [] = []
    go i (x :: xs)
        = if NatSet.elem i ds
             then go (S i) xs
             else x :: go (S i) xs

-- The elements at the set's positions, read directly: the complement a
-- `drop` would need is no finite set.
export
take : NatSet -> List a -> List a
take (Small w) xs = goSmall w xs
  where
    goSmall : Bits64 -> List a -> List a
    goSmall 0 _ = []
    goSmall _ [] = []
    goSmall bits (x :: xs) =
      if prim__and_Bits64 bits 1 /= 0
        then x :: goSmall (prim__shr_Bits64 bits 1) xs
        else goSmall (prim__shr_Bits64 bits 1) xs
take ds xs = go 0 xs
  where
    go : Nat -> List a -> List a
    go _ [] = []
    go i (x :: xs)
        = if NatSet.elem i ds
             then x :: go (S i) xs
             else go (S i) xs

export %inline
isEmpty : NatSet -> Bool
isEmpty (Small w) = w == 0
isEmpty (Wide _ _ _) = False

export
size : NatSet -> Nat
size (Small w) = popCount64 w
size (Wide len _ v) = sumWords v len reflexive 0
  where
    sumWords : Vector len Bits64 -> (k : Nat) -> (0 _ : LTE k len) -> Nat -> Nat
    sumWords _ Z _ acc = acc
    sumWords v (S j) fits acc =
      sumWords v j (lteSuccLeft fits) (acc + popCount64 (index1 v (natToFinLT j {prf = fits})))

export
insert : Nat -> NatSet -> NatSet
insert n ns@(Small w) =
  let k : Int = cast n
      q : Int = prim__shr_Int k 6
      m : Bits64 = bitAt (cast (prim__and_Int k 63)) in
  if q == 0
    then let w' = prim__or_Bits64 w m in
         if w == w' then ns else Small w'
    else case cast {to = Nat} q of
           Z    => let w' = prim__or_Bits64 w m in
                   if w == w' then ns else Small w'
           S qm =>
             Wide (S (S qm)) (LTESucc (LTESucc LTEZero)) $
               unrestricted $ LArray.withArray [<S (S qm)] 0 $ \arr =>
                 let arr1 = if w == 0 then arr else LArray.write1 arr FZ w
                     arr2 = LArray.write1 arr1 (natToFinLT (S qm) {prf = reflexive}) m
                 in LArray.freeze arr2
insert n ns@(Wide len ge2 v) =
  let k : Int = cast n
      q : Int = prim__shr_Int k 6
      m : Bits64 = bitAt (cast (prim__and_Int k 63)) in
  if q < 0
    then ns
    else let qNat : Nat = cast q in
         case choose (qNat < len) of
           Left below =>
             let i  = natToFinLt qNat @{below}
                 w  = index1 v i
                 w' = prim__or_Bits64 w m
             in if w == w'
                  then ns
                  else Wide len ge2 (updateWord len v i w')
           Right notBelow =>
             let 0 lenLeQ   : LTE len qNat     = notLtToLte qNat len notBelow
                 0 ge2New   : LTE 2 (S qNat)   = transitive ge2 (lteSuccRight lenLeQ)
                 0 lenLeNew : LTE len (S qNat) = lteSuccRight lenLeQ
             in Wide (S qNat) ge2New $
                  unrestricted $ LArray.withArray [<S qNat] 0 $ \arr =>
                    let arr1 = copyWords v 0 arr 0 len reflexive lenLeNew
                        arr2 = LArray.write1 arr1 (natToFinLT qNat {prf = reflexive}) m
                    in LArray.freeze arr2

export
delete : Nat -> NatSet -> NatSet
delete n ns@(Small w) =
  let k : Int = cast n in
  if prim__shr_Int k 6 == 0
    then let w' = prim__and_Bits64 w (prim__xor_Bits64 (bitAt (cast (prim__and_Int k 63))) 0xFFFFFFFFFFFFFFFF) in
         if w == w' then ns else Small w'
    else ns
delete n ns@(Wide len ge2 v) =
  let k : Int = cast n
      q : Int = prim__shr_Int k 6
      m : Bits64 = bitAt (cast (prim__and_Int k 63)) in
  if q < 0
    then ns
    else let qNat : Nat = cast q in
         case choose (qNat < len) of
           Right _ => ns
           Left below =>
             let i  = natToFinLt qNat @{below}
                 w  = index1 v i
                 w' = prim__and_Bits64 w (prim__xor_Bits64 m 0xFFFFFFFFFFFFFFFF)
             in if w == w'
                  then ns
                  else let v' = updateWord len v i w' in
                       if S qNat == len && w' == 0
                         then normalize len v'
                         else Wide len ge2 v'

-- Read only the set bits of a 64-bit word starting at `base`, prepending them
-- in ascending order onto `acc` in O(popcount) tail-recursive steps.
wordBits : (left : Nat) -> (base : Int) -> Bits64 -> List Nat -> List Nat
wordBits Z _ _ acc = acc
wordBits (S k) base w acc =
  if w == 0
    then acc
    else let msb = msbBit64 w
             bit = ctz64 msb
         in wordBits k base (prim__xor_Bits64 w msb) (cast (base + bit) :: acc)

export
toList : NatSet -> List Nat
toList (Small w) = wordBits 64 0 w []
toList (Wide len _ v) = walkDown v len reflexive []
  where
    walkDown : Vector len Bits64 -> (k : Nat) -> (0 _ : LTE k len) -> List Nat -> List Nat
    walkDown _ Z _ acc = acc
    walkDown v (S j) fits acc =
      let w = index1 v (natToFinLT j {prf = fits}) in
      walkDown v j (lteSuccLeft fits) (wordBits 64 (prim__shl_Int (cast j) 6) w acc)

export
Show NatSet where
  show ns = show (NatSet.toList ns)

export
partition : NatSet -> List a -> (List a, List a)
partition (Small w) xs = goSmall w xs
  where
    goSmall : Bits64 -> List a -> (List a, List a)
    goSmall 0 xs = ([], xs)
    goSmall _ [] = ([], [])
    goSmall bits (x :: xs) =
      let (ts, fs) = goSmall (prim__shr_Bits64 bits 1) xs in
      if prim__and_Bits64 bits 1 /= 0
        then (x :: ts, fs)
        else (ts, x :: fs)
partition ps xs = go 0 xs
  where
    go : Nat -> List a -> (List a, List a)
    go _ [] = ([], [])
    go i (x :: xs)
      = let (ts, fs) = go (S i) xs in
        if NatSet.elem i ps
           then (x :: ts, fs)
           else (ts, x :: fs)

export
intersection : NatSet -> NatSet -> NatSet
intersection (Small x) (Small y) = Small (prim__and_Bits64 x y)
intersection (Small 0) _ = Small 0
intersection _ (Small 0) = Small 0
intersection (Small x) (Wide _ ge2 v) =
  Small (prim__and_Bits64 x (index1 v (natToFinLT 0 {prf = ge2ToPos ge2})))
intersection (Wide _ ge2 v) (Small y) =
  Small (prim__and_Bits64 (index1 v (natToFinLT 0 {prf = ge2ToPos ge2})) y)
intersection (Wide l1 _ v1) (Wide l2 _ v2) =
  case choose (l1 < l2) of
    Left below =>
      let 0 l1LeL2 = lteSuccLeft (ltOpReflectsLT l1 l2 below) in
      normalize l1 $ unrestricted $ LArray.withArray [<l1] 0 $ \arr =>
        LArray.freeze (zipAndWords v1 v2 arr 0 l1 reflexive l1LeL2 reflexive)
    Right notBelow =>
      let 0 l2LeL1 = notLtToLte l1 l2 notBelow in
      normalize l2 $ unrestricted $ LArray.withArray [<l2] 0 $ \arr =>
        LArray.freeze (zipAndWords v1 v2 arr 0 l2 l2LeL1 reflexive reflexive)

-- Union two `Wide` sets where `l1 <= l2`: the result has width `l2` and its
-- last word is non-zero (either `v2`'s own or OR-ed with `v1`'s).
unionWideLe : (l1, l2 : Nat) -> (0 _ : LTE l1 l2) -> (0 _ : LTE 2 l2) ->
              Vector l1 Bits64 -> Vector l2 Bits64 -> NatSet
unionWideLe l1 l2 le g2 v1 v2 =
  let 0 fits2 : LTE (l1 + minus l2 l1) l2
              = replace {p = \x => LTE x l2}
                  (sym (trans (plusCommutative l1 (minus l2 l1)) (plusMinusLte l1 l2 le)))
                  reflexive
  in Wide l2 g2 $ unrestricted $ LArray.withArray [<l2] 0 $ \arr =>
       let arr1 = zipOrWords v1 v2 arr 0 l1 reflexive le le
           arr2 = copyWords v2 l1 arr1 l1 (minus l2 l1) fits2 fits2
       in LArray.freeze arr2

export
union : NatSet -> NatSet -> NatSet
union (Small x) (Small y) = Small (prim__or_Bits64 x y)
union (Small 0) ys = ys
union xs (Small 0) = xs
union (Small x) ns@(Wide len ge2 v) =
  let i0 = natToFinLT 0 {prf = ge2ToPos ge2}
      w0 = index1 v i0
      w' = prim__or_Bits64 w0 x
  in if w0 == w' then ns else Wide len ge2 (updateWord len v i0 w')
union ns@(Wide len ge2 v) (Small y) =
  let i0 = natToFinLT 0 {prf = ge2ToPos ge2}
      w0 = index1 v i0
      w' = prim__or_Bits64 w0 y
  in if w0 == w' then ns else Wide len ge2 (updateWord len v i0 w')
union (Wide l1 g1 v1) (Wide l2 g2 v2) =
  case choose (l1 < l2) of
    Left below =>
      unionWideLe l1 l2 (lteSuccLeft (ltOpReflectsLT l1 l2 below)) g2 v1 v2
    Right notBelow =>
      unionWideLe l2 l1 (notLtToLte l1 l2 notBelow) g1 v2 v1

export
intersectAll : List NatSet -> NatSet
intersectAll [] = Small 0
intersectAll (x :: xs) = go x xs
  where
    go : NatSet -> List NatSet -> NatSet
    go (Small 0) _ = Small 0
    go acc [] = acc
    go acc (y :: ys) = go (intersection acc y) ys

export
allLessThan : Nat -> NatSet
allLessThan n =
  let k : Int = cast n
      q : Int = prim__shr_Int k 6
      b : Bits64 = cast (prim__and_Int k 63) in
  if q <= 0
    then Small (bitAt b - 1)
    else case cast {to = Nat} q of
           Z => Small (bitAt b - 1)
           S Z =>
             if b == 0
               then Small oneBits
               else Wide 2 (LTESucc (LTESucc LTEZero)) (pairVec oneBits (bitAt b - 1))
           S (S qm) =>
             if b == 0
               then Wide (S (S qm)) (LTESucc (LTESucc LTEZero)) $
                      unrestricted $ LArray.withArray [<S (S qm)] oneBits LArray.freeze
               else Wide (S (S (S qm))) (LTESucc (LTESucc LTEZero)) $
                      unrestricted $ LArray.withArray [<S (S (S qm))] oneBits $ \arr =>
                        LArray.freeze (LArray.write1 arr (natToFinLT (S (S qm)) {prf = reflexive}) (bitAt b - 1))

export
overwrite : a -> NatSet -> List a -> List a
overwrite c (Small w) xs = goSmall w xs
  where
    goSmall : Bits64 -> List a -> List a
    goSmall 0 xs = xs
    goSmall _ [] = []
    goSmall bits (x :: xs) =
      if prim__and_Bits64 bits 1 /= 0
        then c :: goSmall (prim__shr_Bits64 bits 1) xs
        else x :: goSmall (prim__shr_Bits64 bits 1) xs
overwrite c ds xs = go 0 xs
  where
    go : Nat -> List a -> List a
    go _ [] = []
    go i (x :: xs)
        = if NatSet.elem i ds
             then c :: go (S i) xs
             else x :: go (S i) xs

-- Shift a `Wide` vector down by 1 bit, each word taking bit 0 of the next word
-- into bit 63, then canonicalizing if the top word became zero.
popZWide : (len : Nat) -> (0 _ : LTE 2 len) -> Vector len Bits64 -> NatSet
popZWide len ge2 v = normalize len $ unrestricted $ LArray.withArray [<len] 0 $ \arr =>
    LArray.freeze (go 0 len reflexive arr)
  where
    go : (done, left : Nat) -> (0 _ : done + left = len) -> (1 _ : LArray [<len] Bits64) -> LArray [<len] Bits64
    go _ Z _ arr = arr
    go done (S left) eq arr =
      let 0 next  = trans (plusSuccRightSucc done left) eq
          0 ltCur = replace {p = LTE (S done)} next (lteAddRight (S done))
          cur     = index1 v (natToFinLT done {prf = ltCur})
          hiBit : Bits64 = case left of
            Z => 0
            S l' =>
              let 0 ltNext : LT (S done) len
                           = replace {p = LTE (S (S done))}
                               (trans (plusSuccRightSucc (S done) l') next)
                               (lteAddRight (S (S done)))
              in prim__shl_Bits64 (index1 v (natToFinLT (S done) {prf = ltNext})) 63
          w = prim__or_Bits64 (prim__shr_Bits64 cur 1) hiBit
      in go (S done) left next (LArray.write1 arr (natToFinLT done {prf = ltCur}) w)

-- Pop the zero (whether or not in the set) and shift all the
-- other positions by -1 (useful when coming back from under
-- a binder)
export %inline
popZ : NatSet -> NatSet
popZ (Small w) = Small (prim__shr_Bits64 w 1)
popZ (Wide len ge2 v) = popZWide len ge2 v

-- Shift a `Wide` vector up by `b` bits (`1 <= b <= 63`) and prepend `qNat`
-- zero words, in one allocation.
shiftUpWide : (qNat : Nat) -> (b : Bits64) -> (len : Nat) -> (0 _ : LTE 2 len) ->
              Vector len Bits64 -> NatSet
shiftUpWide qNat b len ge2 v =
  let topW     = index1 v (natToFinLT (pred len) {prf = predLtOfGe2 len ge2})
      topCarry = prim__shr_Bits64 topW (64 - b)
  in if topCarry == 0
       then let 0 ge2New = transitive ge2 (lteAddLeft qNat len) in
            Wide (qNat + len) ge2New $ unrestricted $ LArray.withArray [<qNat + len] 0 $ \arr =>
              LArray.freeze (shiftUpCopy b v 0 len arr qNat 0 reflexive reflexive)
       else let 0 ge2New  = transitive (lteSuccRight ge2) (lteAddLeft qNat (S len))
                0 fitsLen : LTE (qNat + len) (qNat + S len)
                          = replace {p = LTE (qNat + len)} (plusSuccRightSucc qNat len) (lteSuccRight reflexive)
                0 ltLast  : LT (qNat + len) (qNat + S len)
                          = replace {p = LTE (S (qNat + len))} (plusSuccRightSucc qNat len) reflexive
            in Wide (qNat + S len) ge2New $ unrestricted $ LArray.withArray [<qNat + S len] 0 $ \arr =>
                 let arr1 = shiftUpCopy b v 0 len arr qNat 0 reflexive fitsLen
                     arr2 = LArray.write1 arr1 (natToFinLT (qNat + len) {prf = ltLast}) topCarry
                 in LArray.freeze arr2

-- Add a 'new' Zero (not in the set) and shift all the
-- other positions by +1 (useful when going under a binder)
export %inline
addZ : NatSet -> NatSet
addZ (Small 0) = Small 0
addZ (Small w) =
  let carry = prim__shr_Bits64 w 63 in
  if carry == 0
    then Small (prim__shl_Bits64 w 1)
    else Wide 2 (LTESucc (LTESucc LTEZero)) (pairVec (prim__shl_Bits64 w 1) carry)
addZ (Wide len ge2 v) = shiftUpWide 0 1 len ge2 v

shiftSmall : Bits64 -> Bits64 -> NatSet
shiftSmall w 0 = Small w
shiftSmall w b =
  let lo = prim__shl_Bits64 w b
      hi = prim__shr_Bits64 w (64 - b) in
  if hi == 0
    then Small lo
    else Wide 2 (LTESucc (LTESucc LTEZero)) (pairVec lo hi)

-- Add `n` new positions below the set's (none in the set) and shift the
-- others by `+n`: the bits below 64 are shifted in, then whole zero words
-- go below, none where the set is empty.
export
addNs : Nat -> NatSet -> NatSet
addNs _ (Small 0) = Small 0
addNs n (Small w) =
  let k : Int = cast n
      q : Int = prim__shr_Int k 6
      b : Bits64 = cast (prim__and_Int k 63) in
  if q <= 0
    then shiftSmall w b
    else case cast {to = Nat} q of
           Z => shiftSmall w b
           S qm =>
             if b == 0
               then Wide (S (S qm)) (LTESucc (LTESucc LTEZero)) $
                      unrestricted $ LArray.withArray [<S (S qm)] 0 $ \arr =>
                        LArray.freeze (LArray.write1 arr (natToFinLT (S qm) {prf = reflexive}) w)
               else let lo = prim__shl_Bits64 w b
                        hi = prim__shr_Bits64 w (64 - b) in
                    if hi == 0
                      then Wide (S (S qm)) (LTESucc (LTESucc LTEZero)) $
                             unrestricted $ LArray.withArray [<S (S qm)] 0 $ \arr =>
                               LArray.freeze (LArray.write1 arr (natToFinLT (S qm) {prf = reflexive}) lo)
                      else Wide (S (S (S qm))) (LTESucc (LTESucc LTEZero)) $
                             unrestricted $ LArray.withArray [<S (S (S qm))] 0 $ \arr =>
                               let arr1 = LArray.write1 arr (natToFinLT (S qm) {prf = lteSuccRight reflexive}) lo
                                   arr2 = LArray.write1 arr1 (natToFinLT (S (S qm)) {prf = reflexive}) hi
                               in LArray.freeze arr2
addNs n ns@(Wide len ge2 v) =
  let k : Int = cast n
      q : Int = prim__shr_Int k 6
      b : Bits64 = cast (prim__and_Int k 63) in
  if q < 0
    then ns
    else let qNat : Nat = cast q in
         if b == 0
           then case qNat of
                  Z => ns
                  _ => let 0 ge2New = transitive ge2 (lteAddLeft qNat len) in
                       Wide (qNat + len) ge2New $ unrestricted $ LArray.withArray [<qNat + len] 0 $ \arr =>
                         LArray.freeze (copyWords v 0 arr qNat len reflexive reflexive)
           else shiftUpWide qNat b len ge2 v

||| The set's words, lowest first, as a TTC writes them.
export
toWords : NatSet -> List Bits64
toWords (Small 0) = []
toWords (Small w) = [w]
toWords (Wide len _ v) = wordsDown v len reflexive []
  where
    wordsDown : Vector len Bits64 -> (k : Nat) -> (0 _ : LTE k len) -> List Bits64 -> List Bits64
    wordsDown _ Z _ acc = acc
    wordsDown v (S j) fits acc =
      wordsDown v j (lteSuccLeft fits) (index1 v (natToFinLT j {prf = fits}) :: acc)

||| The set whose words these are, lowest first: a zero last word is dropped,
||| so any words a TTC holds read as a set.
export
fromWords : List Bits64 -> NatSet
fromWords [] = Small 0
fromWords [w] = Small w
fromWords ws = normalize (length ws) (Array.fromList ws)
