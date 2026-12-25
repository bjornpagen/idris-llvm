-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Natural numbers as the digits the wire carries. `Integer` and `Bits8`
||| arithmetic does not reduce on variables, so every law here is about
||| `Nat`; the primitives meet it only at `byte` and `octet`, whose law is
||| checked on all 256 digits.
module UOp.Digits

import Control.WellFounded
import Data.List
import Data.Nat
import UOp.Switch
import UOp.Types

%default total

data Size : (top, n : Nat) -> Type where
  Within : (0 _ : LTE n top) -> Size top n
  Beyond : (0 _ : LT top n) -> Size top n

size : (top, n : Nat) -> Size top n
size top n with (compareNat n top) proof c
  _ | LT = Within (lteSuccLeft (compareLess n top c))
  _ | EQ = Within (rewrite compareSame n top c in reflexive)
  _ | GT = Beyond (compareGreater n top c)

||| `n` as its lowest digit and the number above it, in base `S top`.
record Split (top, n : Nat) where
  constructor MkSplit
  low, high : Nat
  0 small : LTE low top
  0 whole : n = high * S top + low

settle : (top, q, rest : Nat) -> (0 whole : n = q * S top + rest) ->
         (0 _ : SizeAccessible rest) -> Split top n
settle top q rest whole (Access rec) = case size top rest of
  Within small => MkSplit rest q small whole
  Beyond big =>
    let next : Nat
        next = minus rest (S top)
        0 back : next + S top = rest
        back = plusMinusLte (S top) rest big
    in settle top (S q) next
         (trans whole $ trans (cong (q * S top +) (sym back)) $
          trans (cong (q * S top +) (plusCommutative next (S top))) $
          trans (plusAssociative (q * S top) (S top) next)
                (cong (+ next) (plusCommutative (q * S top) (S top))))
         (rec next (replace {p = LT next} (trans (plusSuccRightSucc next top) back)
                            (LTESucc (lteAddRight next))))

-- Counting on from any quotient that is not too large reaches the same
-- split, so machine division only picks a start that is already the end.
split : (top, n : Nat) -> Split top n
split top n = from (cast (cast {to = Integer} n `div` cast (S top)))
  where
    from : Nat -> Split top n
    from q = case size n (q * S top) of
      Within fits => settle top q (minus n (q * S top))
        (trans (sym (plusMinusLte _ n fits)) (plusCommutative _ (q * S top))) (sizeAccessible _)
      Beyond _ => settle top 0 n Refl (sizeAccessible n)

0 smaller : (s : Split (S top) n) -> LT 0 n -> LT s.high n
smaller (MkSplit _ 0 _ _) pos = pos
smaller (MkSplit low (S h) _ whole) _ =
  rewrite whole in LTESucc (LTESucc (transitive (grown h) (lteAddRight _)))
  where
    grown : (h : Nat) -> LTE h (top + h * S (S top))
    grown Z = LTEZero
    grown (S h) = rewrite plusCommutative top (S h * S (S top)) in
      LTESucc (lteSuccRight (transitive (grown h) (lteAddRight _)))

byte : Nat -> Bits8
byte = cast

octet : Bits8 -> Nat
octet = cast

every : Nat -> (Nat -> Bool) -> Bool
every Z _ = True
every (S k) p = p Z && every k (p . S)

0 everyBelow : (k : Nat) -> (p : Nat -> Bool) -> every k p = True ->
               (n : Nat) -> LT n k -> p n = True
everyBelow (S k) p ok n lt with (p Z) proof first
  everyBelow (S k) p ok Z _ | True = first
  everyBelow (S k) p ok (S n) (LTESucc lt) | True = everyBelow k (p . S) ok n lt
  _ | False = absurd ok

0 octetByte : (n : Nat) -> LTE n 255 -> octet (byte n) = n
octetByte n lt = equalNatSound _ _ $
  everyBelow 256 (\d => octet (byte d) == d) Refl n (LTESucc lt)

encodeNatAcc : (n : Nat) -> (0 _ : SizeAccessible n) -> List Bits8
encodeNatAcc n (Access rec) = case size 127 n of
  Within _ => [byte n]
  Beyond big =>
    let s = split 127 n
    in byte (128 + s.low) :: encodeNatAcc s.high (rec s.high (smaller s (transitive (LTESucc LTEZero) big)))

||| Unsigned LEB128: base-128 digits, lowest first, each but the last with
||| its high bit set.
export
encodeNat : Nat -> List Bits8
encodeNat n = encodeNatAcc n (sizeAccessible n)

||| The number that LEB128 digits spell, or `Nothing` where the bytes end first.
export
readNat : List Bits8 -> Maybe Nat

group : Nat -> List Bits8 -> Maybe Nat
group d bs = case size 127 d of
  Within _ => Just d
  Beyond _ => map (\high => high * 128 + minus d 128) (readNat bs)

readNat [] = Nothing
readNat (b :: bs) = group (octet b) bs

0 readLast : (n : Nat) -> LTE n 127 -> readNat (byte n :: rest) = Just n
readLast n fits = trans (cong (\d => group d rest) back) alone
  where
    back : octet (byte n) = n
    back = octetByte n (transitive fits (lteAddRight 127 {m = 128}))

    alone : group n rest = Just n
    alone with (size 127 n)
      _ | Within _ = Refl
      _ | Beyond big = void (succNotLTEpred (transitive big fits))

0 readMore : (s : Split 127 n) -> readNat bs = Just s.high -> readNat (byte (128 + s.low) :: bs) = Just n
readMore s rest =
  trans (cong (\d => group d bs) (octetByte _ (plusLteMonotoneLeft 128 _ _ s.small))) $
  rewrite rest in rewrite minusZeroRight s.low in cong Just (sym s.whole)

0 readNatAcc : (n : Nat) -> (acc : SizeAccessible n) -> (rest : List Bits8) ->
               readNat (encodeNatAcc n acc ++ rest) = Just n
readNatAcc n (Access rec) rest with (size 127 n)
  _ | Within fits = readLast n fits
  _ | Beyond big = readMore (split 127 n) (readNatAcc _ (rec _ _) rest)

export
0 readNatLaw : (n : Nat) -> (rest : List Bits8) -> readNat (encodeNat n ++ rest) = Just n
readNatLaw n = readNatAcc n (sizeAccessible n)

||| The lowest `k` base-256 digits of `n`, lowest first.
export
encodeBytes : (k : Nat) -> Nat -> List Bits8
encodeBytes Z _ = []
encodeBytes (S k) n = let s = split 255 n in byte s.low :: encodeBytes k s.high

||| The number that `k` base-256 digits spell, or `Nothing` where the bytes end first.
export
readBytes : (k : Nat) -> List Bits8 -> Maybe Nat
readBytes Z _ = Just 0
readBytes (S k) [] = Nothing
readBytes (S k) (b :: bs) = map (\high => high * 256 + octet b) (readBytes k bs)

||| What `k` base-256 digits hold of `n`: the number itself below `256 ^ k`.
export
kept : (k : Nat) -> Nat -> Nat
kept Z _ = 0
kept (S k) n = let s = split 255 n in kept k s.high * 256 + s.low

0 readDigit : {k, above : Nat} -> (s : Split 255 n) -> readBytes k bs = Just above ->
              readBytes (S k) (byte s.low :: bs) = Just (above * 256 + s.low)
readDigit s rest = rewrite rest in rewrite octetByte s.low s.small in Refl

export
0 readBytesLaw : (k, n : Nat) -> (rest : List Bits8) -> readBytes k (encodeBytes k n ++ rest) = Just (kept k n)
readBytesLaw Z _ _ = Refl
readBytesLaw (S k) n rest = readDigit (split 255 n) (readBytesLaw k _ rest)

magnitudeAcc : (n : Nat) -> (0 _ : SizeAccessible n) -> List Bits8
magnitudeAcc Z _ = []
magnitudeAcc n@(S _) (Access rec) =
  let s = split 255 n in byte s.low :: magnitudeAcc s.high (rec s.high (smaller s (LTESucc LTEZero)))

||| All base-256 digits of `n`, lowest first. Zero has none.
export
encodeMagnitude : Nat -> List Bits8
encodeMagnitude n = magnitudeAcc n (sizeAccessible n)

0 magnitudeAccLaw : (n : Nat) -> (acc : SizeAccessible n) -> (rest : List Bits8) ->
                    let bs = magnitudeAcc n acc in readBytes (length bs) (bs ++ rest) = Just n
magnitudeAccLaw Z _ _ = Refl
magnitudeAccLaw n@(S _) (Access rec) rest =
  trans (readDigit (split 255 n) (magnitudeAccLaw _ (rec _ _) rest)) (cong Just (sym (split 255 n).whole))

export
0 magnitudeLaw : (n : Nat) -> (rest : List Bits8) ->
                 readBytes (length (encodeMagnitude n)) (encodeMagnitude n ++ rest) = Just n
magnitudeLaw n = magnitudeAccLaw n (sizeAccessible n)
