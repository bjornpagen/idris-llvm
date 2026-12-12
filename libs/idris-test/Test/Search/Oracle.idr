-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Winters-style contract equivalences, statically >= 2 side differential
||| oracles, pure IEEE-754 ULP comparison, and witness-only kill checks.
module Test.Search.Oracle

import Data.Bits
import Data.List
import Data.Nat
import Data.String
import Hash.XXH3
import Test.Search.Tape

%default total

------------------------------------------------------------------------------
-- Contract Equivalence
------------------------------------------------------------------------------

||| How two answers are judged equal by a contract: `diff` returns `Nothing`
||| iff they agree, `hash` respects `diff` (equal values hash alike), and
||| `describe` formats values for disagreement diagnostics.
public export
record Equivalence (a : Type) where
  constructor MkEquivalence
  diff     : a -> a -> Maybe String
  hash     : a -> Bits64
  describe : a -> String

||| Exact structural equality with an explicit hash function.
public export
exact : (Eq a, Show a) => (a -> Bits64) -> Equivalence a
exact h = MkEquivalence
  (\l, r => if l == r then Nothing else Just (show l ++ " /= " ++ show r))
  h
  show

||| Exact structural equality hashing via `hashString . show`.
public export
exactShow : (Eq a, Show a) => Equivalence a
exactShow = exact (hashString . show)

public export
exactNat : Equivalence Nat
exactNat = exact (\n => mix64 (cast n))

public export
exactInt : Equivalence Int
exactInt = exact (\n => mix64 (cast n))

public export
exactBits64 : Equivalence Bits64
exactBits64 = exact mix64

public export
exactBool : Equivalence Bool
exactBool = exact (\b => if b then 1 else 0)

public export
exactString : Equivalence String
exactString = exact hashString

||| Compare through a projection capturing only what the contract promises.
public export
by : (o -> k) -> Equivalence k -> Equivalence o
by proj inner = MkEquivalence
  (\l, r => inner.diff (proj l) (proj r))
  (\x => inner.hash (proj x))
  (\x => inner.describe (proj x))

||| Exact element-by-element sequence equivalence in order.
public export
ordered : Equivalence a -> Equivalence (List a)
ordered item = MkEquivalence cmpList hashList descList
  where
    cmpAt : Nat -> List a -> List a -> Maybe String
    cmpAt _ [] [] = Nothing
    cmpAt i (x :: xs) (y :: ys) = case item.diff x y of
      Nothing => cmpAt (S i) xs ys
      Just d  => Just ("at index " ++ show i ++ ": " ++ d)
    cmpAt _ _ _ = Just "length mismatch"

    cmpList : List a -> List a -> Maybe String
    cmpList l r =
      if length l /= length r
        then Just (show (length l) ++ " items /= " ++ show (length r) ++ " items")
        else cmpAt 0 l r

    hashList : List a -> Bits64
    hashList xs = foldl (\h, x => h * 31 + item.hash x) (cast (length xs)) xs

    descList : List a -> String
    descList xs = "[" ++ fastConcat (intersperse ", " (map item.describe xs)) ++ "]"

hasEq : Equivalence a -> Bits64 -> a -> List (Bits64, a) -> Bool
hasEq _ _ _ [] = False
hasEq item h x ((hy, y) :: rest) =
  (h == hy && isNothing (item.diff x y)) || hasEq item h x rest

findDuplicate : Equivalence a -> List (Bits64, a) -> List (Bits64, a) -> Maybe a
findDuplicate _ _ [] = Nothing
findDuplicate item seen ((h, x) :: xs) =
  if hasEq item h x seen then Just x else findDuplicate item ((h, x) :: seen) xs

missingFrom : Equivalence a -> List (Bits64, a) -> List (Bits64, a) -> List a
missingFrom item target xs =
  map snd (filter (\(h, x) => not (hasEq item h x target)) xs)

||| Unordered set equivalence: accepts any permutation, rejects duplicate
||| elements on EITHER side (never a multiset).
public export
set : Equivalence a -> Equivalence (List a)
set item = MkEquivalence diffSet hashSet descSet
  where
    descItems : List a -> String
    descItems xs = "[" ++ fastConcat (intersperse ", " (map item.describe xs)) ++ "]"

    diffSet : List a -> List a -> Maybe String
    diffSet l r =
      let lh = map (\x => (item.hash x, x)) l
          rh = map (\x => (item.hash x, x)) r
      in case findDuplicate item [] lh of
           Just dup => Just ("left repeats " ++ item.describe dup ++ " (sets hold each element once)")
           Nothing  => case findDuplicate item [] rh of
             Just dup => Just ("right repeats " ++ item.describe dup ++ " (sets hold each element once)")
             Nothing  =>
               let onlyL = missingFrom item rh lh
                   onlyR = missingFrom item lh rh
               in if null onlyL && null onlyR
                    then Nothing
                    else Just ("only left: " ++ descItems onlyL ++ "; only right: " ++ descItems onlyR)

    hashSet : List a -> Bits64
    hashSet xs = foldl (\acc, x => acc + mix64 (item.hash x)) (cast (length xs)) xs

    descSet : List a -> String
    descSet xs = "{" ++ fastConcat (intersperse ", " (map item.describe xs)) ++ "}"

------------------------------------------------------------------------------
-- Pure IEEE-754 binary64 Bit Extraction & Exact ULP Comparison
------------------------------------------------------------------------------

e1, e2, e4, e8, e16, e32, e64, e128, e256, e512 : Double
e1   = 2.0
e2   = e1 * e1
e4   = e2 * e2
e8   = e4 * e4
e16  = e8 * e8
e32  = e16 * e16
e64  = e32 * e32
e128 = e64 * e64
e256 = e128 * e128
e512 = e256 * e256

m1, m2, m4, m8, m16, m32, m64, m128, m256, m512 : Double
m1   = 0.5
m2   = m1 * m1
m4   = m2 * m2
m8   = m4 * m4
m16  = m8 * m8
m32  = m16 * m16
m64  = m32 * m32
m128 = m64 * m64
m256 = m128 * m128
m512 = m256 * m256

minNormalDouble : Double
minNormalDouble = m512 * (m256 * m128 * m64 * m32 * m16 * m8 * m4 * m2)

pow2_26, pow2_52 : Double
pow2_26 = e16 * e8 * e2
pow2_52 = pow2_26 * pow2_26

scaleDown : (Double, Int) -> Double -> Double -> Int -> (Double, Int)
scaleDown (v, e) thresh inv k = if v >= thresh then (v * inv, e + k) else (v, e)

scaleUp : (Double, Int) -> Double -> Double -> Int -> (Double, Int)
scaleUp (v, e) thresh mul k = if v < thresh then (v * mul, e - k) else (v, e)

int52ToBits64 : Double -> Bits64
int52ToBits64 d =
  let hiD = floor (d / pow2_26)
      loD = d - hiD * pow2_26
      hi : Bits64 = cast {to = Bits64} (the Int (cast hiD))
      lo : Bits64 = cast {to = Bits64} (the Int (cast loD))
  in shiftL hi 26 .|. lo

||| Pure, total, zero-`%foreign` IEEE-754 binary64 bit extraction identical on
||| both stock Chez and native `idris-llvm`.
public export
doubleToIEEEBits : Double -> Bits64
doubleToIEEEBits x =
  if x /= x then 0x7FF8000000000000
  else if x == 0.0 then if (1.0 / x) < 0.0 then 0x8000000000000000 else 0
  else if (x - x) /= 0.0 then if x > 0.0 then 0x7FF0000000000000 else 0xFFF0000000000000
  else
    let sign : Bits64 = if x < 0.0 then 0x8000000000000000 else 0
        ax = abs x
    in if ax < minNormalDouble
         then
           let scaled = ((ax * e512) * e512) * (e32 * e16 * e2)
           in sign .|. int52ToBits64 scaled
         else
           let (norm, ex) =
                 if ax >= 1.0
                   then
                     let s1 = scaleDown (ax, 0) e512 m512 512
                         s2 = scaleDown s1 e256 m256 256
                         s3 = scaleDown s2 e128 m128 128
                         s4 = scaleDown s3 e64 m64 64
                         s5 = scaleDown s4 e32 m32 32
                         s6 = scaleDown s5 e16 m16 16
                         s7 = scaleDown s6 e8 m8 8
                         s8 = scaleDown s7 e4 m4 4
                         s9 = scaleDown s8 e2 m2 2
                     in scaleDown s9 e1 m1 1
                   else
                     let s1 = scaleUp (ax, 0) m512 e512 512
                         s2 = scaleUp s1 m256 e256 256
                         s3 = scaleUp s2 m128 e128 128
                         s4 = scaleUp s3 m64 e64 64
                         s5 = scaleUp s4 m32 e32 32
                         s6 = scaleUp s5 m16 e16 16
                         s7 = scaleUp s6 m8 e8 8
                         s8 = scaleUp s7 m4 e4 4
                         s9 = scaleUp s8 m2 e2 2
                         s10 = scaleUp s9 m1 e1 1
                     in scaleUp s10 1.0 e1 1
               be : Bits64 = cast {to = Bits64} (ex + 1023)
               mant = int52ToBits64 ((norm - 1.0) * pow2_52)
           in sign .|. shiftL be 52 .|. mant

orderedFloatBits : Bits64 -> Bits64
orderedFloatBits u =
  if (u .&. 0x8000000000000000) /= 0
    then complement u + 1
    else u .|. 0x8000000000000000

||| Exact IEEE-754 ULP distance between two doubles, or `Nothing` for NaN or
||| mismatched infinities. `-0.0` and `+0.0` have distance `Just 0`.
public export
ulpDistance : Double -> Double -> Maybe Bits64
ulpDistance a b =
  if a /= a || b /= b then Nothing
  else if (a - a) /= 0.0 || (b - b) /= 0.0 then
    if a == b then Just 0 else Nothing
  else
    let oa = orderedFloatBits (doubleToIEEEBits a)
        ob = orderedFloatBits (doubleToIEEEBits b)
    in Just (if oa >= ob then oa - ob else ob - oa)

||| Equivalence accepting doubles within `maxUlps` IEEE-754 ULPs.
||| Uses an exact hash for `maxUlps == 0` and constant `0` for `maxUlps > 0`
||| so tolerance equivalences never violate the `diff -> hash` invariant.
public export
withinUlp : (maxUlps : Bits64) -> Equivalence Double
withinUlp maxUlps = MkEquivalence diffUlp hashUlp show
  where
    diffUlp : Double -> Double -> Maybe String
    diffUlp l r = case ulpDistance l r of
      Nothing => Just (show l ++ " vs " ++ show r ++ " (non-comparable IEEE-754 values)")
      Just d  => if d <= maxUlps
                   then Nothing
                   else Just (show l ++ " vs " ++ show r ++ " (ULP distance " ++ show d ++ " > " ++ show maxUlps ++ ")")

    hashUlp : Double -> Bits64
    hashUlp x = if maxUlps == 0 then orderedFloatBits (doubleToIEEEBits x) else 0

------------------------------------------------------------------------------
-- Multi-Side Differential Oracles (>= 2 Sides Enforced by Type)
------------------------------------------------------------------------------

||| One named side of a differential oracle.
public export
Side : Type -> Type
Side a = (String, a)

||| At least two named sides, making single-side vacuous agreement impossible.
public export
record Sides (a : Type) where
  constructor MkSides
  first  : Side a
  second : Side a
  more   : List (Side a)

public export
record Disagreement where
  constructor MkDisagreement
  firstName  : String
  secondName : String
  difference : String

public export
Show Disagreement where
  show d = d.firstName ++ " disagrees with " ++ d.secondName ++ ": " ++ d.difference

||| Check that every side agrees with `first` under `eq`.
public export
agree : Equivalence a -> Sides a -> Either Disagreement ()
agree eq (MkSides (n0, v0) s1 rest) = go (s1 :: rest)
  where
    go : List (Side a) -> Either Disagreement ()
    go [] = Right ()
    go ((n, v) :: xs) = case eq.diff v0 v of
      Nothing => go xs
      Just d  => Left (MkDisagreement n0 n d)

------------------------------------------------------------------------------
-- Planted Fault Kills (Checked Only on Deterministic Witness Phase)
------------------------------------------------------------------------------

||| A planted defect the property's deterministic Witness phase must catch.
public export
record Kill (a : Type) where
  constructor MkKill
  name   : String
  why    : String
  mutant : a -> Either String ()

||| Outcome of verifying one planted `Kill` against witness cases.
public export
data KillResult
  = KillCaught String String String
  | KillSurvived String String

public export
Show KillResult where
  show (KillCaught n _ msg) = "KILLED " ++ n ++ " (" ++ msg ++ ")"
  show (KillSurvived n why) = "SURVIVED " ++ n ++ " (" ++ why ++ ")"

public export
isKilled : KillResult -> Bool
isKilled (KillCaught _ _ _) = True
isKilled (KillSurvived _ _) = False
