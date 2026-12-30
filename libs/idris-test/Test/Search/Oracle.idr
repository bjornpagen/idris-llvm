-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract equivalences, >= 2 side differential oracles, IEEE-754 ULP
||| comparison, and witness-only kill checks.
module Test.Search.Oracle

import Data.Bits
import Data.List
import Data.Nat
import Data.String
import Test.Search.Tape

%default total

public export
record Equivalence (a : Type) where
  constructor MkEquivalence
  diff     : a -> a -> Maybe String
  hash     : a -> Bits64
  describe : a -> String

public export exact : (Eq a, Show a) => (a -> Bits64) -> Equivalence a
exact h = MkEquivalence (\l, r => if l == r then Nothing else Just (show l ++ " /= " ++ show r)) h show

public export exactShow : (Eq a, Show a) => Equivalence a; exactShow = exact (labelHash . show)
public export exactNat : Equivalence Nat; exactNat = exact (mix64 . cast)
public export exactInt : Equivalence Int; exactInt = exact (mix64 . cast)
public export exactBits64 : Equivalence Bits64; exactBits64 = exact mix64
public export exactBool : Equivalence Bool; exactBool = exact (\b => if b then 1 else 0)
public export exactString : Equivalence String; exactString = exact labelHash

public export by : (o -> k) -> Equivalence k -> Equivalence o
by proj inner = MkEquivalence (\l, r => inner.diff (proj l) (proj r)) (inner.hash . proj) (inner.describe . proj)

public export
ordered : Equivalence a -> Equivalence (List a)
ordered item = MkEquivalence cmpList
  (\xs => foldl (\h, x => h * 31 + item.hash x) (cast (length xs)) xs)
  (\xs => "[" ++ fastConcat (intersperse ", " (map item.describe xs)) ++ "]")
  where
    cmpAt : Nat -> List a -> List a -> Maybe String
    cmpAt _ [] [] = Nothing
    cmpAt i (x :: xs) (y :: ys) = maybe (cmpAt (S i) xs ys) (\d => Just ("at index " ++ show i ++ ": " ++ d)) (item.diff x y)
    cmpAt _ _ _ = Just "length mismatch"
    cmpList : List a -> List a -> Maybe String
    cmpList l r = if length l /= length r then Just (show (length l) ++ " items /= " ++ show (length r) ++ " items") else cmpAt 0 l r

hasEq : Equivalence a -> Bits64 -> a -> List (Bits64, a) -> Bool
hasEq item h x = any (\(hy, y) => h == hy && isNothing (item.diff x y))

public export
set : Equivalence a -> Equivalence (List a)
set item = MkEquivalence diffSet
  (\xs => foldl (\acc, x => acc + mix64 (item.hash x)) (cast (length xs)) xs)
  (\xs => "{" ++ fastConcat (intersperse ", " (map item.describe xs)) ++ "}")
  where
    dup : List (Bits64, a) -> List (Bits64, a) -> Maybe a
    dup _ [] = Nothing
    dup seen ((h, x) :: xs) = if hasEq item h x seen then Just x else dup ((h, x) :: seen) xs
    diffSet : List a -> List a -> Maybe String
    diffSet l r =
      let lh = map (\x => (item.hash x, x)) l
          rh = map (\x => (item.hash x, x)) r
          desc : List a -> String
          desc xs = "[" ++ fastConcat (intersperse ", " (map item.describe xs)) ++ "]"
      in case dup [] lh of
           Just d => Just ("left repeats " ++ item.describe d ++ " (sets hold each element once)")
           Nothing => case dup [] rh of
             Just d => Just ("right repeats " ++ item.describe d ++ " (sets hold each element once)")
             Nothing =>
               let onlyL = map snd (filter (\(h, x) => not (hasEq item h x rh)) lh)
                   onlyR = map snd (filter (\(h, x) => not (hasEq item h x lh)) rh)
               in if null onlyL && null onlyR then Nothing
                  else Just ("only left: " ++ desc onlyL ++ "; only right: " ++ desc onlyR)

pow2Steps : List (Double, Double, Int)
pow2Steps =
  let e1 = 2.0; e2 = e1*e1; e4 = e2*e2; e8 = e4*e4; e16 = e8*e8; e32 = e16*e16
      e64 = e32*e32; e128 = e64*e64; e256 = e128*e128; e512 = e256*e256
      m1 = 0.5; m2 = m1*m1; m4 = m2*m2; m8 = m4*m4; m16 = m8*m8; m32 = m16*m16
      m64 = m32*m32; m128 = m64*m64; m256 = m128*m128; m512 = m256*m256
  in [(e512,m512,512),(e256,m256,256),(e128,m128,128),(e64,m64,64),(e32,m32,32)
     ,(e16,m16,16),(e8,m8,8),(e4,m4,4),(e2,m2,2),(e1,m1,1)]

pow2_26, pow2_52 : Double
pow2_26 = 67108864.0
pow2_52 = pow2_26 * pow2_26

int52ToBits64 : Double -> Bits64
int52ToBits64 d =
  let hiD = floor (d / pow2_26)
      hi : Bits64 = cast {to = Bits64} (the Int (cast hiD))
      lo : Bits64 = cast {to = Bits64} (the Int (cast (d - hiD * pow2_26)))
  in shiftL hi 26 .|. lo

public export
doubleToIEEEBits : Double -> Bits64
doubleToIEEEBits x =
  if x /= x then 0x7FF8000000000000
  else if x == 0.0 then if (1.0 / x) < 0.0 then 0x8000000000000000 else 0
  else if (x - x) /= 0.0 then if x > 0.0 then 0x7FF0000000000000 else 0xFFF0000000000000
  else
    let sign : Bits64 = if x < 0.0 then 0x8000000000000000 else 0
        ax = abs x
        e512 = fst (fromMaybe (1.0, 1.0, 0) (head' pow2Steps))
        minNorm = foldl (\acc, (_, m, k) => if k == 1 then acc else acc * m) 1.0 pow2Steps
    in if ax < minNorm
         then sign .|. int52ToBits64 (((ax * e512) * e512) * (pow2_52 / 4.0))
         else
           let (norm, ex) = if ax >= 1.0
                 then foldl (\(v, e), (th, inv, k) => if v >= th then (v * inv, e + k) else (v, e)) (ax, 0) pow2Steps
                 else foldl (\(v, e), (mul, th, k) => if v < th then (v * mul, e - k) else (v, e)) (ax, 0) (pow2Steps ++ [(2.0, 1.0, 1)])
               be : Bits64 = cast {to = Bits64} (ex + 1023)
           in sign .|. shiftL be 52 .|. int52ToBits64 ((norm - 1.0) * pow2_52)

orderedFloatBits : Bits64 -> Bits64
orderedFloatBits u = if (u .&. 0x8000000000000000) /= 0 then complement u + 1 else u .|. 0x8000000000000000

public export
ulpDistance : Double -> Double -> Maybe Bits64
ulpDistance a b =
  if a /= a || b /= b then Nothing
  else if (a - a) /= 0.0 || (b - b) /= 0.0 then if a == b then Just 0 else Nothing
  else let (oa, ob) = (orderedFloatBits (doubleToIEEEBits a), orderedFloatBits (doubleToIEEEBits b))
       in Just (if oa >= ob then oa - ob else ob - oa)

public export
withinUlp : (maxUlps : Bits64) -> Equivalence Double
withinUlp maxUlps = MkEquivalence diffUlp (\x => if maxUlps == 0 then orderedFloatBits (doubleToIEEEBits x) else 0) show
  where
    diffUlp : Double -> Double -> Maybe String
    diffUlp l r = case ulpDistance l r of
      Nothing => Just (show l ++ " vs " ++ show r ++ " (non-comparable IEEE-754 values)")
      Just d  => if d <= maxUlps then Nothing
                 else Just (show l ++ " vs " ++ show r ++ " (ULP distance " ++ show d ++ " > " ++ show maxUlps ++ ")")

public export
Side : Type -> Type
Side a = (String, a)
public export
record Sides (a : Type) where
  constructor MkSides
  first, second : Side a
  more : List (Side a)
public export
record Disagreement where
  constructor MkDisagreement
  firstName, secondName, difference : String
public export
Show Disagreement where show d = d.firstName ++ " disagrees with " ++ d.secondName ++ ": " ++ d.difference

public export
agree : Equivalence a -> Sides a -> Either Disagreement ()
agree eq (MkSides (n0, v0) s1 rest) = go (s1 :: rest)
  where
    go : List (Side a) -> Either Disagreement ()
    go [] = Right ()
    go ((n, v) :: xs) = maybe (go xs) (\d => Left (MkDisagreement n0 n d)) (eq.diff v0 v)

public export
record Kill (a : Type) where
  constructor MkKill
  name, why : String
  mutant : a -> Either String ()
public export
data KillResult = KillCaught String String String | KillSurvived String String
public export
Show KillResult where
  show (KillCaught n _ msg) = "KILLED " ++ n ++ " (" ++ msg ++ ")"
  show (KillSurvived n why) = "SURVIVED " ++ n ++ " (" ++ why ++ ")"
public export isKilled : KillResult -> Bool; isKilled (KillCaught _ _ _) = True; isKilled (KillSurvived _ _) = False
