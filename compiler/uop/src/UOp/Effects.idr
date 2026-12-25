-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Five-bit effect row semilattice for eager evaluation and async seams.
|||
||| An unused computation's crash, divergence, exit, wait, or I/O must still
||| happen under eager semantics; only the bottom element `pure` licenses
||| deleting or moving a node.
module UOp.Effects

import Data.Bits
import Data.DPair

%default total

||| Exact five-bit effect mask tracked on every op, external symbol, and function.
public export
record Effects where
  constructor MkEffects
  io      : Bool
  crash   : Bool
  diverge : Bool
  exit    : Bool
  wait    : Bool

public export
allEffects : Effects
allEffects = MkEffects True True True True True

public export
Eq Effects where
  a == b = a.io == b.io
        && a.crash == b.crash
        && a.diverge == b.diverge
        && a.exit == b.exit
        && a.wait == b.wait

public export
Show Effects where
  show e =
    let bits = catMaybes
          [ if e.io      then Just "io"      else Nothing
          , if e.crash   then Just "crash"   else Nothing
          , if e.diverge then Just "diverge" else Nothing
          , if e.exit    then Just "exit"    else Nothing
          , if e.wait    then Just "wait"    else Nothing
          ]
    in case bits of
         [] => "{}"
         xs => "{" ++ joinComma xs ++ "}"
    where
      catMaybes : List (Maybe a) -> List a
      catMaybes [] = []
      catMaybes (Nothing :: xs) = catMaybes xs
      catMaybes (Just x :: xs) = x :: catMaybes xs

      joinComma : List String -> String
      joinComma [] = ""
      joinComma [x] = x
      joinComma (x :: xs) = x ++ "," ++ joinComma xs

||| Bottom element: pure, total, terminating, non-allocating-order-free effect row.
public export
pureEff : Effects
pureEff = MkEffects False False False False False

public export
effIO : Effects
effIO = MkEffects True False False False False

public export
effCrash : Effects
effCrash = MkEffects False True False False False

public export
effExit : Effects
effExit = MkEffects False False False True False

public export
effWait : Effects
effWait = MkEffects False False False False True

||| Least upper bound (bitwise OR) in the five-bit effect lattice.
public export
joinEff : Effects -> Effects -> Effects
joinEff a b = MkEffects
  (a.io      || b.io)
  (a.crash   || b.crash)
  (a.diverge || b.diverge)
  (a.exit    || b.exit)
  (a.wait    || b.wait)

||| Boolean implication helper kept top-level so proofs over `subEff` reduce cleanly.
public export
boolImplies : Bool -> Bool -> Bool
boolImplies False _ = True
boolImplies True  y = y

||| Partial order: `subEff a b = True` iff every bit set in `a` is set in `b`.
public export
subEff : Effects -> Effects -> Bool
subEff a b =
     boolImplies a.io      b.io
  && boolImplies a.crash   b.crash
  && boolImplies a.diverge b.diverge
  && boolImplies a.exit    b.exit
  && boolImplies a.wait    b.wait

||| Under eager semantics, a computation may be discarded or floated only when
||| it has none of the five observable effects.
public export
canEliminate : Effects -> Bool
canEliminate e = not (e.io || e.crash || e.diverge || e.exit || e.wait)

||| Compact 5-bit encoding matching the binary codec and C++ bitmask.
public export
effectsToBits : Effects -> Bits8
effectsToBits e =
      (if e.io      then 1  else 0)
  .|. (if e.crash   then 2  else 0)
  .|. (if e.diverge then 4  else 0)
  .|. (if e.exit    then 8  else 0)
  .|. (if e.wait    then 16 else 0)

||| Boundary decoder carrying the canonical roundtrip proof for every 5-bit mask (`0..31`).
||| Any mask with high bits set (`>= 32`) is rejected instead of silently truncated.
public export
decodeEffects : (b : Bits8) -> Maybe (Subset Effects (\e => effectsToBits e = b))
decodeEffects 0  = Just (Element (MkEffects False False False False False) Refl)
decodeEffects 1  = Just (Element (MkEffects True  False False False False) Refl)
decodeEffects 2  = Just (Element (MkEffects False True  False False False) Refl)
decodeEffects 3  = Just (Element (MkEffects True  True  False False False) Refl)
decodeEffects 4  = Just (Element (MkEffects False False True  False False) Refl)
decodeEffects 5  = Just (Element (MkEffects True  False True  False False) Refl)
decodeEffects 6  = Just (Element (MkEffects False True  True  False False) Refl)
decodeEffects 7  = Just (Element (MkEffects True  True  True  False False) Refl)
decodeEffects 8  = Just (Element (MkEffects False False False True  False) Refl)
decodeEffects 9  = Just (Element (MkEffects True  False False True  False) Refl)
decodeEffects 10 = Just (Element (MkEffects False True  False True  False) Refl)
decodeEffects 11 = Just (Element (MkEffects True  True  False True  False) Refl)
decodeEffects 12 = Just (Element (MkEffects False False True  True  False) Refl)
decodeEffects 13 = Just (Element (MkEffects True  False True  True  False) Refl)
decodeEffects 14 = Just (Element (MkEffects False True  True  True  False) Refl)
decodeEffects 15 = Just (Element (MkEffects True  True  True  True  False) Refl)
decodeEffects 16 = Just (Element (MkEffects False False False False True ) Refl)
decodeEffects 17 = Just (Element (MkEffects True  False False False True ) Refl)
decodeEffects 18 = Just (Element (MkEffects False True  False False True ) Refl)
decodeEffects 19 = Just (Element (MkEffects True  True  False False True ) Refl)
decodeEffects 20 = Just (Element (MkEffects False False True  False True ) Refl)
decodeEffects 21 = Just (Element (MkEffects True  False True  False True ) Refl)
decodeEffects 22 = Just (Element (MkEffects False True  True  False True ) Refl)
decodeEffects 23 = Just (Element (MkEffects True  True  True  False True ) Refl)
decodeEffects 24 = Just (Element (MkEffects False False False True  True ) Refl)
decodeEffects 25 = Just (Element (MkEffects True  False False True  True ) Refl)
decodeEffects 26 = Just (Element (MkEffects False True  False True  True ) Refl)
decodeEffects 27 = Just (Element (MkEffects True  True  False True  True ) Refl)
decodeEffects 28 = Just (Element (MkEffects False False True  True  True ) Refl)
decodeEffects 29 = Just (Element (MkEffects True  False True  True  True ) Refl)
decodeEffects 30 = Just (Element (MkEffects False True  True  True  True ) Refl)
decodeEffects 31 = Just (Element (MkEffects True  True  True  True  True ) Refl)
decodeEffects _  = Nothing

||| Inverse of `effectsToBits`, rejecting any mask with high bits (`>= 32`).
public export
effectsFromBits : Bits8 -> Maybe Effects
effectsFromBits b with (decodeEffects b)
  _ | Just (Element e _) = Just e
  _ | Nothing            = Nothing

-- Erased boolean helpers for bounded join-semilattice and bitmask homomorphism proofs

0 boolOrComm : (x, y : Bool) -> (x || y) = (y || x)
boolOrComm False False = Refl
boolOrComm False True  = Refl
boolOrComm True  False = Refl
boolOrComm True  True  = Refl

0 boolOrAssoc : (x, y, z : Bool) -> ((x || y) || z) = (x || (y || z))
boolOrAssoc False _ _ = Refl
boolOrAssoc True  _ _ = Refl

0 boolOrIdem : (x : Bool) -> (x || x) = x
boolOrIdem False = Refl
boolOrIdem True  = Refl

0 boolOrFalseR : (x : Bool) -> (x || False) = x
boolOrFalseR False = Refl
boolOrFalseR True  = Refl

0 boolImpRefl : (x : Bool) -> boolImplies x x = True
boolImpRefl False = Refl
boolImpRefl True  = Refl

0 boolImpTrueR : (x : Bool) -> boolImplies x True = True
boolImpTrueR False = Refl
boolImpTrueR True  = Refl

0 boolImpTrans : (x, y, z : Bool) -> boolImplies x y = True -> boolImplies y z = True -> boolImplies x z = True
boolImpTrans False _     _     _  _  = Refl
boolImpTrans True  True  True  _  _  = Refl
boolImpTrans True  False _     p  _  = absurd p
boolImpTrans True  True  False _  q  = absurd q

0 boolImpAntisym : (x, y : Bool) -> boolImplies x y = True -> boolImplies y x = True -> x = y
boolImpAntisym False False _ _ = Refl
boolImpAntisym True  True  _ _ = Refl
boolImpAntisym False True  _ q = absurd q
boolImpAntisym True  False p _ = absurd p

0 boolImpOrL : (x, y : Bool) -> boolImplies x (x || y) = True
boolImpOrL False _ = Refl
boolImpOrL True  _ = Refl

0 boolImpOrR : (x, y : Bool) -> boolImplies y (x || y) = True
boolImpOrR False False = Refl
boolImpOrR False True  = Refl
boolImpOrR True  False = Refl
boolImpOrR True  True  = Refl

0 boolImpOrLub : (x, y, z : Bool) -> boolImplies x z = True -> boolImplies y z = True -> boolImplies (x || y) z = True
boolImpOrLub False _     _     _ q = q
boolImpOrLub True  _     _     p _ = p

0 and5True : {p1, p2, p3, p4, p5 : Bool} ->
             p1 = True -> p2 = True -> p3 = True -> p4 = True -> p5 = True ->
             (p1 && p2 && p3 && p4 && p5) = True
and5True Refl Refl Refl Refl Refl = Refl

0 unpackAnd5 : {p1, p2, p3, p4, p5 : Bool} ->
               (p1 && p2 && p3 && p4 && p5) = True ->
               (p1 = True, p2 = True, p3 = True, p4 = True, p5 = True)
unpackAnd5 {p1 = True}  {p2 = True}  {p3 = True}  {p4 = True}  {p5 = True}  Refl = (Refl, Refl, Refl, Refl, Refl)
unpackAnd5 {p1 = False}                                                     p    = absurd p
unpackAnd5 {p1 = True}  {p2 = False}                                        p    = absurd p
unpackAnd5 {p1 = True}  {p2 = True}  {p3 = False}                           p    = absurd p
unpackAnd5 {p1 = True}  {p2 = True}  {p3 = True}  {p4 = False}              p    = absurd p
unpackAnd5 {p1 = True}  {p2 = True}  {p3 = True}  {p4 = True}  {p5 = False} p    = absurd p

0 mkEffEq : {a1, a2, a3, a4, a5, b1, b2, b3, b4, b5 : Bool} ->
            a1 = b1 -> a2 = b2 -> a3 = b3 -> a4 = b4 -> a5 = b5 ->
            MkEffects a1 a2 a3 a4 a5 = MkEffects b1 b2 b3 b4 b5
mkEffEq Refl Refl Refl Refl Refl = Refl

0 eqBoolReflect : (x, y : Bool) -> (x == y) = True -> x = y
eqBoolReflect False False _ = Refl
eqBoolReflect True  True  _ = Refl
eqBoolReflect False True  p = absurd p
eqBoolReflect True  False p = absurd p

0 eqEffectsReflect : (x, y : Effects) -> (x == y) = True -> x = y
eqEffectsReflect (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) prf =
  let (p1, p2, p3, p4, p5) = unpackAnd5 prf
  in mkEffEq (eqBoolReflect a1 b1 p1) (eqBoolReflect a2 b2 p2)
             (eqBoolReflect a3 b3 p3) (eqBoolReflect a4 b4 p4)
             (eqBoolReflect a5 b5 p5)

0 matchJustEff : Maybe Effects -> Effects -> Bool
matchJustEff (Just x) y = x == y
matchJustEff Nothing  _ = False

0 eqMaybeEffectsReflect : (m : Maybe Effects) -> (y : Effects) ->
                          matchJustEff m y = True -> m = Just y
eqMaybeEffectsReflect (Just x) y prf = cong Just (eqEffectsReflect x y prf)
eqMaybeEffectsReflect Nothing  _ p   = absurd p

-- Strict conjunction avoids nested `Lazy` thunks when normalizing finite decidable sweeps.
0 allBool : (Bool -> Bool) -> Bool
allBool f = case f False of
  True  => f True
  False => False

0 allBoolSound : (f : Bool -> Bool) -> allBool f = True -> (b : Bool) -> f b = True
allBoolSound f prf b with (f False) proof eq
  allBoolSound f prf False | True  = eq
  allBoolSound f prf True  | True  = prf
  allBoolSound f prf _     | False = absurd prf

0 allEffectsProp : (Effects -> Bool) -> Bool
allEffectsProp f =
  allBool (\b1 => allBool (\b2 => allBool (\b3 => allBool (\b4 => allBool (\b5 =>
    f (MkEffects b1 b2 b3 b4 b5))))))

0 allEffectsSound : (f : Effects -> Bool) -> allEffectsProp f = True -> (e : Effects) -> f e = True
allEffectsSound f prf (MkEffects b1 b2 b3 b4 b5) =
  let p1 = allBoolSound _ prf b1
      p2 = allBoolSound _ p1  b2
      p3 = allBoolSound _ p2  b3
      p4 = allBoolSound _ p3  b4
  in  allBoolSound _ p4 b5

0 allEffects2Prop : (Effects -> Effects -> Bool) -> Bool
allEffects2Prop f = allEffectsProp (\a => allEffectsProp (\b => f a b))

0 allEffects2Sound : (f : Effects -> Effects -> Bool) -> allEffects2Prop f = True -> (a, b : Effects) -> f a b = True
allEffects2Sound f prf a b =
  allEffectsSound (f a) (allEffectsSound (\x => allEffectsProp (f x)) prf a) b

-- Bounded join-semilattice laws

public export
0 joinEffComm : (a, b : Effects) -> joinEff a b = joinEff b a
joinEffComm (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) =
  mkEffEq (boolOrComm a1 b1) (boolOrComm a2 b2) (boolOrComm a3 b3)
          (boolOrComm a4 b4) (boolOrComm a5 b5)

public export
0 joinEffAssoc : (a, b, c : Effects) -> joinEff (joinEff a b) c = joinEff a (joinEff b c)
joinEffAssoc (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) (MkEffects c1 c2 c3 c4 c5) =
  mkEffEq (boolOrAssoc a1 b1 c1) (boolOrAssoc a2 b2 c2) (boolOrAssoc a3 b3 c3)
          (boolOrAssoc a4 b4 c4) (boolOrAssoc a5 b5 c5)

public export
0 joinEffIdem : (a : Effects) -> joinEff a a = a
joinEffIdem (MkEffects a1 a2 a3 a4 a5) =
  mkEffEq (boolOrIdem a1) (boolOrIdem a2) (boolOrIdem a3)
          (boolOrIdem a4) (boolOrIdem a5)

public export
0 joinEffPureL : (a : Effects) -> joinEff UOp.Effects.pureEff a = a
joinEffPureL (MkEffects _ _ _ _ _) = Refl

public export
0 joinEffPureR : (a : Effects) -> joinEff a UOp.Effects.pureEff = a
joinEffPureR (MkEffects a1 a2 a3 a4 a5) =
  mkEffEq (boolOrFalseR a1) (boolOrFalseR a2) (boolOrFalseR a3)
          (boolOrFalseR a4) (boolOrFalseR a5)

public export
0 joinEffTopL : (a : Effects) -> joinEff UOp.Effects.allEffects a = UOp.Effects.allEffects
joinEffTopL (MkEffects _ _ _ _ _) = Refl

public export
0 joinEffTopR : (a : Effects) -> joinEff a UOp.Effects.allEffects = UOp.Effects.allEffects
joinEffTopR a = rewrite joinEffComm a allEffects in joinEffTopL a

public export
0 subEffRefl : (a : Effects) -> subEff a a = True
subEffRefl (MkEffects a1 a2 a3 a4 a5) =
  and5True (boolImpRefl a1) (boolImpRefl a2) (boolImpRefl a3)
           (boolImpRefl a4) (boolImpRefl a5)

public export
0 subEffTrans : (a, b, c : Effects) -> subEff a b = True -> subEff b c = True -> subEff a c = True
subEffTrans (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) (MkEffects c1 c2 c3 c4 c5) hab hbc =
  let (p1, p2, p3, p4, p5) = unpackAnd5 hab
      (q1, q2, q3, q4, q5) = unpackAnd5 hbc
  in and5True (boolImpTrans a1 b1 c1 p1 q1) (boolImpTrans a2 b2 c2 p2 q2)
              (boolImpTrans a3 b3 c3 p3 q3) (boolImpTrans a4 b4 c4 p4 q4)
              (boolImpTrans a5 b5 c5 p5 q5)

public export
0 subEffAntisym : (a, b : Effects) -> subEff a b = True -> subEff b a = True -> a = b
subEffAntisym (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) hab hba =
  let (p1, p2, p3, p4, p5) = unpackAnd5 hab
      (q1, q2, q3, q4, q5) = unpackAnd5 hba
  in mkEffEq (boolImpAntisym a1 b1 p1 q1) (boolImpAntisym a2 b2 p2 q2)
             (boolImpAntisym a3 b3 p3 q3) (boolImpAntisym a4 b4 p4 q4)
             (boolImpAntisym a5 b5 p5 q5)

public export
0 subEffBot : (a : Effects) -> subEff UOp.Effects.pureEff a = True
subEffBot (MkEffects _ _ _ _ _) = Refl

public export
0 subEffTop : (a : Effects) -> subEff a UOp.Effects.allEffects = True
subEffTop (MkEffects a1 a2 a3 a4 a5) =
  and5True (boolImpTrueR a1) (boolImpTrueR a2) (boolImpTrueR a3)
           (boolImpTrueR a4) (boolImpTrueR a5)

public export
0 subEffJoinL : (a, b : Effects) -> subEff a (joinEff a b) = True
subEffJoinL (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) =
  and5True (boolImpOrL a1 b1) (boolImpOrL a2 b2) (boolImpOrL a3 b3)
           (boolImpOrL a4 b4) (boolImpOrL a5 b5)

public export
0 subEffJoinR : (a, b : Effects) -> subEff b (joinEff a b) = True
subEffJoinR (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) =
  and5True (boolImpOrR a1 b1) (boolImpOrR a2 b2) (boolImpOrR a3 b3)
           (boolImpOrR a4 b4) (boolImpOrR a5 b5)

public export
0 subEffJoinLub : (a, b, c : Effects) -> subEff a c = True -> subEff b c = True -> subEff (joinEff a b) c = True
subEffJoinLub (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) (MkEffects c1 c2 c3 c4 c5) hac hbc =
  let (p1, p2, p3, p4, p5) = unpackAnd5 hac
      (q1, q2, q3, q4, q5) = unpackAnd5 hbc
  in and5True (boolImpOrLub a1 b1 c1 p1 q1) (boolImpOrLub a2 b2 c2 p2 q2)
              (boolImpOrLub a3 b3 c3 p3 q3) (boolImpOrLub a4 b4 c4 p4 q4)
              (boolImpOrLub a5 b5 c5 p5 q5)

public export
0 subEffIffJoin : (a, b : Effects) -> (subEff a b = True -> joinEff a b = b, joinEff a b = b -> subEff a b = True)
subEffIffJoin a b =
  ( \hab => subEffAntisym (joinEff a b) b (subEffJoinLub a b b hab (subEffRefl b)) (subEffJoinR a b)
  , \eq  => rewrite sym eq in subEffJoinL a b
  )

public export
0 joinEffMono : (a, a', b, b' : Effects) -> subEff a a' = True -> subEff b b' = True ->
                subEff (joinEff a b) (joinEff a' b') = True
joinEffMono a a' b b' ha hb =
  subEffJoinLub a b (joinEff a' b')
    (subEffTrans a a' (joinEff a' b') ha (subEffJoinL a' b'))
    (subEffTrans b b' (joinEff a' b') hb (subEffJoinR a' b'))

-- Eliminability laws

public export
0 canEliminatePure : canEliminate UOp.Effects.pureEff = True
canEliminatePure = Refl

public export
0 canEliminateOnlyPure : (e : Effects) -> canEliminate e = True -> e = UOp.Effects.pureEff
canEliminateOnlyPure (MkEffects False False False False False) Refl = Refl
canEliminateOnlyPure (MkEffects True  _     _     _     _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False True  _     _     _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False False True  _     _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False False False True  _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False False False False True ) p    = absurd p

||| Joining two effect rows is eliminable iff both operands are eliminable.
public export
0 canEliminateJoin : (a, b : Effects) -> canEliminate (joinEff a b) = (canEliminate a && canEliminate b)
canEliminateJoin (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) =
  go a1 b1 a2 b2 a3 b3 a4 b4 a5 b5
  where
    0 andFalseR : (p : Bool) -> (p && False) = False
    andFalseR False = Refl
    andFalseR True  = Refl

    0 go : (x1, y1, x2, y2, x3, y3, x4, y4, x5, y5 : Bool) ->
           not ((x1 || y1) || (x2 || y2) || (x3 || y3) || (x4 || y4) || (x5 || y5)) =
           (not (x1 || x2 || x3 || x4 || x5) && not (y1 || y2 || y3 || y4 || y5))
    go True  _     _     _     _     _     _     _     _     _     = Refl
    go False True  x2    _     x3    _     x4    _     x5    _     = sym (andFalseR (not (x2 || x3 || x4 || x5)))
    go False False True  _     _     _     _     _     _     _     = Refl
    go False False False True  x3    _     x4    _     x5    _     = sym (andFalseR (not (x3 || x4 || x5)))
    go False False False False True  _     _     _     _     _     = Refl
    go False False False False False True  x4    _     x5    _     = sym (andFalseR (not (x4 || x5)))
    go False False False False False False True  _     _     _     = Refl
    go False False False False False False False True  x5    _     = sym (andFalseR (not x5))
    go False False False False False False False False True  _     = Refl
    go False False False False False False False False False True  = Refl
    go False False False False False False False False False False = Refl

public export
0 canEliminateAntiMono : (a, b : Effects) -> subEff a b = True -> canEliminate b = True -> canEliminate a = True
canEliminateAntiMono a b hab elimB =
  let bPure = canEliminateOnlyPure b elimB
      aSub  = replace {p = \x => subEff a x = True} bPure hab
      aPure = subEffAntisym a pureEff aSub (subEffBot a)
  in rewrite aPure in Refl

-- Exact 5-bit `Bits8` homomorphism laws

public export
0 effectsToBitsBound : (e : Effects) -> (effectsToBits e < 32) = True
effectsToBitsBound = allEffectsSound (\e => effectsToBits e < 32) Refl

||| Bit-encoding bijection across all 32 elements of the 5-bit effect lattice.
public export
0 effectsBitsRoundtrip : (e : Effects) -> effectsFromBits (effectsToBits e) = Just e
effectsBitsRoundtrip e =
  eqMaybeEffectsReflect (effectsFromBits (effectsToBits e)) e $
    allEffectsSound (\x => matchJustEff (effectsFromBits (effectsToBits x)) x) Refl e

||| Every accepted `Bits8` wire mask re-encodes to itself verbatim (zero silent truncation).
public export
0 effectsFromBitsCanon : (b : Bits8) -> (e : Effects) -> effectsFromBits b = Just e -> effectsToBits e = b
effectsFromBitsCanon b e prf with (decodeEffects b)
  effectsFromBitsCanon b e Refl | Just (Element e ok) = ok
  effectsFromBitsCanon b _ Refl | Nothing impossible

public export
0 effectsToBitsJoin : (a, b : Effects) -> effectsToBits (joinEff a b) = (effectsToBits a .|. effectsToBits b)
effectsToBitsJoin a b =
  effectsFromBitsCanon (effectsToBits a .|. effectsToBits b) (joinEff a b) $
    eqMaybeEffectsReflect (effectsFromBits (effectsToBits a .|. effectsToBits b)) (joinEff a b) $
      allEffects2Sound
        (\x, y => matchJustEff (effectsFromBits (effectsToBits x .|. effectsToBits y)) (joinEff x y))
        Refl a b

public export
0 effectsToBitsSub : (a, b : Effects) -> subEff a b = ((effectsToBits a .&. effectsToBits b) == effectsToBits a)
effectsToBitsSub a b =
  eqBoolReflect _ _ $
    allEffects2Sound
      (\x, y => subEff x y == ((effectsToBits x .&. effectsToBits y) == effectsToBits x))
      Refl a b

public export
0 effectsToBitsElim : (e : Effects) -> canEliminate e = (effectsToBits e == 0)
effectsToBitsElim e =
  eqBoolReflect _ _ $
    allEffectsSound (\x => canEliminate x == (effectsToBits x == 0)) Refl e

||| Totality clears `diverge` (`mustprogress`) but never `crash`: an eager
||| computation that may crash still has to run.
public export
0 totalityPreservesCrash : (e : Effects) -> e.crash = True ->
                           canEliminate ({ diverge := False } e) = False
totalityPreservesCrash (MkEffects False True _ _ _) Refl = Refl
totalityPreservesCrash (MkEffects True  True _ _ _) Refl = Refl
