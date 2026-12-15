-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Five-bit effect row semilattice for eager evaluation and async seams.
|||
||| An unused computation's crash, divergence, exit, wait, or I/O must still
||| happen under eager semantics; only the bottom element `pure` licenses
||| deleting or moving a node.
module UOp.Effects

import Data.Bits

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
effDiverge : Effects
effDiverge = MkEffects False False True False False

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
  + (if e.crash   then 2  else 0)
  + (if e.diverge then 4  else 0)
  + (if e.exit    then 8  else 0)
  + (if e.wait    then 16 else 0)

||| Inverse of `effectsToBits` on any 5-bit mask (`< 32`).
public export
effectsFromBits : Bits8 -> Effects
effectsFromBits b =
  MkEffects ((b .&. 1) /= 0) ((b .&. 2) /= 0) ((b .&. 4) /= 0) ((b .&. 8) /= 0) ((b .&. 16) /= 0)

||| Bit-encoding bijection across all 32 elements of the 5-bit effect lattice.
public export
effectsBitsRoundtrip : (e : Effects) -> effectsFromBits (effectsToBits e) = e
effectsBitsRoundtrip (MkEffects False False False False False) = Refl
effectsBitsRoundtrip (MkEffects False False False False True ) = Refl
effectsBitsRoundtrip (MkEffects False False False True  False) = Refl
effectsBitsRoundtrip (MkEffects False False False True  True ) = Refl
effectsBitsRoundtrip (MkEffects False False True  False False) = Refl
effectsBitsRoundtrip (MkEffects False False True  False True ) = Refl
effectsBitsRoundtrip (MkEffects False False True  True  False) = Refl
effectsBitsRoundtrip (MkEffects False False True  True  True ) = Refl
effectsBitsRoundtrip (MkEffects False True  False False False) = Refl
effectsBitsRoundtrip (MkEffects False True  False False True ) = Refl
effectsBitsRoundtrip (MkEffects False True  False True  False) = Refl
effectsBitsRoundtrip (MkEffects False True  False True  True ) = Refl
effectsBitsRoundtrip (MkEffects False True  True  False False) = Refl
effectsBitsRoundtrip (MkEffects False True  True  False True ) = Refl
effectsBitsRoundtrip (MkEffects False True  True  True  False) = Refl
effectsBitsRoundtrip (MkEffects False True  True  True  True ) = Refl
effectsBitsRoundtrip (MkEffects True  False False False False) = Refl
effectsBitsRoundtrip (MkEffects True  False False False True ) = Refl
effectsBitsRoundtrip (MkEffects True  False False True  False) = Refl
effectsBitsRoundtrip (MkEffects True  False False True  True ) = Refl
effectsBitsRoundtrip (MkEffects True  False True  False False) = Refl
effectsBitsRoundtrip (MkEffects True  False True  False True ) = Refl
effectsBitsRoundtrip (MkEffects True  False True  True  False) = Refl
effectsBitsRoundtrip (MkEffects True  False True  True  True ) = Refl
effectsBitsRoundtrip (MkEffects True  True  False False False) = Refl
effectsBitsRoundtrip (MkEffects True  True  False False True ) = Refl
effectsBitsRoundtrip (MkEffects True  True  False True  False) = Refl
effectsBitsRoundtrip (MkEffects True  True  False True  True ) = Refl
effectsBitsRoundtrip (MkEffects True  True  True  False False) = Refl
effectsBitsRoundtrip (MkEffects True  True  True  False True ) = Refl
effectsBitsRoundtrip (MkEffects True  True  True  True  False) = Refl
effectsBitsRoundtrip (MkEffects True  True  True  True  True ) = Refl

-- Semilattice laws

boolOrComm : (x, y : Bool) -> (x || y) = (y || x)
boolOrComm False False = Refl
boolOrComm False True  = Refl
boolOrComm True  False = Refl
boolOrComm True  True  = Refl

boolOrAssoc : (x, y, z : Bool) -> ((x || y) || z) = (x || (y || z))
boolOrAssoc False _ _ = Refl
boolOrAssoc True  _ _ = Refl

boolOrIdem : (x : Bool) -> (x || x) = x
boolOrIdem False = Refl
boolOrIdem True  = Refl

boolOrFalseR : (x : Bool) -> (x || False) = x
boolOrFalseR False = Refl
boolOrFalseR True  = Refl

boolImpRefl : (x : Bool) -> boolImplies x x = True
boolImpRefl False = Refl
boolImpRefl True  = Refl

boolImpTrans : (x, y, z : Bool) -> boolImplies x y = True -> boolImplies y z = True -> boolImplies x z = True
boolImpTrans False _     _     _  _  = Refl
boolImpTrans True  True  True  _  _  = Refl
boolImpTrans True  False _     p  _  = absurd p
boolImpTrans True  True  False _  q  = absurd q

andTrueL : {x, y : Bool} -> (x && y) = True -> x = True
andTrueL {x = True}  _ = Refl
andTrueL {x = False} p = absurd p

andTrueR : {x, y : Bool} -> (x && y) = True -> y = True
andTrueR {x = True}  p = p
andTrueR {x = False} p = absurd p

public export
joinEffComm : (a, b : Effects) -> joinEff a b = joinEff b a
joinEffComm (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) =
  rewrite boolOrComm a1 b1 in
  rewrite boolOrComm a2 b2 in
  rewrite boolOrComm a3 b3 in
  rewrite boolOrComm a4 b4 in
  rewrite boolOrComm a5 b5 in Refl

public export
joinEffAssoc : (a, b, c : Effects) -> joinEff (joinEff a b) c = joinEff a (joinEff b c)
joinEffAssoc (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) (MkEffects c1 c2 c3 c4 c5) =
  rewrite boolOrAssoc a1 b1 c1 in
  rewrite boolOrAssoc a2 b2 c2 in
  rewrite boolOrAssoc a3 b3 c3 in
  rewrite boolOrAssoc a4 b4 c4 in
  rewrite boolOrAssoc a5 b5 c5 in Refl

public export
joinEffIdem : (a : Effects) -> joinEff a a = a
joinEffIdem (MkEffects a1 a2 a3 a4 a5) =
  rewrite boolOrIdem a1 in
  rewrite boolOrIdem a2 in
  rewrite boolOrIdem a3 in
  rewrite boolOrIdem a4 in
  rewrite boolOrIdem a5 in Refl

public export
joinEffPureL : (a : Effects) -> joinEff UOp.Effects.pureEff a = a
joinEffPureL (MkEffects _ _ _ _ _) = Refl

public export
joinEffPureR : (a : Effects) -> joinEff a UOp.Effects.pureEff = a
joinEffPureR (MkEffects a1 a2 a3 a4 a5) =
  rewrite boolOrFalseR a1 in
  rewrite boolOrFalseR a2 in
  rewrite boolOrFalseR a3 in
  rewrite boolOrFalseR a4 in
  rewrite boolOrFalseR a5 in Refl

public export
subEffRefl : (a : Effects) -> subEff a a = True
subEffRefl (MkEffects a1 a2 a3 a4 a5) =
  rewrite boolImpRefl a1 in
  rewrite boolImpRefl a2 in
  rewrite boolImpRefl a3 in
  rewrite boolImpRefl a4 in
  rewrite boolImpRefl a5 in Refl

public export
subEffTrans : (a, b, c : Effects) -> subEff a b = True -> subEff b c = True -> subEff a c = True
subEffTrans (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) (MkEffects c1 c2 c3 c4 c5) hab hbc =
  let p1 = andTrueL hab
      p' = andTrueR hab
      p2 = andTrueL p'
      p'' = andTrueR p'
      p3 = andTrueL p''
      p''' = andTrueR p''
      p4 = andTrueL p'''
      p5 = andTrueR p'''
      q1 = andTrueL hbc
      q' = andTrueR hbc
      q2 = andTrueL q'
      q'' = andTrueR q'
      q3 = andTrueL q''
      q''' = andTrueR q''
      q4 = andTrueL q'''
      q5 = andTrueR q'''
  in rewrite boolImpTrans a1 b1 c1 p1 q1 in
     rewrite boolImpTrans a2 b2 c2 p2 q2 in
     rewrite boolImpTrans a3 b3 c3 p3 q3 in
     rewrite boolImpTrans a4 b4 c4 p4 q4 in
     rewrite boolImpTrans a5 b5 c5 p5 q5 in Refl

public export
canEliminateOnlyPure : (e : Effects) -> canEliminate e = True -> e = UOp.Effects.pureEff
canEliminateOnlyPure (MkEffects False False False False False) Refl = Refl
canEliminateOnlyPure (MkEffects True  _     _     _     _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False True  _     _     _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False False True  _     _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False False False True  _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False False False False True ) p    = absurd p

||| Joining two effect rows is eliminable iff both operands are eliminable.
public export
canEliminateJoin : (a, b : Effects) -> canEliminate (joinEff a b) = (canEliminate a && canEliminate b)
canEliminateJoin (MkEffects a1 a2 a3 a4 a5) (MkEffects b1 b2 b3 b4 b5) =
  go a1 b1 a2 b2 a3 b3 a4 b4 a5 b5
  where
    andFalseR : (p : Bool) -> (p && False) = False
    andFalseR False = Refl
    andFalseR True  = Refl

    go : (x1, y1, x2, y2, x3, y3, x4, y4, x5, y5 : Bool) ->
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
