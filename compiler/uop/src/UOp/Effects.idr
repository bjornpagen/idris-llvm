-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Five-bit effect rows for eager evaluation and async seams.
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

||| Boolean implication, kept top-level so the `OpSpec` obligations reduce.
public export
boolImplies : Bool -> Bool -> Bool
boolImplies False _ = True
boolImplies True  y = y

||| Under eager semantics, a computation may be discarded or floated only when
||| it has none of the five observable effects.
public export
canEliminate : Effects -> Bool
canEliminate e = not (e.io || e.crash || e.diverge || e.exit || e.wait)

||| The five effects as the low five bits of a byte.
public export
effectsToBits : Effects -> Bits8
effectsToBits e =
      (if e.io      then 1  else 0)
  .|. (if e.crash   then 2  else 0)
  .|. (if e.diverge then 4  else 0)
  .|. (if e.exit    then 8  else 0)
  .|. (if e.wait    then 16 else 0)

public export
0 canEliminateOnlyPure : (e : Effects) -> canEliminate e = True -> e = UOp.Effects.pureEff
canEliminateOnlyPure (MkEffects False False False False False) Refl = Refl
canEliminateOnlyPure (MkEffects True  _     _     _     _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False True  _     _     _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False False True  _     _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False False False True  _    ) p    = absurd p
canEliminateOnlyPure (MkEffects False False False False True ) p    = absurd p

||| Totality clears `diverge` (`mustprogress`) but never `crash`: an eager
||| computation that may crash still has to run.
public export
0 totalityPreservesCrash : (e : Effects) -> e.crash = True ->
                           canEliminate ({ diverge := False } e) = False
totalityPreservesCrash (MkEffects False True _ _ _) Refl = Refl
totalityPreservesCrash (MkEffects True  True _ _ _) Refl = Refl
