-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased facts shared by reachability proofs for values and sum dependencies.
module UOp.Proofs.Value.Visit

import UOp.SumIndex

%default total

export
0 splitAndTrue : {0 a, b : Bool} -> (a && b) = True -> (a = True, b = True)
splitAndTrue {a = True} p = (Refl, p)
splitAndTrue {a = False} p = absurd p

export
0 bindNothing : (m : Maybe a) -> ((x : a) -> f x = Nothing) -> (m >>= f) = Nothing
bindNothing Nothing  _ = Refl
bindNothing (Just x) g = g x

export
0 elemConsHead : (x : Nat) -> (xs : List Nat) -> elem x (x :: xs) = True
elemConsHead x xs = rewrite natEqSelf x in Refl

export
0 elemConsTail : (x, y : Nat) -> (xs : List Nat) -> elem x xs = True -> elem x (y :: xs) = True
elemConsTail x y xs h with (x == y)
  _ | True  = Refl
  _ | False = h

export
0 elemConsFalse : (x, y : Nat) -> (xs : List Nat) -> (x = y -> Void) -> elem x xs = False -> elem x (y :: xs) = False
elemConsFalse x y xs neq h with (x == y) proof eq
  _ | True  = absurd (neq (natEqSound x y eq))
  _ | False = h

export
0 decBoolVal : (b : Bool) -> Either (b = True) (b = False)
decBoolVal True  = Left Refl
decBoolVal False = Right Refl

export
0 notHeadEl : (a, b : Nat) -> (rest : List Nat) -> (a = b -> Void) ->
              elem a (b :: rest) = True -> elem a rest = True
notHeadEl a b rest neq h with (a == b) proof eq
  _ | True  = absurd (neq (natEqSound a b eq))
  _ | False = h

export
0 justEqInj : {0 x, y : b} -> Just x = Just y -> x = y
justEqInj Refl = Refl

public export
0 Subset : List Nat -> List Nat -> Type
Subset xs ys = (x : Nat) -> elem x xs = True -> elem x ys = True

export
0 subRefl : Subset xs xs
subRefl _ h = h

export
0 subTrans : Subset xs ys -> Subset ys zs -> Subset xs zs
subTrans f g x h = g x (f x h)

export
0 subCons : (x : Nat) -> Subset xs (x :: xs)
subCons x y h = elemConsTail y x xs h
