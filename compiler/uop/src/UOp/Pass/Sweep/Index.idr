-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep.Index

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import public UOp.SumIndex
import UOp.Switch

%default total

-- Check every row in key order, including rows no lookup would reach in a
-- malformed tree. Only the proof follows the tree; no entry list is built.
export
data MapAll : (0 p : Nat -> a -> Type) -> (0 m : SumTree a) -> Type where
  LeafOK : MapAll p STLeaf
  BinOK : (0 left : MapAll p l) -> (0 row : p k v) -> (0 right : MapAll p r) -> MapAll p (STNode c k v l r)

export
checkMap0 : {0 p : Nat -> a -> Type} ->
            ((k : Nat) -> (v : a) -> Maybe (Subset () (\_ => p k v))) ->
            (m : SumTree a) -> Maybe (Subset () (\_ => MapAll p m))
checkMap0 _ STLeaf = Just (Element () LeafOK)
checkMap0 f (STNode _ k v l r) = do
  Element () pl <- checkMap0 f l
  Element () row <- f k v
  Element () pr <- checkMap0 f r
  pure (Element () (BinOK pl row pr))

public export
0 elemAppendLeft : Elem x xs -> Elem x (xs ++ ys)
elemAppendLeft Here = Here
elemAppendLeft (There p) = There (elemAppendLeft p)

public export
0 elemAppendRight : (xs : List a) -> Elem x ys -> Elem x (xs ++ ys)
elemAppendRight [] p = p
elemAppendRight (_ :: xs) p = There (elemAppendRight xs p)

export
0 nmAt : (q : Nat) -> (v : a) -> (m : SumTree a) ->
         MapAll p m -> stLookup q m = Just v -> p q v
nmAt _ _ STLeaf _ eq = absurd eq
nmAt q v (STNode _ k v' l r) (BinOK pl row pr) eq with (compareNat q k) proof cmp
  _ | LT = nmAt q v l pl eq
  _ | EQ = rewrite compareSame q k cmp in rewrite sym (injective eq) in row
  _ | GT = nmAt q v r pr eq

public export
0 allElemSelf : (xs : List a) -> All (\x => Elem x xs) xs
allElemSelf [] = []
allElemSelf (x :: xs) = Here :: All.mapProperty There (allElemSelf xs)

public export
checkAll0 : ((x : a) -> Maybe (Subset () (\_ => p x))) -> (xs : List a) -> Maybe (Subset () (\_ => All p xs))
checkAll0 _ [] = Just (Element () [])
checkAll0 f (x :: xs) = do
  Element () px <- f x
  Element () ps <- checkAll0 f xs
  pure (Element () (px :: ps))

-- Membership is relative to the original list from the start. Lifting an
-- already-built tree through There at each insertion would copy every suffix.
public export
indexElemMap : (xs : List a) -> (a -> Nat) -> SumTree (Subset a (\x => Elem x xs))
indexElemMap xs keyOf = build xs id
  where
    build : (ys : List a) -> (0 liftEl : {0 y : a} -> Elem y ys -> Elem y xs) ->
            SumTree (Subset a (\x => Elem x xs))
    build [] _ = STLeaf
    build (y :: ys) liftEl =
      stInsert (keyOf y) (Element y (liftEl Here)) (build ys (\el => liftEl (There el)))
