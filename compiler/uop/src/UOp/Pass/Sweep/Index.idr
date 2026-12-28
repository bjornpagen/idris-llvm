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
import UOp.Switch

%default total

public export
data NatMap : Type -> Type where
  NLeaf : NatMap a
  NBin  : (height : Nat) -> (key : Nat) -> (val : a) ->
          (left : NatMap a) -> (right : NatMap a) -> NatMap a

public export
nmHeight : NatMap a -> Nat
nmHeight NLeaf = 0
nmHeight (NBin h _ _ _ _) = h

public export
nmNode : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmNode k v l r = NBin (S (max (nmHeight l) (nmHeight r))) k v l r

public export
nmBalance : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalance k v l r =
  if nmHeight l > S (nmHeight r) then case l of
    NLeaf => nmNode k v l r
    NBin _ x a ll lr =>
      if nmHeight ll >= nmHeight lr then nmNode x a ll (nmNode k v lr r)
      else case lr of
        NLeaf => nmNode k v (nmNode x a ll lr) r
        NBin _ y b ml mr => nmNode y b (nmNode x a ll ml) (nmNode k v mr r)
  else if nmHeight r > S (nmHeight l) then case r of
    NLeaf => nmNode k v l r
    NBin _ x a rl rr =>
      if nmHeight rr >= nmHeight rl then nmNode x a (nmNode k v l rl) rr
      else case rl of
        NLeaf => nmNode k v l (nmNode x a rl rr)
        NBin _ y b ml mr => nmNode y b (nmNode k v l ml) (nmNode x a mr rr)
  else nmNode k v l r

public export
nmLookup : Nat -> NatMap a -> Maybe a
nmLookup _ NLeaf = Nothing
nmLookup q (NBin _ k v l r) =
  case compare q k of
    LT => nmLookup q l
    EQ => Just v
    GT => nmLookup q r

public export
nmInsertWith : (a -> a -> a) -> Nat -> a -> NatMap a -> NatMap a
nmInsertWith _ k v NLeaf = NBin 1 k v NLeaf NLeaf
nmInsertWith merge k v (NBin _ k' v' l r) =
  case compare k k' of
    LT => nmBalance k' v' (nmInsertWith merge k v l) r
    EQ => nmNode k (merge v v') l r
    GT => nmBalance k' v' l (nmInsertWith merge k v r)

public export
nmInsert : Nat -> a -> NatMap a -> NatMap a
nmInsert = nmInsertWith const

-- Check every row in key order, including rows no lookup would reach in a
-- malformed tree. Only the proof follows the tree; no entry list is built.
export
data MapAll : (0 p : Nat -> a -> Type) -> (0 m : NatMap a) -> Type where
  LeafOK : MapAll p NLeaf
  BinOK : (0 left : MapAll p l) -> (0 row : p k v) -> (0 right : MapAll p r) -> MapAll p (NBin h k v l r)

export
checkMap0 : {0 p : Nat -> a -> Type} ->
            ((k : Nat) -> (v : a) -> Maybe (Subset () (\_ => p k v))) ->
            (m : NatMap a) -> Maybe (Subset () (\_ => MapAll p m))
checkMap0 _ NLeaf = Just (Element () LeafOK)
checkMap0 f (NBin _ k v l r) = do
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
0 nmAt : (q : Nat) -> (v : a) -> (m : NatMap a) ->
         MapAll p m -> nmLookup q m = Just v -> p q v
nmAt _ _ NLeaf _ eq = absurd eq
nmAt q v (NBin _ k v' l r) (BinOK pl row pr) eq with (compare q k) proof cmp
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
indexElemMap : (xs : List a) -> (a -> Nat) -> NatMap (Subset a (\x => Elem x xs))
indexElemMap xs keyOf = build xs id
  where
    build : (ys : List a) -> (0 liftEl : {0 y : a} -> Elem y ys -> Elem y xs) ->
            NatMap (Subset a (\x => Elem x xs))
    build [] _ = NLeaf
    build (y :: ys) liftEl =
      nmInsert (keyOf y) (Element y (liftEl Here)) (build ys (\el => liftEl (There el)))
