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
nmBalLR : Nat -> a -> NatMap a -> NatMap a -> Nat -> a -> NatMap a -> NatMap a
nmBalLR lk lv ll (NBin _ lrk lrv lrl lrr) k v r =
  nmNode lrk lrv (nmNode lk lv ll lrl) (nmNode k v lrr r)
nmBalLR lk lv ll NLeaf k v r =
  nmNode k v (NBin (S (max (nmHeight ll) 0)) lk lv ll NLeaf) r

public export
nmBalLeft : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalLeft k v NLeaf r = nmNode k v NLeaf r
nmBalLeft k v (NBin _ lk lv ll lr) r =
  if nmHeight ll >= nmHeight lr
    then nmNode lk lv ll (nmNode k v lr r)
    else nmBalLR lk lv ll lr k v r

public export
nmBalRL : Nat -> a -> NatMap a -> Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalRL k v l rk rv (NBin _ rlk rlv rll rlr) rr =
  nmNode rlk rlv (nmNode k v l rll) (nmNode rk rv rlr rr)
nmBalRL k v l rk rv NLeaf rr =
  nmNode k v l (NBin (S (max 0 (nmHeight rr))) rk rv NLeaf rr)

public export
nmBalRight : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalRight k v l NLeaf = nmNode k v l NLeaf
nmBalRight k v l (NBin _ rk rv rl rr) =
  if nmHeight rr >= nmHeight rl
    then nmNode rk rv (nmNode k v l rl) rr
    else nmBalRL k v l rk rv rl rr

public export
nmBalance : Nat -> a -> NatMap a -> NatMap a -> NatMap a
nmBalance k v l r =
  if nmHeight l > S (nmHeight r) then nmBalLeft k v l r
  else if nmHeight r > S (nmHeight l) then nmBalRight k v l r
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
nmInsert : Nat -> a -> NatMap a -> NatMap a
nmInsert k v NLeaf = NBin 1 k v NLeaf NLeaf
nmInsert k v (NBin _ k' v' l r) =
  case compare k k' of
    LT => nmBalance k' v' (nmInsert k v l) r
    EQ => nmNode k v l r
    GT => nmBalance k' v' l (nmInsert k v r)

public export
nmModify : Nat -> (Maybe a -> a) -> NatMap a -> NatMap a
nmModify k f tbl = nmInsert k (f (nmLookup k tbl)) tbl

public export
nmToList : NatMap a -> List (Nat, a)
nmToList NLeaf = []
nmToList (NBin _ k v l r) = nmToList l ++ ((k, v) :: nmToList r)

public export
0 elemAppendLeft : Elem x xs -> Elem x (xs ++ ys)
elemAppendLeft Here = Here
elemAppendLeft (There p) = There (elemAppendLeft p)

public export
0 elemAppendRight : (xs : List a) -> Elem x ys -> Elem x (xs ++ ys)
elemAppendRight [] p = p
elemAppendRight (_ :: xs) p = There (elemAppendRight xs p)

0 compareEqRefl : (q, k : Nat) -> compare q k = EQ -> q = k
compareEqRefl Z Z _ = Refl
compareEqRefl (S q) (S k) eq = cong S (compareEqRefl q k eq)
compareEqRefl Z (S _) eq = case eq of {}
compareEqRefl (S _) Z eq = case eq of {}

public export
0 nmLookupInToList : (q : Nat) -> (v : a) -> (m : NatMap a) ->
                     nmLookup q m = Just v -> Elem (q, v) (nmToList m)
nmLookupInToList _ _ NLeaf eq = absurd eq
nmLookupInToList q v (NBin _ k v' l r) eq with (compare q k) proof cmp
  _ | LT = elemAppendLeft (nmLookupInToList q v l eq)
  _ | EQ =
    let qk = compareEqRefl q k cmp
        vv = injective eq
    in rewrite qk in rewrite vv in elemAppendRight (nmToList l) Here
  _ | GT = elemAppendRight (nmToList l) (There (nmLookupInToList q v r eq))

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
