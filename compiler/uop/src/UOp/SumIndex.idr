-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The sum dependency index. Admission, immutable-result queries and the
||| evaluator use the same ordered constructor rows, including sparse IDs.
module UOp.SumIndex

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.SortedSet as SS
import Decidable.Equality
import UOp.Switch
import UOp.Types

%default total

public export
SumRows : Type
SumRows = List (Nat, List (List Ty))

||| Balanced binary search tree indexed by `Nat` sum IDs, with pure algebraic
||| structure so erased proofs can induct directly over lookup and updates.
public export
data SumTree : Type -> Type where
  STLeaf : SumTree a
  STNode : (key : Nat) -> (val : a) -> (left : SumTree a) -> (right : SumTree a) -> SumTree a

public export
stLookup : Nat -> SumTree a -> Maybe a
stLookup _ STLeaf = Nothing
stLookup q (STNode k v l r) = case compareNat q k of
  LT => stLookup q l
  EQ => Just v
  GT => stLookup q r

public export
stSize : SumTree a -> Nat
stSize STLeaf = Z
stSize (STNode _ _ l r) = S (stSize l + stSize r)

public export
stMap : (a -> b) -> SumTree a -> SumTree b
stMap _ STLeaf = STLeaf
stMap f (STNode k v l r) = STNode k (f v) (stMap f l) (stMap f r)

public export
stModify : Nat -> (a -> a) -> SumTree a -> SumTree a
stModify _ _ STLeaf = STLeaf
stModify q f (STNode k v l r) = case compareNat q k of
  LT => STNode k v (stModify q f l) r
  EQ => STNode k (f v) l r
  GT => STNode k v l (stModify q f r)

public export
stMarkFalse : Nat -> SumTree Bool -> (Bool, SumTree Bool)
stMarkFalse _ STLeaf = (False, STLeaf)
stMarkFalse q (STNode k v l r) = case compareNat q k of
  LT => case stMarkFalse q l of
    (ch, l') => (ch, STNode k v l' r)
  EQ => if v then (True, STNode k False l r) else (False, STNode k False l r)
  GT => case stMarkFalse q r of
    (ch, r') => (ch, STNode k v l r')

public export
0 stToList : SumTree a -> List (Nat, a)
stToList STLeaf = []
stToList (STNode k v l r) = stToList l ++ ((k, v) :: stToList r)

public export
prependLeft : a -> (List a, List a) -> (List a, List a)
prependLeft x pair = (x :: fst pair, snd pair)

public export
splitMid : List a -> List a -> (List a, List a)
splitMid (_ :: _ :: fast) (x :: slow) =
  prependLeft x (splitMid fast slow)
splitMid _ slow = ([], slow)

public export
0 splitMidAppend : (fast, slow : List a) -> fst (splitMid fast slow) ++ snd (splitMid fast slow) = slow
splitMidAppend (_ :: _ :: fast) (x :: slow) = cong (x ::) (splitMidAppend fast slow)
splitMidAppend [] _ = Refl
splitMidAppend [_] _ = Refl
splitMidAppend (_ :: _ :: _) [] = Refl

public export
0 splitMidStrict : (fast, slow : List a) ->
                   (0 le : LTE (length fast) (length slow)) ->
                   (0 ge2 : LTE 2 (length fast)) ->
                   (LT (length (fst (splitMid fast slow))) (length slow),
                    LT (length (snd (splitMid fast slow))) (length slow))
splitMidStrict (_ :: _ :: []) (x :: y :: ss) _ _ =
  (LTESucc (LTESucc LTEZero), LTESucc reflexive)
splitMidStrict (_ :: _ :: [_]) (x :: y :: ss) _ _ =
  (LTESucc (LTESucc LTEZero), LTESucc reflexive)
splitMidStrict (_ :: _ :: fs@(_ :: _ :: _)) (x :: y :: ss) (LTESucc (LTESucc le)) _ =
  let (hL, hR) = splitMidStrict fs (y :: ss) (lteSuccRight le) (LTESucc (LTESucc LTEZero))
  in (LTESucc hL, lteSuccRight hR)
splitMidStrict [] _ _ ge2 = absurd ge2
splitMidStrict [_] _ _ ge2 = absurd (fromLteSucc ge2)
splitMidStrict (_ :: _ :: _) [] le _ = absurd le
splitMidStrict (_ :: _ :: _) [_] le _ = absurd (fromLteSucc le)

public export
0 splitMidSndNonEmpty : (xs : List a) -> (0 ge2 : LTE 2 (length xs)) -> snd (splitMid xs xs) = [] -> Void
splitMidSndNonEmpty xs ge2 eqEmpty =
  let hL = fst (splitMidStrict xs xs reflexive ge2)
      app = splitMidAppend xs xs
      eqFst = trans (sym (appendNilRightNeutral (fst (splitMid xs xs))))
                    (replace {p = \ys => fst (splitMid xs xs) ++ ys = xs} eqEmpty app)
  in succNotLTEpred (replace {p = \ys => LT (length ys) (length xs)} eqFst hL)

public export
mergeByKey : List (Nat, a) -> List (Nat, a) -> List (Nat, a)
mergeByKey [] ys = ys
mergeByKey xs [] = xs
mergeByKey (x :: xs) (y :: ys) = case compareNat (fst x) (fst y) of
  GT => y :: mergeByKey (x :: xs) ys
  _  => x :: mergeByKey xs (y :: ys)

public export
0 sortLeftOk : {0 a : Type} -> (k : Nat) -> (x, y : (Nat, a)) -> (rest : List (Nat, a)) ->
               (0 ok : LTE (length (x :: y :: rest)) (S k)) ->
               LTE (length (fst (splitMid (x :: y :: rest) (x :: y :: rest)))) k
sortLeftOk _ x y rest ok =
  fromLteSucc (transitive (fst (splitMidStrict (x :: y :: rest) (x :: y :: rest) reflexive (LTESucc (LTESucc LTEZero)))) ok)

public export
0 sortRightOk : {0 a : Type} -> (k : Nat) -> (x, y : (Nat, a)) -> (rest : List (Nat, a)) ->
                (0 ok : LTE (length (x :: y :: rest)) (S k)) ->
                LTE (length (snd (splitMid (x :: y :: rest) (x :: y :: rest)))) k
sortRightOk _ x y rest ok =
  fromLteSucc (transitive (snd (splitMidStrict (x :: y :: rest) (x :: y :: rest) reflexive (LTESucc (LTESucc LTEZero)))) ok)

public export
0 splitTreeLeftOk : {0 a : Type} -> (k : Nat) -> (x, y : (Nat, a)) -> (rest : List (Nat, a)) ->
                    (0 ok : LTE (length (x :: y :: rest)) (S k)) ->
                    {0 l, r : List (Nat, a)} -> {0 mk : Nat} -> {0 mv : a} ->
                    (0 spEq : splitMid (x :: y :: rest) (x :: y :: rest) = (l, (mk, mv) :: r)) ->
                    LTE (length l) k
splitTreeLeftOk _ x y rest ok spEq =
  fromLteSucc (transitive (replace {p = \ys => LT (length ys) (length (x :: y :: rest))} (cong fst spEq)
    (fst (splitMidStrict (x :: y :: rest) (x :: y :: rest) reflexive (LTESucc (LTESucc LTEZero))))) ok)

public export
0 splitTreeRightOk : {0 a : Type} -> (k : Nat) -> (x, y : (Nat, a)) -> (rest : List (Nat, a)) ->
                     (0 ok : LTE (length (x :: y :: rest)) (S k)) ->
                     {0 l, r : List (Nat, a)} -> {0 mk : Nat} -> {0 mv : a} ->
                     (0 spEq : splitMid (x :: y :: rest) (x :: y :: rest) = (l, (mk, mv) :: r)) ->
                     LTE (length r) k
splitTreeRightOk _ x y rest ok spEq =
  fromLteSucc (transitive (lteSuccLeft (replace {p = \ys => LT (length ys) (length (x :: y :: rest))} (cong snd spEq)
    (snd (splitMidStrict (x :: y :: rest) (x :: y :: rest) reflexive (LTESucc (LTESucc LTEZero)))))) ok)

mutual
  ||| Merge sort bounded by an erased length proof (no zero-budget fallback arm).
  public export
  total
  sortByKeyGo : (budget : Nat) -> (xs : List (Nat, a)) -> (0 ok : LTE (length xs) budget) -> List (Nat, a)
  sortByKeyGo _ [] _ = []
  sortByKeyGo _ [x] _ = [x]
  sortByKeyGo Z (_ :: _ :: _) ok = void (uninhabited ok)
  sortByKeyGo (S k) (x :: y :: rest) ok =
    sortHalves k (splitMid (x :: y :: rest) (x :: y :: rest))
      (sortLeftOk k x y rest ok) (sortRightOk k x y rest ok)

  public export
  total
  sortHalves : (k : Nat) -> (halves : (List (Nat, a), List (Nat, a))) ->
               (0 lOk : LTE (length (fst halves)) k) ->
               (0 rOk : LTE (length (snd halves)) k) ->
               List (Nat, a)
  sortHalves k halves lOk rOk =
    mergeByKey (sortByKeyGo k (fst halves) lOk) (sortByKeyGo k (snd halves) rOk)

public export
sortByKey : List (Nat, a) -> List (Nat, a)
sortByKey xs = sortByKeyGo (length xs) xs reflexive

public export
checkStrictAsc : List (Nat, a) -> Either Nat ()
checkStrictAsc [] = Right ()
checkStrictAsc [_] = Right ()
checkStrictAsc ((k1, _) :: rest@((k2, _) :: _)) = case compareNat k1 k2 of
  LT => checkStrictAsc rest
  _  => Left k1

mutual
  ||| Build a balanced BST from strictly ascending rows (no zero-budget or empty-right fallback).
  public export
  total
  fromSortedGo : (budget : Nat) -> (xs : List (Nat, a)) -> (0 ok : LTE (length xs) budget) -> SumTree a
  fromSortedGo _ [] _ = STLeaf
  fromSortedGo _ [x] _ = STNode (fst x) (snd x) STLeaf STLeaf
  fromSortedGo Z (_ :: _ :: _) ok = void (uninhabited ok)
  fromSortedGo (S k) (x :: y :: rest) ok =
    fromSortedSplit k x y rest ok (splitMid (x :: y :: rest) (x :: y :: rest)) Refl

  public export
  total
  fromSortedSplit : (k : Nat) -> (x, y : (Nat, a)) -> (rest : List (Nat, a)) ->
                    (0 ok : LTE (length (x :: y :: rest)) (S k)) ->
                    (sp : (List (Nat, a), List (Nat, a))) ->
                    (0 spEq : splitMid (x :: y :: rest) (x :: y :: rest) = sp) -> SumTree a
  fromSortedSplit k x y rest ok (_, []) spEq =
    void (splitMidSndNonEmpty (x :: y :: rest) (LTESucc (LTESucc LTEZero)) (cong snd spEq))
  fromSortedSplit k x y rest ok (l, (mKey, mVal) :: r) spEq =
    STNode mKey mVal
      (fromSortedGo k l (splitTreeLeftOk k x y rest ok spEq))
      (fromSortedGo k r (splitTreeRightOk k x y rest ok spEq))

public export
fromSorted : List (Nat, a) -> SumTree a
fromSorted xs = fromSortedGo (length xs) xs reflexive

||| Linear row lookup matching `UOp.Types.lookupSum` on `rowsToSums`.
public export
lookupRow : Nat -> List (Nat, a) -> Maybe a
lookupRow _ [] = Nothing
lookupRow q ((k, v) :: rest) = if k == q then Just v else lookupRow q rest

-- Reuses `UOp.Switch.{compareSame, compareLess, compareGreater}` and `Data.Nat.succNotLTEpred`.
public export
0 natEqSelf : (n : Nat) -> (n == n) = True
natEqSelf Z = Refl
natEqSelf (S k) = natEqSelf k

public export
0 natEqSound : (a, b : Nat) -> (a == b) = True -> a = b
natEqSound Z Z _ = Refl
natEqSound (S a) (S b) h = cong S (natEqSound a b h)
natEqSound Z (S _) h = absurd h
natEqSound (S _) Z h = absurd h

public export
0 natNeqBoolFalse : (a, b : Nat) -> ((a = b) -> Void) -> (a == b) = False
natNeqBoolFalse a b neq with (a == b) proof eq
  _ | True  = void (neq (natEqSound a b eq))
  _ | False = Refl

public export
0 ltCompareNat : (a, b : Nat) -> LT a b -> compareNat a b = LT
ltCompareNat Z (S _) _ = Refl
ltCompareNat (S a) (S b) (LTESucc h) = ltCompareNat a b h

0 elemAppendLeft' : Elem x xs -> Elem x (xs ++ ys)
elemAppendLeft' Here = Here
elemAppendLeft' (There p) = There (elemAppendLeft' p)

0 elemAppendRight' : (xs : List a) -> Elem x ys -> Elem x (xs ++ ys)
elemAppendRight' [] p = p
elemAppendRight' (_ :: xs) p = There (elemAppendRight' xs p)

0 elemAppendSplit : (xs, ys : List a) -> Elem x (xs ++ ys) -> Either (Elem x xs) (Elem x ys)
elemAppendSplit [] _ p = Right p
elemAppendSplit (_ :: _) _ Here = Left Here
elemAppendSplit (_ :: xs) ys (There p) = case elemAppendSplit xs ys p of
  Left l  => Left (There l)
  Right r => Right r

public export
0 mergeByKeyElem : (xs, ys : List (Nat, a)) -> (kv : (Nat, a)) ->
                   Elem kv (mergeByKey xs ys) -> Either (Elem kv xs) (Elem kv ys)
mergeByKeyElem [] _ _ p = Right p
mergeByKeyElem (_ :: _) [] _ p = Left p
mergeByKeyElem (x :: xs) (y :: ys) kv p with (compareNat (fst x) (fst y))
  _ | LT = case p of
             Here => Left Here
             There q => case mergeByKeyElem xs (y :: ys) kv q of
               Left l  => Left (There l)
               Right r => Right r
  _ | EQ = case p of
             Here => Left Here
             There q => case mergeByKeyElem xs (y :: ys) kv q of
               Left l  => Left (There l)
               Right r => Right r
  _ | GT = case p of
             Here => Right Here
             There q => case mergeByKeyElem (x :: xs) ys kv q of
               Left l  => Left l
               Right r => Right (There r)

public export
0 elemMergeByKeyLeft : (xs, ys : List (Nat, a)) -> (kv : (Nat, a)) ->
                       Elem kv xs -> Elem kv (mergeByKey xs ys)
elemMergeByKeyLeft [] _ _ p = absurd p
elemMergeByKeyLeft (_ :: _) [] _ p = p
elemMergeByKeyLeft (x :: xs) (y :: ys) kv p with (compareNat (fst x) (fst y))
  _ | LT = case p of
             Here => Here
             There q => There (elemMergeByKeyLeft xs (y :: ys) kv q)
  _ | EQ = case p of
             Here => Here
             There q => There (elemMergeByKeyLeft xs (y :: ys) kv q)
  _ | GT = There (elemMergeByKeyLeft (x :: xs) ys kv p)

public export
0 elemMergeByKeyRight : (xs, ys : List (Nat, a)) -> (kv : (Nat, a)) ->
                        Elem kv ys -> Elem kv (mergeByKey xs ys)
elemMergeByKeyRight [] _ _ p = p
elemMergeByKeyRight (_ :: _) [] _ p = absurd p
elemMergeByKeyRight (x :: xs) (y :: ys) kv p with (compareNat (fst x) (fst y))
  _ | LT = There (elemMergeByKeyRight xs (y :: ys) kv p)
  _ | EQ = There (elemMergeByKeyRight xs (y :: ys) kv p)
  _ | GT = case p of
             Here => Here
             There q => There (elemMergeByKeyRight (x :: xs) ys kv q)

public export
0 sortByKeyGoElem : (budget : Nat) -> (xs : List (Nat, a)) -> (0 ok : LTE (length xs) budget) ->
                    (kv : (Nat, a)) -> Elem kv (sortByKeyGo budget xs ok) -> Elem kv xs
sortByKeyGoElem Z [] _ _ p = p
sortByKeyGoElem (S _) [] _ _ p = p
sortByKeyGoElem Z [_] _ _ p = p
sortByKeyGoElem (S _) [_] _ _ p = p
sortByKeyGoElem Z (_ :: _ :: _) ok _ _ = void (uninhabited ok)
sortByKeyGoElem (S k) (x :: y :: rest) ok kv p =
  let elSplit = case mergeByKeyElem (sortByKeyGo k (fst (splitMid (x :: y :: rest) (x :: y :: rest))) (sortLeftOk k x y rest ok))
                                    (sortByKeyGo k (snd (splitMid (x :: y :: rest) (x :: y :: rest))) (sortRightOk k x y rest ok)) kv p of
        Left l  => elemAppendLeft' (sortByKeyGoElem k (fst (splitMid (x :: y :: rest) (x :: y :: rest))) (sortLeftOk k x y rest ok) kv l)
        Right r => elemAppendRight' (fst (splitMid (x :: y :: rest) (x :: y :: rest)))
                                    (sortByKeyGoElem k (snd (splitMid (x :: y :: rest) (x :: y :: rest))) (sortRightOk k x y rest ok) kv r)
  in replace {p = Elem kv} (splitMidAppend (x :: y :: rest) (x :: y :: rest)) elSplit

public export
0 elemSortByKeyGo : (budget : Nat) -> (xs : List (Nat, a)) -> (0 ok : LTE (length xs) budget) ->
                    (kv : (Nat, a)) -> Elem kv xs -> Elem kv (sortByKeyGo budget xs ok)
elemSortByKeyGo Z [] _ _ p = p
elemSortByKeyGo (S _) [] _ _ p = p
elemSortByKeyGo Z [_] _ _ p = p
elemSortByKeyGo (S _) [_] _ _ p = p
elemSortByKeyGo Z (_ :: _ :: _) ok _ _ = void (uninhabited ok)
elemSortByKeyGo (S k) (x :: y :: rest) ok kv p =
  let elApp = replace {p = Elem kv} (sym (splitMidAppend (x :: y :: rest) (x :: y :: rest))) p
  in case elemAppendSplit (fst (splitMid (x :: y :: rest) (x :: y :: rest))) (snd (splitMid (x :: y :: rest) (x :: y :: rest))) elApp of
       Left l  => elemMergeByKeyLeft (sortByKeyGo k (fst (splitMid (x :: y :: rest) (x :: y :: rest))) (sortLeftOk k x y rest ok))
                                     (sortByKeyGo k (snd (splitMid (x :: y :: rest) (x :: y :: rest))) (sortRightOk k x y rest ok)) kv
                                     (elemSortByKeyGo k (fst (splitMid (x :: y :: rest) (x :: y :: rest))) (sortLeftOk k x y rest ok) kv l)
       Right r => elemMergeByKeyRight (sortByKeyGo k (fst (splitMid (x :: y :: rest) (x :: y :: rest))) (sortLeftOk k x y rest ok))
                                      (sortByKeyGo k (snd (splitMid (x :: y :: rest) (x :: y :: rest))) (sortRightOk k x y rest ok)) kv
                                      (elemSortByKeyGo k (snd (splitMid (x :: y :: rest) (x :: y :: rest))) (sortRightOk k x y rest ok) kv r)

public export
0 sortByKeyElem : (ss : List (Nat, a)) -> (kv : (Nat, a)) -> Elem kv (sortByKey ss) -> Elem kv ss
sortByKeyElem ss = sortByKeyGoElem (length ss) ss reflexive

public export
0 elemSortByKey : (ss : List (Nat, a)) -> (kv : (Nat, a)) -> Elem kv ss -> Elem kv (sortByKey ss)
elemSortByKey ss = elemSortByKeyGo (length ss) ss reflexive

0 checkStrictAscTail : (x : (Nat, a)) -> (xs : List (Nat, a)) ->
                       checkStrictAsc (x :: xs) = Right () ->
                       (checkStrictAsc xs = Right (), (y : (Nat, a)) -> Elem y xs -> LT (fst x) (fst y))
checkStrictAscTail _ [] _ = (Refl, \_, p => absurd p)
checkStrictAscTail (k1, v1) ((k2, v2) :: rest) h with (compareNat k1 k2) proof cmp1
  _ | LT =
    let (_, ltRest) = checkStrictAscTail (k2, v2) rest h
        lt12 = compareLess k1 k2 cmp1
    in (h, \y, el => case el of
         Here => lt12
         There q => transitive lt12 (lteSuccLeft (ltRest y q)))
  _ | EQ = absurd h
  _ | GT = absurd h

0 checkStrictAscSplit : (l, r : List (Nat, a)) ->
                        checkStrictAsc (l ++ r) = Right () ->
                        (checkStrictAsc l = Right (), checkStrictAsc r = Right (),
                         (x, y : (Nat, a)) -> Elem x l -> Elem y r -> LT (fst x) (fst y))
checkStrictAscSplit [] _ h = (Refl, h, \_, _, p, _ => absurd p)
checkStrictAscSplit ((kx, vx) :: l) r h =
  let (hTail, ltTail) = checkStrictAscTail (kx, vx) (l ++ r) h
      (hL, hR, ltLR) = checkStrictAscSplit l r hTail
  in (consAsc l hL ltTail, hR, \a, b, elA, elB => case elA of
       Here => ltTail b (elemAppendRight' l elB)
       There q => ltLR a b q elB)
  where
    consAsc : (ys : List (Nat, a)) -> checkStrictAsc ys = Right () ->
              ((y : (Nat, a)) -> Elem y (ys ++ r) -> LT kx (fst y)) ->
              checkStrictAsc ((kx, vx) :: ys) = Right ()
    consAsc [] _ _ = Refl
    consAsc ((kz, vz) :: _) hYs ltYs =
      rewrite ltCompareNat kx kz (ltYs (kz, vz) (elemAppendLeft' Here)) in hYs

public export
0 lookupRowInSorted : (xs : List (Nat, a)) -> (k : Nat) -> (v : a) ->
                      lookupRow k xs = Just v -> Elem (k, v) xs
lookupRowInSorted [] _ _ h = absurd h
lookupRowInSorted ((k1, v1) :: rest) k v h with (k1 == k) proof eq
  _ | True = case h of Refl => rewrite natEqSound k1 k eq in Here
  _ | False = There (lookupRowInSorted rest k v h)

public export
0 sortedRowLookup : (sorted : List (Nat, a)) -> checkStrictAsc sorted = Right () ->
                    (k : Nat) -> (v : a) -> Elem (k, v) sorted -> lookupRow k sorted = Just v
sortedRowLookup [] _ _ _ p = absurd p
sortedRowLookup ((k1, v1) :: rest) asc k v p =
  let (hRest, ltRest) = checkStrictAscTail (k1, v1) rest asc
  in case p of
       Here => rewrite natEqSelf k in Refl
       There q =>
         let lt = ltRest (k, v) q
         in rewrite natNeqBoolFalse k1 k (\eq => succNotLTEpred (replace {p = \z => LT z k} eq lt)) in
            sortedRowLookup rest hRest k v q

public export
0 lookupRowSortEq : (ss : List (Nat, a)) -> checkStrictAsc (sortByKey ss) = Right () ->
                    (q : Nat) -> lookupRow q (sortByKey ss) = lookupRow q ss
lookupRowSortEq ss asc q with (lookupRow q (sortByKey ss)) proof hSort
  _ | Just v =
    let elOrig = sortByKeyElem ss (q, v) (lookupRowInSorted (sortByKey ss) q v hSort)
        uniq : (w : a) -> Elem (q, w) ss -> w = v
        uniq w ew =
          let eq1 = sortedRowLookup (sortByKey ss) asc q w (elemSortByKey ss (q, w) ew)
          in case trans (sym eq1) hSort of Refl => Refl
    in sym (go ss elOrig uniq)
    where
      go : (xs : List (Nat, a)) -> Elem (q, v) xs ->
           ((w : a) -> Elem (q, w) xs -> w = v) -> lookupRow q xs = Just v
      go [] p _ = absurd p
      go ((k1, v1) :: rest) p uniq with (k1 == q) proof eq
        _ | True =
          let eqK = natEqSound k1 q eq
              eqV = uniq v1 (rewrite sym eqK in Here)
          in rewrite eqV in Refl
        _ | False = case p of
          Here => void (absurd (trans (sym eq) (natEqSelf q)))
          There r => go rest r (\w, ew => uniq w (There ew))
  _ | Nothing with (lookupRow q ss) proof hOrig
    _ | Nothing = Refl
    _ | Just v =
      let elSort = elemSortByKey ss (q, v) (lookupRowInSorted ss q v hOrig)
          contra = sortedRowLookup (sortByKey ss) asc q v elSort
      in absurd (trans (sym hSort) contra)

public export
record ImmWork where
  constructor MkImmWork
  good  : SumTree Bool
  queue : List Nat
  rev   : SumTree (List Nat)

public export
addRevEdges : Nat -> List Nat -> SumTree (List Nat) -> SumTree (List Nat)
addRevEdges _ [] rev = rev
addRevEdges sid (d :: ds) rev = addRevEdges sid ds (stModify d (sid ::) rev)

public export
enqueueBad : SumTree Bool -> List Nat -> List Nat -> (SumTree Bool, List Nat)
enqueueBad good q [] = (good, q)
enqueueBad good q (p :: ps) = case stMarkFalse p good of
  (True, good')  => enqueueBad good' (p :: q) ps
  (False, good') => enqueueBad good' q ps

public export
stepImmutable : SumTree (List (List Ty)) -> ImmWork -> (Nat, List (List Ty)) -> ImmWork
stepImmutable base (MkImmWork good q rev) (sid, cs) =
  case inspectCtors ImmutableResult (\d, ds => Just (d :: ds)) cs (the (List Nat) []) of
    Nothing =>
      let bq = enqueueBad good q [sid]
      in MkImmWork (fst bq) (snd bq) rev
    Just deps =>
      if all (\d => isJust (stLookup d base)) deps
        then MkImmWork good q (addRevEdges sid deps rev)
        else let bq = enqueueBad good q [sid]
             in MkImmWork (fst bq) (snd bq) rev

public export
initImmutable : SumTree (List (List Ty)) -> SumRows -> ImmWork -> ImmWork
initImmutable _ [] st = st
initImmutable base (row :: rows) st = initImmutable base rows (stepImmutable base st row)

public export
0 countTrue : SumTree Bool -> Nat
countTrue STLeaf = Z
countTrue (STNode _ True  l r) = S (countTrue l + countTrue r)
countTrue (STNode _ False l r) = countTrue l + countTrue r

public export
0 countTrueAllTrue : (t : SumTree a) -> countTrue (stMap (\_ => True) t) = stSize t
countTrueAllTrue STLeaf = Refl
countTrueAllTrue (STNode _ _ l r) =
  cong S (cong2 (+) (countTrueAllTrue l) (countTrueAllTrue r))

public export
0 markedCount : (Bool, SumTree Bool) -> Nat
markedCount (True,  t) = S (countTrue t)
markedCount (False, t) = countTrue t

public export
0 stMarkFalseCount : (q : Nat) -> (t : SumTree Bool) ->
                     markedCount (stMarkFalse q t) = countTrue t
stMarkFalseCount _ STLeaf = Refl
stMarkFalseCount q (STNode k v l r) with (compareNat q k)
  _ | LT with (stMarkFalse q l) proof hl
    _ | (True, l') =
      let ih = replace {p = \x => markedCount x = countTrue l} hl (stMarkFalseCount q l)
      in case v of
           True  => cong S (cong (+ countTrue r) ih)
           False => cong (+ countTrue r) ih
    _ | (False, l') =
      let ih = replace {p = \x => markedCount x = countTrue l} hl (stMarkFalseCount q l)
      in case v of
           True  => cong S (cong (+ countTrue r) ih)
           False => cong (+ countTrue r) ih
  _ | EQ = case v of
             True  => Refl
             False => Refl
  _ | GT with (stMarkFalse q r) proof hr
    _ | (True, r') =
      let ih = replace {p = \x => markedCount x = countTrue r} hr (stMarkFalseCount q r)
      in case v of
           True  => cong S (trans (plusSuccRightSucc (countTrue l) (countTrue r')) (cong (countTrue l +) ih))
           False => trans (plusSuccRightSucc (countTrue l) (countTrue r')) (cong (countTrue l +) ih)
    _ | (False, r') =
      let ih = replace {p = \x => markedCount x = countTrue r} hr (stMarkFalseCount q r)
      in case v of
           True  => cong S (cong (countTrue l +) ih)
           False => cong (countTrue l +) ih

public export
0 enqueueBadMeasure : (good : SumTree Bool) -> (q, ps : List Nat) ->
                      countTrue (fst (enqueueBad good q ps)) + length (snd (enqueueBad good q ps)) = countTrue good + length q
enqueueBadMeasure _ _ [] = Refl
enqueueBadMeasure good q (p :: ps) with (stMarkFalse p good) proof hp
  _ | (True, good') =
    let ih = enqueueBadMeasure good' (p :: q) ps
        mc = replace {p = \x => markedCount x = countTrue good} hp (stMarkFalseCount p good)
    in trans ih (trans (sym (plusSuccRightSucc (countTrue good') (length q))) (cong (+ length q) mc))
  _ | (False, good') =
    let ih = enqueueBadMeasure good' q ps
        mc = replace {p = \x => markedCount x = countTrue good} hp (stMarkFalseCount p good)
    in trans ih (cong (+ length q) mc)

public export
0 stepImmutableMeasure : (base : SumTree (List (List Ty))) -> (st : ImmWork) -> (row : (Nat, List (List Ty))) ->
                         let st' = stepImmutable base st row
                         in countTrue st'.good + length st'.queue = countTrue st.good + length st.queue
stepImmutableMeasure base (MkImmWork good q rev) (sid, cs)
  with (inspectCtors ImmutableResult (\d, ds => Just (d :: ds)) cs (the (List Nat) []))
  _ | Nothing = enqueueBadMeasure good q [sid]
  _ | Just deps with (all (\d => isJust (stLookup d base)) deps)
    _ | True  = Refl
    _ | False = enqueueBadMeasure good q [sid]

public export
0 initImmutableMeasure : (base : SumTree (List (List Ty))) -> (rows : SumRows) -> (st : ImmWork) ->
                         let st' = initImmutable base rows st
                         in countTrue st'.good + length st'.queue = countTrue st.good + length st.queue
initImmutableMeasure _ [] _ = Refl
initImmutableMeasure base (row :: rows) st =
  trans (initImmutableMeasure base rows (stepImmutable base st row))
        (stepImmutableMeasure base st row)

public export
0 emptyQueueBudget : (a, b : Nat) -> LTE (a + S b) Z -> Void
emptyQueueBudget a b ok = uninhabited (replace {p = \n => LTE n Z} (sym (plusSuccRightSucc a b)) ok)

mutual
  ||| Drain the bad-sum reverse-edge queue under the exact invariant
  ||| `countTrue good + length q <= budget`. Each distinct sum flips from `True`
  ||| to `False` at most once, so `Z` with an inhabited queue is impossible.
  public export
  total
  propagateBad : (budget : Nat) -> (good : SumTree Bool) -> (q : List Nat) -> (rev : SumTree (List Nat)) ->
                 (0 ok : LTE (countTrue good + length q) budget) -> SumTree Bool
  propagateBad _ good [] _ _ = good
  propagateBad Z good (_ :: q) _ ok = void (emptyQueueBudget (countTrue good) (length q) ok)
  propagateBad (S k) good (u :: q) rev ok =
    let revU = fromMaybe [] (stLookup u rev)
    in propagateNext k (enqueueBad good q revU) rev
         (fromLteSucc (replace {p = \n => LTE n (S k)}
           (trans (sym (plusSuccRightSucc (countTrue good) (length q)))
                  (cong S (sym (enqueueBadMeasure good q revU)))) ok))

  public export
  total
  propagateNext : (k : Nat) -> (next : (SumTree Bool, List Nat)) -> (rev : SumTree (List Nat)) ->
                  (0 ok : LTE (countTrue (fst next) + length (snd next)) k) -> SumTree Bool
  propagateNext k next rev ok = propagateBad k (fst next) (snd next) rev ok

public export
0 stToListFromSortedGo : (budget : Nat) -> (xs : List (Nat, a)) -> (0 ok : LTE (length xs) budget) ->
                         stToList (fromSortedGo budget xs ok) = xs
stToListFromSortedGo Z [] _ = Refl
stToListFromSortedGo (S _) [] _ = Refl
stToListFromSortedGo Z [(_, _)] _ = Refl
stToListFromSortedGo (S _) [(_, _)] _ = Refl
stToListFromSortedGo Z (_ :: _ :: _) ok = void (uninhabited ok)
stToListFromSortedGo (S k) (x :: y :: rest) ok =
  aux (splitMid (x :: y :: rest) (x :: y :: rest)) Refl
  where
    aux : (sp : (List (Nat, a), List (Nat, a))) ->
          (0 spEq : splitMid (x :: y :: rest) (x :: y :: rest) = sp) ->
          stToList (fromSortedSplit k x y rest ok sp spEq) = x :: y :: rest
    aux (_, []) spEq =
      void (splitMidSndNonEmpty (x :: y :: rest) (LTESucc (LTESucc LTEZero)) (cong snd spEq))
    aux (l, (mKey, mVal) :: r) spEq =
      let app = replace {p = \sp => fst sp ++ snd sp = x :: y :: rest} spEq
                  (splitMidAppend (x :: y :: rest) (x :: y :: rest))
      in trans (cong2 (\ls, rs => ls ++ ((mKey, mVal) :: rs))
                  (stToListFromSortedGo k l (splitTreeLeftOk k x y rest ok spEq))
                  (stToListFromSortedGo k r (splitTreeRightOk k x y rest ok spEq)))
               app

public export
0 stToListFromSorted : {0 a : Type} -> (xs : List (Nat, a)) -> stToList (fromSorted xs) = xs
stToListFromSorted {a} xs = stToListFromSortedGo {a} (length xs) xs reflexive

0 lookupRowAppendMiss : (l, r : List (Nat, a)) -> (q : Nat) ->
                        lookupRow q l = Nothing -> lookupRow q (l ++ r) = lookupRow q r
lookupRowAppendMiss [] _ _ _ = Refl
lookupRowAppendMiss ((k, _) :: l) r q miss with (k == q)
  _ | True  = absurd miss
  _ | False = lookupRowAppendMiss l r q miss

0 lookupRowAppendHit : (l, r : List (Nat, a)) -> (q : Nat) -> (v : a) ->
                       lookupRow q l = Just v -> lookupRow q (l ++ r) = Just v
lookupRowAppendHit [] _ _ _ hit = absurd hit
lookupRowAppendHit ((k, v1) :: l) r q v hit with (k == q)
  _ | True  = hit
  _ | False = lookupRowAppendHit l r q v hit

0 lookupRowNoneIf : (xs : List (Nat, a)) -> (q : Nat) ->
                    ((y : (Nat, a)) -> Elem y xs -> (fst y = q) -> Void) -> lookupRow q xs = Nothing
lookupRowNoneIf [] _ _ = Refl
lookupRowNoneIf ((k, v) :: rest) q notIn with (k == q) proof eq
  _ | True  = void (notIn (k, v) Here (natEqSound k q eq))
  _ | False = lookupRowNoneIf rest q (\y, el => notIn y (There el))

public export
0 stLookupToList : (t : SumTree a) -> checkStrictAsc (stToList t) = Right () ->
                   (q : Nat) -> stLookup q t = lookupRow q (stToList t)
stLookupToList STLeaf _ _ = Refl
stLookupToList (STNode k v l r) asc q with (compareNat q k) proof cmp
  _ | LT =
    let (hL, hKR, _) = checkStrictAscSplit (stToList l) ((k, v) :: stToList r) asc
        (_, ltKR) = checkStrictAscTail (k, v) (stToList r) hKR
        ltQK = compareLess q k cmp
        ihL = stLookupToList l hL q
        missR = lookupRowNoneIf (stToList r) q (\y, el, eq =>
                  succNotLTEpred (replace {p = \z => LT q z} eq (transitive ltQK (lteSuccLeft (ltKR y el)))))
        notK = natNeqBoolFalse k q (\eqKQ => succNotLTEpred (replace {p = \z => LT q z} eqKQ ltQK))
    in goLeft (lookupRow q (stToList l)) Refl ihL missR notK
    where
      goLeft : (m : Maybe a) -> lookupRow q (stToList l) = m ->
               stLookup q l = lookupRow q (stToList l) ->
               lookupRow q (stToList r) = Nothing ->
               (k == q) = False ->
               stLookup q l = lookupRow q (stToList l ++ ((k, v) :: stToList r))
      goLeft (Just x) hm ih _ _ =
        trans ih (trans hm (sym (lookupRowAppendHit (stToList l) ((k, v) :: stToList r) q x hm)))
      goLeft Nothing hm ih missR notK =
        trans ih (trans hm (sym (trans (lookupRowAppendMiss (stToList l) ((k, v) :: stToList r) q hm)
                                       (rewrite notK in missR))))
  _ | EQ =
    let (_, _, ltLKR) = checkStrictAscSplit (stToList l) ((k, v) :: stToList r) asc
        eqQK = compareSame q k cmp
        missL = lookupRowNoneIf (stToList l) q (\x, el, eqX =>
                  succNotLTEpred (replace {p = \z => LT z k} (trans eqX eqQK) (ltLKR x (k, v) el Here)))
    in sym (trans (lookupRowAppendMiss (stToList l) ((k, v) :: stToList r) q missL)
                  (rewrite sym eqQK in rewrite natEqSelf q in Refl))
  _ | GT =
    let (_, hKR, ltLKR) = checkStrictAscSplit (stToList l) ((k, v) :: stToList r) asc
        (hR, _) = checkStrictAscTail (k, v) (stToList r) hKR
        ltKQ = compareGreater q k cmp
        ihR = stLookupToList r hR q
        missL = lookupRowNoneIf (stToList l) q (\x, el, eqX =>
                  succNotLTEpred (replace {p = \z => LT z q} eqX (transitive (ltLKR x (k, v) el Here) (lteSuccLeft ltKQ))))
        notK = natNeqBoolFalse k q (\eqKQ => succNotLTEpred (replace {p = \z => LT z q} eqKQ ltKQ))
    in trans ihR (sym (trans (lookupRowAppendMiss (stToList l) ((k, v) :: stToList r) q missL)
                             (rewrite notK in Refl)))

public export
0 stLookupFromSorted : (sorted : List (Nat, a)) -> checkStrictAsc sorted = Right () ->
                       (q : Nat) -> stLookup q (fromSorted sorted) = lookupRow q sorted
stLookupFromSorted sorted asc q =
  let eqL = stToListFromSorted sorted
      okT = replace {p = \xs => checkStrictAsc xs = Right ()} (sym eqL) asc
  in trans (stLookupToList (fromSorted sorted) okT q) (cong (lookupRow q) eqL)

public export
0 stLookupBaseEq : (ss : List (Nat, a)) -> checkStrictAsc (sortByKey ss) = Right () ->
                   (q : Nat) -> stLookup q (fromSorted (sortByKey ss)) = lookupRow q ss
stLookupBaseEq ss asc q = trans (stLookupFromSorted (sortByKey ss) asc q) (lookupRowSortEq ss asc q)

-- Single-key update and single true-to-false enqueue transition laws.
public export
0 stLookupMap : (f : a -> b) -> (t : SumTree a) -> (q : Nat) ->
                stLookup q (stMap f t) = map f (stLookup q t)
stLookupMap _ STLeaf _ = Refl
stLookupMap f (STNode k v l r) q with (compareNat q k)
  _ | LT = stLookupMap f l q
  _ | EQ = Refl
  _ | GT = stLookupMap f r q

public export
0 stLookupModifySame : (k : Nat) -> (f : a -> a) -> (t : SumTree a) ->
                       stLookup k (stModify k f t) = map f (stLookup k t)
stLookupModifySame _ _ STLeaf = Refl
stLookupModifySame k f (STNode k' v l r) with (compareNat k k') proof cmpK
  _ | LT = rewrite cmpK in stLookupModifySame k f l
  _ | EQ = rewrite cmpK in Refl
  _ | GT = rewrite cmpK in stLookupModifySame k f r

public export
0 stLookupModifyAt : u = d -> (f : a -> a) -> (t : SumTree a) ->
                     stLookup u (stModify d f t) = map f (stLookup d t)
stLookupModifyAt Refl = stLookupModifySame _

public export
0 stLookupModifyOther : (q, k : Nat) -> (Not (q = k)) -> (f : a -> a) -> (t : SumTree a) ->
                        stLookup q (stModify k f t) = stLookup q t
stLookupModifyOther _ _ _ _ STLeaf = Refl
stLookupModifyOther q k neq f (STNode k' v l r) with (compareNat k k') proof cmpK
  _ | LT with (compareNat q k')
    _ | LT = stLookupModifyOther q k neq f l
    _ | EQ = Refl
    _ | GT = Refl
  _ | EQ with (compareNat q k') proof cmpQ
    _ | LT = Refl
    _ | EQ = void (neq (trans (compareSame q k' cmpQ) (sym (compareSame k k' cmpK))))
    _ | GT = Refl
  _ | GT with (compareNat q k')
    _ | LT = Refl
    _ | EQ = Refl
    _ | GT = stLookupModifyOther q k neq f r

public export
0 stMarkFalseTrueIff : (k : Nat) -> (t : SumTree Bool) ->
                       fst (stMarkFalse k t) = (stLookup k t == Just True)
stMarkFalseTrueIff _ STLeaf = Refl
stMarkFalseTrueIff k (STNode k' v l r) with (compareNat k k')
  _ | LT with (stMarkFalse k l) proof hl
    _ | (ch, l') = replace {p = \p => fst p = (stLookup k l == Just True)} hl (stMarkFalseTrueIff k l)
  _ | EQ = case v of { True => Refl; False => Refl }
  _ | GT with (stMarkFalse k r) proof hr
    _ | (ch, r') = replace {p = \p => fst p = (stLookup k r == Just True)} hr (stMarkFalseTrueIff k r)

public export
0 stLookupMarkFalseSame : (k : Nat) -> (t : SumTree Bool) ->
                          stLookup k (snd (stMarkFalse k t)) = map (\_ => False) (stLookup k t)
stLookupMarkFalseSame _ STLeaf = Refl
stLookupMarkFalseSame k (STNode k' v l r) with (compareNat k k') proof cmpK
  _ | LT with (stMarkFalse k l) proof hl
    _ | (ch, l') = rewrite cmpK in replace {p = \p => stLookup k (snd p) = map (\_ => False) (stLookup k l)} hl (stLookupMarkFalseSame k l)
  _ | EQ = case v of { True => rewrite cmpK in Refl; False => rewrite cmpK in Refl }
  _ | GT with (stMarkFalse k r) proof hr
    _ | (ch, r') = rewrite cmpK in replace {p = \p => stLookup k (snd p) = map (\_ => False) (stLookup k r)} hr (stLookupMarkFalseSame k r)

public export
0 stLookupMarkFalseOther : (q, k : Nat) -> (Not (q = k)) -> (t : SumTree Bool) ->
                           stLookup q (snd (stMarkFalse k t)) = stLookup q t
stLookupMarkFalseOther _ _ _ STLeaf = Refl
stLookupMarkFalseOther q k neq (STNode k' v l r) with (compareNat k k') proof cmpK
  _ | LT with (stMarkFalse k l) proof hl
    _ | (_, l') with (compareNat q k')
      _ | LT = replace {p = \p => stLookup q (snd p) = stLookup q l} hl (stLookupMarkFalseOther q k neq l)
      _ | EQ = Refl
      _ | GT = Refl
  _ | EQ with (compareNat q k') proof cmpQ
    _ | LT = case v of
               True  => rewrite cmpQ in Refl
               False => rewrite cmpQ in Refl
    _ | EQ = void (neq (trans (compareSame q k' cmpQ) (sym (compareSame k k' cmpK))))
    _ | GT = case v of
               True  => rewrite cmpQ in Refl
               False => rewrite cmpQ in Refl
  _ | GT with (stMarkFalse k r) proof hr
    _ | (_, r') with (compareNat q k')
      _ | LT = Refl
      _ | EQ = Refl
      _ | GT = replace {p = \p => stLookup q (snd p) = stLookup q r} hr (stLookupMarkFalseOther q k neq r)

0 isJustMap : (f : a -> b) -> (m : Maybe a) -> isJust (map f m) = isJust m
isJustMap _ Nothing  = Refl
isJustMap _ (Just _) = Refl

public export
0 stLookupAddRevDom : (sid : Nat) -> (ds : List Nat) -> (rev : SumTree (List Nat)) -> (q : Nat) ->
                      isJust (stLookup q (addRevEdges sid ds rev)) = isJust (stLookup q rev)
stLookupAddRevDom _ [] _ _ = Refl
stLookupAddRevDom sid (d :: ds) rev q =
  let step = case decEq q d of
        Yes eq => rewrite eq in rewrite stLookupModifySame d (sid ::) rev in isJustMap (sid ::) (stLookup d rev)
        No neq => rewrite stLookupModifyOther q d neq (sid ::) rev in Refl
  in trans (stLookupAddRevDom sid ds (stModify d (sid ::) rev) q) step

0 elemConsMapJust : (sid : Nat) -> (m : Maybe (List Nat)) -> isJust m = True ->
                    elem sid (fromMaybe (the (List Nat) []) (map (sid ::) m)) = True
elemConsMapJust _ Nothing h = absurd h
elemConsMapJust sid (Just _) _ = rewrite natEqSelf sid in Refl

0 elemConsKeep : (sid, x : Nat) -> (m : Maybe (List Nat)) ->
                 elem sid (fromMaybe (the (List Nat) []) m) = True ->
                 elem sid (fromMaybe (the (List Nat) []) (map (x ::) m)) = True
elemConsKeep _ _ Nothing h = absurd h
elemConsKeep sid x (Just ys) h with (sid == x)
  _ | True  = Refl
  _ | False = h

public export
0 stLookupAddRevHit : (sid : Nat) -> (ds : List Nat) -> (rev : SumTree (List Nat)) ->
                      (d : Nat) -> elem d ds = True -> isJust (stLookup d rev) = True ->
                      elem sid (fromMaybe (the (List Nat) []) (stLookup d (addRevEdges sid ds rev))) = True
stLookupAddRevHit _ [] _ _ el _ = absurd el
stLookupAddRevHit sid (x :: ds) rev d el dom with (d == x) proof eq
  _ | True =
    let eqDX = natEqSound d x eq
        after = rewrite eqDX in rewrite stLookupModifySame x (sid ::) rev in
                elemConsMapJust sid (stLookup x rev) (replace {p = \y => isJust (stLookup y rev) = True} eqDX dom)
    in goKeep ds (stModify x (sid ::) rev) after
    where
      goKeep : (ys : List Nat) -> (t : SumTree (List Nat)) ->
               elem sid (fromMaybe (the (List Nat) []) (stLookup d t)) = True ->
               elem sid (fromMaybe (the (List Nat) []) (stLookup d (addRevEdges sid ys t))) = True
      goKeep [] _ h = h
      goKeep (y :: ys) t h = goKeep ys (stModify y (sid ::) t) $
        case decEq d y of
          Yes eqY => rewrite eqY in rewrite stLookupModifySame y (sid ::) t in
                     elemConsKeep sid sid (stLookup y t) (replace {p = \z => elem sid (fromMaybe (the (List Nat) []) (stLookup z t)) = True} eqY h)
          No neqY => rewrite stLookupModifyOther d y neqY (sid ::) t in h
  _ | False =
    let dom' = case decEq d x of
                 Yes e => absurd (trans (sym eq) (rewrite e in natEqSelf x))
                 No ne => rewrite stLookupModifyOther d x ne (sid ::) rev in dom
    in stLookupAddRevHit sid ds (stModify x (sid ::) rev) d el dom'

0 elemConsInv : (sid, p : Nat) -> (m : Maybe (List Nat)) ->
                elem p (fromMaybe (the (List Nat) []) (map (sid ::) m)) = True ->
                Either (elem p (fromMaybe (the (List Nat) []) m) = True) (p = sid)
elemConsInv _ _ Nothing h = absurd h
elemConsInv sid p (Just ys) h with (p == sid) proof epEq
  _ | True  = Right (natEqSound p sid epEq)
  _ | False = Left h

0 orTrueStep : (b : Bool) -> {0 rest : Bool} -> rest = True -> (b || Delay rest) = True
orTrueStep True  _ = Refl
orTrueStep False h = h

public export
0 stLookupAddRevFrom : (sid : Nat) -> (ds : List Nat) -> (rev : SumTree (List Nat)) ->
                       (u, p : Nat) ->
                       elem p (fromMaybe (the (List Nat) []) (stLookup u (addRevEdges sid ds rev))) = True ->
                       Either (elem p (fromMaybe (the (List Nat) []) (stLookup u rev)) = True) (p = sid, elem u ds = True)
stLookupAddRevFrom _ [] _ _ _ h = Left h
stLookupAddRevFrom sid (d :: ds) rev u p h =
  case stLookupAddRevFrom sid ds (stModify d (sid ::) rev) u p h of
    Right (ep, el) => Right (ep, orTrueStep (u == d) el)
    Left prev => case decEq u d of
      No ne => Left (replace {p = \m => elem p (fromMaybe (the (List Nat) []) m) = True} (stLookupModifyOther u d ne (sid ::) rev) prev)
      Yes eqUD =>
        let prev' = replace {p = \m => elem p (fromMaybe (the (List Nat) []) m) = True} (stLookupModifyAt eqUD (sid ::) rev) prev
        in case elemConsInv sid p (stLookup d rev) prev' of
             Right ep => Right (ep, rewrite eqUD in rewrite natEqSelf d in Refl)
             Left pr  => Left (rewrite eqUD in pr)

public export
initImmState : SumTree (List (List Ty)) -> SumRows -> ImmWork
initImmState base sorted = initImmutable base sorted (MkImmWork (stMap (\_ => True) base) [] (stMap (\_ => []) base))

public export
finishImmutable : (budget : Nat) -> (st : ImmWork) ->
                  (0 ok : LTE (countTrue st.good + length st.queue) budget) -> SumTree Bool
finishImmutable budget st ok = propagateBad budget st.good st.queue st.rev ok

public export
0 initImmutableBudget : (base : SumTree (List (List Ty))) -> (sorted : SumRows) ->
                        LTE (countTrue (initImmState base sorted).good + length (initImmState base sorted).queue) (stSize base)
initImmutableBudget base sorted =
  replace {p = \n => LTE n (stSize base)}
    (sym (trans (initImmutableMeasure base sorted (MkImmWork (stMap (\_ => True) base) [] (stMap (\_ => []) base)))
                (trans (plusZeroRightNeutral (countTrue (stMap (\_ => True) base))) (countTrueAllTrue base))))
    reflexive

-- Called only on the `Left` duplicate error path to preserve exact
-- left-to-right duplicate error precedence.
public export
firstDupKey : Nat -> List (Nat, a) -> Nat
firstDupKey fallback = go SS.empty
  where
    go : SS.SortedSet Nat -> List (Nat, a) -> Nat
    go _ [] = fallback
    go seen ((k, _) :: rest) =
      if SS.contains k seen then k else go (SS.insert k seen) rest

public export
finishImmutableBase : SumTree (List (List Ty)) -> SumRows -> SumTree Bool
finishImmutableBase base sorted =
  finishImmutable (stSize base) (initImmState base sorted) (initImmutableBudget base sorted)
