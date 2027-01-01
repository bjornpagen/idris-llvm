-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Population-sized indices for sparse identifiers and dense ordinals.
module UOp.Arena.Index

import Array
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.Notation
import UOp.Arena.Error
import public UOp.Id
import UOp.Id.Numbered

%hide Linear.Notation.(.)

%default total

-- Both indices use the number of definitions as the extent. A sparse
-- identifier can add a binding but can never increase that extent.
-- Constructor is private so callers cannot forge out-of-range keys in `high`.
export
data ById : Type -> Type -> Type where
  Indexed : (count : Nat) -> Vector count (Maybe a) -> SM.SortedMap k a -> ById k a

export
indexExtent : ById k a -> Nat
indexExtent (Indexed n _ _) = n

export
atId : Key k => k -> ById k a -> Maybe a
atId k (Indexed n slots high) = case checkIndex n (slot k) of
  Just i => index1 slots i
  Nothing => SM.lookup k high

-- Dense ordinals come from the declaration spine itself. Store each row once.
export
data Ranked : Type -> Type where
  RankedBy : (len : Nat) -> Vector len a -> Ranked a

export
ranked : List a -> Ranked a
ranked xs = RankedBy (length xs) (Array.fromList xs)

export
rankCount : Ranked a -> Nat
rankCount (RankedBy len _) = len

export
atRank : Nat -> Ranked a -> Maybe a
atRank i (RankedBy len xs) = map (index1 xs) (checkIndex len i)

export
rankedToList : Ranked a -> List a
rankedToList (RankedBy totalLen vec) = go totalLen []
  where
    go : Nat -> List a -> List a
    go Z acc = acc
    go (S i) acc = case checkIndex totalLen i of
      Just fi => go i (index1 vec fi :: acc)
      Nothing => go i acc

export
byIdFromPairsWithSize : (Key k, Ord k) => Nat -> List (k, a) -> ById k a
byIdFromPairsWithSize n rows = unrestricted (LArray.withArray [<n] Nothing (fill rows SM.empty))
  where
    fill : List (k, a) -> SM.SortedMap k a -> (1 arr : LArray [<n] (Maybe a)) -> !* (ById k a)
    fill [] high arr = case LArray.freeze arr of
      MkBang slots => MkBang (Indexed n slots high)
    fill ((k, v) :: rest) high arr = case checkIndex n (slot k) of
      Just i => case LArray.exchange arr [<i] (Just v) of
        _ # next => fill rest high next
      Nothing => fill rest (SM.insert k v high) arr

export
byIdFromPairs : (Key k, Ord k) => List (k, a) -> ById k a
byIdFromPairs rows = byIdFromPairsWithSize (length rows) rows

export
byIdFromKeyed : (Key k, Ord k) => (a -> k) -> List a -> ById k a
byIdFromKeyed key xs = byIdFromPairs (map (\x => (key x, x)) xs)

export
buildById : (Key k, Ord k) => (n : Nat) -> (k -> VerifyError) -> List (k, a) -> Either VerifyError (ById k a)
buildById n dupErr rows = unrestricted (LArray.withArray [<n] Nothing (fill rows SM.empty))
  where
    fill : List (k, a) -> SM.SortedMap k a -> (1 arr : LArray [<n] (Maybe a)) ->
           !* (Either VerifyError (ById k a))
    fill [] high arr = case LArray.freeze arr of
      MkBang slots => MkBang (Right (Indexed n slots high))
    fill ((k, v) :: rest) high arr = case checkIndex n (slot k) of
      Just i => case LArray.exchange arr [<i] (Just v) of
        Just _  # next => case LArray.freeze next of MkBang _ => MkBang (Left (dupErr k))
        Nothing # next => fill rest high next
      Nothing => case SM.lookup k high of
        Just _  => case LArray.freeze arr of MkBang _ => MkBang (Left (dupErr k))
        Nothing => fill rest (SM.insert k v high) arr
