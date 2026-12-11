-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.UserNameMap

-- Thin wrapper around IntMap via a bijective dense Int key over interned Ids.

import Core.Name
import Libraries.Data.IntMap

%default total

-- Bijection from `UserName` to dense non-negative `Int` keys:
-- `Underscore -> 0`, `Basic i -> 2 * identId i + 1`, `Field i -> 2 * identId i + 2`.
%inline
userNameKey : UserName -> Int
userNameKey Underscore = 0
userNameKey (Basic i)  = prim__add_Int (prim__shl_Int (identId i) 1) 1
userNameKey (Field i)  = prim__add_Int (prim__shl_Int (identId i) 1) 2

export
data UserNameMap : Type -> Type where
  MkUNM : IntMap (UserName, v) -> UserNameMap v

export
empty : UserNameMap v
empty = MkUNM IntMap.empty

export
lookup : UserName -> UserNameMap v -> Maybe v
lookup k (MkUNM m) = map snd (IntMap.lookup (userNameKey k) m)

export
lookupName : (n : Name) -> (dict : UserNameMap v) -> Maybe v
lookupName n dict = case userNameRoot n of
  Nothing => Nothing
  Just un => lookup un dict

||| The map with `k` bound to `v`, or, where `k` is bound already, to `f v`
||| of its value there: one search, where a lookup and an insertion are two.
export
insertWith : (f : v -> v -> v) -> UserName -> v -> UserNameMap v -> UserNameMap v
insertWith f k v (MkUNM m) =
  MkUNM (IntMap.insertWith (\(_, newV), (_, oldV) => (k, f newV oldV)) (userNameKey k) (k, v) m)

export
insert : UserName -> v -> UserNameMap v -> UserNameMap v
insert k v (MkUNM m) = MkUNM (IntMap.insert (userNameKey k) (k, v) m)

export
insertFrom : List (UserName, v) -> UserNameMap v -> UserNameMap v
insertFrom = flip $ foldl $ flip $ uncurry insert

export
delete : UserName -> UserNameMap v -> UserNameMap v
delete k (MkUNM m) = MkUNM (IntMap.delete (userNameKey k) m)

export
fromList : List (UserName, v) -> UserNameMap v
fromList l = foldl (flip (uncurry insert)) empty l

export
toList : UserNameMap v -> List (UserName, v)
toList (MkUNM m) = IntMap.values m

||| Gets the Keys of the map.
export
keys : UserNameMap v -> List UserName
keys = map fst . UserNameMap.toList

export
implementation Functor UserNameMap where
  map f (MkUNM m) = MkUNM (map (\(k, v) => (k, f v)) m)

mergeWith : (v -> v -> v) -> UserNameMap v -> UserNameMap v -> UserNameMap v
mergeWith f (MkUNM x) (MkUNM y) =
  MkUNM (IntMap.mergeWith (\(k, vx), (_, vy) => (k, f vx vy)) x y)

||| Merge two maps using the Semigroup (and by extension, Monoid) operation.
export
merge : Semigroup v => UserNameMap v -> UserNameMap v -> UserNameMap v
merge = mergeWith (<+>)

||| Left-biased merge.
export
mergeLeft : UserNameMap v -> UserNameMap v -> UserNameMap v
mergeLeft (MkUNM x) (MkUNM y) = MkUNM (IntMap.mergeLeft x y)

export
adjust : UserName -> (v -> v) -> UserNameMap v -> UserNameMap v
adjust k f m =
  case lookup k m of
    Nothing => m
    Just v => insert k (f v) m

export
Show v => Show (UserNameMap v) where
  show m = show $ map (\(k, v) => show k ++ "->" ++ show v) $ UserNameMap.toList m

export
Semigroup v => Semigroup (UserNameMap v) where
  (<+>) = merge

export
(Semigroup v) => Monoid (UserNameMap v) where
  neutral = empty
