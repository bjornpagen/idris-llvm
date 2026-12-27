-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.NameMap

-- Hash-bucketed map over interned `Name`s, delegating tree structure to
-- `Libraries.Data.IntMap`. Collisions compare full `Name` values by `Eq Name`
-- (`DN _ n` ignores its display identifier).

import Core.Name
import Data.List
import Libraries.Data.IntMap

%default total

%inline
stepHash : Bits32 -> Bits32 -> Bits32
stepHash h x = prim__xor_Bits32 h x * 16777619

hashRawAcc : Bits32 -> Name -> Bits32
hashRawAcc acc (NS ns (UN (Basic i))) =
  stepHash (stepHash (stepHash acc 0) (cast (nsHash ns))) (cast (identId i))
hashRawAcc acc (NS ns n) = hashRawAcc (stepHash (stepHash acc 1) (cast (nsHash ns))) n
hashRawAcc acc (UN (Basic i)) = stepHash (stepHash acc 2) (cast (identId i))
hashRawAcc acc (UN (Field i)) = stepHash (stepHash acc 3) (cast (identId i))
hashRawAcc acc (UN Underscore) = stepHash acc 4
hashRawAcc acc (MN i y) = stepHash (stepHash (stepHash acc 5) (cast (identId i))) (cast y)
hashRawAcc acc (PV n y) = hashRawAcc (stepHash (stepHash acc 6) (cast y)) n
hashRawAcc acc (DN _ n) = hashRawAcc (stepHash acc 7) n
hashRawAcc acc (Nested (a, b) n) = hashRawAcc (stepHash (stepHash (stepHash acc 8) (cast a)) (cast b)) n
hashRawAcc acc (CaseBlock n o) = hashRawAcc (stepHash (stepHash acc 9) (cast o)) n
hashRawAcc acc (WithBlock n o) = hashRawAcc (stepHash (stepHash acc 10) (cast o)) n
hashRawAcc acc (Resolved x) = stepHash (stepHash acc 11) (cast x)

export %inline
hashName : Name -> Int
hashName n = cast (hashRawAcc 2166136261 n)

bucketLookup : Name -> List (Name, v) -> Maybe v
bucketLookup _ [] = Nothing
bucketLookup k ((k', v) :: rest) = if k == k' then Just v else bucketLookup k rest

bucketPut : (v -> v -> v) -> Name -> v -> List (Name, v) -> List (Name, v)
bucketPut _ k v [] = [(k, v)]
bucketPut f k v ((k', v') :: rest) =
  if k == k' then (k, f v v') :: rest else (k', v') :: bucketPut f k v rest

bucketDelete : Name -> List (Name, v) -> List (Name, v)
bucketDelete _ [] = []
bucketDelete k ((k', v') :: rest) =
  if k == k' then rest else (k', v') :: bucketDelete k rest

bucketMerge : (v -> v -> v) -> List (Name, v) -> List (Name, v) -> List (Name, v)
bucketMerge f xs ys = foldl (\acc, (k, v) => bucketPut f k v acc) ys xs

export
data NameMap : Type -> Type where
  MkNM : IntMap (List (Name, v)) -> NameMap v

export
empty : NameMap v
empty = MkNM IntMap.empty

export
singleton : Name -> v -> NameMap v
singleton k v = MkNM (IntMap.singleton (hashName k) [(k, v)])

export
null : NameMap v -> Bool
null (MkNM m) = IntMap.isEmpty m

export
lookup : Name -> NameMap v -> Maybe v
lookup k (MkNM m) = IntMap.lookup (hashName k) m >>= bucketLookup k

export
insertWith : (v -> v -> v) -> Name -> v -> NameMap v -> NameMap v
insertWith f k v (MkNM m) =
  MkNM (IntMap.insertWith (\_, old => bucketPut f k v old) (hashName k) [(k, v)] m)

export
insert : Name -> v -> NameMap v -> NameMap v
insert = insertWith const

export
insertFrom : List (Name, v) -> NameMap v -> NameMap v
insertFrom xs m = foldl (\acc, (k, v) => insert k v acc) m xs

export
delete : Name -> NameMap v -> NameMap v
delete k (MkNM m) =
  let h = hashName k in
  case IntMap.lookup h m of
    Nothing => MkNM m
    Just bs => case bucketDelete k bs of
      [] => MkNM (IntMap.delete h m)
      bs' => MkNM (IntMap.insert h bs' m)

export
fromList : List (Name, v) -> NameMap v
fromList xs = insertFrom xs empty

export
toList : NameMap v -> List (Name, v)
toList (MkNM m) = concat (IntMap.values m)

export
Show v => Show (NameMap v) where
  show m = if null m then "Empty NameMap"
           else "NameMap: " ++ show (map (\(k, v) => show k ++ " -> " ++ show v) (NameMap.toList m))

export
keys : NameMap v -> List Name
keys = map fst . NameMap.toList

export
values : NameMap v -> List v
values = map snd . NameMap.toList

export
implementation Functor NameMap where
  map f (MkNM m) = MkNM (map (map (\(k, v) => (k, f v))) m)

export
foldlWithKey : (acc -> Name -> v -> acc) -> acc -> NameMap v -> acc
foldlWithKey f z m = foldl (\st, (k, v) => f st k v) z (NameMap.toList m)

export
foldlNames : (acc -> Name -> v -> acc) -> acc -> NameMap v -> acc
foldlNames = foldlWithKey

export
merge : Semigroup v => NameMap v -> NameMap v -> NameMap v
merge (MkNM x) (MkNM y) = MkNM (IntMap.mergeWith (bucketMerge (<+>)) x y)

export
mergeLeft : NameMap v -> NameMap v -> NameMap v
mergeLeft (MkNM x) (MkNM y) = MkNM (IntMap.mergeWith (bucketMerge const) x y)

export
Semigroup v => Semigroup (NameMap v) where
  (<+>) = merge

export
Semigroup v => Monoid (NameMap v) where
  neutral = empty

export
mapMaybeM : Monad m => (Name -> m (Maybe a)) -> NameMap v -> m (NameMap a)
mapMaybeM test nm = go empty (keys nm)
  where
    go : NameMap a -> List Name -> m (NameMap a)
    go acc [] = pure acc
    go acc (k :: ks) = do
      Just a <- test k | Nothing => go acc ks
      go (insert k a acc) ks
