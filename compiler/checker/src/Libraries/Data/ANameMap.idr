-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Like NameMap, but able to return ambiguous names by root and namespace
-- approximation: the names of a root together, in `contentOrder`. A user's
-- name has its user name for root, and any other is its own.
module Libraries.Data.ANameMap

import Core.Name
import Data.List
import Data.SortedMap
import Libraries.Data.NameMap

%default total

record CName where
  constructor MkCName
  raw : Name

Eq CName where
  MkCName a == MkCName b = contentOrder a b == EQ

Ord CName where
  compare (MkCName a) (MkCName b) = contentOrder a b

Bucket : Type -> Type
Bucket a = SortedMap CName a

export
data ANameMap : Type -> Type where
  MkANameMap : NameMap (Bucket a) -> ANameMap a

rootOf : Name -> Name
rootOf n = maybe n UN (userNameRoot n)

bucketEntries : Bucket a -> List (Name, a)
bucketEntries b = map (\(k, v) => (k.raw, v)) (SortedMap.toList b)

entries : ANameMap a -> List (Name, a)
entries (MkANameMap roots) = concatMap bucketEntries (NameMap.values roots)

export
empty : ANameMap a
empty = MkANameMap NameMap.empty

export
lookupExact : Name -> ANameMap a -> Maybe a
lookupExact n (MkANameMap roots) = NameMap.lookup (rootOf n) roots >>= SortedMap.lookup (MkCName n)

export
lookupName : Name -> ANameMap a -> List (Name, a)
lookupName n m@(MkANameMap roots) = case userNameRoot n of
  Nothing => maybe [] (\res => [(n, res)]) (lookupExact n m)
  Just r  => filter (matches n . fst) (maybe [] bucketEntries (NameMap.lookup (UN r) roots))

export
addName : Name -> a -> ANameMap a -> ANameMap a
addName n val (MkANameMap roots) =
  MkANameMap (NameMap.insertWith mergeLeft (rootOf n) (SortedMap.singleton (MkCName n) val) roots)

export
removeExact : Name -> ANameMap a -> ANameMap a
removeExact n (MkANameMap roots) = MkANameMap $
  maybe roots (\b => NameMap.insert (rootOf n) (SortedMap.delete (MkCName n) b) roots) (NameMap.lookup (rootOf n) roots)

export
toList : ANameMap a -> List (Name, a)
toList = sortBy (\x, y => contentOrder (fst x) (fst y)) . entries

||| The second map with the first's entries whose value satisfies `pred`,
||| which win.
export
mergeDirectFilter : (a -> Bool) -> ANameMap a -> ANameMap a -> ANameMap a
mergeDirectFilter pred new old =
  foldl (\acc, (n, val) => if pred val then addName n val acc else acc) old (entries new)

export
fromList : List (Name, a) -> ANameMap a
fromList = foldl (\acc, (k, v) => addName k v acc) empty

export
merge : ANameMap a -> ANameMap a -> ANameMap a
merge = mergeDirectFilter (const True)
