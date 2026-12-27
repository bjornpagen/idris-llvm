-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Like NameMap, but able to return ambiguous names by root and namespace
-- approximation. User-rooted names live in `byRoot` (ordered by `contentOrder`
-- via `Data.SortedMap`), while non-user names live in `nonUser`.
module Libraries.Data.ANameMap

import Core.Name
import Data.List
import Data.SortedMap
import Libraries.Data.NameMap
import Libraries.Data.UserNameMap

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
record ANameMap a where
  constructor MkANameMap
  byRoot  : UserNameMap (Bucket a)
  nonUser : NameMap a

export
empty : ANameMap a
empty = MkANameMap UserNameMap.empty NameMap.empty

export
lookupExact : Name -> ANameMap a -> Maybe a
lookupExact n (MkANameMap byRoot nonUser) = case userNameRoot n of
  Nothing => NameMap.lookup n nonUser
  Just r  => UserNameMap.lookup r byRoot >>= SortedMap.lookup (MkCName n)

export
lookupName : Name -> ANameMap a -> List (Name, a)
lookupName n (MkANameMap byRoot nonUser) = case userNameRoot n of
  Nothing => maybe [] (\res => [(n, res)]) (NameMap.lookup n nonUser)
  Just r  => case UserNameMap.lookup r byRoot of
    Nothing => []
    Just b  => mapMaybe (\(MkCName k, v) => if matches n k then Just (k, v) else Nothing) (SortedMap.toList b)

export
addName : Name -> a -> ANameMap a -> ANameMap a
addName n val (MkANameMap byRoot nonUser) = case userNameRoot n of
  Nothing => MkANameMap byRoot (NameMap.insert n val nonUser)
  Just r  => MkANameMap (UserNameMap.insertWith mergeLeft r (SortedMap.singleton (MkCName n) val) byRoot) nonUser

export
removeExact : Show a => Name -> ANameMap a -> ANameMap a
removeExact n m@(MkANameMap byRoot nonUser) = case userNameRoot n of
  Nothing => if NameMap.null nonUser then m else MkANameMap byRoot (NameMap.delete n nonUser)
  Just r  => case UserNameMap.lookup r byRoot of
    Nothing => m
    Just b  => let b' = SortedMap.delete (MkCName n) b in
      if null (SortedMap.toList b')
        then MkANameMap (UserNameMap.delete r byRoot) nonUser
        else MkANameMap (UserNameMap.insert r b' byRoot) nonUser

export
toList : ANameMap a -> List (Name, a)
toList (MkANameMap byRoot nonUser) =
  let users = concatMap (\(_, b) => map (\(MkCName k, v) => (k, v)) (SortedMap.toList b)) (UserNameMap.toList byRoot)
  in sortBy (\x, y => contentOrder (fst x) (fst y)) (NameMap.toList nonUser ++ users)

export
fromList : List (Name, a) -> ANameMap a
fromList = foldl (\acc, (k, v) => addName k v acc) empty

export
mergeDirectFilter : (a -> Bool) -> ANameMap a -> ANameMap a -> ANameMap a
mergeDirectFilter pred (MkANameMap newRoots newNonUser) (MkANameMap ctxtRoots ctxtNonUser) =
  let roots' = foldl (\acc, (r, b) =>
        let kept = SortedMap.fromList (filter (pred . snd) (SortedMap.toList b)) in
        if null (SortedMap.toList kept) then acc
        else UserNameMap.insertWith mergeLeft r kept acc) ctxtRoots (UserNameMap.toList newRoots)
      nonUser' = if NameMap.null newNonUser then ctxtNonUser
                 else foldlNames (\acc, n, val => if pred val then NameMap.insert n val acc else acc)
                                 ctxtNonUser newNonUser
  in MkANameMap roots' nonUser'

export
merge : ANameMap a -> ANameMap a -> ANameMap a
merge (MkANameMap newRoots newNonUser) (MkANameMap ctxtRoots ctxtNonUser) =
  MkANameMap (foldl (\acc, (r, b) => UserNameMap.insertWith mergeLeft r b acc) ctxtRoots (UserNameMap.toList newRoots))
             (NameMap.mergeLeft newNonUser ctxtNonUser)
