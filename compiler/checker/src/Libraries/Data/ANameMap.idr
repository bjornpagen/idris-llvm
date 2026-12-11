-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- like name map, but able to return ambiguous names
module Libraries.Data.ANameMap

import Core.Name

import Data.List
import Libraries.Data.NameMap
import Libraries.Data.UserNameMap

%default total

export
record ANameMap a where
     constructor MkANameMap
     -- for looking up by exact (completely qualified) names
     exactNames : NameMap a
     -- for looking up by name root or partially qualified (so possibly
     -- ambiguous) names. This doesn't store machine generated names.
     hierarchy : UserNameMap (List (Name, a))

export
empty : ANameMap a
empty = MkANameMap empty empty

||| Given a Name, and an ANameMap, look up that name exactly
export
lookupExact : Name -> ANameMap a -> Maybe a
lookupExact n dict = lookup n (exactNames dict)

export
lookupName : Name -> ANameMap a -> List (Name, a)
lookupName n dict
    = case userNameRoot n of
           Nothing => case lookupExact n dict of
                           Nothing => []
                           Just res => [(n, res)]
           Just r => case lookup r (hierarchy dict) of
                          Nothing => []
                          Just ns => filter (matches n . fst) ns

addToHier : Name -> a ->
            UserNameMap (List (Name, a)) -> UserNameMap (List (Name, a))
addToHier n val hier
     -- Only add user defined names. Machine generated names can only be
     -- found with the exactNames. Keeping each bucket ordered by contentOrder
     -- makes lookup order deterministic without sorting the whole map on merge.
     = case userNameRoot n of
            Nothing => hier
            Just root => insertWith (\_, ns => insertOrdered ns) root [(n, val)] hier
  where
    insertOrdered : List (Name, a) -> List (Name, a)
    insertOrdered [] = [(n, val)]
    insertOrdered (old :: xs)
      = case contentOrder n (fst old) of
             EQ => (n, val) :: xs
             LT => (n, val) :: old :: xs
             GT => old :: insertOrdered xs

export
addName : Name -> a -> ANameMap a -> ANameMap a
addName n val (MkANameMap dict hier)
     = let dict' = insert n val dict
           hier' = addToHier n val hier in
           MkANameMap dict' hier'

||| Remove a fully qualified name
export
removeExact : Show a => Name -> ANameMap a -> ANameMap a
removeExact n (MkANameMap dict hier)
    = let dict' = delete n dict
          n' = userNameRoot n
          hier' = maybe hier
                     (\foundName => deleteFromList foundName hier) n'
      in MkANameMap dict' hier'
  where
    -- When we find the list of namespace candidates, we need to remove the one that we are pointing
    -- at and leave the others untouched. We do this by filtering the list of candidates and removing
    -- the one that matches the namespace of the given name `n`. While we're using `filter`, there should
    -- only be one of them.
    deleteFromList : (un : UserName) -> (um : UserNameMap (List (Name, a))) -> UserNameMap (List (Name, a))
    deleteFromList un = adjust un (filter (\(key, _) => not $ key `matches` n))

||| Every entry by its full name, in the order of the names' content: a file
||| holds them in it, and a merge or a copy adds them in it, which is the
||| order a name's entries are found in, so the first of two fixities that
||| conflict is the same in every session.
export
toList : ANameMap a -> List (Name, a)
toList dict = sortBy (\x, y => contentOrder (fst x) (fst y)) (toList (exactNames dict))

export
fromList : List (Name, a) -> ANameMap a
fromList = fromList' empty
  where
    fromList' : ANameMap a -> List (Name, a) -> ANameMap a
    fromList' acc [] = acc
    fromList' acc ((k, v) :: ns) = fromList' (addName k v acc) ns

-- Merge two contexts directly from the first map's structure, with entries in
-- the first overriding entries in the second.
export
mergeDirect : ANameMap a -> ANameMap a -> ANameMap a
mergeDirect new ctxt
    = foldlNames (\acc, n, val => addName n val acc) ctxt (exactNames new)

-- Merge entries in the first map satisfying the predicate directly into the
-- second, without materialising an intermediate ANameMap or sorted list.
export
mergeDirectFilter : (a -> Bool) -> ANameMap a -> ANameMap a -> ANameMap a
mergeDirectFilter pred new ctxt
    = foldlNames (\acc, n, val => if pred val then addName n val acc else acc)
                 ctxt (exactNames new)

-- Merge two contexts, with entries in the first overriding entries in
-- the second
export
merge : ANameMap a -> ANameMap a -> ANameMap a
merge = mergeDirect
