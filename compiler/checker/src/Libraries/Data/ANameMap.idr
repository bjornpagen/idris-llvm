-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Like NameMap, but able to return ambiguous names by root and namespace
-- approximation. User-rooted names live solely in `byRoot` (ordered by
-- `contentOrder`), while non-user names live in `nonUser`, so exact and
-- hierarchical queries always read one authoritative state.
module Libraries.Data.ANameMap

import Core.Name

import Data.List
import Libraries.Data.NameMap
import Libraries.Data.UserNameMap

%default total

-- AA-tree (isomorphic to a 2-3 tree) ordered by `contentOrder` per user-name
-- root. Leaves are flat 2-field `One` nodes (zero tree overhead for singleton
-- roots); `byRoot` stores only non-empty trees (`One` or `Bin`).
data CTree : Type -> Type where
  Tip : CTree a
  One : Name -> a -> CTree a
  Bin : Int -> CTree a -> Name -> a -> CTree a -> CTree a

%inline
level : CTree a -> Int
level Tip = 0
level (One _ _) = 1
level (Bin lv _ _ _ _) = lv

%inline
mkBin : Int -> CTree a -> Name -> a -> CTree a -> CTree a
mkBin _ Tip k v Tip = One k v
mkBin lv l k v r = Bin lv l k v r

%inline
skew : CTree a -> CTree a
skew t@(Bin lv (Bin llv ll lk lv' lr) k v r) =
  if llv == lv then Bin llv ll lk lv' (mkBin lv lr k v r) else t
skew (Bin 1 (One lk lv') k v r) = Bin 1 Tip lk lv' (mkBin 1 Tip k v r)
skew t = t

%inline
split : CTree a -> CTree a
split t@(Bin lv l k v (Bin rlv rl rk rv rr)) =
  if lv == rlv && rlv == level rr then Bin (rlv + 1) (mkBin lv l k v rl) rk rv rr else t
split t = t

joinTree : CTree a -> Name -> a -> CTree a -> CTree a
joinTree l k v r =
  let hl = level l
      hr = level r in
  if hl > hr then joinR hr l
  else if hr > hl then joinL hl r
  else mkBin (hl + 1) l k v r
  where
    joinR : Int -> CTree a -> CTree a
    joinR _ (One lk lv') = Bin 1 Tip lk lv' (One k v)
    joinR hr (Bin llv ll lk lv' lr) =
      if llv == hr + 1 && level lr == hr
        then split (Bin llv ll lk lv' (mkBin (hr + 1) lr k v r))
        else split (Bin llv ll lk lv' (joinR hr lr))
    joinR _ Tip = mkBin 1 Tip k v r

    joinL : Int -> CTree a -> CTree a
    joinL _ (One rk rv) = Bin 1 Tip k v (One rk rv)
    joinL hl (Bin rlv rl rk rv rr) =
      if rlv == hl + 1
        then split (skew (Bin rlv (mkBin (hl + 1) l k v rl) rk rv rr))
        else split (skew (Bin rlv (joinL hl rl) rk rv rr))
    joinL _ Tip = mkBin 1 l k v Tip

tLookup : Name -> CTree a -> Maybe a
tLookup _ Tip = Nothing
tLookup k (One k' v) = if k == k' then Just v else Nothing
tLookup k (Bin _ l k' v r) = case contentOrder k k' of
  EQ => Just v
  LT => tLookup k l
  GT => tLookup k r

tPut : (keep : Bool) -> Name -> a -> CTree a -> Maybe (CTree a)
tPut _ k v Tip = Just (One k v)
tPut keep k v (One k' v') = case contentOrder k k' of
  EQ => if keep then Nothing else Just (One k v)
  LT => Just (Bin 1 Tip k v (One k' v'))
  GT => Just (Bin 1 Tip k' v' (One k v))
tPut keep k v (Bin lv l k' v' r) = case contentOrder k k' of
  EQ => if keep then Nothing else Just (Bin lv l k v r)
  LT => case tPut keep k v l of { Nothing => Nothing; Just l' => Just (split (skew (Bin lv l' k' v' r))) }
  GT => case tPut keep k v r of { Nothing => Nothing; Just r' => Just (split (skew (Bin lv l k' v' r'))) }

glue : CTree a -> CTree a -> CTree a
glue Tip r = r
glue l Tip = l
glue l (One rk rv) = joinTree l rk rv Tip
glue l (Bin _ rl rk rv rr) = let (mk, mv, r') = popMin rl rk rv rr in joinTree l mk mv r'
  where
    popMin : CTree a -> Name -> a -> CTree a -> (Name, a, CTree a)
    popMin Tip k v r = (k, v, r)
    popMin (One lk lv) k v r = (lk, lv, joinTree Tip k v r)
    popMin (Bin _ ll lk lv lr) k v r = let (mk, mv, l') = popMin ll lk lv lr in (mk, mv, joinTree l' k v r)

tDelete : Name -> CTree a -> Maybe (CTree a)
tDelete _ Tip = Nothing
tDelete k (One k' _) = if k == k' then Just Tip else Nothing
tDelete k (Bin _ l k' v' r) = case contentOrder k k' of
  LT => case tDelete k l of { Nothing => Nothing; Just l' => Just (joinTree l' k' v' r) }
  GT => case tDelete k r of { Nothing => Nothing; Just r' => Just (joinTree l k' v' r') }
  EQ => Just (glue l r)

splitDrop : Name -> CTree a -> (CTree a, CTree a)
splitDrop _ Tip = (Tip, Tip)
splitDrop k t@(One k' _) = case contentOrder k k' of
  EQ => (Tip, Tip)
  LT => (Tip, t)
  GT => (t, Tip)
splitDrop k (Bin _ l k' v' r) = case contentOrder k k' of
  EQ => (l, r)
  LT => let (ll, lr) = splitDrop k l in (ll, joinTree lr k' v' r)
  GT => let (rl, rr) = splitDrop k r in (joinTree l k' v' rl, rr)

-- Left-biased union (`t1` overrides `t2`), O(min log(max/min + 1)) sharing untouched subtrees.
tUnion : CTree a -> CTree a -> CTree a
tUnion Tip t2 = t2
tUnion t1 Tip = t1
tUnion (One k v) t2 = case tPut False k v t2 of { Nothing => t2; Just t' => t' }
tUnion t1 (One k v) = case tPut True k v t1 of { Nothing => t1; Just t' => t' }
tUnion (Bin _ l1 k1 v1 r1) t2 =
  let (l2, r2) = splitDrop k1 t2 in joinTree (tUnion l1 l2) k1 v1 (tUnion r1 r2)

Semigroup (CTree a) where
  (<+>) = tUnion

tFilter : (a -> Bool) -> CTree a -> CTree a
tFilter _ Tip = Tip
tFilter p t@(One _ v) = if p v then t else Tip
tFilter p (Bin _ l k v r) =
  let l' = tFilter p l
      r' = tFilter p r in
  if p v then joinTree l' k v r' else glue l' r'

tToList : CTree a -> List (Name, a) -> List (Name, a)
tToList Tip acc = acc
tToList (One k v) acc = (k, v) :: acc
tToList (Bin _ l k v r) acc = tToList l ((k, v) :: tToList r acc)

tAppendMatching : Name -> CTree a -> List (Name, a) -> List (Name, a)
tAppendMatching _ Tip acc = acc
tAppendMatching q (One k v) acc = if matches q k then (k, v) :: acc else acc
tAppendMatching q (Bin _ l k v r) acc =
  let acc' = tAppendMatching q r acc in
  tAppendMatching q l (if matches q k then (k, v) :: acc' else acc')

-- Flat binary-counter stack building a balanced `CTree` in O(k) from an
-- ascending same-root run without sorting, reversing, or `Maybe`/tuple boxes.
data RunStack : Type -> Type where
  RNil  : RunStack a
  RSkip : RunStack a -> RunStack a
  RHold : CTree a -> Name -> a -> RunStack a -> RunStack a

pushRun : CTree a -> Name -> a -> RunStack a -> RunStack a
pushRun l k v RNil = RHold l k v RNil
pushRun l k v (RSkip st) = RHold l k v st
pushRun l k v (RHold ll lk lv st) = RSkip (pushRun (mkBin (level l + 1) ll lk lv l) k v st)

finishRun : RunStack a -> Name -> a -> CTree a
finishRun st k v = go (One k v) st
  where
    go : CTree a -> RunStack a -> CTree a
    go acc RNil = acc
    go acc (RSkip xs) = go acc xs
    go acc (RHold ll lk lv xs) = go (joinTree ll lk lv acc) xs

export
record ANameMap a where
  constructor MkANameMap
  byRoot  : UserNameMap (CTree a)
  nonUser : NameMap a

export
empty : ANameMap a
empty = MkANameMap UserNameMap.empty NameMap.empty

||| Given a Name, and an ANameMap, look up that name exactly
export
lookupExact : Name -> ANameMap a -> Maybe a
lookupExact n (MkANameMap byRoot nonUser) = case userNameRoot n of
  Nothing => NameMap.lookup n nonUser
  Just r  => case UserNameMap.lookup r byRoot of { Nothing => Nothing; Just t => tLookup n t }

export
lookupName : Name -> ANameMap a -> List (Name, a)
lookupName n (MkANameMap byRoot nonUser) = case userNameRoot n of
  Nothing => case NameMap.lookup n nonUser of { Nothing => []; Just res => [(n, res)] }
  Just r  => case UserNameMap.lookup r byRoot of { Nothing => []; Just t => tAppendMatching n t [] }

export
addName : Name -> a -> ANameMap a -> ANameMap a
addName n val (MkANameMap byRoot nonUser) = case userNameRoot n of
  Nothing => MkANameMap byRoot (NameMap.insert n val nonUser)
  Just r  => MkANameMap (UserNameMap.insertWith tUnion r (One n val) byRoot) nonUser

||| Remove a fully qualified name by exact identity; absent deletes are no-ops
||| and removing a root's final entry removes its bucket.
export
removeExact : Show a => Name -> ANameMap a -> ANameMap a
removeExact n m@(MkANameMap byRoot nonUser) = case userNameRoot n of
  Nothing => if NameMap.null nonUser then m else MkANameMap byRoot (NameMap.delete n nonUser)
  Just r  => case UserNameMap.lookup r byRoot of
    Nothing => m
    Just t  => case tDelete n t of
      Nothing  => m
      Just Tip => MkANameMap (UserNameMap.delete r byRoot) nonUser
      Just t'  => MkANameMap (UserNameMap.insert r t' byRoot) nonUser

||| Every entry by its full name, in the order of the names' content: a file
||| holds them in it, and a merge or a copy adds them in it, which is the
||| order a name's entries are found in, so the first of two fixities that
||| conflict is the same in every session.
export
toList : ANameMap a -> List (Name, a)
toList (MkANameMap byRoot nonUser) =
  sortBy (\x, y => contentOrder (fst x) (fst y))
         (foldl (\acc, (_, t) => tToList t acc) (NameMap.toList nonUser) (UserNameMap.toList byRoot))

export
fromList : List (Name, a) -> ANameMap a
fromList = goEmpty UserNameMap.empty NameMap.empty
  where
    flush : UserName -> RunStack a -> Name -> a -> UserNameMap (CTree a) -> UserNameMap (CTree a)
    flush r st k v byRoot = UserNameMap.insertWith tUnion r (finishRun st k v) byRoot

    goRun : UserNameMap (CTree a) -> NameMap a -> UserName ->
            RunStack a -> Name -> a -> List (Name, a) -> ANameMap a
    goRun byRoot nonUser r st lastK lastV [] = MkANameMap (flush r st lastK lastV byRoot) nonUser
    goRun byRoot nonUser r st lastK lastV ((k, v) :: xs) = case userNameRoot k of
      Nothing => goRun byRoot (NameMap.insert k v nonUser) r st lastK lastV xs
      Just r' =>
        if r' == r then case contentOrder lastK k of
          LT => goRun byRoot nonUser r (pushRun Tip lastK lastV st) k v xs
          EQ => goRun byRoot nonUser r st k v xs
          GT => goRun (flush r st lastK lastV byRoot) nonUser r RNil k v xs
        else goRun (flush r st lastK lastV byRoot) nonUser r' RNil k v xs

    goEmpty : UserNameMap (CTree a) -> NameMap a -> List (Name, a) -> ANameMap a
    goEmpty byRoot nonUser [] = MkANameMap byRoot nonUser
    goEmpty byRoot nonUser ((k, v) :: xs) = case userNameRoot k of
      Nothing => goEmpty byRoot (NameMap.insert k v nonUser) xs
      Just r  => goRun byRoot nonUser r RNil k v xs

-- Merge entries in the first map satisfying the predicate directly into the
-- second, touching only roots present in `new` without sorting `ctxt`.
export
mergeDirectFilter : (a -> Bool) -> ANameMap a -> ANameMap a -> ANameMap a
mergeDirectFilter pred (MkANameMap newRoots newNonUser) (MkANameMap ctxtRoots ctxtNonUser) =
  let roots' = foldRoots (UserNameMap.toList newRoots) ctxtRoots
      nonUser' = if NameMap.null newNonUser then ctxtNonUser
                 else foldlNames (\acc, n, val => if pred val then NameMap.insert n val acc else acc)
                                 ctxtNonUser newNonUser
  in MkANameMap roots' nonUser'
  where
    foldRoots : List (UserName, CTree a) -> UserNameMap (CTree a) -> UserNameMap (CTree a)
    foldRoots [] acc = acc
    foldRoots ((r, t) :: bs) acc = case tFilter pred t of
      Tip => foldRoots bs acc
      t'  => foldRoots bs (UserNameMap.insertWith tUnion r t' acc)

-- Merge two contexts, with entries in the first overriding entries in
-- the second, skipping disjoint roots in O(1).
export
merge : ANameMap a -> ANameMap a -> ANameMap a
merge (MkANameMap newRoots newNonUser) (MkANameMap ctxtRoots ctxtNonUser) =
  MkANameMap (UserNameMap.merge newRoots ctxtRoots)
             (NameMap.mergeLeft newNonUser ctxtNonUser)
