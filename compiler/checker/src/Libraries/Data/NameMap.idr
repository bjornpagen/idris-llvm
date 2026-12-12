-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.NameMap

-- Persistent binary PATRICIA hash trie over `Name` with 60-bit fixnum hashes.
--
-- Every `Branch` holds exactly two immutable children (`left` and `right`),
-- `Leaf1` holds a single entry with zero list allocation, and `LeafMany` holds
-- at least two distinct entries sharing a 60-bit hash. No bitmap/length
-- convention, no `Vect` walks, no level-fuel bound, no partial index lookups,
-- and no mutable reference cycles.

import Core.Name

%default total

Key : Type
Key = Name

-- Fast deterministic structural hash over interned Ids and tags
-- (zero string hashing). Matches `Eq Name` exactly: `DN _ n` ignores its
-- display identifier. Finalized with splitmix64 and masked to 60 bits so every
-- hash fits in a non-negative Chez fixnum while staying collision-free in
-- practice (and exact on any 60-bit collision via `LeafMany`).
mixConst : Bits64
mixConst = 0x9E3779B97F4A7C15

%inline
stepHash : Bits64 -> Bits64 -> Bits64
stepHash h x =
  let z = prim__xor_Bits64 h (x + mixConst + prim__shl_Bits64 h 6 + prim__shr_Bits64 h 2)
  in z * mixConst

%inline
fmix64 : Bits64 -> Bits64
fmix64 z0 =
  let z1 = prim__xor_Bits64 z0 (prim__shr_Bits64 z0 30) * 0xBF58476D1CE4E5B9
      z2 = prim__xor_Bits64 z1 (prim__shr_Bits64 z1 27) * 0x94D049BB133111EB
  in prim__xor_Bits64 z2 (prim__shr_Bits64 z2 31)

hashUserName : UserName -> Bits64
hashUserName (Basic i)  = stepHash 11 (cast (identId i))
hashUserName (Field i)  = stepHash 13 (cast (identId i))
hashUserName Underscore = 17

hashIdentList : Bits64 -> List Ident -> Bits64
hashIdentList h [] = h
hashIdentList h (i :: is) = hashIdentList (stepHash h (cast (identId i))) is

hashRaw : Name -> Bits64
hashRaw (NS ns n)         = hashIdentList (stepHash 0 (hashRaw n)) (unsafeUnfoldNamespace ns)
hashRaw (UN un)           = stepHash 1 (hashUserName un)
hashRaw (MN i y)          = stepHash (stepHash 2 (cast (identId i))) (cast y)
hashRaw (PV n y)          = stepHash (stepHash 3 (hashRaw n)) (cast y)
hashRaw (DN _ n)          = stepHash 4 (hashRaw n)
hashRaw (Nested (a, b) n) = stepHash (stepHash (stepHash 6 (hashRaw n)) (cast a)) (cast b)
hashRaw (CaseBlock n o)   = stepHash (stepHash 7 (hashRaw n)) (cast o)
hashRaw (WithBlock n o)   = stepHash (stepHash 8 (hashRaw n)) (cast o)
hashRaw (Resolved x)      = stepHash 9 (cast x)

%inline
hashName : Name -> Int
hashName n = cast (prim__and_Bits64 (fmix64 (hashRaw n)) 0x0FFFFFFFFFFFFFFF)

-- Highest set bit (power of two in `{2^0 .. 2^59}`) of positive `Int` `h1 `xor` h2`.
%inline
highestBitPos : Int -> Int
highestBitPos x0 =
  let x1 = prim__or_Int x0 (prim__shr_Int x0 1)
      x2 = prim__or_Int x1 (prim__shr_Int x1 2)
      x3 = prim__or_Int x2 (prim__shr_Int x2 4)
      x4 = prim__or_Int x3 (prim__shr_Int x3 8)
      x5 = prim__or_Int x4 (prim__shr_Int x4 16)
      x6 = prim__or_Int x5 (prim__shr_Int x5 32)
  in prim__xor_Int x6 (prim__shr_Int x6 1)

%inline
maskPrefix : Int -> Int -> Int
maskPrefix h b = prim__and_Int h (prim__xor_Int (b + (b - 1)) (-1))

-- Non-empty PATRICIA hash trie node.
-- `LeafMany` carries at least two distinct entries by construction.
private
data CNode : Type -> Type where
  Leaf1    : (h : Int) -> (key : Name) -> v -> CNode v
  LeafMany : (h : Int) -> (k1 : Name) -> v -> (k2 : Name) -> v -> List (Name, v) -> CNode v
  Branch   : (prefixBits : Int) -> (branchBit : Int) ->
             (left : CNode v) -> (right : CNode v) -> CNode v

%inline
join : Int -> CNode v -> Int -> CNode v -> CNode v
join p1 t1 p2 t2 =
  let b = highestBitPos (prim__xor_Int p1 p2)
      p = maskPrefix p1 b
  in if prim__and_Int p1 b == 0
       then Branch p b t1 t2
       else Branch p b t2 t1

listLookup : Name -> List (Name, v) -> Maybe v
listLookup _ [] = Nothing
listLookup k ((k', v) :: rest) = if k == k' then Just v else listLookup k rest

listInsertWith : (v -> v -> v) -> Name -> v -> List (Name, v) -> List (Name, v)
listInsertWith _ k val [] = [(k, val)]
listInsertWith f k val ((k', v') :: rest) =
  if k == k'
    then (k, f val v') :: rest
    else (k', v') :: listInsertWith f k val rest

listDelete : Name -> List (Name, v) -> Maybe (List (Name, v))
listDelete _ [] = Nothing
listDelete k ((k', v') :: rest) =
  if k == k'
    then Just rest
    else map ((k', v') ::) (listDelete k rest)

cLookup : Int -> Name -> CNode v -> Maybe v
cLookup h k (Leaf1 ch k1 v1) =
  if h == ch && k == k1 then Just v1 else Nothing
cLookup h k (LeafMany ch k1 v1 k2 v2 rest) =
  if h /= ch then Nothing
  else if k == k1 then Just v1
  else if k == k2 then Just v2
  else listLookup k rest
cLookup h k (Branch p b l r) =
  if maskPrefix h b /= p
    then Nothing
    else if prim__and_Int h b == 0
           then cLookup h k l
           else cLookup h k r

cInsertWith : (v -> v -> v) -> Int -> Name -> v -> CNode v -> CNode v
cInsertWith f h k val leaf@(Leaf1 ch k1 v1) =
  if h == ch
    then if k == k1
           then Leaf1 ch k (f val v1)
           else LeafMany ch k val k1 v1 []
    else join h (Leaf1 h k val) ch leaf
cInsertWith f h k val node@(LeafMany ch k1 v1 k2 v2 rest) =
  if h == ch
    then if k == k1 then LeafMany ch k (f val v1) k2 v2 rest
         else if k == k2 then LeafMany ch k1 v1 k (f val v2) rest
         else LeafMany ch k1 v1 k2 v2 (listInsertWith f k val rest)
    else join h (Leaf1 h k val) ch node
cInsertWith f h k val node@(Branch p b l r) =
  if maskPrefix h b /= p
    then join h (Leaf1 h k val) p node
    else if prim__and_Int h b == 0
           then Branch p b (cInsertWith f h k val l) r
           else Branch p b l (cInsertWith f h k val r)

private
data DelRes : Type -> Type where
  DelUnchanged : DelRes v
  DelEmpty     : DelRes v
  DelNode      : CNode v -> DelRes v

cDelete : Int -> Name -> CNode v -> DelRes v
cDelete h k (Leaf1 ch k1 _) =
  if h == ch && k == k1 then DelEmpty else DelUnchanged
cDelete h k (LeafMany ch k1 v1 k2 v2 rest) =
  if h /= ch then DelUnchanged
  else if k == k1
         then case rest of
                []               => DelNode (Leaf1 ch k2 v2)
                (k3, v3) :: xs   => DelNode (LeafMany ch k2 v2 k3 v3 xs)
  else if k == k2
         then case rest of
                []               => DelNode (Leaf1 ch k1 v1)
                (k3, v3) :: xs   => DelNode (LeafMany ch k1 v1 k3 v3 xs)
  else case listDelete k rest of
         Nothing    => DelUnchanged
         Just rest' => DelNode (LeafMany ch k1 v1 k2 v2 rest')
cDelete h k (Branch p b l r) =
  if maskPrefix h b /= p
    then DelUnchanged
    else if prim__and_Int h b == 0
           then case cDelete h k l of
                  DelUnchanged => DelUnchanged
                  DelEmpty     => DelNode r
                  DelNode l'   => DelNode (Branch p b l' r)
           else case cDelete h k r of
                  DelUnchanged => DelUnchanged
                  DelEmpty     => DelNode l
                  DelNode r'   => DelNode (Branch p b l r')

cFoldl : (acc -> Name -> v -> acc) -> acc -> CNode v -> acc
cFoldl f z (Leaf1 _ k v) = f z k v
cFoldl f z (LeafMany _ k1 v1 k2 v2 rest) =
  foldl (\st, (k, v) => f st k v) (f (f z k1 v1) k2 v2) rest
cFoldl f z (Branch _ _ l r) = cFoldl f (cFoldl f z l) r

cToList : CNode v -> List (Name, v) -> List (Name, v)
cToList (Leaf1 _ k v) acc = (k, v) :: acc
cToList (LeafMany _ k1 v1 k2 v2 rest) acc = (k1, v1) :: (k2, v2) :: (rest ++ acc)
cToList (Branch _ _ l r) acc = cToList l (cToList r acc)

cMap : (a -> b) -> CNode a -> CNode b
cMap f (Leaf1 h k v) = Leaf1 h k (f v)
cMap f (LeafMany h k1 v1 k2 v2 rest) =
  LeafMany h k1 (f v1) k2 (f v2) (map (\(k, v) => (k, f v)) rest)
cMap f (Branch p b l r) = Branch p b (cMap f l) (cMap f r)

insertBucket : (v -> v -> v) -> Int -> List (Name, v) -> CNode v -> CNode v
insertBucket _ _ [] t = t
insertBucket f h ((k, v) :: xs) t = insertBucket f h xs (cInsertWith f h k v t)

cMergeWith : (v -> v -> v) -> CNode v -> CNode v -> CNode v
cMergeWith f (Leaf1 h k v) t2 = cInsertWith f h k v t2
cMergeWith f (LeafMany h k1 v1 k2 v2 rest) t2 =
  insertBucket f h rest (cInsertWith f h k2 v2 (cInsertWith f h k1 v1 t2))
cMergeWith f t1 (Leaf1 h k v) =
  cInsertWith (\newV, oldV => f oldV newV) h k v t1
cMergeWith f t1 (LeafMany h k1 v1 k2 v2 rest) =
  let comb = \newV, oldV => f oldV newV in
  insertBucket comb h rest (cInsertWith comb h k2 v2 (cInsertWith comb h k1 v1 t1))
cMergeWith f t1@(Branch p1 b1 l1 r1) t2@(Branch p2 b2 l2 r2) =
  if b1 == b2 && p1 == p2
    then Branch p1 b1 (cMergeWith f l1 l2) (cMergeWith f r1 r2)
    else if b1 > b2 && maskPrefix p2 b1 == p1
           then if prim__and_Int p2 b1 == 0
                  then Branch p1 b1 (cMergeWith f l1 t2) r1
                  else Branch p1 b1 l1 (cMergeWith f r1 t2)
           else if b2 > b1 && maskPrefix p1 b2 == p2
                  then if prim__and_Int p1 b2 == 0
                         then Branch p2 b2 (cMergeWith f t1 l2) r2
                         else Branch p2 b2 l2 (cMergeWith f t1 r2)
                  else join p1 t1 p2 t2

export
data NameMap : Type -> Type where
  Empty : NameMap v
  M     : CNode v -> NameMap v

export
empty : NameMap v
empty = Empty

export
singleton : Name -> v -> NameMap v
singleton k v = M (Leaf1 (hashName k) k v)

export
null : NameMap v -> Bool
null Empty = True
null _ = False

export
lookup : Name -> NameMap v -> Maybe v
lookup _ Empty = Nothing
lookup k (M root) = cLookup (hashName k) k root

||| Bind `k` to `v`, or to `f v old` where `k` is already bound to `old`.
export
insertWith : (v -> v -> v) -> Name -> v -> NameMap v -> NameMap v
insertWith _ k v Empty = M (Leaf1 (hashName k) k v)
insertWith f k v (M root) = M (cInsertWith f (hashName k) k v root)

export
insert : Name -> v -> NameMap v -> NameMap v
insert = insertWith const

export
insertFrom : List (Name, v) -> NameMap v -> NameMap v
insertFrom = flip $ foldl $ flip $ uncurry insert

export
delete : Name -> NameMap v -> NameMap v
delete _ Empty = Empty
delete k m@(M root) = case cDelete (hashName k) k root of
  DelUnchanged => m
  DelEmpty     => Empty
  DelNode r'   => M r'

export
fromList : List (Name, v) -> NameMap v
fromList l = foldl (flip (uncurry insert)) empty l

export
toList : NameMap v -> List (Name, v)
toList Empty = []
toList (M root) = cToList root []

export
Show v => Show (NameMap v) where
  show Empty = "Empty NameMap"
  show m = "NameMap: " ++ show (map (\(k, v) => show k ++ " -> " ++ show v) (NameMap.toList m))

||| Gets the Keys of the map.
export
keys : NameMap v -> List Name
keys = map fst . toList

||| Gets the values of the map. Could contain duplicates.
export
values : NameMap v -> List v
values = map snd . toList

export
implementation Functor NameMap where
  map _ Empty = Empty
  map f (M root) = M (cMap f root)

||| Left fold over all entries in the map.
export
foldlWithKey : (acc -> Name -> v -> acc) -> acc -> NameMap v -> acc
foldlWithKey _ z Empty = z
foldlWithKey f z (M root) = cFoldl f z root

export
foldlNames : (acc -> Name -> v -> acc) -> acc -> NameMap v -> acc
foldlNames = foldlWithKey

mergeWith : (v -> v -> v) -> NameMap v -> NameMap v -> NameMap v
mergeWith _ Empty y = y
mergeWith _ x Empty = x
mergeWith f (M x) (M y) = M (cMergeWith f x y)

||| Merge two maps using the Semigroup (and by extension, Monoid) operation.
export
merge : Semigroup v => NameMap v -> NameMap v -> NameMap v
merge = mergeWith (<+>)

||| Left-biased merge.
export
mergeLeft : NameMap v -> NameMap v -> NameMap v
mergeLeft = mergeWith const

export
Semigroup v => Semigroup (NameMap v) where
  (<+>) = merge

export
(Semigroup v) => Monoid (NameMap v) where
  neutral = empty

export
filterBy : (Name -> Bool) -> NameMap v -> NameMap v
filterBy test = foldlWithKey (\acc, k, v => if test k then insert k v acc else acc) empty

cMapMaybeM : Monad m => (Name -> m (Maybe a)) -> NameMap a -> CNode v -> m (NameMap a)
cMapMaybeM test acc (Leaf1 _ k _) = addOne acc k
  where
    addOne : NameMap a -> Name -> m (NameMap a)
    addOne st nm = do
      Just a <- test nm | Nothing => pure st
      pure (insert nm a st)
cMapMaybeM test acc (LeafMany _ k1 _ k2 _ rest) = do
  acc1 <- addOne acc k1
  acc2 <- addOne acc1 k2
  loopList acc2 rest
  where
    addOne : NameMap a -> Name -> m (NameMap a)
    addOne st nm = do
      Just a <- test nm | Nothing => pure st
      pure (insert nm a st)

    loopList : NameMap a -> List (Name, v) -> m (NameMap a)
    loopList st [] = pure st
    loopList st ((k, _) :: xs) = do
      st' <- addOne st k
      loopList st' xs
cMapMaybeM test acc (Branch _ _ l r) = do
  acc1 <- cMapMaybeM test acc l
  cMapMaybeM test acc1 r

export
mapMaybeM : Monad m => (Name -> m (Maybe a)) -> NameMap v -> m (NameMap a)
mapMaybeM _ Empty = pure empty
mapMaybeM test (M root) = cMapMaybeM test empty root
