-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.NameMap

-- Persistent binary PATRICIA hash trie over interned names.
--
-- Every `Branch` holds exactly two immutable children (`left` and `right`),
-- `Leaf1` holds a single entry with zero list allocation, and `LeafMany` holds
-- at least two distinct entries sharing a hash. No bitmap/length
-- convention, no `Vect` walks, no level-fuel bound, no partial index lookups,
-- and no mutable reference cycles.

import Core.Name

%default total

-- A hash selects a path. At the leaf even a collision compares full names.
-- The intermediate products fit in a fixnum on the bootstrap host.
%inline
stepHash : Bits32 -> Bits32 -> Bits32
stepHash h x = prim__xor_Bits32 h x * 16777619

-- Tail-recursive accumulator hash over `Name` using cached O(1) `nsHash`.
-- Matches `Eq Name` exactly: `DN _ n` ignores its display identifier.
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

-- Highest differing bit of two paths.
%inline
highestBitPos : Int -> Int
highestBitPos x0 =
  let x1 = prim__or_Int x0 (prim__shr_Int x0 1)
      x2 = prim__or_Int x1 (prim__shr_Int x1 2)
      x3 = prim__or_Int x2 (prim__shr_Int x2 4)
      x4 = prim__or_Int x3 (prim__shr_Int x3 8)
      x5 = prim__or_Int x4 (prim__shr_Int x4 16)
  in prim__xor_Int x5 (prim__shr_Int x5 1)

%inline
maskPrefix : Int -> Int -> Int
maskPrefix h b = prim__and_Int h (prim__xor_Int (b + (b - 1)) (-1))

-- True iff all bits strictly above `b = 2^m` match `p` (where `p` has bits
-- `0..m` zeroed and `h, p >= 0`). Equivalent to `maskPrefix h b == p`.
%inline
matchPrefix : Int -> Int -> Int -> Bool
matchPrefix h p b = prim__shr_Int (prim__xor_Int h p) 1 < b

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
  in if prim__and_Int p1 b == 0 then Branch p b t1 t2 else Branch p b t2 t1

listLookup : Name -> List (Name, v) -> Maybe v
listLookup _ [] = Nothing
listLookup k ((k', v) :: rest) = if k == k' then Just v else listLookup k rest

listDelete : Name -> List (Name, v) -> Maybe (List (Name, v))
listDelete _ [] = Nothing
listDelete k ((k', v') :: rest) =
  if k == k' then Just rest
  else case listDelete k rest of { Nothing => Nothing; Just xs => Just ((k', v') :: xs) }

cLookup : Int -> Name -> CNode v -> Maybe v
cLookup h k (Leaf1 ch k1 v1) = if h == ch && k == k1 then Just v1 else Nothing
cLookup h k (LeafMany ch k1 v1 k2 v2 rest) =
  if h /= ch then Nothing
  else if k == k1 then Just v1
  else if k == k2 then Just v2
  else listLookup k rest
cLookup h k (Branch p b l r) =
  if matchPrefix h p b
    then if prim__and_Int h b == 0 then cLookup h k l else cLookup h k r
    else Nothing

-- Closed first-order conflict policy for trie updates and merges: `DoPut` and
-- `DoKeep` carry no callback; `DoKeep` returns `Maybe` so unchanged trees are
-- never rebuilt; `DoCombine` runs `f new old` keeping `new`'s key;
-- `DoCombineFlip` runs `f old new` preserving `old`'s (left) key presentation.
data PutKind = DoPut | DoKeep | DoCombine | DoCombineFlip

PutArg : PutKind -> Type -> Type
PutArg DoPut         _ = ()
PutArg DoKeep        _ = ()
PutArg DoCombine     v = v -> v -> v
PutArg DoCombineFlip v = v -> v -> v

ResultOf : PutKind -> Type -> Type
ResultOf DoKeep a = Maybe a
ResultOf _      a = a

%inline
liftRes : (pk : PutKind) -> a -> ResultOf pk a
liftRes DoKeep        x = Just x
liftRes DoPut         x = x
liftRes DoCombine     x = x
liftRes DoCombineFlip x = x

%inline
mapRes : (pk : PutKind) -> (a -> b) -> ResultOf pk a -> ResultOf pk b
mapRes DoKeep        g Nothing  = Nothing
mapRes DoKeep        g (Just x) = Just (g x)
mapRes DoPut         g x        = g x
mapRes DoCombine     g x        = g x
mapRes DoCombineFlip g x        = g x

%inline
resolveHit : (pk : PutKind) -> PutArg pk v -> v -> v -> ResultOf pk v
resolveHit DoKeep        _ _   _   = Nothing
resolveHit DoPut         _ val _   = val
resolveHit DoCombine     f val old = f val old
resolveHit DoCombineFlip f val old = f old val

%inline
pickKey : (pk : PutKind) -> Name -> Name -> Name
pickKey DoCombineFlip _ oldK = oldK
pickKey _             k _    = k

listPut : (pk : PutKind) -> PutArg pk v -> Name -> v -> List (Name, v) -> ResultOf pk (List (Name, v))
listPut pk _ k val [] = liftRes pk [(k, val)]
listPut pk arg k val (hd@(k', v') :: rest) =
  if k == k'
    then let res = resolveHit pk arg val v' in mapRes pk (\x => (pickKey pk k k', x) :: rest) res
    else mapRes pk (Prelude.(::) hd) (listPut pk arg k val rest)

cPut : (pk : PutKind) -> PutArg pk v -> Int -> Name -> v -> CNode v -> ResultOf pk (CNode v)
cPut pk arg h k val leaf@(Leaf1 ch k1 v1) =
  if h == ch
    then if k == k1
           then let res = resolveHit pk arg val v1 in mapRes pk (\x => Leaf1 ch (pickKey pk k k1) x) res
           else liftRes pk (LeafMany ch k val k1 v1 [])
    else liftRes pk (join h (Leaf1 h k val) ch leaf)
cPut pk arg h k val node@(LeafMany ch k1 v1 k2 v2 rest) =
  if h == ch
    then if k == k1
           then let res = resolveHit pk arg val v1 in mapRes pk (\x => LeafMany ch (pickKey pk k k1) x k2 v2 rest) res
         else if k == k2
           then let res = resolveHit pk arg val v2 in mapRes pk (\x => LeafMany ch k1 v1 (pickKey pk k k2) x rest) res
         else let rest' = listPut pk arg k val rest in mapRes pk (\xs => LeafMany ch k1 v1 k2 v2 xs) rest'
    else liftRes pk (join h (Leaf1 h k val) ch node)
cPut pk arg h k val node@(Branch p b l r) =
  if matchPrefix h p b
    then if prim__and_Int h b == 0
           then let l' = cPut pk arg h k val l in mapRes pk (\x => Branch p b x r) l'
           else let r' = cPut pk arg h k val r in mapRes pk (\x => Branch p b l x) r'
    else liftRes pk (join h (Leaf1 h k val) p node)

private
data DelRes : Type -> Type where
  DelUnchanged : DelRes v
  DelEmpty     : DelRes v
  DelNode      : CNode v -> DelRes v

%inline
dropMany : Int -> Name -> v -> List (Name, v) -> DelRes v
dropMany ch k v [] = DelNode (Leaf1 ch k v)
dropMany ch k v ((k3, v3) :: xs) = DelNode (LeafMany ch k v k3 v3 xs)

%inline
delChild : Bool -> Int -> Int -> CNode v -> DelRes v -> DelRes v
delChild _     _ _ _   DelUnchanged = DelUnchanged
delChild _     _ _ sib DelEmpty     = DelNode sib
delChild True  p b r   (DelNode l') = DelNode (Branch p b l' r)
delChild False p b l   (DelNode r') = DelNode (Branch p b l r')

cDelete : Int -> Name -> CNode v -> DelRes v
cDelete h k (Leaf1 ch k1 _) = if h == ch && k == k1 then DelEmpty else DelUnchanged
cDelete h k (LeafMany ch k1 v1 k2 v2 rest) =
  if h /= ch then DelUnchanged
  else if k == k1 then dropMany ch k2 v2 rest
  else if k == k2 then dropMany ch k1 v1 rest
  else case listDelete k rest of
    Nothing    => DelUnchanged
    Just rest' => DelNode (LeafMany ch k1 v1 k2 v2 rest')
cDelete h k (Branch p b l r) =
  if matchPrefix h p b
    then if prim__and_Int h b == 0
           then delChild True  p b r (cDelete h k l)
           else delChild False p b l (cDelete h k r)
    else DelUnchanged

cFoldl : (acc -> Name -> v -> acc) -> acc -> CNode v -> acc
cFoldl f z (Leaf1 _ k v) = f z k v
cFoldl f z (LeafMany _ k1 v1 k2 v2 rest) =
  foldl (\st, (k, v) => f st k v) (f (f z k1 v1) k2 v2) rest
cFoldl f z (Branch _ _ l r) = cFoldl f (cFoldl f z l) r

cToList : CNode v -> List (Name, v) -> List (Name, v)
cToList (Leaf1 _ k v) acc = (k, v) :: acc
cToList (LeafMany _ k1 v1 k2 v2 rest) acc = (k1, v1) :: (k2, v2) :: (rest ++ acc)
cToList (Branch _ _ l r) acc = cToList l (cToList r acc)

cKeys : CNode v -> List Name -> List Name
cKeys (Leaf1 _ k _) acc = k :: acc
cKeys (LeafMany _ k1 _ k2 _ rest) acc = k1 :: k2 :: foldr (\(k, _), tl => k :: tl) acc rest
cKeys (Branch _ _ l r) acc = cKeys l (cKeys r acc)

cValues : CNode v -> List v -> List v
cValues (Leaf1 _ _ v) acc = v :: acc
cValues (LeafMany _ _ v1 _ v2 rest) acc = v1 :: v2 :: foldr (\(_, v), tl => v :: tl) acc rest
cValues (Branch _ _ l r) acc = cValues l (cValues r acc)

cMap : (a -> b) -> CNode a -> CNode b
cMap f (Leaf1 h k v) = Leaf1 h k (f v)
cMap f (LeafMany h k1 v1 k2 v2 rest) =
  LeafMany h k1 (f v1) k2 (f v2) (map (\(k, v) => (k, f v)) rest)
cMap f (Branch p b l r) = Branch p b (cMap f l) (cMap f r)

%inline
applyPut : (pk : PutKind) -> PutArg pk v -> Int -> Name -> v -> CNode v -> CNode v
applyPut DoKeep        _ h k val t = case cPut DoKeep () h k val t of { Nothing => t; Just t' => t' }
applyPut DoPut         _ h k val t = cPut DoPut () h k val t
applyPut DoCombine     f h k val t = cPut DoCombine f h k val t
applyPut DoCombineFlip f h k val t = cPut DoCombineFlip f h k val t

putMany : (pk : PutKind) -> PutArg pk v -> Int -> Name -> v -> Name -> v -> List (Name, v) -> CNode v -> CNode v
putMany pk arg h k1 v1 k2 v2 rest t = go rest (applyPut pk arg h k2 v2 (applyPut pk arg h k1 v1 t))
  where
    go : List (Name, v) -> CNode v -> CNode v
    go [] acc = acc
    go ((k, v) :: xs) acc = go xs (applyPut pk arg h k v acc)

data MergeMode = MLeft | MCombine

MergeArg : MergeMode -> Type -> Type
MergeArg MLeft    _ = ()
MergeArg MCombine v = v -> v -> v

cMerge : (m : MergeMode) -> MergeArg m v -> CNode v -> CNode v -> CNode v
cMerge MLeft    _ (Leaf1 h k v) t2 = cPut DoPut () h k v t2
cMerge MCombine f (Leaf1 h k v) t2 = cPut DoCombine f h k v t2
cMerge MLeft    _ (LeafMany h k1 v1 k2 v2 rest) t2 = putMany DoPut () h k1 v1 k2 v2 rest t2
cMerge MCombine f (LeafMany h k1 v1 k2 v2 rest) t2 = putMany DoCombine f h k1 v1 k2 v2 rest t2
cMerge MLeft    _ t1 (Leaf1 h k v) = applyPut DoKeep () h k v t1
cMerge MCombine f t1 (Leaf1 h k v) = cPut DoCombineFlip f h k v t1
cMerge MLeft    _ t1 (LeafMany h k1 v1 k2 v2 rest) = putMany DoKeep () h k1 v1 k2 v2 rest t1
cMerge MCombine f t1 (LeafMany h k1 v1 k2 v2 rest) = putMany DoCombineFlip f h k1 v1 k2 v2 rest t1
cMerge m arg t1@(Branch p1 b1 l1 r1) t2@(Branch p2 b2 l2 r2) =
  if b1 == b2 && p1 == p2
    then Branch p1 b1 (cMerge m arg l1 l2) (cMerge m arg r1 r2)
    else if b1 > b2 && matchPrefix p2 p1 b1
           then if prim__and_Int p2 b1 == 0
                  then Branch p1 b1 (cMerge m arg l1 t2) r1
                  else Branch p1 b1 l1 (cMerge m arg r1 t2)
           else if b2 > b1 && matchPrefix p1 p2 b2
                  then if prim__and_Int p1 b2 == 0
                         then Branch p2 b2 (cMerge m arg t1 l2) r2
                         else Branch p2 b2 l2 (cMerge m arg t1 r2)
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
insertWith f k v (M root) = M (cPut DoCombine f (hashName k) k v root)

export
insert : Name -> v -> NameMap v -> NameMap v
insert k v Empty = M (Leaf1 (hashName k) k v)
insert k v (M root) = M (cPut DoPut () (hashName k) k v root)

export
insertFrom : List (Name, v) -> NameMap v -> NameMap v
insertFrom [] m = m
insertFrom ((k, v) :: xs) m = insertFrom xs (insert k v m)

export
delete : Name -> NameMap v -> NameMap v
delete _ Empty = Empty
delete k m@(M root) = case cDelete (hashName k) k root of
  DelUnchanged => m
  DelEmpty     => Empty
  DelNode r'   => M r'

export
fromList : List (Name, v) -> NameMap v
fromList xs = insertFrom xs empty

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
keys Empty = []
keys (M root) = cKeys root []

||| Gets the values of the map. Could contain duplicates.
export
values : NameMap v -> List v
values Empty = []
values (M root) = cValues root []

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

||| Merge two maps using the Semigroup (and by extension, Monoid) operation.
export
merge : Semigroup v => NameMap v -> NameMap v -> NameMap v
merge Empty y = y
merge x Empty = x
merge (M x) (M y) = M (cMerge MCombine (<+>) x y)

||| Left-biased merge.
export
mergeLeft : NameMap v -> NameMap v -> NameMap v
mergeLeft Empty y = y
mergeLeft x Empty = x
mergeLeft (M x) (M y) = M (cMerge MLeft () x y)

export
Semigroup v => Semigroup (NameMap v) where
  (<+>) = merge

export
(Semigroup v) => Monoid (NameMap v) where
  neutral = empty

export
mapMaybeM : Monad m => (Name -> m (Maybe a)) -> NameMap v -> m (NameMap a)
mapMaybeM _ Empty = pure empty
mapMaybeM test (M root) = go empty root
  where
    addOne : NameMap a -> Name -> m (NameMap a)
    addOne st nm = do
      Just a <- test nm | Nothing => pure st
      pure (insert nm a st)

    goList : NameMap a -> List (Name, v) -> m (NameMap a)
    goList st [] = pure st
    goList st ((k, _) :: xs) = goList !(addOne st k) xs

    go : NameMap a -> CNode v -> m (NameMap a)
    go acc (Leaf1 _ k _) = addOne acc k
    go acc (LeafMany _ k1 _ k2 _ rest) = goList !(addOne !(addOne acc k1) k2) rest
    go acc (Branch _ _ l r) = go !(go acc l) r
