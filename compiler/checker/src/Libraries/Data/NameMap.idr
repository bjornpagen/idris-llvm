-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.NameMap

-- Steindorfer & Vinju CHAMP 32-way bitmap-compressed hash trie over Name.

import Core.Name
import Data.Bits
import Data.Fin
import Data.So
import Data.Vect

%default total

Key : Type
Key = Name

-- 13 five-bit levels exhaust all 64 bits of a Bits64 hash (shifts 0, 5, ..., 60);
-- level 0 remaining (`fuel = Z`) is the exact collision bucket boundary.
maxLevels : Nat
maxLevels = 13

-- Fast deterministic 64-bit structural hash over interned Ids and tags
-- (zero string hashing).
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

-- Matches `Eq Name` exactly: notably `DN _ n` ignores its display identifier.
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
hashName : Name -> Bits64
hashName n = fmix64 (hashRaw n)

-- Fast 32-bit SWAR population count without dictionary dispatch.
%inline
popCount32 : Bits32 -> Nat
popCount32 x0 =
  let x1 = x0 - (prim__shr_Bits32 x0 1 .&. 0x55555555)
      x2 = (x1 .&. 0x33333333) + (prim__shr_Bits32 x1 2 .&. 0x33333333)
      x3 = (x2 + prim__shr_Bits32 x2 4) .&. 0x0F0F0F0F
      x4 = prim__shr_Bits32 (x3 * 0x01010101) 24
  in cast x4

%inline
bit32 : Bits32 -> Bits32
bit32 c = prim__shl_Bits32 1 c

%inline
hashChunk : Bits64 -> Bits8 -> Bits32
hashChunk h shift = prim__and_Bits32 (cast (prim__shr_Bits64 h (cast shift))) 31

-- A bitmap rank selects one of n slots, or one of S n gaps on insertion.
%inline
rank : (n : Nat) -> Bits32 -> Bits32 -> Maybe (Fin n)
rank n bitmap bit =
  let i = popCount32 (bitmap .&. (bit - 1)) in
  case choose (i < n) of
    Left below => Just (natToFinLt i @{below})
    Right _ => Nothing

-- CHAMP node: `dataMap` and `nodeMap` are disjoint bitmaps with
-- `nd == popCount32 dataMap` and `nn == popCount32 nodeMap`.
-- Each spine has at most 32 slots. Updates share the tail past the edit.
-- Every non-root `Champ` carries at least 2 entries in total (never `nd == 1, nn == 0`);
-- `Collide` holds >= 2 distinct keys sharing an identical 64-bit hash at `fuel = Z`.
private
data CNode : Type -> Type where
  EmptyN  : CNode v
  Champ   : (dataMap : Bits32) -> (nodeMap : Bits32) ->
            (nd : Nat) -> (nn : Nat) ->
            Vect nd (Name, v) -> Vect nn (CNode v) -> CNode v
  Collide : Bits64 -> List (Name, v) -> CNode v

-- Collision bucket list helpers.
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

-- Place two distinct entries `(k1, v1)` and `(k2, v2)` into a canonical sub-trie
-- starting at `shift` with `fuel` 5-bit hash levels remaining.
mergeTwo : (fuel : Nat) -> (shift : Bits8) ->
           Bits64 -> (Name, v) -> Bits64 -> (Name, v) -> CNode v
mergeTwo Z _ h1 e1 _ e2 = Collide h1 [e2, e1]
mergeTwo (S fuel') shift h1 e1 h2 e2 =
  let c1 = hashChunk h1 shift
      c2 = hashChunk h2 shift
      b1 = bit32 c1
      b2 = bit32 c2
  in if c1 == c2
       then Champ 0 b1 0 1 [] [mergeTwo fuel' (shift + 5) h1 e1 h2 e2]
       else Champ (b1 .|. b2) 0 2 0 (if c1 < c2 then [e1, e2] else [e2, e1]) []

cLookup : Nat -> Bits8 -> Bits64 -> Name -> CNode v -> Maybe v
cLookup _ _ _ _ EmptyN = Nothing
cLookup _ _ h k (Collide ch kvs) = if h == ch then listLookup k kvs else Nothing
cLookup Z _ _ _ (Champ {}) = Nothing
cLookup (S fuel') shift h k (Champ dMap nMap nd nn entries nodes) =
  let b = bit32 (hashChunk h shift) in
  if (dMap .&. b) /= 0
    then case rank nd dMap b of
           Nothing => Nothing
           Just fin =>
             let (k', v') = index fin entries in
             if k == k' then Just v' else Nothing
    else if (nMap .&. b) /= 0
           then case rank nn nMap b of
                  Nothing  => Nothing
                  Just fin => cLookup fuel' (shift + 5) h k (index fin nodes)
           else Nothing

cInsertWith : Nat -> Bits8 -> (v -> v -> v) -> Bits64 -> Name -> v -> CNode v -> CNode v
cInsertWith _ shift _ h k val EmptyN =
  Champ (bit32 (hashChunk h shift)) 0 1 0 [(k, val)] []
cInsertWith _ _ f h k val node@(Collide ch kvs) =
  if h == ch then Collide ch (listInsertWith f k val kvs) else node
cInsertWith Z _ _ _ _ _ node@(Champ {}) = node
cInsertWith (S fuel') shift f h k val node@(Champ dMap nMap nd nn entries nodes) =
  let b = bit32 (hashChunk h shift) in
  if (dMap .&. b) /= 0
    then case rank nd dMap b of
           Nothing => node
           Just fin =>
             let (k', v') = index fin entries
             in if k == k'
                  then Champ dMap nMap nd nn (replaceAt fin (k, f val v') entries) nodes
                  else promote nd entries fin (k', v')
    else if (nMap .&. b) /= 0
           then case rank nn nMap b of
                  Nothing => node
                  Just fin =>
                    let child' = cInsertWith fuel' (shift + 5) f h k val (index fin nodes)
                    in Champ dMap nMap nd nn entries (replaceAt fin child' nodes)
           else case rank (S nd) dMap b of
                  Nothing => node
                  Just pos => Champ (dMap .|. b) nMap (S nd) nn (insertAt pos (k, val) entries) nodes
  where
    promote : (m : Nat) -> Vect m (Name, v) -> Fin m -> (Name, v) -> CNode v
    promote (S m') es pos oldEntry =
      let b = bit32 (hashChunk h shift) in
      case rank (S nn) nMap b of
        Nothing => node
        Just slot =>
          let sub = mergeTwo fuel' (shift + 5) (hashName (fst oldEntry)) oldEntry h (k, val)
          in Champ (prim__xor_Bits32 dMap b) (nMap .|. b) m' (S nn)
                   (deleteAt pos es) (insertAt slot sub nodes)

private
data DelRes : Type -> Type where
  DelUnchanged : DelRes v
  DelEmpty     : DelRes v
  DelInline    : (Name, v) -> DelRes v
  DelNode      : CNode v -> DelRes v

cDelete : Nat -> Bits8 -> Bits64 -> Name -> CNode v -> DelRes v
cDelete _ _ _ _ EmptyN = DelUnchanged
cDelete _ _ h k (Collide ch kvs) =
  if h /= ch
    then DelUnchanged
    else case listDelete k kvs of
           Nothing       => DelUnchanged
           Just []       => DelEmpty
           Just [single] => DelInline single
           Just rest     => DelNode (Collide ch rest)
cDelete Z _ _ _ (Champ {}) = DelUnchanged
cDelete (S fuel') shift h k (Champ dMap nMap nd nn entries nodes) =
  let b = bit32 (hashChunk h shift) in
  if (dMap .&. b) /= 0
    then case rank nd dMap b of
           Nothing => DelUnchanged
           Just fin =>
             let (k', _) = index fin entries
             in if k /= k'
                  then DelUnchanged
                  else removeData b nd nn entries nodes fin
    else if (nMap .&. b) /= 0
           then case rank nn nMap b of
                  Nothing => DelUnchanged
                  Just fin =>
                    case cDelete fuel' (shift + 5) h k (index fin nodes) of
                      DelUnchanged   => DelUnchanged
                      DelNode child' => DelNode (Champ dMap nMap nd nn entries (replaceAt fin child' nodes))
                      DelEmpty       => removeEmptyNode b nd nn entries nodes fin
                      DelInline e    => inlineChild b nd nn entries nodes fin e
           else DelUnchanged
  where
    removeData : Bits32 -> (md, mn : Nat) -> Vect md (Name, v) -> Vect mn (CNode v) ->
                 Fin md -> DelRes v
    removeData _ (S Z) Z _ _ _ = DelEmpty
    removeData _ (S (S Z)) Z [x, y] _ FZ = DelInline y
    removeData _ (S (S Z)) Z [x, y] _ (FS _) = DelInline x
    removeData b (S md') mn es ns pos =
      DelNode (Champ (prim__xor_Bits32 dMap b) nMap md' mn (deleteAt pos es) ns)

    removeEmptyNode : Bits32 -> (md, mn : Nat) -> Vect md (Name, v) -> Vect mn (CNode v) ->
                      Fin mn -> DelRes v
    removeEmptyNode _ Z (S Z) _ _ _ = DelEmpty
    removeEmptyNode _ (S Z) (S Z) [entry] _ _ = DelInline entry
    removeEmptyNode b md (S mn') es ns pos =
      DelNode (Champ dMap (prim__xor_Bits32 nMap b) md mn' es (deleteAt pos ns))

    inlineChild : Bits32 -> (md, mn : Nat) -> Vect md (Name, v) -> Vect mn (CNode v) ->
                  Fin mn -> (Name, v) -> DelRes v
    inlineChild _ Z (S Z) _ _ _ entry = DelInline entry
    inlineChild b md (S mn') es ns pos entry =
      case rank (S md) dMap b of
        Nothing => DelUnchanged
        Just slot =>
          DelNode (Champ (dMap .|. b) (prim__xor_Bits32 nMap b) (S md) mn'
                         (insertAt slot entry es) (deleteAt pos ns))

cFoldl : (acc -> Name -> v -> acc) -> acc -> CNode v -> acc
cFoldl _ z EmptyN = z
cFoldl f z (Collide _ kvs) = foldl (\st, (k, v) => f st k v) z kvs
cFoldl f z (Champ _ _ _ _ entries nodes) =
  foldNodes nodes (foldl (\st, (k, v) => f st k v) z entries)
  where
    foldNodes : Vect n (CNode v) -> acc -> acc
    foldNodes [] st = st
    foldNodes (x :: xs) st = foldNodes xs (cFoldl f st x)

cToList : CNode v -> List (Name, v) -> List (Name, v)
cToList EmptyN acc = acc
cToList (Collide _ kvs) acc = kvs ++ acc
cToList (Champ _ _ _ _ entries nodes) acc = prepend entries (children nodes)
  where
    children : Vect n (CNode v) -> List (Name, v)
    children [] = acc
    children (x :: xs) = cToList x (children xs)

    prepend : Vect n (Name, v) -> List (Name, v) -> List (Name, v)
    prepend [] rest = rest
    prepend (x :: xs) rest = x :: prepend xs rest

cMap : (a -> b) -> CNode a -> CNode b
cMap _ EmptyN = EmptyN
cMap f (Collide h kvs) = Collide h (map (\(k, v) => (k, f v)) kvs)
cMap f (Champ dMap nMap nd nn entries nodes) =
  Champ dMap nMap nd nn (map (\(k, v) => (k, f v)) entries) (children nodes)
  where
    children : Vect n (CNode a) -> Vect n (CNode b)
    children [] = []
    children (x :: xs) = cMap f x :: children xs

export
data NameMap : Type -> Type where
  MkNM : CNode v -> NameMap v

export
empty : NameMap v
empty = MkNM EmptyN

export
singleton : Name -> v -> NameMap v
singleton k v =
  let h = hashName k in
  MkNM (Champ (bit32 (hashChunk h 0)) 0 1 0 [(k, v)] [])

export
null : NameMap v -> Bool
null (MkNM EmptyN) = True
null _ = False

export
lookup : Name -> NameMap v -> Maybe v
lookup k (MkNM root) = cLookup maxLevels 0 (hashName k) k root

||| Bind `k` to `v`, or to `f v old` where `k` is already bound to `old`.
export
insertWith : (v -> v -> v) -> Name -> v -> NameMap v -> NameMap v
insertWith f k v (MkNM root) = MkNM (cInsertWith maxLevels 0 f (hashName k) k v root)

export
insert : Name -> v -> NameMap v -> NameMap v
insert = insertWith const

export
insertFrom : List (Name, v) -> NameMap v -> NameMap v
insertFrom = flip $ foldl $ flip $ uncurry insert

export
delete : Name -> NameMap v -> NameMap v
delete k m@(MkNM root) = case cDelete maxLevels 0 (hashName k) k root of
  DelUnchanged      => m
  DelEmpty          => MkNM EmptyN
  DelInline (k', v') => singleton k' v'
  DelNode root'     => MkNM root'

export
fromList : List (Name, v) -> NameMap v
fromList l = foldl (flip (uncurry insert)) empty l

export
toList : NameMap v -> List (Name, v)
toList (MkNM root) = cToList root []

export
Show v => Show (NameMap v) where
  show (MkNM EmptyN) = "Empty NameMap"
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
  map _ (MkNM EmptyN) = MkNM EmptyN
  map f (MkNM root)   = MkNM (cMap f root)

||| Left fold over all entries in the map.
export
foldlWithKey : (acc -> Name -> v -> acc) -> acc -> NameMap v -> acc
foldlWithKey f z (MkNM root) = cFoldl f z root

export
foldlNames : (acc -> Name -> v -> acc) -> acc -> NameMap v -> acc
foldlNames = foldlWithKey

mergeWith : (v -> v -> v) -> NameMap v -> NameMap v -> NameMap v
mergeWith _ (MkNM EmptyN) y = y
mergeWith _ x (MkNM EmptyN) = x
mergeWith f x y = foldlWithKey (\acc, k, vy => insertWith (\newV, oldV => f oldV newV) k vy acc) x y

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
cMapMaybeM _ acc EmptyN = pure acc
cMapMaybeM test acc (Collide _ kvs) = loopList acc kvs
  where
    loopList : NameMap a -> List (Name, v) -> m (NameMap a)
    loopList st [] = pure st
    loopList st ((k, _) :: rest) = do
      Just a <- test k | Nothing => loopList st rest
      loopList (insert k a st) rest
cMapMaybeM test acc (Champ _ _ _ _ entries nodes) = do
  acc1 <- loopEntries entries acc
  loopNodes nodes acc1
  where
    loopEntries : Vect n (Name, v) -> NameMap a -> m (NameMap a)
    loopEntries [] st = pure st
    loopEntries ((k, _) :: es) st = do
      Just a <- test k | Nothing => loopEntries es st
      loopEntries es (insert k a st)

    loopNodes : Vect n (CNode v) -> NameMap a -> m (NameMap a)
    loopNodes [] st = pure st
    loopNodes (x :: xs) st = do
      st' <- cMapMaybeM test st x
      loopNodes xs st'

export
mapMaybeM : Monad m => (Name -> m (Maybe a)) -> NameMap v -> m (NameMap a)
mapMaybeM test (MkNM root) = cMapMaybeM test empty root
