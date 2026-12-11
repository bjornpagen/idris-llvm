-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.NameMap

-- Steindorfer & Vinju CHAMP 32-way bitmap-compressed hash trie over Name.

import Array
import Core.Name
import Data.Bits
import Data.Nat
import Data.So
import Linear.Notation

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

-- Erased arithmetic helpers: zero run-time cost.
0 notLtToLte : (a, b : Nat) -> So (not (a < b)) -> LTE b a
notLtToLte _     Z     _   = LTEZero
notLtToLte Z     (S _) prf = absurd prf
notLtToLte (S a) (S b) prf = LTESucc (notLtToLte a b prf)

0 posPlusRest : (pos, n : Nat) -> LTE pos n -> pos + minus n pos = n
posPlusRest pos n fits = trans (plusCommutative pos (minus n pos)) (plusMinusLte pos n fits)

-- Flat 1D vector helpers over `LArray`.
emptyVec : Vector 0 a
emptyVec = Array.fromList []

vecSingle : a -> Vector 1 a
vecSingle x = unrestricted $ LArray.withArray [<1] x LArray.freeze

vecPair : a -> a -> Vector 2 a
vecPair x y = unrestricted $ LArray.withArray [<2] x $ \arr =>
  LArray.freeze (LArray.write1 arr (FS FZ) y)

copyRange : Vector m a -> (si : Nat) -> (1 _ : LArray [<n] a) -> (di, left : Nat) ->
            (0 _ : LTE (si + left) m) -> (0 _ : LTE (di + left) n) -> LArray [<n] a
copyRange _ _ dst _ Z _ _ = dst
copyRange src si dst di (S left) fm fn =
  let 0 nextM = replace {p = \x => LTE x m} (sym (plusSuccRightSucc si left)) fm
      0 nextN = replace {p = \x => LTE x n} (sym (plusSuccRightSucc di left)) fn
      0 ltM   = transitive (lteAddRight (S si)) nextM
      0 ltN   = transitive (lteAddRight (S di)) nextN
      x       = index1 src (natToFinLT si {prf = ltM})
  in copyRange src (S si) (LArray.write1 dst (natToFinLT di {prf = ltN}) x) (S di) left nextM nextN

vecReplace : (n : Nat) -> Vector n a -> Fin n -> a -> Vector n a
vecReplace n v idx val = unrestricted $ LArray.withArray [<n] val $ \arr =>
  LArray.freeze (LArray.write1 (copyRange v 0 arr 0 n reflexive reflexive) idx val)

vecInsert : (n : Nat) -> Vector n a -> (pos : Nat) -> (0 _ : LTE pos n) -> a -> Vector (S n) a
vecInsert n v pos fits val =
  let 0 eqRest  : (pos + minus n pos = n) = posPlusRest pos n fits
      0 fitsSrc : LTE (pos + minus n pos) n
                = replace {p = \x => LTE x n} (sym eqRest) reflexive
      0 fitsDst : LTE (S pos + minus n pos) (S n)
                = LTESucc fitsSrc
  in unrestricted $ LArray.withArray [<S n] val $ \arr =>
       let arr1 = copyRange v 0 arr 0 pos fits (lteSuccRight fits)
           arr2 = copyRange v pos arr1 (S pos) (minus n pos) fitsSrc fitsDst
       in LArray.freeze arr2

vecRemove : (n : Nat) -> Vector (S n) a -> (pos : Nat) -> (0 _ : LT pos (S n)) -> Vector n a
vecRemove Z _ _ _ = emptyVec
vecRemove (S m) v pos ltPos =
  let 0 lePos   : LTE pos (S m) = fromLteSucc ltPos
      0 eqRest  : (pos + minus (S m) pos = S m) = posPlusRest pos (S m) lePos
      0 fitsDst : LTE (pos + minus (S m) pos) (S m)
                = replace {p = \x => LTE x (S m)} (sym eqRest) reflexive
      0 fitsSrc : LTE (S pos + minus (S m) pos) (S (S m))
                = LTESucc fitsDst
  in unrestricted $ LArray.withArray [<S m] (index1 v FZ) $ \arr =>
       let arr1 = copyRange v 0 arr 0 pos (lteSuccRight lePos) lePos
           arr2 = copyRange v (S pos) arr1 pos (minus (S m) pos) fitsSrc fitsDst
       in LArray.freeze arr2

vecMap : (a -> b) -> (n : Nat) -> Vector n a -> Vector n b
vecMap _ Z _ = emptyVec
vecMap f (S m) v = unrestricted $ LArray.withArray [<S m] (f (index1 v FZ)) $ \arr =>
    LArray.freeze (go arr 1 m Refl)
  where
    go : (1 _ : LArray [<S m] b) -> (done, left : Nat) -> (0 _ : done + left = S m) -> LArray [<S m] b
    go arr _ Z _ = arr
    go arr done (S left) eq =
      let 0 next = trans (plusSuccRightSucc done left) eq
          0 lt   = replace {p = LTE (S done)} next (lteAddRight (S done))
          idx    = natToFinLT done {prf = lt}
      in go (LArray.write1 arr idx (f (index1 v idx))) (S done) left next

-- CHAMP node: `dataMap` and `nodeMap` are disjoint bitmaps with
-- `nd == popCount32 dataMap` and `nn == popCount32 nodeMap`.
-- Every non-root `Champ` carries at least 2 entries in total (never `nd == 1, nn == 0`);
-- `Collide` holds >= 2 distinct keys sharing an identical 64-bit hash at `fuel = Z`.
private
data CNode : Type -> Type where
  EmptyN  : CNode v
  Champ   : (dataMap : Bits32) -> (nodeMap : Bits32) ->
            (nd : Nat) -> (nn : Nat) ->
            Vector nd (Name, v) -> Vector nn (CNode v) -> CNode v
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
       then Champ 0 b1 0 1 emptyVec (vecSingle (mergeTwo fuel' (shift + 5) h1 e1 h2 e2))
       else let pair = if c1 < c2 then vecPair e1 e2 else vecPair e2 e1
            in Champ (b1 .|. b2) 0 2 0 pair emptyVec

cLookup : Nat -> Bits8 -> Bits64 -> Name -> CNode v -> Maybe v
cLookup _ _ _ _ EmptyN = Nothing
cLookup _ _ h k (Collide ch kvs) = if h == ch then listLookup k kvs else Nothing
cLookup Z _ _ _ (Champ {}) = Nothing
cLookup (S fuel') shift h k (Champ dMap nMap nd nn entries nodes) =
  let b = bit32 (hashChunk h shift) in
  if (dMap .&. b) /= 0
    then case checkIndex nd (popCount32 (dMap .&. (b - 1))) of
           Nothing => Nothing
           Just fin =>
             let (k', v') = index1 entries fin in
             if k == k' then Just v' else Nothing
    else if (nMap .&. b) /= 0
           then case checkIndex nn (popCount32 (nMap .&. (b - 1))) of
                  Nothing  => Nothing
                  Just fin => cLookup fuel' (shift + 5) h k (index1 nodes fin)
           else Nothing

cInsertWith : Nat -> Bits8 -> (v -> v -> v) -> Bits64 -> Name -> v -> CNode v -> CNode v
cInsertWith _ shift _ h k val EmptyN =
  Champ (bit32 (hashChunk h shift)) 0 1 0 (vecSingle (k, val)) emptyVec
cInsertWith _ _ f h k val node@(Collide ch kvs) =
  if h == ch then Collide ch (listInsertWith f k val kvs) else node
cInsertWith Z _ _ _ _ _ node@(Champ {}) = node
cInsertWith (S fuel') shift f h k val node@(Champ dMap nMap nd nn entries nodes) =
  let b = bit32 (hashChunk h shift) in
  if (dMap .&. b) /= 0
    then let idx = popCount32 (dMap .&. (b - 1)) in
         case choose (idx < nd) of
           Right _ => node
           Left below =>
             let fin      = natToFinLt idx @{below}
                 (k', v') = index1 entries fin
             in if k == k'
                  then Champ dMap nMap nd nn (vecReplace nd entries fin (k, f val v')) nodes
                  else promote nd entries idx (ltOpReflectsLT idx nd below) (k', v')
    else if (nMap .&. b) /= 0
           then let nIdx = popCount32 (nMap .&. (b - 1)) in
                case choose (nIdx < nn) of
                  Right _ => node
                  Left below =>
                    let fin    = natToFinLt nIdx @{below}
                        child' = cInsertWith fuel' (shift + 5) f h k val (index1 nodes fin)
                    in Champ dMap nMap nd nn entries (vecReplace nn nodes fin child')
           else let dIdx = popCount32 (dMap .&. (b - 1)) in
                case choose (nd < dIdx) of
                  Left _ => node
                  Right notGt =>
                    let entries' = vecInsert nd entries dIdx (notLtToLte nd dIdx notGt) (k, val) in
                    Champ (dMap .|. b) nMap (S nd) nn entries' nodes
  where
    promote : (m : Nat) -> Vector m (Name, v) -> (pos : Nat) -> (0 _ : LT pos m) -> (Name, v) -> CNode v
    promote (S m') es pos lt oldEntry =
      let b    = bit32 (hashChunk h shift)
          nIdx = popCount32 (nMap .&. (b - 1))
      in case choose (nn < nIdx) of
           Left _ => node
           Right notGt =>
             let sub      = mergeTwo fuel' (shift + 5) (hashName (fst oldEntry)) oldEntry h (k, val)
                 entries' = vecRemove m' es pos lt
                 nodes'   = vecInsert nn nodes nIdx (notLtToLte nn nIdx notGt) sub
             in Champ (prim__xor_Bits32 dMap b) (nMap .|. b) m' (S nn) entries' nodes'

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
    then let idx = popCount32 (dMap .&. (b - 1)) in
         case choose (idx < nd) of
           Right _ => DelUnchanged
           Left below =>
             let fin      = natToFinLt idx @{below}
                 (k', _)  = index1 entries fin
             in if k /= k'
                  then DelUnchanged
                  else removeData b nd nn entries nodes idx (ltOpReflectsLT idx nd below)
    else if (nMap .&. b) /= 0
           then let nIdx = popCount32 (nMap .&. (b - 1)) in
                case choose (nIdx < nn) of
                  Right _ => DelUnchanged
                  Left below =>
                    let fin = natToFinLt nIdx @{below} in
                    case cDelete fuel' (shift + 5) h k (index1 nodes fin) of
                      DelUnchanged   => DelUnchanged
                      DelNode child' => DelNode (Champ dMap nMap nd nn entries (vecReplace nn nodes fin child'))
                      DelEmpty       => removeEmptyNode b nd nn entries nodes nIdx (ltOpReflectsLT nIdx nn below)
                      DelInline e    => inlineChild b nd nn entries nodes nIdx (ltOpReflectsLT nIdx nn below) e
           else DelUnchanged
  where
    removeData : Bits32 -> (md, mn : Nat) -> Vector md (Name, v) -> Vector mn (CNode v) ->
                 (pos : Nat) -> (0 _ : LT pos md) -> DelRes v
    removeData _ (S Z) Z _ _ _ _ = DelEmpty
    removeData _ (S (S Z)) Z es _ pos _ =
      if pos == 0 then DelInline (index1 es (FS FZ)) else DelInline (index1 es FZ)
    removeData b (S md') mn es ns pos lt =
      DelNode (Champ (prim__xor_Bits32 dMap b) nMap md' mn (vecRemove md' es pos lt) ns)

    removeEmptyNode : Bits32 -> (md, mn : Nat) -> Vector md (Name, v) -> Vector mn (CNode v) ->
                      (pos : Nat) -> (0 _ : LT pos mn) -> DelRes v
    removeEmptyNode _ Z (S Z) _ _ _ _ = DelEmpty
    removeEmptyNode _ (S Z) (S Z) es _ _ _ = DelInline (index1 es FZ)
    removeEmptyNode b md (S mn') es ns pos lt =
      DelNode (Champ dMap (prim__xor_Bits32 nMap b) md mn' es (vecRemove mn' ns pos lt))

    inlineChild : Bits32 -> (md, mn : Nat) -> Vector md (Name, v) -> Vector mn (CNode v) ->
                  (pos : Nat) -> (0 _ : LT pos mn) -> (Name, v) -> DelRes v
    inlineChild _ Z (S Z) _ _ _ _ entry = DelInline entry
    inlineChild b md (S mn') es ns pos lt entry =
      let dIdx = popCount32 (dMap .&. (b - 1)) in
      case choose (md < dIdx) of
        Left _ => DelUnchanged
        Right notGt =>
          let es' = vecInsert md es dIdx (notLtToLte md dIdx notGt) entry
              ns' = vecRemove mn' ns pos lt
          in DelNode (Champ (dMap .|. b) (prim__xor_Bits32 nMap b) (S md) mn' es' ns')

cFoldl : Nat -> (acc -> Name -> v -> acc) -> acc -> CNode v -> acc
cFoldl _ _ z EmptyN = z
cFoldl _ f z (Collide _ kvs) = foldl (\st, (k, v) => f st k v) z kvs
cFoldl Z _ z (Champ {}) = z
cFoldl (S fuel') f z (Champ _ _ nd nn entries nodes) =
  let z1 = foldEntries entries 0 nd reflexive z in
  foldNodes nodes 0 nn reflexive z1
  where
    foldEntries : Vector nd (Name, v) -> (done, left : Nat) -> (0 _ : LTE (done + left) nd) -> acc -> acc
    foldEntries _ _ Z _ st = st
    foldEntries es done (S left) fits st =
      let 0 next   = replace {p = \x => LTE x nd} (sym (plusSuccRightSucc done left)) fits
          0 lt     = transitive (lteAddRight (S done)) next
          (k, val) = index1 es (natToFinLT done {prf = lt})
      in foldEntries es (S done) left next (f st k val)

    foldNodes : Vector nn (CNode v) -> (done, left : Nat) -> (0 _ : LTE (done + left) nn) -> acc -> acc
    foldNodes _ _ Z _ st = st
    foldNodes ns done (S left) fits st =
      let 0 next = replace {p = \x => LTE x nn} (sym (plusSuccRightSucc done left)) fits
          0 lt   = transitive (lteAddRight (S done)) next
          st'    = cFoldl fuel' f st (index1 ns (natToFinLT done {prf = lt}))
      in foldNodes ns (S done) left next st'

cToList : Nat -> CNode v -> List (Name, v) -> List (Name, v)
cToList _ EmptyN acc = acc
cToList _ (Collide _ kvs) acc = kvs ++ acc
cToList Z (Champ {}) acc = acc
cToList (S fuel') (Champ _ _ nd nn entries nodes) acc =
  let acc1 = nodesDown nodes nn reflexive acc in
  entriesDown entries nd reflexive acc1
  where
    nodesDown : Vector nn (CNode v) -> (k : Nat) -> (0 _ : LTE k nn) -> List (Name, v) -> List (Name, v)
    nodesDown _ Z _ rest = rest
    nodesDown ns (S j) fits rest =
      nodesDown ns j (lteSuccLeft fits) (cToList fuel' (index1 ns (natToFinLT j {prf = fits})) rest)

    entriesDown : Vector nd (Name, v) -> (k : Nat) -> (0 _ : LTE k nd) -> List (Name, v) -> List (Name, v)
    entriesDown _ Z _ rest = rest
    entriesDown es (S j) fits rest =
      entriesDown es j (lteSuccLeft fits) (index1 es (natToFinLT j {prf = fits}) :: rest)

cMap : Nat -> (a -> b) -> CNode a -> CNode b
cMap _ _ EmptyN = EmptyN
cMap _ f (Collide h kvs) = Collide h (map (\(k, v) => (k, f v)) kvs)
cMap Z _ (Champ {}) = EmptyN
cMap (S fuel') f (Champ dMap nMap nd nn entries nodes) =
  Champ dMap nMap nd nn (vecMap (\(k, v) => (k, f v)) nd entries) (vecMap (cMap fuel' f) nn nodes)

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
  MkNM (Champ (bit32 (hashChunk h 0)) 0 1 0 (vecSingle (k, v)) emptyVec)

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
toList (MkNM root) = cToList maxLevels root []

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
  map f (MkNM root)   = MkNM (cMap maxLevels f root)

||| Left fold over all entries in the map.
export
foldlWithKey : (acc -> Name -> v -> acc) -> acc -> NameMap v -> acc
foldlWithKey f z (MkNM root) = cFoldl maxLevels f z root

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

cMapMaybeM : Monad m => Nat -> (Name -> m (Maybe a)) -> NameMap a -> CNode v -> m (NameMap a)
cMapMaybeM _ _ acc EmptyN = pure acc
cMapMaybeM _ test acc (Collide _ kvs) = loopList acc kvs
  where
    loopList : NameMap a -> List (Name, v) -> m (NameMap a)
    loopList st [] = pure st
    loopList st ((k, _) :: rest) = do
      Just a <- test k | Nothing => loopList st rest
      loopList (insert k a st) rest
cMapMaybeM Z _ acc (Champ {}) = pure acc
cMapMaybeM (S fuel') test acc (Champ _ _ nd nn entries nodes) = do
  acc1 <- loopEntries entries 0 nd reflexive acc
  loopNodes nodes 0 nn reflexive acc1
  where
    loopEntries : Vector nd (Name, v) -> (done, left : Nat) -> (0 _ : LTE (done + left) nd) ->
                  NameMap a -> m (NameMap a)
    loopEntries _ _ Z _ st = pure st
    loopEntries es done (S left) fits st = do
      let 0 next = replace {p = \x => LTE x nd} (sym (plusSuccRightSucc done left)) fits
          0 lt   = transitive (lteAddRight (S done)) next
          (k, _) = index1 es (natToFinLT done {prf = lt})
      Just a <- test k | Nothing => loopEntries es (S done) left next st
      loopEntries es (S done) left next (insert k a st)

    loopNodes : Vector nn (CNode v) -> (done, left : Nat) -> (0 _ : LTE (done + left) nn) ->
                NameMap a -> m (NameMap a)
    loopNodes _ _ Z _ st = pure st
    loopNodes ns done (S left) fits st = do
      let 0 next = replace {p = \x => LTE x nn} (sym (plusSuccRightSucc done left)) fits
          0 lt   = transitive (lteAddRight (S done)) next
      st' <- cMapMaybeM fuel' test st (index1 ns (natToFinLT done {prf = lt}))
      loopNodes ns (S done) left next st'

export
mapMaybeM : Monad m => (Name -> m (Maybe a)) -> NameMap v -> m (NameMap a)
mapMaybeM test (MkNM root) = cMapMaybeM maxLevels test empty root
