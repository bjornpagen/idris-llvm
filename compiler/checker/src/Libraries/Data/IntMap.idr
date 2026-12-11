-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.IntMap

-- Ordered 32-way bitmap-compressed radix trie over signed Int keys.

import Array
import Data.Bits
import Data.Nat
import Data.So
import Linear.Notation

%default total

Key : Type
Key = Int

-- Maximum number of 5-bit branching levels for 64-bit keys:
-- shifts 60, 55, 50, 45, 40, 35, 30, 25, 20, 15, 10, 5, 0 (13 levels).
maxDepth : Nat
maxDepth = 13

-- Flip the sign bit so unsigned Bits64 order matches signed Int order.
%inline
uKey : Int -> Bits64
uKey k = prim__xor_Bits64 (cast k) 0x8000000000000000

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

-- The 5-bit chunk at `shift` (`shift` in {0, 5, ..., 60}).
%inline
chunk : Bits64 -> Bits8 -> Bits32
chunk uk shift = prim__and_Bits32 (cast (prim__shr_Bits64 uk (cast shift))) 31

-- The high bits strictly above `shift`'s 5-bit chunk (0 at `shift = 60`,
-- avoiding an invalid shift by 65).
%inline
prefixAt : Bits8 -> Bits64 -> Bits64
prefixAt shift uk =
  if shift >= 60
    then 0
    else prim__shr_Bits64 uk (cast shift + 5)

-- Highest 5-bit level `s` in {0, 5, ..., 60} where non-zero `d` has a set bit.
-- At most 4 unsigned comparisons, zero loops, zero division.
diffShift : Bits64 -> Bits8
diffShift d =
  if d < 0x0000000800000000
    then if d < 0x0000000000008000
           then if d < 0x0000000000000020 then 0
                else if d < 0x0000000000000400 then 5
                else 10
           else if d < 0x0000000002000000
                  then if d < 0x0000000000100000 then 15 else 20
                  else if d < 0x0000000040000000 then 25 else 30
    else if d < 0x0004000000000000
           then if d < 0x0000010000000000 then 35
                else if d < 0x0000200000000000 then 40
                else 45
           else if d < 0x0080000000000000 then 50
                else if d < 0x1000000000000000 then 55
                else 60

-- Erased arithmetic helpers: zero run-time cost.
0 notLtToLte : (a, b : Nat) -> So (not (a < b)) -> LTE b a
notLtToLte _     Z     _   = LTEZero
notLtToLte Z     (S _) prf = absurd prf
notLtToLte (S a) (S b) prf = LTESucc (notLtToLte a b prf)

0 posPlusRest : (pos, n : Nat) -> LTE pos n -> pos + minus n pos = n
posPlusRest pos n fits = trans (plusCommutative pos (minus n pos)) (plusMinusLte pos n fits)

-- Flat 1D vector helpers over `LArray`.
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

-- Remove element at `pos < S (S m)`, yielding length `S m >= 1`.
vecRemove : (m : Nat) -> Vector (S (S m)) a -> (pos : Nat) -> (0 _ : LT pos (S (S m))) -> Vector (S m) a
vecRemove m v pos ltPos =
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

-- Invariant: every `Branch` holds `n >= 2` children in ascending bit order
-- with `n == popCount32 mask`, and every child's keys share `prefixBits` at
-- `shift` and diverge at a strictly smaller `shift` (so max depth is 13).
private
data Node : Type -> Type where
  Leaf   : (uk : Bits64) -> (orig : Key) -> v -> Node v
  Branch : (prefixBits : Bits64) -> (shift : Bits8) -> (mask : Bits32) ->
           (n : Nat) -> (0 _ : LTE 2 n) -> Vector n (Node v) -> Node v

mkTwo : Bits64 -> Bits8 -> Bits32 -> Node v -> Bits32 -> Node v -> Node v
mkTwo pfx shift c1 n1 c2 n2 =
  let mask = bit32 c1 .|. bit32 c2
      pair = if c1 < c2 then vecPair n1 n2 else vecPair n2 n1
  in Branch pfx shift mask 2 (LTESucc (LTESucc LTEZero)) pair

nodeLookup : Nat -> Bits64 -> Node v -> Maybe v
nodeLookup _ uk (Leaf luk _ v) = if uk == luk then Just v else Nothing
nodeLookup Z _ (Branch {}) = Nothing
nodeLookup (S d) uk (Branch pfx shift mask n _ children) =
  if prefixAt shift uk /= pfx
    then Nothing
    else let b = bit32 (chunk uk shift) in
         if (mask .&. b) == 0
           then Nothing
           else case checkIndex n (popCount32 (mask .&. (b - 1))) of
                  Nothing  => Nothing
                  Just fin => nodeLookup d uk (index1 children fin)

-- Least entry in a non-empty subtree: always slot 0 down the left spine.
nodeLeast : Nat -> Node v -> Maybe (Key, v)
nodeLeast _ (Leaf _ orig v) = Just (orig, v)
nodeLeast Z (Branch {}) = Nothing
nodeLeast (S d) (Branch _ _ _ _ ge2 children) =
  nodeLeast d (index1 children (natToFinLT 0 {prf = lteSuccLeft ge2}))

-- Entry of the least key strictly greater than `uk`.
nodeLookupAbove : Nat -> Bits64 -> Node v -> Maybe (Key, v)
nodeLookupAbove _ uk (Leaf luk orig v) = if uk < luk then Just (orig, v) else Nothing
nodeLookupAbove Z _ (Branch {}) = Nothing
nodeLookupAbove (S d) uk (Branch pfx shift mask n ge2 children) =
  let kp = prefixAt shift uk in
  if kp < pfx
    then nodeLeast d (index1 children (natToFinLT 0 {prf = lteSuccLeft ge2}))
    else if kp > pfx
           then Nothing
           else let c   = chunk uk shift
                    b   = bit32 c
                    idx = popCount32 (mask .&. (b - 1)) in
                if (mask .&. b) /= 0
                  then case checkIndex n idx of
                         Nothing => Nothing
                         Just fin =>
                           case nodeLookupAbove d uk (index1 children fin) of
                             Just res => Just res
                             Nothing =>
                               case checkIndex n (S idx) of
                                 Nothing      => Nothing
                                 Just nextFin => nodeLeast d (index1 children nextFin)
                  else case checkIndex n idx of
                         Nothing      => Nothing
                         Just nextFin => nodeLeast d (index1 children nextFin)

nodeInsertWith : Nat -> (v -> v -> v) -> Bits64 -> Key -> v -> Node v -> Node v
nodeInsertWith _ f uk orig val leaf@(Leaf luk _ lv) =
  if uk == luk
    then Leaf uk orig (f val lv)
    else let s    = diffShift (prim__xor_Bits64 uk luk)
             pfx  = prefixAt s uk
             cNew = chunk uk s
             cOld = chunk luk s
         in mkTwo pfx s cNew (Leaf uk orig val) cOld leaf
nodeInsertWith Z _ _ _ _ node@(Branch {}) = node
nodeInsertWith (S d) f uk orig val node@(Branch pfx shift mask n ge2 children) =
  if prefixAt shift uk /= pfx
    then let rep  = if shift >= 60 then 0 else prim__shl_Bits64 pfx (cast shift + 5)
             s    = diffShift (prim__xor_Bits64 uk rep)
             nPfx = prefixAt s uk
             cNew = chunk uk s
             cOld = chunk rep s
         in mkTwo nPfx s cNew (Leaf uk orig val) cOld node
    else let c   = chunk uk shift
             b   = bit32 c
             idx = popCount32 (mask .&. (b - 1)) in
         if (mask .&. b) /= 0
           then case choose (idx < n) of
                  Left below =>
                    let fin    = natToFinLt idx @{below}
                        child' = nodeInsertWith d f uk orig val (index1 children fin)
                    in Branch pfx shift mask n ge2 (vecReplace n children fin child')
                  Right _ => node
           else case choose (n < idx) of
                  Right notGt =>
                    let 0 fits = notLtToLte n idx notGt
                        children' = vecInsert n children idx fits (Leaf uk orig val)
                    in Branch pfx shift (mask .|. b) (S n) (lteSuccRight ge2) children'
                  Left _ => node

private
data DelRes : Type -> Type where
  DelUnchanged : DelRes v
  DelEmpty     : DelRes v
  DelNode      : Node v -> DelRes v

nodeDelete : Nat -> Bits64 -> Node v -> DelRes v
nodeDelete _ uk (Leaf luk _ _) = if uk == luk then DelEmpty else DelUnchanged
nodeDelete Z _ (Branch {}) = DelUnchanged
nodeDelete (S d) uk (Branch pfx shift mask n ge2 children) =
  if prefixAt shift uk /= pfx
    then DelUnchanged
    else let b = bit32 (chunk uk shift) in
         if (mask .&. b) == 0
           then DelUnchanged
           else let idx = popCount32 (mask .&. (b - 1)) in
                case choose (idx < n) of
                  Right _ => DelUnchanged
                  Left below =>
                    let fin = natToFinLt idx @{below} in
                    case nodeDelete d uk (index1 children fin) of
                      DelUnchanged => DelUnchanged
                      DelNode child' =>
                        DelNode (Branch pfx shift mask n ge2 (vecReplace n children fin child'))
                      DelEmpty => removeChild n ge2 children idx (ltOpReflectsLT idx n below)
  where
    removeChild : (k : Nat) -> (0 _ : LTE 2 k) -> Vector k (Node v) ->
                  (pos : Nat) -> (0 _ : LT pos k) -> DelRes v
    removeChild (S (S Z)) _ cs pos _ =
      -- Collapsing a 2-child branch leaves one sibling, preserving `n >= 2`.
      if pos == 0
        then DelNode (index1 cs (FS FZ))
        else DelNode (index1 cs FZ)
    removeChild (S (S (S m))) _ cs pos ltPos =
      let cs' = vecRemove (S m) cs pos ltPos in
      DelNode (Branch pfx shift (prim__xor_Bits32 mask (bit32 (chunk uk shift)))
                      (S (S m)) (LTESucc (LTESucc LTEZero)) cs')

nodeToList : Nat -> Node v -> List (Key, v) -> List (Key, v)
nodeToList _ (Leaf _ orig v) acc = (orig, v) :: acc
nodeToList Z (Branch {}) acc = acc
nodeToList (S d) (Branch _ _ _ n _ children) acc = walkDown children n reflexive acc
  where
    walkDown : Vector n (Node v) -> (k : Nat) -> (0 _ : LTE k n) -> List (Key, v) -> List (Key, v)
    walkDown _ Z _ rest = rest
    walkDown cs (S j) fits rest =
      walkDown cs j (lteSuccLeft fits) (nodeToList d (index1 cs (natToFinLT j {prf = fits})) rest)

nodeFoldl : Nat -> (acc -> Key -> v -> acc) -> acc -> Node v -> acc
nodeFoldl _ f z (Leaf _ orig v) = f z orig v
nodeFoldl Z _ z (Branch {}) = z
nodeFoldl (S d) f z (Branch _ _ _ n _ children) = walkUp children 0 n reflexive z
  where
    walkUp : Vector n (Node v) -> (done, left : Nat) -> (0 _ : LTE (done + left) n) -> acc -> acc
    walkUp _ _ Z _ st = st
    walkUp cs done (S left) fits st =
      let 0 next = replace {p = \x => LTE x n} (sym (plusSuccRightSucc done left)) fits
          0 lt   = transitive (lteAddRight (S done)) next
          st'    = nodeFoldl d f st (index1 cs (natToFinLT done {prf = lt}))
      in walkUp cs (S done) left next st'

fillMapped : (a -> Maybe b) -> Vector n a -> (1 _ : LArray [<n] b) ->
             (done, left : Nat) -> (0 _ : done + left = n) -> !* (Maybe (Vector n b))
fillMapped _ _ dst _ Z _ =
  let MkBang v = LArray.freeze dst in MkBang (Just v)
fillMapped f src dst done (S left) eq =
  let 0 next = trans (plusSuccRightSucc done left) eq
      0 lt   = replace {p = LTE (S done)} next (lteAddRight (S done))
      idx    = natToFinLT done {prf = lt}
  in case f (index1 src idx) of
       Nothing => let MkBang _ = LArray.freeze dst in MkBang Nothing
       Just y  => fillMapped f src (LArray.write1 dst idx y) (S done) left next

vecMapMaybe : (a -> Maybe b) -> (n : Nat) -> (0 _ : LTE 2 n) -> Vector n a -> Maybe (Vector n b)
vecMapMaybe f (S (S m)) _ v = do
  b0 <- f (index1 v FZ)
  unrestricted $ LArray.withArray [<S (S m)] b0 $ \arr =>
    fillMapped f v arr 1 (S m) Refl

nodeMap : Nat -> (a -> b) -> Node a -> Maybe (Node b)
nodeMap _ f (Leaf uk orig v) = Just (Leaf uk orig (f v))
nodeMap Z _ (Branch {}) = Nothing
nodeMap (S d) f (Branch pfx shift mask n ge2 children) = do
  children' <- vecMapMaybe (nodeMap d f) n ge2 children
  Just (Branch pfx shift mask n ge2 children')

export
data IntMap : Type -> Type where
  Empty : IntMap v
  M     : Node v -> IntMap v

export
empty : IntMap v
empty = Empty

export
isEmpty : IntMap v -> Bool
isEmpty Empty = True
isEmpty _ = False

export
lookup : Int -> IntMap v -> Maybe v
lookup _ Empty = Nothing
lookup k (M t) = nodeLookup maxDepth (uKey k) t

||| The entry of the least key greater than `k`.
export
lookupAbove : Int -> IntMap v -> Maybe (Int, v)
lookupAbove _ Empty = Nothing
lookupAbove k (M t) = nodeLookupAbove maxDepth (uKey k) t

||| The entry of the least key.
export
leastEntry : IntMap v -> Maybe (Int, v)
leastEntry Empty = Nothing
leastEntry (M t) = nodeLeast maxDepth t

||| Bind `k` to `v`, or to `f v old` where `k` is already bound to `old`.
export
insertWith : (v -> v -> v) -> Int -> v -> IntMap v -> IntMap v
insertWith _ k v Empty = M (Leaf (uKey k) k v)
insertWith f k v (M t) = M (nodeInsertWith maxDepth f (uKey k) k v t)

export
insert : Int -> v -> IntMap v -> IntMap v
insert = insertWith const

export
singleton : Int -> v -> IntMap v
singleton k v = M (Leaf (uKey k) k v)

export
insertFrom : List (Int, v) -> IntMap v -> IntMap v
insertFrom = flip $ foldl $ flip $ uncurry insert

export
delete : Int -> IntMap v -> IntMap v
delete _ Empty = Empty
delete k m@(M t) = case nodeDelete maxDepth (uKey k) t of
  DelUnchanged => m
  DelEmpty     => Empty
  DelNode t'   => M t'

export
fromList : List (Int, v) -> IntMap v
fromList l = foldl (flip (uncurry insert)) empty l

export
toList : IntMap v -> List (Int, v)
toList Empty = []
toList (M t) = nodeToList maxDepth t []

||| Gets the Keys of the map.
export
keys : IntMap v -> List Int
keys = map fst . toList

||| Gets the values of the map. Could contain duplicates.
export
values : IntMap v -> List v
values = map snd . toList

||| Left fold over all entries in ascending key order.
export
foldlWithKey : (acc -> Int -> v -> acc) -> acc -> IntMap v -> acc
foldlWithKey _ z Empty = z
foldlWithKey f z (M t) = nodeFoldl maxDepth f z t

export
implementation Functor IntMap where
  map _ Empty = Empty
  map f (M t) = case nodeMap maxDepth f t of
    Just t' => M t'
    Nothing => Empty

||| Merge two maps. When encountering duplicate keys, using a function to combine the values.
||| Uses the ordering of the first map given.
export
mergeWith : (v -> v -> v) -> IntMap v -> IntMap v -> IntMap v
mergeWith _ Empty y = y
mergeWith _ x Empty = x
mergeWith f x y = foldlWithKey (\acc, k, vy => insertWith (\newV, oldV => f oldV newV) k vy acc) x y

||| Merge two maps using the Semigroup (and by extension, Monoid) operation.
||| Uses mergeWith internally, so the ordering of the left map is kept.
export
merge : Semigroup v => IntMap v -> IntMap v -> IntMap v
merge = mergeWith (<+>)

||| Left-biased merge, also keeps the ordering specified by the left map.
export
mergeLeft : IntMap v -> IntMap v -> IntMap v
mergeLeft = mergeWith const

export
Semigroup v => Semigroup (IntMap v) where
  (<+>) = merge

export
(Semigroup v) => Monoid (IntMap v) where
  neutral = empty
