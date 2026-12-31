-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.IntMap

-- Persistent big-endian binary PATRICIA trie over signed 64-bit Int keys.
--
-- Negative (< 0) and non-negative (>= 0) keys live in separate sub-tries so:
--   1. Signed order (`Neg < NonNeg`) holds by construction at the root, and
--      within each half two's-complement bit order equals signed `Int` order.
--   2. Every `Branch` has exactly two immutable children (`left` and `right`)
--      by construction — no bitmap/length convention, no `Vect` scan, no
--      partial index bounds check, and no mutable reference cycles.
--   3. Keys in `[-2^60, 2^60)` stay in Chez fixnums with zero bignum
--      allocations while still supporting the full 64-bit `Int` range
--      (`minBound .. maxBound`) without signed overflow.

%default total

Key : Type
Key = Int

-- Highest set bit (power of two in `{2^0 .. 2^62}`) of a positive `Int`
-- (branchless SWAR). Always invoked on `k1 `xor` k2` for distinct keys of the
-- same sign, so bit 63 is 0 and `d > 0`.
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

-- Bits of `k` strictly above the single positive bit `b` (`b in {2^0 .. 2^62}`).
-- `b + (b - 1)` never overflows even at `b = 2^62` (`2^63 - 1 = maxBound`),
-- and `xor (-1)` leaves bits strictly above `b` (for `b = 2^62`, bit 63 only,
-- which is constant across each sign half).
%inline
maskPrefix : Int -> Int -> Int
maskPrefix k b = prim__and_Int k (prim__xor_Int (b + (b - 1)) (-1))

-- True iff all bits strictly above `b = 2^m` (`0 <= m <= 62`) match `p`,
-- given `k` and `p` share their sign bit and `p` has bits `0..m` zeroed.
-- Equivalent to `maskPrefix k b == p` across the full signed 64-bit Int range.
%inline
matchPrefix : Int -> Int -> Int -> Bool
matchPrefix k p b = prim__shr_Int (prim__xor_Int k p) 1 < b

-- Non-empty same-sign binary PATRICIA node. Every `Branch` splits on
-- `branchBit = 2^m` (`0 <= m <= 62`) with `left` holding bit `m = 0` and
-- `right` holding bit `m = 1`; `prefixBits` holds the shared bits above `m`.
private
data Node : Type -> Type where
  Leaf   : (key : Key) -> v -> Node v
  Branch : (prefixBits : Int) -> (branchBit : Int) ->
           (left : Node v) -> (right : Node v) -> Node v

%inline
join : Int -> Node v -> Int -> Node v -> Node v
join p1 t1 p2 t2 =
  let b = highestBitPos (prim__xor_Int p1 p2)
      p = maskPrefix p1 b
  in if prim__and_Int p1 b == 0
       then Branch p b t1 t2
       else Branch p b t2 t1

nodeLookup : Key -> Node v -> Maybe v
nodeLookup k (Leaf lk v) = if k == lk then Just v else Nothing
nodeLookup k (Branch p b l r) =
  if matchPrefix k p b
    then if prim__and_Int k b == 0
           then nodeLookup k l
           else nodeLookup k r
    else Nothing

-- Least entry in a non-empty subtree: always down the left spine.
nodeLeast : Node v -> (Key, v)
nodeLeast (Leaf k v) = (k, v)
nodeLeast (Branch _ _ l _) = nodeLeast l

-- Entry of the least key from `k` on within one sign half.
nodeLookupFrom : Key -> Node v -> Maybe (Key, v)
nodeLookupFrom k (Leaf lk v) = if k <= lk then Just (lk, v) else Nothing
nodeLookupFrom k (Branch p b l r) =
  let mp = maskPrefix k b in
  if mp < p then Just (nodeLeast l)
  else if mp > p then Nothing
  else if prim__and_Int k b == 0
         then case nodeLookupFrom k l of
                Just res => Just res
                Nothing  => Just (nodeLeast r)
         else nodeLookupFrom k r

-- Insert only when `k` is absent (used by `mergeLeft` via `mergeWith const`).
nodeInsertWith : (v -> v -> v) -> Key -> v -> Node v -> Node v
nodeInsertWith f k val leaf@(Leaf lk lv) =
  if k == lk
    then Leaf k (f val lv)
    else join k (Leaf k val) lk leaf
nodeInsertWith f k val node@(Branch p b l r) =
  if matchPrefix k p b
    then if prim__and_Int k b == 0
           then Branch p b (nodeInsertWith f k val l) r
           else Branch p b l (nodeInsertWith f k val r)
    else join k (Leaf k val) p node

private
data DelRes : Type -> Type where
  DelUnchanged : DelRes v
  DelEmpty     : DelRes v
  DelNode      : Node v -> DelRes v

nodeDelete : Key -> Node v -> DelRes v
nodeDelete k (Leaf lk _) = if k == lk then DelEmpty else DelUnchanged
nodeDelete k (Branch p b l r) =
  if matchPrefix k p b
    then if prim__and_Int k b == 0
           then case nodeDelete k l of
                  DelUnchanged => DelUnchanged
                  DelEmpty     => DelNode r
                  DelNode l'   => DelNode (Branch p b l' r)
           else case nodeDelete k r of
                  DelUnchanged => DelUnchanged
                  DelEmpty     => DelNode l
                  DelNode r'   => DelNode (Branch p b l r')
    else DelUnchanged

nodeToList : Node v -> List (Key, v) -> List (Key, v)
nodeToList (Leaf k v) acc = (k, v) :: acc
nodeToList (Branch _ _ l r) acc = nodeToList l (nodeToList r acc)

nodeKeys : Node v -> List Key -> List Key
nodeKeys (Leaf k _) acc = k :: acc
nodeKeys (Branch _ _ l r) acc = nodeKeys l (nodeKeys r acc)

nodeValues : Node v -> List v -> List v
nodeValues (Leaf _ v) acc = v :: acc
nodeValues (Branch _ _ l r) acc = nodeValues l (nodeValues r acc)

nodeMap : (a -> b) -> Node a -> Node b
nodeMap f (Leaf k v) = Leaf k (f v)
nodeMap f (Branch p b l r) = Branch p b (nodeMap f l) (nodeMap f r)

-- Unified merge for two same-sign tries, skipping disjoint subtrees in O(1).
nodeMergeWith : (v -> v -> v) -> Node v -> Node v -> Node v
nodeMergeWith f (Leaf k1 v1) t2 = nodeInsertWith f k1 v1 t2
nodeMergeWith f t1 (Leaf k2 v2) = nodeInsertWith (\newV, oldV => f oldV newV) k2 v2 t1
nodeMergeWith f t1@(Branch p1 b1 l1 r1) t2@(Branch p2 b2 l2 r2) =
  if b1 == b2 && p1 == p2
    then Branch p1 b1 (nodeMergeWith f l1 l2) (nodeMergeWith f r1 r2)
    else if b1 > b2 && matchPrefix p2 p1 b1
           then if prim__and_Int p2 b1 == 0
                  then Branch p1 b1 (nodeMergeWith f l1 t2) r1
                  else Branch p1 b1 l1 (nodeMergeWith f r1 t2)
           else if b2 > b1 && matchPrefix p1 p2 b2
                  then if prim__and_Int p1 b2 == 0
                         then Branch p2 b2 (nodeMergeWith f t1 l2) r2
                         else Branch p2 b2 l2 (nodeMergeWith f t1 r2)
                  else join p1 t1 p2 t2

||| A type whose values are `Int`s, though only the module that made it may see
||| that. Two such types cannot share a map, and neither costs anything.
public export
data IntKey : Type -> Type where
  IsInt : IntKey Int

export
data KeyMap : (0 key : Type) -> Type -> Type where
  Empty  : KeyMap k v
  Neg    : Node v -> KeyMap k v
  NonNeg : Node v -> KeyMap k v
  Both   : (neg : Node v) -> (nonNeg : Node v) -> KeyMap k v

public export
IntMap : Type -> Type
IntMap = KeyMap Int

export
empty : KeyMap k v
empty = Empty

export
isEmpty : KeyMap k v -> Bool
isEmpty Empty = True
isEmpty _ = False

export
lookup : (0 _ : IntKey k) => k -> KeyMap k v -> Maybe v
lookup @{IsInt} _ Empty = Nothing
lookup @{IsInt} k (Neg n) = if k < 0 then nodeLookup k n else Nothing
lookup @{IsInt} k (NonNeg p) = if k < 0 then Nothing else nodeLookup k p
lookup @{IsInt} k (Both n p) = if k < 0 then nodeLookup k n else nodeLookup k p

||| The entry of the least key from `k` on.
export
lookupFrom : (0 _ : IntKey k) => k -> KeyMap k v -> Maybe (k, v)
lookupFrom @{IsInt} _ Empty = Nothing
lookupFrom @{IsInt} k (Neg n) = if k < 0 then nodeLookupFrom k n else Nothing
lookupFrom @{IsInt} k (NonNeg p) = if k < 0 then Just (nodeLeast p) else nodeLookupFrom k p
lookupFrom @{IsInt} k (Both n p) =
  if k < 0
    then case nodeLookupFrom k n of
           Just res => Just res
           Nothing  => Just (nodeLeast p)
    else nodeLookupFrom k p

||| Bind `k` to `v`, or to `f v old` where `k` is already bound to `old`.
export
insertWith : (0 _ : IntKey k) => (v -> v -> v) -> k -> v -> KeyMap k v -> KeyMap k v
insertWith @{IsInt} _ k v Empty = if k < 0 then Neg (Leaf k v) else NonNeg (Leaf k v)
insertWith @{IsInt} f k v (Neg n) = if k < 0 then Neg (nodeInsertWith f k v n) else Both n (Leaf k v)
insertWith @{IsInt} f k v (NonNeg p) = if k < 0 then Both (Leaf k v) p else NonNeg (nodeInsertWith f k v p)
insertWith @{IsInt} f k v (Both n p) =
  if k < 0
    then Both (nodeInsertWith f k v n) p
    else Both n (nodeInsertWith f k v p)

export
insert : (0 _ : IntKey k) => k -> v -> KeyMap k v -> KeyMap k v
insert = insertWith const

export
singleton : (0 _ : IntKey k) => k -> v -> KeyMap k v
singleton @{IsInt} k v = if k < 0 then Neg (Leaf k v) else NonNeg (Leaf k v)

export
delete : (0 _ : IntKey k) => k -> KeyMap k v -> KeyMap k v
delete @{IsInt} _ Empty = Empty
delete @{IsInt} k m@(Neg n) =
  if k >= 0 then m
  else case nodeDelete k n of
         DelUnchanged => m
         DelEmpty     => Empty
         DelNode n'   => Neg n'
delete @{IsInt} k m@(NonNeg p) =
  if k < 0 then m
  else case nodeDelete k p of
         DelUnchanged => m
         DelEmpty     => Empty
         DelNode p'   => NonNeg p'
delete @{IsInt} k m@(Both n p) =
  if k < 0
    then case nodeDelete k n of
           DelUnchanged => m
           DelEmpty     => NonNeg p
           DelNode n'   => Both n' p
    else case nodeDelete k p of
           DelUnchanged => m
           DelEmpty     => Neg n
           DelNode p'   => Both n p'

export
fromList : (0 _ : IntKey k) => List (k, v) -> KeyMap k v
fromList = foldl (\m, (k, v) => insert k v m) empty

export
toList : (0 _ : IntKey k) => KeyMap k v -> List (k, v)
toList @{IsInt} Empty = []
toList @{IsInt} (Neg n) = nodeToList n []
toList @{IsInt} (NonNeg p) = nodeToList p []
toList @{IsInt} (Both n p) = nodeToList n (nodeToList p [])

||| Gets the Keys of the map.
export
keys : (0 _ : IntKey k) => KeyMap k v -> List k
keys @{IsInt} Empty = []
keys @{IsInt} (Neg n) = nodeKeys n []
keys @{IsInt} (NonNeg p) = nodeKeys p []
keys @{IsInt} (Both n p) = nodeKeys n (nodeKeys p [])

||| Gets the values of the map. Could contain duplicates.
export
values : KeyMap k v -> List v
values Empty = []
values (Neg n) = nodeValues n []
values (NonNeg p) = nodeValues p []
values (Both n p) = nodeValues n (nodeValues p [])

export
implementation Functor (KeyMap k) where
  map _ Empty = Empty
  map f (Neg n) = Neg (nodeMap f n)
  map f (NonNeg p) = NonNeg (nodeMap f p)
  map f (Both n p) = Both (nodeMap f n) (nodeMap f p)

||| Merge two maps. When encountering duplicate keys, using a function to combine the values.
||| Uses the ordering of the first map given.
export
mergeWith : (v -> v -> v) -> KeyMap k v -> KeyMap k v -> KeyMap k v
mergeWith _ Empty y = y
mergeWith _ x Empty = x
mergeWith f (Neg n1) (Neg n2) = Neg (nodeMergeWith f n1 n2)
mergeWith _ (Neg n1) (NonNeg p2) = Both n1 p2
mergeWith f (Neg n1) (Both n2 p2) = Both (nodeMergeWith f n1 n2) p2
mergeWith _ (NonNeg p1) (Neg n2) = Both n2 p1
mergeWith f (NonNeg p1) (NonNeg p2) = NonNeg (nodeMergeWith f p1 p2)
mergeWith f (NonNeg p1) (Both n2 p2) = Both n2 (nodeMergeWith f p1 p2)
mergeWith f (Both n1 p1) (Neg n2) = Both (nodeMergeWith f n1 n2) p1
mergeWith f (Both n1 p1) (NonNeg p2) = Both n1 (nodeMergeWith f p1 p2)
mergeWith f (Both n1 p1) (Both n2 p2) = Both (nodeMergeWith f n1 n2) (nodeMergeWith f p1 p2)

||| Left-biased merge, also keeps the ordering specified by the left map.
export
mergeLeft : KeyMap k v -> KeyMap k v -> KeyMap k v
mergeLeft = mergeWith const
