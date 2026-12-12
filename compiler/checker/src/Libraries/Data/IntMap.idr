-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.IntMap

-- Ordered 32-way bitmap-compressed radix trie over signed Int keys.

import Data.Bits
import Data.Fin
import Data.So
import Data.Vect

%default total

Key : Type
Key = Int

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

-- Each branch has one child per set bit, in ascending bit order. Its two
-- required children make the leftmost descent total even after deletion.
private
data Node : Type -> Type where
  Leaf   : (uk : Bits64) -> (orig : Key) -> v -> Node v
  Branch : (prefixBits : Bits64) -> (shift : Bits8) -> (mask : Bits32) ->
           (extra : Nat) -> Vect (S (S extra)) (Node v) -> Node v

mkTwo : Bits64 -> Bits8 -> Bits32 -> Node v -> Bits32 -> Node v -> Node v
mkTwo pfx shift c1 n1 c2 n2 =
  let mask = bit32 c1 .|. bit32 c2
  in Branch pfx shift mask 0 (if c1 < c2 then [n1, n2] else [n2, n1])

%inline
rank : Bits32 -> Bits32 -> Nat
rank mask b = popCount32 (mask .&. (b - 1))

nodeLookup : Bits64 -> Node v -> Maybe v
nodeLookup uk (Leaf luk _ v) = if uk == luk then Just v else Nothing
nodeLookup uk (Branch pfx shift mask _ children) =
  let b = bit32 (chunk uk shift) in
  if prefixAt shift uk /= pfx || (mask .&. b) == 0
    then Nothing
    else seek (rank mask b) children
  where
    seek : Nat -> Vect n (Node v) -> Maybe v
    seek _ [] = Nothing
    seek Z (child :: _) = nodeLookup uk child
    seek (S i) (_ :: rest) = seek i rest

-- Least entry in a non-empty subtree: always slot 0 down the left spine.
nodeLeast : Node v -> (Key, v)
nodeLeast (Leaf _ orig v) = (orig, v)
nodeLeast (Branch _ _ _ _ (first :: _)) = nodeLeast first

-- Entry of the least key strictly greater than `uk`.
nodeLookupAbove : Bits64 -> Node v -> Maybe (Key, v)
nodeLookupAbove uk (Leaf luk orig v) = if uk < luk then Just (orig, v) else Nothing
nodeLookupAbove uk node@(Branch pfx shift mask _ children) =
  case compare (prefixAt shift uk) pfx of
    LT => Just (nodeLeast node)
    GT => Nothing
    EQ => seek (rank mask b) children
  where
    b : Bits32
    b = bit32 (chunk uk shift)

    -- A missing bit puts the next larger subtree at the insertion rank.
    seek : Nat -> Vect n (Node v) -> Maybe (Key, v)
    seek _ [] = Nothing
    seek (S i) (_ :: rest) = seek i rest
    seek Z (child :: rest) =
      if (mask .&. b) == 0
        then Just (nodeLeast child)
        else case nodeLookupAbove uk child of
               Just res => Just res
               Nothing => case rest of
                            [] => Nothing
                            next :: _ => Just (nodeLeast next)

nodeInsertWith : (v -> v -> v) -> Bits64 -> Key -> v -> Node v -> Node v
nodeInsertWith f uk orig val leaf@(Leaf luk _ lv) =
  if uk == luk
    then Leaf uk orig (f val lv)
    else let s    = diffShift (prim__xor_Bits64 uk luk)
             pfx  = prefixAt s uk
             cNew = chunk uk s
             cOld = chunk luk s
         in mkTwo pfx s cNew (Leaf uk orig val) cOld leaf
nodeInsertWith f uk orig val node@(Branch pfx shift mask extra children) =
  if prefixAt shift uk /= pfx
    then let rep  = if shift >= 60 then 0 else prim__shl_Bits64 pfx (cast shift + 5)
             s    = diffShift (prim__xor_Bits64 uk rep)
             nPfx = prefixAt s uk
             cNew = chunk uk s
             cOld = chunk rep s
         in mkTwo nPfx s cNew (Leaf uk orig val) cOld node
    else let b = bit32 (chunk uk shift)
             idx = rank mask b in
         if (mask .&. b) /= 0
           then Branch pfx shift mask extra (update idx children)
           else case choose (idx < S (S (S extra))) of
                  Left below => Branch pfx shift (mask .|. b) (S extra)
                                  (insertAt (natToFinLt idx @{below}) (Leaf uk orig val) children)
                  Right _ => node
  where
    update : Nat -> Vect n (Node v) -> Vect n (Node v)
    update _ [] = []
    update Z (child :: rest) = nodeInsertWith f uk orig val child :: rest
    update (S i) (child :: rest) = child :: update i rest

private
data DelRes : Type -> Type where
  DelUnchanged : DelRes v
  DelEmpty     : DelRes v
  DelNode      : Node v -> DelRes v

nodeDelete : Bits64 -> Node v -> DelRes v
nodeDelete uk (Leaf luk _ _) = if uk == luk then DelEmpty else DelUnchanged
nodeDelete uk (Branch pfx shift mask extra children) =
  let b = bit32 (chunk uk shift) in
  if prefixAt shift uk /= pfx || (mask .&. b) == 0
    then DelUnchanged
    else let idx = rank mask b in
         case choose (idx < S (S extra)) of
           Right _ => DelUnchanged
           Left below =>
             let fin = natToFinLt idx @{below} in
             case descend fin children of
               DelUnchanged => DelUnchanged
               DelNode child => DelNode (Branch pfx shift mask extra (replaceAt fin child children))
               DelEmpty => DelNode (removeChild extra (prim__xor_Bits32 mask b) (deleteAt fin children))
  where
    descend : Fin n -> Vect n (Node v) -> DelRes v
    descend FZ (child :: _) = nodeDelete uk child
    descend (FS i) (_ :: rest) = descend i rest

    -- A lone surviving child replaces its parent.
    removeChild : (m : Nat) -> Bits32 -> Vect (S m) (Node v) -> Node v
    removeChild Z _ [child] = child
    removeChild (S m) mask' cs = Branch pfx shift mask' m cs

nodeToList : Node v -> List (Key, v) -> List (Key, v)
nodeToList (Leaf _ orig v) acc = (orig, v) :: acc
nodeToList (Branch _ _ _ _ children) acc = walk children
  where
    walk : Vect n (Node v) -> List (Key, v)
    walk [] = acc
    walk (child :: rest) = nodeToList child (walk rest)

nodeFoldl : (acc -> Key -> v -> acc) -> acc -> Node v -> acc
nodeFoldl f z (Leaf _ orig v) = f z orig v
nodeFoldl f z (Branch _ _ _ _ children) = walk z children
  where
    walk : acc -> Vect n (Node v) -> acc
    walk st [] = st
    walk st (child :: rest) = walk (nodeFoldl f st child) rest

nodeMap : (a -> b) -> Node a -> Node b
nodeMap f (Leaf uk orig v) = Leaf uk orig (f v)
nodeMap f (Branch pfx shift mask extra children) =
  Branch pfx shift mask extra (walk children)
  where
    walk : Vect n (Node a) -> Vect n (Node b)
    walk [] = []
    walk (child :: rest) = nodeMap f child :: walk rest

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
lookup k (M t) = nodeLookup (uKey k) t

||| The entry of the least key greater than `k`.
export
lookupAbove : Int -> IntMap v -> Maybe (Int, v)
lookupAbove _ Empty = Nothing
lookupAbove k (M t) = nodeLookupAbove (uKey k) t

||| The entry of the least key.
export
leastEntry : IntMap v -> Maybe (Int, v)
leastEntry Empty = Nothing
leastEntry (M t) = Just (nodeLeast t)

||| Bind `k` to `v`, or to `f v old` where `k` is already bound to `old`.
export
insertWith : (v -> v -> v) -> Int -> v -> IntMap v -> IntMap v
insertWith _ k v Empty = M (Leaf (uKey k) k v)
insertWith f k v (M t) = M (nodeInsertWith f (uKey k) k v t)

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
delete k m@(M t) = case nodeDelete (uKey k) t of
  DelUnchanged => m
  DelEmpty     => Empty
  DelNode t'   => M t'

export
fromList : List (Int, v) -> IntMap v
fromList l = foldl (flip (uncurry insert)) empty l

export
toList : IntMap v -> List (Int, v)
toList Empty = []
toList (M t) = nodeToList t []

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
foldlWithKey f z (M t) = nodeFoldl f z t

export
implementation Functor IntMap where
  map _ Empty = Empty
  map f (M t) = M (nodeMap f t)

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
