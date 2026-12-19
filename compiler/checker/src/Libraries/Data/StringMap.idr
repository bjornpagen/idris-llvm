-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.StringMap

-- Hand specialised map, for efficiency...

%default total

Key : Type
Key = String

-- The tree and the map are public so that a structure holding maps of
-- itself (a trie's children) can recurse through them structurally: a fold
-- that hid them would hand each child to a function, where Idris no longer
-- sees that it is smaller than the structure holding it.
public export
data Tree : Nat -> Type -> Type where
  Leaf : String -> v -> Tree Z v
  Branch2 : Tree n v -> String -> Tree n v -> Tree (S n) v
  Branch3 : Tree n v -> String -> Tree n v -> String -> Tree n v -> Tree (S n) v

branch4 :
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v ->
  Tree (S (S n)) v
branch4 a b c d e f g =
  Branch2 (Branch2 a b c) d (Branch2 e f g)

branch5 :
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v ->
  Tree (S (S n)) v
branch5 a b c d e f g h i =
  Branch2 (Branch2 a b c) d (Branch3 e f g h i)

branch6 :
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v ->
  Tree (S (S n)) v
branch6 a b c d e f g h i j k =
  Branch3 (Branch2 a b c) d (Branch2 e f g) h (Branch2 i j k)

branch7 :
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v -> Key ->
  Tree n v ->
  Tree (S (S n)) v
branch7 a b c d e f g h i j k l m =
  Branch3 (Branch3 a b c d e) f (Branch2 g h i) j (Branch2 k l m)

merge1 : Tree n v -> Key -> Tree (S n) v -> Key -> Tree (S n) v -> Tree (S (S n)) v
merge1 a b (Branch2 c d e) f (Branch2 g h i) = branch5 a b c d e f g h i
merge1 a b (Branch2 c d e) f (Branch3 g h i j k) = branch6 a b c d e f g h i j k
merge1 a b (Branch3 c d e f g) h (Branch2 i j k) = branch6 a b c d e f g h i j k
merge1 a b (Branch3 c d e f g) h (Branch3 i j k l m) = branch7 a b c d e f g h i j k l m

merge2 : Tree (S n) v -> Key -> Tree n v -> Key -> Tree (S n) v -> Tree (S (S n)) v
merge2 (Branch2 a b c) d e f (Branch2 g h i) = branch5 a b c d e f g h i
merge2 (Branch2 a b c) d e f (Branch3 g h i j k) = branch6 a b c d e f g h i j k
merge2 (Branch3 a b c d e) f g h (Branch2 i j k) = branch6 a b c d e f g h i j k
merge2 (Branch3 a b c d e) f g h (Branch3 i j k l m) = branch7 a b c d e f g h i j k l m

merge3 : Tree (S n) v -> Key -> Tree (S n) v -> Key -> Tree n v -> Tree (S (S n)) v
merge3 (Branch2 a b c) d (Branch2 e f g) h i = branch5 a b c d e f g h i
merge3 (Branch2 a b c) d (Branch3 e f g h i) j k = branch6 a b c d e f g h i j k
merge3 (Branch3 a b c d e) f (Branch2 g h i) j k = branch6 a b c d e f g h i j k
merge3 (Branch3 a b c d e) f (Branch3 g h i j k) l m = branch7 a b c d e f g h i j k l m

treeLookup : Key -> Tree n v -> Maybe v
treeLookup k (Leaf k' v) =
  if k == k' then
    Just v
  else
    Nothing
treeLookup k (Branch2 t1 k' t2) =
  if k <= k' then
    treeLookup k t1
  else
    treeLookup k t2
treeLookup k (Branch3 t1 k1 t2 k2 t3) =
  if k <= k1 then
    treeLookup k t1
  else if k <= k2 then
    treeLookup k t2
  else
    treeLookup k t3

-- Flat insertion result avoids nested `Either` + 3-tuple pair allocations on splits.
private
data InsRes : Nat -> Type -> Type where
  InsSame  : Tree n v -> InsRes n v
  InsSplit : Tree n v -> Key -> Tree n v -> InsRes n v

treeInsert' : Key -> v -> Tree n v -> InsRes n v
treeInsert' k v leaf@(Leaf k' _) =
  case compare k k' of
    LT => InsSplit (Leaf k v) k leaf
    EQ => InsSame (Leaf k v)
    GT => InsSplit leaf k' (Leaf k v)
treeInsert' k v (Branch2 t1 k' t2) =
  if k <= k' then
    case treeInsert' k v t1 of
      InsSame t1' => InsSame (Branch2 t1' k' t2)
      InsSplit a b c => InsSame (Branch3 a b c k' t2)
  else
    case treeInsert' k v t2 of
      InsSame t2' => InsSame (Branch2 t1 k' t2')
      InsSplit a b c => InsSame (Branch3 t1 k' a b c)
treeInsert' k v (Branch3 t1 k1 t2 k2 t3) =
  if k <= k1 then
    case treeInsert' k v t1 of
      InsSame t1' => InsSame (Branch3 t1' k1 t2 k2 t3)
      InsSplit a b c => InsSplit (Branch2 a b c) k1 (Branch2 t2 k2 t3)
  else
    if k <= k2 then
      case treeInsert' k v t2 of
        InsSame t2' => InsSame (Branch3 t1 k1 t2' k2 t3)
        InsSplit a b c => InsSplit (Branch2 t1 k1 a) b (Branch2 c k2 t3)
    else
      case treeInsert' k v t3 of
        InsSame t3' => InsSame (Branch3 t1 k1 t2 k2 t3')
        InsSplit a b c => InsSplit (Branch2 t1 k1 t2) k2 (Branch2 a b c)

delType : Nat -> Type -> Type
delType Z v = ()
delType (S n) v = Tree n v

treeDelete : {n : _} -> Key -> Tree n v -> Either (Tree n v) (delType n v)
treeDelete k leaf@(Leaf k' _) =
  if k == k' then
    Right ()
  else
    Left leaf
treeDelete {n=S Z} k (Branch2 t1 k' t2) =
  if k <= k' then
    case treeDelete k t1 of
      Left t1' => Left (Branch2 t1' k' t2)
      Right () => Right t2
  else
    case treeDelete k t2 of
      Left t2' => Left (Branch2 t1 k' t2')
      Right () => Right t1
treeDelete {n=S Z} k (Branch3 t1 k1 t2 k2 t3) =
  if k <= k1 then
    case treeDelete k t1 of
      Left t1' => Left (Branch3 t1' k1 t2 k2 t3)
      Right () => Left (Branch2 t2 k2 t3)
  else if k <= k2 then
    case treeDelete k t2 of
      Left t2' => Left (Branch3 t1 k1 t2' k2 t3)
      Right () => Left (Branch2 t1 k1 t3)
  else
    case treeDelete k t3 of
      Left t3' => Left (Branch3 t1 k1 t2 k2 t3')
      Right () => Left (Branch2 t1 k1 t2)
treeDelete {n=S (S _)} k (Branch2 t1 k' t2) =
  if k <= k' then
    case treeDelete k t1 of
      Left t1' => Left (Branch2 t1' k' t2)
      Right t1' =>
        case t2 of
          Branch2 a b c => Right (Branch3 t1' k' a b c)
          Branch3 a b c d e => Left (branch4 t1' k' a b c d e)
  else
    case treeDelete k t2 of
      Left t2' => Left (Branch2 t1 k' t2')
      Right t2' =>
        case t1 of
          Branch2 a b c => Right (Branch3 a b c k' t2')
          Branch3 a b c d e => Left (branch4 a b c d e k' t2')
treeDelete {n=(S (S _))} k (Branch3 t1 k1 t2 k2 t3) =
  if k <= k1 then
    case treeDelete k t1 of
      Left t1' => Left (Branch3 t1' k1 t2 k2 t3)
      Right t1' => Left (merge1 t1' k1 t2 k2 t3)
  else if k <= k2 then
    case treeDelete k t2 of
      Left t2' => Left (Branch3 t1 k1 t2' k2 t3)
      Right t2' => Left (merge2 t1 k1 t2' k2 t3)
  else
    case treeDelete k t3 of
      Left t3' => Left (Branch3 t1 k1 t2 k2 t3')
      Right t3' => Left (merge3 t1 k1 t2 k2 t3')

treeToListAcc : Tree n v -> List (Key, v) -> List (Key, v)
treeToListAcc (Leaf k v) acc = (k, v) :: acc
treeToListAcc (Branch2 t1 _ t2) acc = treeToListAcc t1 (treeToListAcc t2 acc)
treeToListAcc (Branch3 t1 _ t2 _ t3) acc = treeToListAcc t1 (treeToListAcc t2 (treeToListAcc t3 acc))

treeToList : Tree n v -> List (Key, v)
treeToList t = treeToListAcc t []

public export
data StringMap : Type -> Type where
  Empty : StringMap v
  M : (n : Nat) -> Tree n v -> StringMap v

export
empty : StringMap v
empty = Empty

export
singleton : String -> v -> StringMap v
singleton k v = M Z (Leaf k v)

export
lookup : String -> StringMap v -> Maybe v
lookup _ Empty = Nothing
lookup k (M _ t) = treeLookup k t

export
insert : String -> v -> StringMap v -> StringMap v
insert k v Empty = M Z (Leaf k v)
insert k v (M n t) =
  case treeInsert' k v t of
    InsSame t' => M n t'
    InsSplit a b c => M (S n) (Branch2 a b c)

insertFrom : List (String, v) -> StringMap v -> StringMap v
insertFrom [] m = m
insertFrom ((k, v) :: xs) m = insertFrom xs (insert k v m)

export
delete : String -> StringMap v -> StringMap v
delete _ Empty = Empty
delete k (M Z t) =
  case treeDelete k t of
    Left t' => (M _ t')
    Right () => Empty
delete k (M (S _) t) =
  case treeDelete k t of
    Left t' => (M _ t')
    Right t' => (M _ t')

export
fromList : List (String, v) -> StringMap v
fromList xs = insertFrom xs empty

export
toList : StringMap v -> List (String, v)
toList Empty = []
toList (M _ t) = treeToList t

treeMap : (a -> b) -> Tree n a -> Tree n b
treeMap f (Leaf k v) = Leaf k (f v)
treeMap f (Branch2 t1 k t2) = Branch2 (treeMap f t1) k (treeMap f t2)
treeMap f (Branch3 t1 k1 t2 k2 t3)
    = Branch3 (treeMap f t1) k1 (treeMap f t2) k2 (treeMap f t3)

export
implementation Functor StringMap where
  map _ Empty = Empty
  map f (M n t) = M _ (treeMap f t)

mergeTree : (v -> v -> v) -> Tree n v -> StringMap v -> StringMap v
mergeTree f (Leaf k v) acc =
  case lookup k acc of
    Nothing => insert k v acc
    Just vx => insert k (f vx v) acc
mergeTree f (Branch2 t1 _ t2) acc = mergeTree f t2 (mergeTree f t1 acc)
mergeTree f (Branch3 t1 _ t2 _ t3) acc = mergeTree f t3 (mergeTree f t2 (mergeTree f t1 acc))

||| Merge two maps. When encountering duplicate keys, using a function to combine the values.
||| Uses the ordering of the first map given.
mergeWith : (v -> v -> v) -> StringMap v -> StringMap v -> StringMap v
mergeWith _ Empty y = y
mergeWith _ x Empty = x
mergeWith f x (M _ y) = mergeTree f y x

||| Merge two maps using the Semigroup (and by extension, Monoid) operation.
||| Uses mergeWith internally, so the ordering of the left map is kept.
export
merge : Semigroup v => StringMap v -> StringMap v -> StringMap v
merge = mergeWith (<+>)

export
Show v => Show (StringMap v) where
  show m = show $ map {b=String} (\(k,v) => k ++ "->" ++ show v) $ StringMap.toList m

export
Semigroup v => Semigroup (StringMap v) where
  (<+>) = merge

export
(Semigroup v) => Monoid (StringMap v) where
  neutral = empty
