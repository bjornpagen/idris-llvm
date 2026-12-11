-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Classes of keys made one by merging, each with a payload its members
||| share. It merges, finds and splits a payload; it never searches.
|||
||| Every member names its class's root directly, so finding a class is one
||| lookup and needs no recursion; a merge renames the members of the
||| smaller class to the larger's root, so a key is renamed at most
||| logarithmically often in the number of keys, and joins the payloads by
||| the payload's own `<+>`. It is persistent: an elaborator that tries a
||| branch and backtracks keeps the classes it had, with the rest of its
||| state.
|||
||| The keys are open: elaboration makes new ones as it goes. A key no merge
||| has reached is a class of its own, with the neutral payload, and the
||| structure holds nothing for it, as a sparse matrix holds nothing for a
||| zero.
module Libraries.Data.UnionFind

import Data.Maybe

import Libraries.Data.IntMap

%default total

-- Balanced persistent bag of class members: O(1) merge and O(k) fold.
-- Putting the smaller merged bag on the left keeps non-tail fold depth <= log2 N
-- while the right child is traversed in tail position.
private
data IntBag : Type where
  EmptyB : IntBag
  OneB   : Int -> IntBag
  CatB   : IntBag -> IntBag -> IntBag

catBag : IntBag -> IntBag -> IntBag
catBag EmptyB y = y
catBag x EmptyB = x
catBag x y = CatB x y

foldBag : (acc -> Int -> acc) -> acc -> IntBag -> acc
foldBag _ z EmptyB = z
foldBag f z (OneB k) = f z k
foldBag f z (CatB l r) = foldBag f (foldBag f z l) r

||| A class with more than its root, or a payload: its other members and how
||| many keys it holds.
record Class p where
  constructor MkClass
  others : IntBag
  size : Nat
  payload : p

export
record UnionFind p where
  constructor MkUnionFind
  -- each merged key that is not its class's root, to that root
  rootOf : IntMap Int
  -- each root with other members or a payload, to its class
  classes : IntMap (Class p)

export
empty : UnionFind p
empty = MkUnionFind IntMap.empty IntMap.empty

-- The root of a key's class: itself when no merge has reached it.
root : Int -> UnionFind p -> Int
root k uf = fromMaybe k (lookup k uf.rootOf)

classAt : Monoid p => Int -> UnionFind p -> Class p
classAt r uf = fromMaybe (MkClass EmptyB 1 neutral) (lookup r uf.classes)

||| Adds to the payload of a key's class.
export
addTo : Monoid p => Int -> p -> UnionFind p -> UnionFind p
addTo k x uf
    = let r = root k uf
          c = classAt r uf in
          { classes $= insert r ({ payload := c.payload <+> x } c) } uf

||| Splits the payload of a key's class in two, by `split`: the first part
||| taken out, the second left in the class. A class the structure holds
||| nothing for keeps holding nothing.
export
takeWith : Monoid p => (p -> (q, p)) -> Int -> UnionFind p -> (q, UnionFind p)
takeWith split k uf
    = let r = root k uf in
          case lookup r uf.classes of
               Nothing => (fst (split neutral), uf)
               Just c => let (taken, kept) = split c.payload in
                             (taken, { classes $= insert r ({ payload := kept } c) } uf)

||| Makes the classes of two keys one, their payloads joined. The smaller
||| class's members are renamed to the larger's root.
export
merge : Monoid p => Int -> Int -> UnionFind p -> UnionFind p
merge a b uf
    = let ra = root a uf
          rb = root b uf in
          if ra == rb
             then uf
             else let ca = classAt ra uf
                      cb = classAt rb uf in
                      if ca.size <= cb.size
                         then into ra ca rb cb
                         else into rb cb ra ca
  where
    -- The class at the root `src` joins the class at the root `dst`.
    into : Int -> Class p -> Int -> Class p -> UnionFind p
    into src csrc dst cdst
        = let moved = catBag (OneB src) csrc.others in
              MkUnionFind
                (foldBag (\m, k => insert k dst m) uf.rootOf moved)
                (insert dst (MkClass (catBag moved cdst.others)
                                     (csrc.size + cdst.size)
                                     (cdst.payload <+> csrc.payload))
                        (delete src uf.classes))
