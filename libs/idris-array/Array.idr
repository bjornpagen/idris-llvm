-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed arrays: `Array.Core`'s types and generating set, and the library
||| code over them.
|||
||| Nothing here sees how an array is held: every definition is written
||| over the generating set, and compiles as written to what those
||| functions become. Every fold here but `foldr`, the right fold its name
||| asks for, means its left fold in index order, so a sum of floats adds
||| in the order a program reads, on every target.
module Array

import public Array.Core
import public Data.Zippable
import Data.Nat
import Data.So
import Linear.Notation

%default total

export infixl 10 !?

||| The array of the extents with every element `v`.
export
fill : Extents s -> a -> Array s a
fill = fillArray

||| The array of one element.
export
scalar : a -> Scalar a
scalar v = fill [<] v

||| `i` as a position below `n`, when it is one: one comparison, the
||| program's own, its proof erased.
export
checkIndex : (n : Nat) -> Nat -> Maybe (Fin n)
checkIndex n i = case choose (i < n) of
  Left below => Just (natToFinLt i @{below})
  Right _ => Nothing

||| An integer as a position below `n`, when it is one: none for a
||| negative integer or one at or past `n`.
export
coordinate : (n : Nat) -> Integer -> Maybe (Fin n)
coordinate n i = if i < 0 then Nothing else checkIndex n (cast i)

namespace Coordinates
  ||| Integer coordinates of a position in a shape, one per axis, each yet
  ||| to be checked against its axis's length: as many as the shape has
  ||| axes, by their type.
  public export
  data Coordinates : Shape -> Type where
    Lin : Coordinates [<]
    (:<) : Coordinates s -> Integer -> Coordinates (s :< n)

indexOf : Extents s -> Coordinates s -> Maybe (Index s)
indexOf Ext0 [<] = Just Idx0
indexOf (Ext1 n0 eq0) ([<] :< i) =
  map (\j => idx1 (replace {p = Fin} eq0 j)) (coordinate (dimNat n0) i)
indexOf (Ext2 n0 n1 eq0 eq1) ([<] :< i :< j) =
  case coordinate (dimNat n0) i of
    Nothing => Nothing
    Just fi => case coordinate (dimNat n1) j of
      Nothing => Nothing
      Just fj => Just (idx2 (replace {p = Fin} eq0 fi) (replace {p = Fin} eq1 fj))
indexOf (Ext3 n0 n1 n2 eq0 eq1 eq2) ([<] :< i :< j :< k) = do
  fi <- coordinate (dimNat n0) i
  fj <- coordinate (dimNat n1) j
  fk <- coordinate (dimNat n2) k
  pure (Idx0 :< replace {p = Fin} eq0 fi :< replace {p = Fin} eq1 fj :< replace {p = Fin} eq2 fk)
indexOf (Ext4 n0 n1 n2 n3 eq0 eq1 eq2 eq3) ([<] :< i :< j :< k :< l) = do
  fi <- coordinate (dimNat n0) i
  fj <- coordinate (dimNat n1) j
  fk <- coordinate (dimNat n2) k
  fl <- coordinate (dimNat n3) l
  pure (Idx0 :< replace {p = Fin} eq0 fi :< replace {p = Fin} eq1 fj
             :< replace {p = Fin} eq2 fk :< replace {p = Fin} eq3 fl)
indexOf (ExtN _ _ _ _ _ _) _ = Nothing

||| The element at coordinates computed from integers: `Nothing` for a
||| negative coordinate, or one at or past its axis's length.
export
(!?) : Array s a -> Coordinates s -> Maybe a
x !? is = map (x !!) (indexOf (shape x) is)

export
Functor (Array s) where
  map = mapArray

||| Folds in row-major order. `foldMap` is the left fold, not the default
||| right one, so the Prelude's `sum` and `product` combine from the left.
export
Foldable (Array s) where
  foldl = foldlArray
  foldr = foldrArray
  toList x = foldl (:<) [<] x <>> []
  null x = volume (shape x) == 0
  foldMap f x = foldl (\acc, v => acc <+> f v) neutral x

||| Arrays of one shape, combined element by element. `unzipWith` applies
||| `f` once at each index and takes both arrays from its results.
export
Zippable (Array s) where
  zipWith = zipArray
  unzipWith f x = let ys = map f x in (map fst ys, map snd ys)

------------------------------------------------------------------------------
-- Linear arrays, element by element
------------------------------------------------------------------------------

namespace LArray
  ||| The array with each element replaced by `f` of it, in place, in
  ||| row-major order.
  export
  map : (a -> a) -> (1 _ : LArray s a) -> LArray s a
  map = mapLArray

  ||| The left fold of the elements in row-major order, and the array given
  ||| back unchanged.
  export
  foldl : (b -> a -> b) -> b -> (1 _ : LArray s a) -> Res b (const (LArray s a))
  foldl = foldlLArray

  ||| Each element replaced, in place, by what `f` gives for its index, the
  ||| element and the state, the elements taken in row-major order and the
  ||| state threaded from each to the next; the last state, and the array
  ||| given back. The state is linear, so it may be another linear array,
  ||| read or written at each index.
  export
  traverse : (Index s -> a -> (1 _ : t) -> Res a (const t)) -> (1 _ : t) -> (1 _ : LArray s a) ->
             LPair t (LArray s a)
  traverse = traverseLArray

------------------------------------------------------------------------------
-- Scattering
------------------------------------------------------------------------------

||| At each index of `z`'s extents, the left fold from `z`'s element there,
||| by `g`, over the elements of `values` at the positions where `owners`
||| holds that index, in the row-major order of those positions: `values`
||| scattered into `z`, each combined with what its index holds. Folding
||| each binder's uses in a semiring, each use naming its binder, is one.
export
accumulate : (b -> a -> b) -> Array t b -> Array s (Index t) -> Array s a -> Array t b
accumulate = scatterArray

------------------------------------------------------------------------------
-- From a list
------------------------------------------------------------------------------

||| The elements of `xs`, each written in place at its own position of a
||| linear array of `n`, the first at `done`: `done` positions come before
||| them and the list fills the rest, so every position is below `n`.
writeFrom : (1 _ : LArray [<n] a) -> (done : Nat) -> (xs : List a) -> (0 _ : done + length xs = n) -> LArray [<n] a
writeFrom arr done [] _ = arr
writeFrom arr done (x :: xs) fills =
  let 0 next = trans (plusSuccRightSucc done (length xs)) fills in
  writeFrom (LArray.write1 arr (natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))}) x)
    (S done) xs next

||| The empty axis has no position, so nothing is ever read from it.
noIndex : Index [<Z] -> a
noIndex i = absurd (toFin1 i)

||| The list's elements in order along one axis as long as the list. An
||| empty list has no element to fill slots with, and an array of no element
||| holds none, so it is the one case built without a write; otherwise the
||| first element fills a fresh linear array and each later one replaces its
||| own slot.
export
fromList : (xs : List a) -> Vector (length xs) a
fromList [] = tabulate [<Z] noIndex
fromList (x :: xs) = unrestricted (withArray [<S (length xs)] x (\arr => freeze (writeFrom arr 1 xs Refl)))
