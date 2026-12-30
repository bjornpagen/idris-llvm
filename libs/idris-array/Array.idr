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

data RevIndex : List Nat -> Type where
  RNil : RevIndex []
  RCons : Fin n -> RevIndex ns -> RevIndex (n :: ns)

snocIndex : Index f -> RevIndex ns -> Index (f <>< ns)
snocIndex acc RNil = acc
snocIndex acc (RCons j rest) = snocIndex (acc :< j) rest

indexOfAcc : Extents f -> Coordinates f -> RevIndex ns -> Maybe (Index (f <>< ns))
indexOfAcc [<] [<] suf = Just (snocIndex [<] suf)
indexOfAcc (e :< n) (is :< i) suf = case coordinate n i of
  Nothing => Nothing
  Just j => indexOfAcc e is (RCons j suf)

||| The index coordinates name, when each is a position of its axis.
indexOf : Extents s -> Coordinates s -> Maybe (Index s)
indexOf [<] [<] = Just [<]
indexOf ([<] :< n) ([<] :< i) = map (\j => [<j]) (coordinate n i)
indexOf ([<] :< m :< n) ([<] :< i :< j) = case coordinate m i of
  Nothing => Nothing
  Just fi => case coordinate n j of
    Nothing => Nothing
    Just fj => Just [<fi, fj]
indexOf e is = indexOfAcc e is RNil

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
noIndex [<j] = absurd j

||| The list's elements in order along one axis as long as the list. An
||| empty list has no element to fill slots with, and an array of no element
||| holds none, so it is the one case built without a write; otherwise the
||| first element fills a fresh linear array and each later one replaces its
||| own slot.
export
fromList : (xs : List a) -> Vector (length xs) a
fromList [] = tabulate [<Z] noIndex
fromList (x :: xs) = unrestricted (withArray [<S (length xs)] x (\arr => freeze (writeFrom arr 1 xs Refl)))
