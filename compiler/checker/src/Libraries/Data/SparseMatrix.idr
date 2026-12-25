-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| The sparse form a call's size-change graph is kept in, in a definition
||| and its TTC: only the arcs that say something. A search reads each
||| call's graph into its arcs once and composes walks by their arcs
||| (`Core.Termination.SizeChange`).
module Libraries.Data.SparseMatrix

import Algebra.SizeChange

import Data.List
import Data.List1

%default total

namespace Vector
  ||| A sparse vector is a list of pairs consisting of an index and its
  ||| corresponding element.
  |||
  ||| Invariants:
  ||| - indices must appear in order and should to be duplicate-free,
  ||| - elements must be other than `Unknown`,
  ||| - missing entries are `Unknown`.
  public export
  Vector : Type -> Type
  Vector a = List (Nat, a)

  export
  lookupOrd : Ord k => k -> List (k, a) -> Maybe a
  lookupOrd i [] = Nothing
  lookupOrd i ((k, x) :: xs) =
    case compare i k of
      LT => Nothing
      EQ => Just x
      GT => lookupOrd i xs

namespace Vector1
  public export
  Vector1 : Type -> Type
  Vector1 a = List1 (Nat, a)

  export
  lookupOrd : Ord k => k -> List1 (k, a) -> Maybe a
  lookupOrd i ((k, x) ::: xs) =
    case compare i k of
      LT => Nothing
      EQ => Just x
      GT => lookupOrd i xs

  export
  maxIndex : Vector1 a -> Nat
  maxIndex ((i, x) ::: xs) = maybe i fst (last' xs)

||| A sparse matrix is a sparse vector of (non-empty) sparse vectors.
public export
Matrix : Type -> Type
Matrix a = Vector (Vector1 a)

-- What `f` keeps of each element of a list, at the element's place.
sparse : (a -> Maybe b) -> List a -> Vector b
sparse f = go Z
  where
    go : Nat -> List a -> Vector b
    go i [] = []
    go i (x :: xs)
        = case f x of
               Nothing => go (S i) xs
               Just y => (i, y) :: go (S i) xs

||| The matrix of a list of rows: the elements that say something, in the
||| rows that have one.
export
fromListList : List (List SizeChange) -> Matrix SizeChange
fromListList
    = sparse (Data.List1.fromList . sparse (\x => if x == Unknown then Nothing else Just x))
