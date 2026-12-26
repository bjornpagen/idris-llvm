-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Parallel

import public Concurrent.Partition
import Data.List

%default total

export
0 outputSize : (lo : Nat) -> (f : a -> b) -> (xs : List a) ->
               endAt lo (map f xs) = endAt lo xs
outputSize lo f [] = Refl
outputSize lo f (_ :: xs) = outputSize (S lo) f xs

||| The schedule identifies its exact input, including element order.
||| Cold and hot fragments can finish in either order.
public export
data Schedule : List a -> Type where
  Slice : (xs : List a) -> Schedule xs
  Beside : Schedule xs -> Schedule ys -> Schedule (xs ++ ys)

export
mapSlice : (f : a -> b) -> (xs : List a) ->
           (1 dst : Output epoch lo (endAt lo xs)) ->
           Written epoch lo (endAt lo xs) (map f xs)
mapSlice f xs dst = write dst (map f xs) (outputSize _ f xs)

export
mapSchedule : (f : a -> b) -> Schedule xs ->
              (1 dst : Output epoch lo (endAt lo xs)) ->
              Written epoch lo (endAt lo xs) (map f xs)
mapSchedule f (Slice xs) dst = mapSlice f xs dst
mapSchedule {lo} f (Beside {xs} {ys} x y) dst =
  rewrite adjacent lo xs ys in
  rewrite mapAppend f xs ys in
  let left # right = Concurrent.Partition.split (rewrite sym (adjacent lo xs ys) in dst)
                          (endAt lo xs) (through lo xs) (through (endAt lo xs) ys)
  in join (mapSchedule f x left) (mapSchedule f y right)

||| Preserve the user-specified fold order, including for floating point.
export
foldOrdered : (a -> b) -> (c -> b -> c) -> c -> List a -> c
foldOrdered f step seed xs = foldl step seed (map f xs)

||| Run owner checks in source order. Return the original diagnostic
||| immediately. No search index or second execution is needed.
public export
firstResult : (a -> Either e ()) -> List a -> Either e ()
firstResult f [] = Right ()
firstResult f (x :: xs) = case f x of
  Left err => Left err
  Right () => firstResult f xs

-- Only the discriminant is needed when the decision is evaluated.
public export
data ErasedDec : (0 p : Type) -> Type where
  EYes : (0 why : p) -> ErasedDec p
  ENo : (0 why : p -> Void) -> ErasedDec p

public export
bit : ErasedDec p -> Bool
bit (EYes _) = True
bit (ENo _) = False
