-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Parallel

import public Concurrent.Partition
import Data.Nat

%default total

||| Sequential meaning of a parallel map. The compiler admits another
||| placement only after proving this recursion and the worker contract.
public export
mapOrdered : {0 a, b : Type} -> (a -> b) -> List a -> List b
mapOrdered f [] = []
mapOrdered f (x :: xs) = f x :: mapOrdered f xs

export
0 sequential : (f : a -> b) -> (xs : List a) -> mapOrdered f xs = map f xs
sequential f [] = Refl
sequential f (x :: xs) = cong (f x ::) (sequential f xs)

export
0 outputSize : (lo : Nat) -> (f : a -> b) -> (xs : List a) ->
               endAt lo (mapOrdered f xs) = endAt lo xs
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
           Written epoch lo (endAt lo xs) (mapOrdered f xs)
mapSlice f xs dst = write dst (mapOrdered f xs) (outputSize _ f xs)

export
0 orderedJoin : (f : a -> b) -> (xs, ys : List a) ->
                mapOrdered f (xs ++ ys) = mapOrdered f xs ++ mapOrdered f ys
orderedJoin f [] ys = Refl
orderedJoin f (x :: xs) ys = cong (f x ::) (orderedJoin f xs ys)

-- Equality transport consumes the original capability once.
align : (0 eq : hi = limit) -> (1 out : Output epoch lo hi) -> Output epoch lo limit
align Refl out = out

finish : (0 bound : hi = limit) -> (0 exact : answer = expected) ->
         (1 out : Written epoch lo hi answer) -> Written epoch lo limit expected
finish Refl Refl out = out

export
mapSchedule : (f : a -> b) -> Schedule xs ->
              (1 dst : Output epoch lo (endAt lo xs)) ->
              Written epoch lo (endAt lo xs) (mapOrdered f xs)
mapSchedule f (Slice xs) dst = mapSlice f xs dst
mapSchedule {lo} f (Beside {xs} {ys} x y) dst =
  let left # right = split (align (adjacent lo xs ys) dst)
                           (endAt lo xs) (through lo xs) (through (endAt lo xs) ys)
  in finish (sym (adjacent lo xs ys)) (sym (orderedJoin f xs ys))
            (join (mapSchedule f x left) (mapSchedule f y right))

||| Preserve the user-specified fold order, including for floating point.
export
foldOrdered : (a -> b) -> (c -> b -> c) -> c -> List a -> c
foldOrdered f step seed xs = foldl step seed (mapOrdered f xs)
