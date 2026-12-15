-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Parallel

import public Concurrent.Partition

%default total

||| Request an ordered batch. Each piece has a first row and room for
||| at most `additional` more. Only independently executable rows may
||| run concurrently. Both hosts preserve this source order and result.
public export
mapChunks : {0 a, b : Type} -> (additional : Bits32) -> (a -> b) -> List a -> List b
mapChunks additional f [] = []
mapChunks additional f (x :: xs) = f x :: mapChunks additional f xs

export
0 sequential : (additional : Bits32) -> (f : a -> b) -> (xs : List a) ->
               mapChunks additional f xs = map f xs
sequential _ f [] = Refl
sequential n f (x :: xs) = cong (f x ::) (sequential n f xs)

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
0 orderedJoin : (f : a -> b) -> (xs, ys : List a) ->
                map f (xs ++ ys) = map f xs ++ map f ys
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
              Written epoch lo (endAt lo xs) (map f xs)
mapSchedule f (Slice xs) dst = mapSlice f xs dst
mapSchedule {lo} f (Beside {xs} {ys} x y) dst =
  let left # right = Concurrent.Partition.split (align (adjacent lo xs ys) dst)
                           (endAt lo xs) (through lo xs) (through (endAt lo xs) ys)
  in finish (sym (adjacent lo xs ys)) (sym (orderedJoin f xs ys))
            (join (mapSchedule f x left) (mapSchedule f y right))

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
