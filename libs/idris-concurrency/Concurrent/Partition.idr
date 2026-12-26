-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Partition

import Data.Nat

%default total

||| Right boundary after placing one destination per input starting at lo.
||| This definition lets the proof follow the same spine as the producer.
public export
0 endAt : Nat -> List a -> Nat
endAt lo [] = lo
endAt lo (_ :: xs) = endAt (S lo) xs

public export
0 through : (lo : Nat) -> (xs : List a) -> LTE lo (endAt lo xs)
through lo [] = reflexive
through lo (_ :: xs) = lteSuccLeft (through (S lo) xs)

public export
0 adjacent : (lo : Nat) -> (xs, ys : List a) ->
             endAt lo (xs ++ ys) = endAt (endAt lo xs) ys
adjacent lo [] ys = Refl
adjacent lo (_ :: xs) ys = adjacent (S lo) xs ys

||| The epoch is generated at allocation. Only adjacent slices from this
||| epoch can reassemble the receipt consumed by the owner.
export
data Output : (0 epoch : Type) -> (0 lo, hi : Nat) -> Type where
  Vacant : Output epoch lo hi

export
data Written : (0 epoch : Type) -> (0 lo, hi : Nat) -> (0 answer : List b) -> Type where
  Filled : (ys : List b) -> (0 exact : endAt lo ys = hi) -> Written epoch lo hi ys
  Joined : (1 left : Written epoch lo mid xs) -> (1 right : Written epoch mid hi ys) ->
           Written epoch lo hi (xs ++ ys)

export
split : (1 dest : Output epoch lo hi) -> (0 cut : Nat) ->
        (0 left : LTE lo cut) -> (0 right : LTE cut hi) ->
        LPair (Output epoch lo cut) (Output epoch cut hi)
split Vacant cut left right = Vacant # Vacant

export
join : (1 left : Written epoch lo mid xs) -> (1 right : Written epoch mid hi ys) ->
       Written epoch lo hi (xs ++ ys)
-- Normalize only constant-time list constructors. Longer prefixes stay suspended.
join (Filled [] Refl) right = right
join (Filled [x] Refl) (Filled ys end) = Filled (x :: ys) end
join left right = Joined left right

export
write : (1 dest : Output epoch lo hi) -> (xs : List b) ->
        (0 exact : endAt lo xs = hi) -> Written epoch lo hi xs
write Vacant xs exact = Filled xs exact

-- Append each slice once. Joining a growing left prefix must not copy it.
data Drained b = Rows (List b)

drain : {0 xs : List b} -> (1 receipt : Written epoch lo hi xs) -> List b -> Drained b
drain (Filled ys _) [] = Rows ys
drain (Filled ys _) rest = Rows (ys ++ rest)
drain (Joined l r) rest = let Rows ys = drain r rest in drain l ys

export
withOutput : {0 size : Nat} -> {0 answer : List b} ->
             (1 fill : (0 epoch : Type) -> (1 dst : Output epoch 0 size) ->
                       Written epoch 0 size answer) -> List b
withOutput fill = let Rows ys = drain (fill () Vacant) [] in ys
