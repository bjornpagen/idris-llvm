-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.NatSet

import Data.Bits

%default total

||| A finite set of naturals: the word of its members below 64, then the words
||| of the 64 positions above each, lowest first, the last of them never zero
||| (`more` makes every one). Every set has a single representation, and one
||| whose members all lie below 64 is two scalars and no heap cell.
export
record NatSet where
  constructor MkNatSet
  low : Bits64
  high : List Bits64

-- A word under those above it: a zero word under none is no word.
more : Bits64 -> List Bits64 -> List Bits64
more 0 [] = []
more w ws = w :: ws

export %inline
empty : NatSet
empty = MkNatSet 0 []

export
isEmpty : NatSet -> Bool
isEmpty (MkNatSet 0 []) = True
isEmpty _ = False

-- The word that holds a position, and its place in the word.
%inline
wordOf : Nat -> Nat
wordOf n = cast (prim__shr_Bits64 (cast n) 6)

%inline
placeOf : Nat -> Bits64
placeOf n = prim__and_Bits64 (cast n) 63

export
elem : Nat -> NatSet -> Bool
elem n (MkNatSet w ws) = prim__and_Bits64 (prim__shr_Bits64 (at (wordOf n) w ws) (placeOf n)) 1 /= 0
  where
    at : Nat -> Bits64 -> List Bits64 -> Bits64
    at Z w _ = w
    at (S k) _ (w :: ws) = at k w ws
    at (S _) _ [] = 0

||| Zero-allocation unboxed-`Int` membership test (`O(1)` bit test for `0 <= i < 64`;
||| safe `False` on `i < 0`; zero Peano `Nat` conversion on hot local-scope paths).
export
elemInt : Int -> NatSet -> Bool
elemInt i (MkNatSet w ws) =
  if i < 0 then False
  else if i < 64 then prim__and_Bits64 w (prim__shl_Bits64 1 (cast i)) /= 0
  else
    let wi : Nat = cast (prim__shr_Bits64 (cast {to = Bits64} i) 6 - 1)
        bit : Bits64 = prim__shl_Bits64 1 (prim__and_Bits64 (cast {to = Bits64} i) 63)
    in atHigh wi bit ws
  where
    atHigh : Nat -> Bits64 -> List Bits64 -> Bool
    atHigh Z bit (v :: _) = prim__and_Bits64 v bit /= 0
    atHigh (S k) bit (_ :: vs) = atHigh k bit vs
    atHigh _ _ [] = False

export
size : NatSet -> Nat
size (MkNatSet w ws) = foldl (\n, v => n + popCount v) (popCount w) ws

||| Add `n` new positions below the set's (none in the set) and shift the
||| others by `+n`: the bits below 64 are shifted in, then whole zero words
||| go below, none where the set is empty.
export
addNs : Nat -> NatSet -> NatSet
addNs n (MkNatSet w ws) = below (wordOf n) (MkNatSet (prim__shl_Bits64 w b) (up w ws))
  where
    b : Bits64
    b = placeOf n

    -- The words above `w` shifted up, each taking the top bits of the one
    -- below it, by two shifts, since one by all 64 has no meaning.
    up : Bits64 -> List Bits64 -> List Bits64
    up w ws =
      let carry = prim__shr_Bits64 (prim__shr_Bits64 w 1) (63 - b) in
      case ws of
        [] => more carry []
        v :: vs => prim__or_Bits64 (prim__shl_Bits64 v b) carry :: up v vs

    below : Nat -> NatSet -> NatSet
    below Z ns = ns
    below (S k) (MkNatSet w ws) = below k (MkNatSet 0 (more w ws))

||| Pop the zero (whether or not in the set) and shift all the
||| other positions by -1 (useful when coming back from under
||| a binder)
export
popZ : NatSet -> NatSet
popZ (MkNatSet w ws) = MkNatSet (down w ws) (shifted ws)
  where
    down : Bits64 -> List Bits64 -> Bits64
    down w [] = prim__shr_Bits64 w 1
    down w (v :: _) = prim__or_Bits64 (prim__shr_Bits64 w 1) (prim__shl_Bits64 v 63)

    shifted : List Bits64 -> List Bits64
    shifted [] = []
    shifted (w :: ws) = more (down w ws) (shifted ws)

export
union : NatSet -> NatSet -> NatSet
union (MkNatSet x xs) (MkNatSet y ys) = MkNatSet (prim__or_Bits64 x y) (both xs ys)
  where
    both : List Bits64 -> List Bits64 -> List Bits64
    both [] ys = ys
    both xs [] = xs
    both (x :: xs) (y :: ys) = prim__or_Bits64 x y :: both xs ys

export
insert : Nat -> NatSet -> NatSet
insert n ns = union (addNs n (MkNatSet 1 [])) ns

||| Unboxed-`Int` insertion (`O(1)` scalar bitwise-OR for `0 <= i < 64`; no-op
||| on `i < 0`; preserves canonical non-zero trailing word invariant).
export
insertInt : Int -> NatSet -> NatSet
insertInt i ns@(MkNatSet w ws) =
  if i < 0 then ns
  else if i < 64 then MkNatSet (prim__or_Bits64 w (prim__shl_Bits64 1 (cast i))) ws
  else
    let wi : Nat = cast (prim__shr_Bits64 (cast {to = Bits64} i) 6 - 1)
        bit : Bits64 = prim__shl_Bits64 1 (prim__and_Bits64 (cast {to = Bits64} i) 63)
    in MkNatSet w (setHigh wi bit ws)
  where
    setHigh : Nat -> Bits64 -> List Bits64 -> List Bits64
    setHigh Z bit [] = [bit]
    setHigh Z bit (v :: vs) = prim__or_Bits64 v bit :: vs
    setHigh (S k) bit [] = 0 :: setHigh k bit []
    setHigh (S k) bit (v :: vs) = v :: setHigh k bit vs

||| Unboxed-`Int` deletion (`O(1)` scalar bit-clear for `0 <= i < 64`; preserves
||| canonical `more` representation so `isEmpty` stays exact on `MkNatSet 0 []`).
export
deleteInt : Int -> NatSet -> NatSet
deleteInt i ns@(MkNatSet w ws) =
  if i < 0 then ns
  else if i < 64 then MkNatSet (prim__and_Bits64 w (complement (prim__shl_Bits64 1 (cast i)))) ws
  else
    let wi : Nat = cast (prim__shr_Bits64 (cast {to = Bits64} i) 6 - 1)
        mask : Bits64 = complement (prim__shl_Bits64 1 (prim__and_Bits64 (cast {to = Bits64} i) 63))
    in MkNatSet w (clrHigh wi mask ws)
  where
    clrHigh : Nat -> Bits64 -> List Bits64 -> List Bits64
    clrHigh _ _ [] = []
    clrHigh Z mask (v :: vs) = more (prim__and_Bits64 v mask) vs
    clrHigh (S k) mask (v :: vs) = more v (clrHigh k mask vs)

export
intersection : NatSet -> NatSet -> NatSet
intersection (MkNatSet x xs) (MkNatSet y ys) = MkNatSet (prim__and_Bits64 x y) (both xs ys)
  where
    both : List Bits64 -> List Bits64 -> List Bits64
    both (x :: xs) (y :: ys) = more (prim__and_Bits64 x y) (both xs ys)
    both _ _ = []

export
allLessThan : Nat -> NatSet
allLessThan Z = empty
allLessThan (S n) = insert n (allLessThan n)

export
toList : NatSet -> List Nat
toList (MkNatSet w ws) = members 0 w ws
  where
    -- The members among the `left` positions of a word from `i`, then those
    -- of the words after it.
    inWord : (left, i : Nat) -> Bits64 -> List Nat -> List Nat
    inWord Z _ _ rest = rest
    inWord (S k) i w rest =
      if w == 0 then rest else
      if prim__and_Bits64 w 1 /= 0
        then i :: inWord k (S i) (prim__shr_Bits64 w 1) rest
        else inWord k (S i) (prim__shr_Bits64 w 1) rest

    members : Nat -> Bits64 -> List Bits64 -> List Nat
    members i w [] = inWord 64 i w []
    members i w (v :: vs) = inWord 64 i w (members (64 + i) v vs)

export
Show NatSet where
  show ns = show (NatSet.toList ns)

||| The elements at the set's positions.
export
take : NatSet -> List a -> List a
take _ [] = []
take ns (x :: xs) = if elem 0 ns then x :: take (popZ ns) xs else take (popZ ns) xs

||| The elements at the set's positions, and the others.
export
partition : NatSet -> List a -> (List a, List a)
partition _ [] = ([], [])
partition ns (x :: xs) =
  let (ts, fs) = partition (popZ ns) xs in
  if elem 0 ns then (x :: ts, fs) else (ts, x :: fs)

||| The list with `c` at the set's positions.
export
overwrite : a -> NatSet -> List a -> List a
overwrite _ _ [] = []
overwrite c ns ys@(x :: xs) =
  if isEmpty ns then ys else (if elem 0 ns then c else x) :: overwrite c (popZ ns) xs

||| The set's words, lowest first, as a TTC writes them.
export
toWords : NatSet -> List Bits64
toWords (MkNatSet w ws) = more w ws

||| The set whose words these are, lowest first: a zero last word is dropped,
||| so any words a TTC holds read as a set.
export
fromWords : List Bits64 -> NatSet
fromWords [] = empty
fromWords (w :: ws) = MkNatSet w (foldr more [] ws)
