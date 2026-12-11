-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Linear lists: a list whose spine and elements are used exactly once,
||| as upstream's `Data.Linear.LList` has them, so that a program written
||| over either reads the same. An element used freely is wrapped in `!*`.
module Linear.List

import Linear.Notation

%default total

public export
data LList : Type -> Type where
  Nil : LList a
  (::) : a -@ LList a -@ LList a

%name LList xs, ys, zs, ws

||| The length, with the list consumed; its elements are unrestricted.
export
length : LList (!* a) -@ Nat
length xs = go 0 xs
  where
    go : Nat -> LList (!* a) -@ Nat
    go acc [] = acc
    go acc (MkBang _ :: ys) = go (S acc) ys

||| The list reversed onto an accumulator, in place.
export
reverseOnto : LList a -@ LList a -@ LList a
reverseOnto acc [] = acc
reverseOnto acc (x :: xs) = reverseOnto (x :: acc) xs

||| The list reversed, in place.
export
reverse : LList a -@ LList a
reverse xs = reverseOnto [] xs

||| Each element transformed by `f`, rebuilding the spine in place.
export
map : (a -@ b) -> LList a -@ LList b
map f [] = []
map f (x :: xs) = f x :: map f xs

||| Two linear lists concatenated, reusing the first spine in place.
export
append : LList a -@ LList a -@ LList a
append [] ys = ys
append (x :: xs) ys = x :: append xs ys

||| Left fold consuming the list and threading a linear accumulator.
export
foldl : (b -@ a -@ b) -> b -@ LList a -@ b
foldl f acc [] = acc
foldl f acc (x :: xs) = foldl f (f acc x) xs

||| A standard list lifted into a linear list of unrestricted elements.
export
fromList : List a -> LList (!* a)
fromList [] = []
fromList (x :: xs) = MkBang x :: fromList xs

||| A linear list of unrestricted elements consumed into a standard list.
export
toList : LList (!* a) -@ List a
toList xs = go [<] xs
  where
    go : SnocList a -> LList (!* a) -@ List a
    go acc [] = acc <>> []
    go acc (MkBang x :: ys) = go (acc :< x) ys

||| Consume a linear list whose elements are unrestricted, discarding them.
export
drop : LList (!* a) -@ ()
drop [] = ()
drop (MkBang _ :: xs) = drop xs
