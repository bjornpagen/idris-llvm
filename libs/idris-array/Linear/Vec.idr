-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A growable linear array: a linear array and how many of its leading
||| elements are the vector's, that number in the vector's type.
|||
||| The capacity is the linear array's extent, held there alone, so that no
||| second count can drift from it. A push or a reservation stores in place
||| while there is room, and else moves to the room `roomFor` gives, at
||| least twice as long and at least 4: `n` pushes copy fewer than `2n`
||| elements. One function, `ensure`, decides which, and gives back the
||| proof that the elements asked for fit. Every slot holds a value from
||| the start, so a read gives the element, not a `Maybe` of it.
|||
||| The size is the type's index, so a position is a `Fin` of it and a pop
||| takes a vector that has an element: no index is outside the vector and
||| no pop meets an empty one. A natural index is the caller's to check
||| (`Array.checkIndex`), and the caller says what a position outside means.
||| How many elements a loop pushes may depend on data: such a loop gives
||| back the size with the vector, `Res Nat (\n => Vec n a)`; `size` gives
||| the index itself, a `Singleton` whose match names it.
|||
||| A slot past the size holds the vector's fill, the value it was made
||| with, and never an element: a pop puts the fill back where the element
||| was, and a growth fills its new slots with it. So an element leaves the
||| vector with no reference to it left behind, and a slot is never unset.
module Linear.Vec

import Array
import Data.Fin.Properties
import Data.Nat
import Data.Singleton
import Data.So
import Linear.Notation

%default total

||| A vector of `n` elements, at the front of a linear array of `cap`, the
||| fill in every slot after them, the proof that they fit erased. The size
||| is held as the index it is, so that `size` and a match on it read it.
export
data Vec : Nat -> Type -> Type where
  MkVec : {0 cap : Nat} -> (n : Nat) -> (0 fits : LTE n cap) -> (fill : a) ->
          (1 cells : LArray [<cap] a) -> Vec n a

||| A vector of `n` elements, each `v`, with room for exactly them and `v`
||| for its fill, given to a continuation as `withArray` gives an array:
||| used once, its result unrestricted, so that the vector cannot leave it
||| but by `freeze`.
export
withVec : (n : Nat) -> a -> (1 _ : (1 _ : Vec n a) -> !* b) -> !* b
withVec n v k = withArray [<n] v (\cells => k (MkVec n reflexive v cells))

||| An empty vector with room for `cap` elements and `v` for its fill, given
||| to a continuation as `withVec` gives one.
export
withCapacity : (cap : Nat) -> a -> (1 _ : (1 _ : Vec 0 a) -> !* b) -> !* b
withCapacity cap v k = withArray [<cap] v (\cells => k (MkVec 0 LTEZero v cells))

||| The number of elements, with the vector given back: the size the type
||| is indexed by, so that a match on it gives the caller that index.
export
size : (1 _ : Vec n a) -> Res (Singleton n) (const (Vec n a))
size (MkVec n fits v cells) = Val n # MkVec n fits v cells

||| How many elements the vector holds before a push must grow it, with
||| the vector given back.
export
capacity : (1 _ : Vec n a) -> Res Nat (const (Vec n a))
capacity (MkVec n fits v cells) = let Val c # cells = LArray.lastExtent cells in c # MkVec n fits v cells

||| An element's position as a `Fin` position of the backing array: the same
||| number, below the capacity since the elements fit. No `Index` cell is
||| constructed.
slot : Fin n -> (0 fits : LTE n cap) -> Fin cap
slot i fits = natToFinLT (finToNat i) {prf = transitive (elemSmallerThanBound i) fits}

||| The element at `i`, with the vector given back.
export
read : (1 _ : Vec n a) -> Fin n -> Res a (const (Vec n a))
read (MkVec n fits v cells) i =
  let x # cells = LArray.read1 cells (slot i fits) in x # MkVec n fits v cells

||| The vector with `x` at `i`, in place.
export
write : (1 _ : Vec n a) -> Fin n -> a -> Vec n a
write (MkVec n fits v cells) i x = MkVec n fits v (LArray.write1 cells (slot i fits) x)

||| Swap `x` into slot `i` in place, returning the previous element and the
||| vector in one atomic linear move.
export
exchange : (1 _ : Vec n a) -> Fin n -> a -> Res a (const (Vec n a))
exchange (MkVec n fits v cells) i x =
  let old # cells = LArray.exchange1 cells (slot i fits) x in old # MkVec n fits v cells

||| Swap slots `i` and `j` in place. Total when `i` and `j` name the same
||| slot.
export
swap : (1 _ : Vec n a) -> Fin n -> Fin n -> Vec n a
swap (MkVec n fits v cells) i j =
  MkVec n fits v (LArray.swap1 cells (slot i fits) (slot j fits))

||| Update slot `i` in place with `f` of its current element.
export
modify : (1 _ : Vec n a) -> Fin n -> (a -> a) -> Vec n a
modify (MkVec n fits v cells) i f =
  MkVec n fits v (LArray.modify1 cells (slot i fits) f)

||| Cells with room for `need` elements: a linear array of a capacity no
||| less than `need`, the proof erased.
data Room : Nat -> Type -> Type where
  Roomy : {0 cap : Nat} -> (0 fits : LTE need cap) -> (1 cells : LArray [<cap] a) -> Room need a

||| `c` and what `r` has past it hold `r`: what an array of `c` slots grows
||| by to have room for `r`.
0 covers : (c, r : Nat) -> LTE r (c + minus r c)
covers c Z = LTEZero
covers Z (S r) = reflexive
covers (S c) (S r) = LTESucc (covers c r)

||| The cells with room for `need` elements: as they are when they have it,
||| else grown to the room `roomFor` gives, the new slots holding the fill.
||| The one comparison is the program's own, its evidence the room's.
ensure : (need : Nat) -> a -> (1 _ : LArray [<cap] a) -> Room need a
ensure need v cells =
  let Val c # cells = LArray.lastExtent cells in
  case choose (need < S c) of
    Left fits => Roomy (fromLteSucc (ltOpReflectsLT need (S c) fits)) cells
    Right _ => Roomy (transitive (lteAddRight need) (covers c (roomFor c need)))
                 (grow (minus (roomFor c need) c) v cells)

||| `x` after the `n` elements, in the slot the room has for it.
pushInto : (n : Nat) -> a -> a -> (1 _ : Room (S n) a) -> Vec (S n) a
pushInto n v x (Roomy fits cells) =
  MkVec (S n) fits v (LArray.write1 cells (natToFinLT n {prf = fits}) x)

||| The vector with `x` after its last element: stored in place while the
||| array has room; else the array grows, its new slots holding the fill,
||| and since the vector was full, the first of them, after its last
||| element, takes `x`.
export
push : (1 _ : Vec n a) -> a -> Vec (S n) a
push (MkVec n fits v cells) x = pushInto n v x (ensure (S n) v cells)

||| The last element, taken off, with the vector given back. The capacity
||| stays, and the slot takes the fill back in one atomic exchange, so the
||| vector keeps no reference to the element it gave.
export
pop : (1 _ : Vec (S n) a) -> Res a (const (Vec n a))
pop (MkVec (S n) fits v cells) =
  let x # cells = LArray.exchange1 cells (natToFinLT n {prf = fits}) v in
  x # MkVec n (lteSuccLeft fits) v cells

||| Drop `drop` trailing slots above `keep`, writing the fill into each so
||| no reference to a dropped element stays behind.
dropTail : (keep, drop : Nat) -> (0 fits : LTE (keep + drop) cap) ->
           (fill : a) -> (1 cells : LArray [<cap] a) -> Vec keep a
dropTail keep Z fits fill cells =
  MkVec keep (replace {p = \m => LTE m cap} (plusZeroRightNeutral keep) fits) fill cells
dropTail keep (S d) fits fill cells =
  let 0 topFits : LTE (S (keep + d)) cap
      topFits = replace {p = \m => LTE m cap} (sym (plusSuccRightSucc keep d)) fits in
  dropTail keep d (lteSuccLeft topFits) fill
    (LArray.write1 cells (natToFinLT (keep + d) {prf = topFits}) fill)

||| The vector shortened to its first `k` elements, its capacity unchanged;
||| every dropped slot is reset to the fill so no stale reference remains.
export
truncate : (k : Nat) -> (0 le : LTE k n) -> (1 _ : Vec n a) -> Vec k a
truncate k le (MkVec {cap} n fits fill cells) =
  dropTail k (minus n k)
    (replace {p = \m => LTE m cap}
      (sym (trans (plusCommutative k (minus n k)) (plusMinusLte k n le))) fits)
    fill cells

||| The `n` elements in cells with room for `k` more.
reserved : (n : Nat) -> a -> (1 _ : Room (n + k) a) -> Vec n a
reserved n v (Roomy fits cells) = MkVec n (transitive (lteAddRight n) fits) v cells

||| The vector with room for `k` more elements than its size: as it was
||| when it has it, else its array grown, the new slots holding the fill.
export
reserve : (1 _ : Vec n a) -> Nat -> Vec n a
reserve (MkVec n fits v cells) k = reserved n {k} v (ensure (n + k) v cells)

||| The elements, frozen: the linear phase ends.
export
freeze : (1 _ : Vec n a) -> !* (Vector n a)
freeze (MkVec n fits _ cells) = let MkBang arr = LArray.freeze cells in MkBang (take n @{fits} arr)
