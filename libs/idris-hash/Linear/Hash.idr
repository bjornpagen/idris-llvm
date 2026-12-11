-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Continuation-scoped linear Robin Hood open-addressed hash table over a
||| power-of-two `LArray`.
|||
||| Capacity is `S mask` (a power of two >= 8), so every slot index is a
||| `Fin (S mask)` accessed via `LArray.read1`/`write1`/`exchange1` with zero
||| `Index` allocation. Load factor stays <= 0.65 (`cap * 13 >= S used * 20`),
||| doubling and rehashing cached 64-bit hashes without re-hashing or calling
||| `Eq`. With no deletion, slots are pointer-niched (`Empty | Occupied`) with
||| no tombstones.
module Linear.Hash

import Array
import Control.WellFounded
import Data.Bits
import Data.Nat
import Data.Nat.Order.Properties
import Data.So
import Linear.Notation

%default total

------------------------------------------------------------------------------
-- Representation
------------------------------------------------------------------------------

||| Empty (pointer-niched) or occupied slot caching its 64-bit hash so probes
||| reject mismatches before calling `Eq`.
data Slot : Type -> Type -> Type where
  Empty    : Slot k v
  Occupied : (hash : Bits64) -> (key : k) -> (val : v) -> Slot k v

||| Linear Robin Hood hash table threaded at quantity 1 inside `withHash` and
||| released via `drop`. Capacity is `S mask` (power of two >= 8) and
||| `mask64 == cast mask`.
export
data Table : Type -> Type -> Type where
  MkTable : (hashFn : k -> Bits64) ->
            (eqFn : k -> k -> Bool) ->
            (mask : Nat) ->
            (mask64 : Bits64) ->
            (used : Nat) ->
            (1 cells : LArray [<S mask] (Slot k v)) ->
            Table k v

||| What a write-capable probe does when an equal key is already present.
data Policy : Type -> Type where
  SetVal    : Policy v
  MergeVal  : (v -> v -> v) -> Policy v
  KeepExist : Policy v

||| Outcome of probing `cells`: the resulting value alongside the array,
||| distinguishing a fresh insertion (`Added`) from an existing key (`Matched`).
data ProbeOut : (0 cap : Nat) -> Type -> Type -> Type where
  Added   : (val : v) -> (1 cells : LArray [<cap] (Slot k v)) -> ProbeOut cap k v
  Matched : (val : v) -> (1 cells : LArray [<cap] (Slot k v)) -> ProbeOut cap k v

------------------------------------------------------------------------------
-- Capacity and ring coordinates
------------------------------------------------------------------------------

0 ltSubPos : (a, b : Nat) -> LT a b -> LT 0 (minus b a)
ltSubPos Z (S _) _ = LTESucc LTEZero
ltSubPos (S a) (S b) (LTESucc p) = ltSubPos a b p
ltSubPos _ Z p = absurd p

0 subPositive : (a, b : Nat) -> LT 0 b -> LT (minus b (S a)) b
subPositive _ Z p = absurd p
subPositive a (S r) _ = LTESucc (minusLTE a r)

0 doubleShrinks : (m, n : Nat) -> LT (S m) n -> LT (minus n (S m + S m)) (minus n (S m))
doubleShrinks m n lt =
  replace {p = \x => LT x (minus n (S m))} (minusMinusMinusPlus n (S m) (S m))
    (subPositive m (minus n (S m)) (ltSubPos (S m) n lt))

||| Smallest `mask` such that `S mask` is a power of two at least `max 8 n`.
nextPow2Mask : Nat -> Nat
nextPow2Mask n = go 7 (wellFounded (minus n 8))
  where
    go : (m : Nat) -> (0 _ : Accessible LT (minus n (S m))) -> Nat
    go m (Access rec) = case choose (S m < n) of
      Left more =>
        let 0 lt = ltOpReflectsLT (S m) n more in
        go (m + S m) (rec (minus n (S m + S m)) (doubleShrinks m n lt))
      Right _ => m

||| Coerce a slot offset into `Fin (S mask)`, wrapping at or past `S mask` to
||| `FZ` (used once at ring-buffer boundaries: hash mask and circular advance).
boundFin : (mask : Nat) -> Nat -> Fin (S mask)
boundFin mask i = case choose (i < S mask) of
  Left ok => natToFinLt i @{ok}
  Right _ => FZ

slotIndex : (mask : Nat) -> (mask64 : Bits64) -> Bits64 -> Fin (S mask)
slotIndex mask mask64 h = boundFin mask (cast (h .&. mask64))

nextSlot : (mask : Nat) -> Fin (S mask) -> Fin (S mask)
nextSlot mask i = boundFin mask (S (finToNat i))

||| Circular distance of `slotIdx` from home `h .&. mask64` modulo `mask64 + 1`.
probeDist : (mask64, slotIdx, h : Bits64) -> Bits64
probeDist mask64 slotIdx h = (slotIdx - (h .&. mask64)) .&. mask64

------------------------------------------------------------------------------
-- Robin Hood probing and doubling rehash
------------------------------------------------------------------------------

||| Place an entry known to be absent from `cells`, preserving the Robin Hood
||| invariant without reallocating displaced `Occupied` cells.
placeDisplaced : (mask : Nat) -> (mask64 : Bits64) -> Fin (S mask) -> Bits64 -> Nat ->
                 (h : Bits64) -> (entry : Slot k v) ->
                 (1 cells : LArray [<S mask] (Slot k v)) -> LArray [<S mask] (Slot k v)
placeDisplaced _ _ _ _ Z _ _ cells = cells
placeDisplaced mask mask64 i d (S left) h entry cells =
  let cur # cells = LArray.read1 cells i in
  case cur of
    Empty => LArray.write1 cells i entry
    Occupied h' _ _ =>
      let dCur = probeDist mask64 (cast (finToNat i)) h' in
      if dCur < d
        then placeDisplaced mask mask64 (nextSlot mask i) (dCur + 1) left h' cur
               (LArray.write1 cells i entry)
        else placeDisplaced mask mask64 (nextSlot mask i) (d + 1) left h entry cells

||| Move every occupied slot out of `cells` via `LArray.exchange1`, clearing
||| all slots to `Empty` so `LArray.grow` produces a clean doubled array.
extractAll : (mask : Nat) -> (done, left : Nat) -> (0 _ : done + left = S mask) ->
             List (Slot k v) -> (1 cells : LArray [<S mask] (Slot k v)) ->
             Res (List (Slot k v)) (const (LArray [<S mask] (Slot k v)))
extractAll _ _ Z _ acc cells = acc # cells
extractAll mask done (S left) prf acc cells =
  let 0 next = trans (plusSuccRightSucc done left) prf
      idx = natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))}
      s # cells = LArray.exchange1 cells idx Empty
  in case s of
       Empty => extractAll mask (S done) left next acc cells
       Occupied _ _ _ => extractAll mask (S done) left next (s :: acc) cells

||| Reinsert moved `Occupied` cells into an empty doubled array using cached
||| hashes (zero `hashFn`, `Eq`, or `Occupied` allocations).
reinsertAll : (mask : Nat) -> (mask64 : Bits64) -> List (Slot k v) ->
              (1 cells : LArray [<S mask] (Slot k v)) -> LArray [<S mask] (Slot k v)
reinsertAll _ _ [] cells = cells
reinsertAll mask mask64 (Empty :: rest) cells = reinsertAll mask mask64 rest cells
reinsertAll mask mask64 (s@(Occupied h _ _) :: rest) cells =
  reinsertAll mask mask64 rest
    (placeDisplaced mask mask64 (slotIndex mask mask64 h) 0 (S mask) h s cells)

||| Double capacity when adding one entry would exceed load factor 0.65.
ensureRoom : (1 _ : Table k v) -> Table k v
ensureRoom (MkTable hashFn eqFn mask mask64 used cells) =
  if S mask * 13 < S used * 20
    then let entries # emptyCells = extractAll mask 0 (S mask) Refl [] cells
             rehashed = reinsertAll (mask + S mask) (cast (mask + S mask)) entries
                          (LArray.grow (S mask) Empty emptyCells)
         in MkTable hashFn eqFn (mask + S mask) (cast (mask + S mask)) used rehashed
    else MkTable hashFn eqFn mask mask64 used cells

probeLookup : (k -> k -> Bool) -> (mask : Nat) -> (mask64 : Bits64) ->
              Fin (S mask) -> Bits64 -> Nat -> (h : Bits64) -> (key : k) ->
              (1 cells : LArray [<S mask] (Slot k v)) ->
              Res (Maybe v) (const (LArray [<S mask] (Slot k v)))
probeLookup _ _ _ _ _ Z _ _ cells = Nothing # cells
probeLookup eqFn mask mask64 i d (S left) h key cells =
  let cur # cells = LArray.read1 cells i in
  case cur of
    Empty => Nothing # cells
    Occupied h' k' v' =>
      if h' == h && eqFn k' key then Just v' # cells
      else if probeDist mask64 (cast (finToNat i)) h' < d then Nothing # cells
      else probeLookup eqFn mask mask64 (nextSlot mask i) (d + 1) left h key cells

probeInsert : (k -> k -> Bool) -> (mask : Nat) -> (mask64 : Bits64) ->
              Policy v -> Fin (S mask) -> Bits64 -> Nat ->
              (h : Bits64) -> (key : k) -> (val : v) ->
              (1 cells : LArray [<S mask] (Slot k v)) -> ProbeOut (S mask) k v
probeInsert _ _ _ _ _ _ Z _ _ val cells = Matched val cells
probeInsert eqFn mask mask64 policy i d (S left) h key val cells =
  let cur # cells = LArray.read1 cells i in
  case cur of
    Empty => Added val (LArray.write1 cells i (Occupied h key val))
    Occupied h' k' v' =>
      if h' == h && eqFn k' key
        then case policy of
               KeepExist  => Matched v' cells
               SetVal     => Matched val (LArray.write1 cells i (Occupied h key val))
               MergeVal f => let merged = f val v' in
                             Matched merged (LArray.write1 cells i (Occupied h key merged))
        else let dCur = probeDist mask64 (cast (finToNat i)) h' in
             if dCur < d
               then Added val (placeDisplaced mask mask64 (nextSlot mask i) (dCur + 1) left h' cur
                                (LArray.write1 cells i (Occupied h key val)))
               else probeInsert eqFn mask mask64 policy (nextSlot mask i) (d + 1) left h key val cells

finishTable : (k -> Bits64) -> (k -> k -> Bool) -> (mask : Nat) -> Bits64 -> (used : Nat) ->
              (1 _ : ProbeOut (S mask) k v) -> Table k v
finishTable hashFn eqFn mask mask64 used (Added _ cells)   = MkTable hashFn eqFn mask mask64 (S used) cells
finishTable hashFn eqFn mask mask64 used (Matched _ cells) = MkTable hashFn eqFn mask mask64 used cells

finishVal : (k -> Bits64) -> (k -> k -> Bool) -> (mask : Nat) -> Bits64 -> (used : Nat) ->
            (1 _ : ProbeOut (S mask) k v) -> Res v (const (Table k v))
finishVal hashFn eqFn mask mask64 used (Added val cells)   = val # MkTable hashFn eqFn mask mask64 (S used) cells
finishVal hashFn eqFn mask mask64 used (Matched val cells) = val # MkTable hashFn eqFn mask mask64 used cells

putWith : Policy v -> (1 _ : Table k v) -> k -> v -> Table k v
putWith policy tbl key val =
  let MkTable hashFn eqFn mask mask64 used cells = ensureRoom tbl
      h = hashFn key
  in finishTable hashFn eqFn mask mask64 used
       (probeInsert eqFn mask mask64 policy (slotIndex mask mask64 h) 0 (S mask) h key val cells)

collectPairs : (mask : Nat) -> (done, left : Nat) -> (0 _ : done + left = S mask) ->
               List (k, v) -> (1 cells : LArray [<S mask] (Slot k v)) ->
               Res (List (k, v)) (const (LArray [<S mask] (Slot k v)))
collectPairs _ _ Z _ acc cells = acc # cells
collectPairs mask done (S left) prf acc cells =
  let 0 next = trans (plusSuccRightSucc done left) prf
      idx = natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))}
      s # cells = LArray.read1 cells idx
  in case s of
       Empty => collectPairs mask (S done) left next acc cells
       Occupied _ k v => collectPairs mask (S done) left next ((k, v) :: acc) cells

------------------------------------------------------------------------------
-- Public API
------------------------------------------------------------------------------

||| Run `k` with a fresh linear hash table of power-of-two capacity at least
||| `max 8 initCap`. Consume the table via `drop` before returning `!* r`.
export
withHash : (k -> Bits64) -> Eq k => (initCap : Nat) ->
           (1 _ : (1 _ : Table k v) -> !* r) -> !* r
withHash hashFn initCap k =
  let mask = nextPow2Mask initCap in
  LArray.withArray [<S mask] Empty (\cells => k (MkTable hashFn (==) mask (cast mask) Z cells))

||| Look up `key`, returning `Just v` if present or `Nothing`, with the table.
export
lookup : (1 _ : Table k v) -> k -> Res (Maybe v) (const (Table k v))
lookup (MkTable hashFn eqFn mask mask64 used cells) key =
  let h = hashFn key
      res # cells = probeLookup eqFn mask mask64 (slotIndex mask mask64 h) 0 (S mask) h key cells
  in res # MkTable hashFn eqFn mask mask64 used cells

||| Insert `(key, val)`, replacing any existing value for `key`.
export
insert : (1 _ : Table k v) -> k -> v -> Table k v
insert = putWith SetVal

||| Insert `(key, val)`, combining with `f newVal oldVal` if `key` exists
||| (matching `Data.SortedMap.insertWith`).
export
insertWith : (v -> v -> v) -> (1 _ : Table k v) -> k -> v -> Table k v
insertWith f = putWith (MergeVal f)

||| Return the existing value for `key` if present, otherwise insert and return
||| `val` in a single probe.
export
getOrInsert : (1 _ : Table k v) -> k -> v -> Res v (const (Table k v))
getOrInsert tbl key val =
  let MkTable hashFn eqFn mask mask64 used cells = ensureRoom tbl
      h = hashFn key
  in finishVal hashFn eqFn mask mask64 used
       (probeInsert eqFn mask mask64 KeepExist (slotIndex mask mask64 h) 0 (S mask) h key val cells)

||| Number of distinct keys in the table, with the table returned unchanged.
export
size : (1 _ : Table k v) -> Res Nat (const (Table k v))
size (MkTable hashFn eqFn mask mask64 used cells) =
  used # MkTable hashFn eqFn mask mask64 used cells

||| All `(key, value)` entries in the table, with the table returned unchanged.
export
toList : (1 _ : Table k v) -> Res (List (k, v)) (const (Table k v))
toList (MkTable hashFn eqFn mask mask64 used cells) =
  let xs # cells = collectPairs mask 0 (S mask) Refl [] cells
  in xs # MkTable hashFn eqFn mask mask64 used cells

||| Consume and release the table at the end of a `withHash` scope.
export
drop : (1 _ : Table k v) -> ()
drop (MkTable _ _ _ _ _ cells) = let MkBang _ = LArray.freeze cells in ()
