-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Immutable bytes behind a quantity-1 handle: a linear byte array frozen
||| in place (`LArray.withFrozen`), read while nothing writes it, and thawed
||| back in place when the handle is given back.
|||
||| A read of the handle orders with nothing: the bytes do not change while
||| the handle lives, so a read is a value of the handle and an offset, two
||| reads at one offset are one, and a read nothing uses is no read. Only
||| giving the handle back, which ends the bytes' immutable life, is ordered.
|||
||| A view of the bytes is a `Span`: two offsets, holding no reference, so a
||| frame may keep one past its last use. Every span carries the region of
||| the handle it was taken from, a type fresh for each `withFrozen`, so no
||| span leaves the continuation that holds the handle, and the buffer is
||| thawed only after every view of it has ended.
module Linear.Bytes

import Array
import Data.Buffer
import Data.Nat
import Linear.Notation

%default total

------------------------------------------------------------------------------
-- The handle
------------------------------------------------------------------------------

||| A quantity-1 handle to `n` bytes that nothing writes while it lives, in
||| the region `r`: a linear byte array frozen in place, whose own extents
||| hold how many there are. A read gives the same handle back; the handle
||| itself is used once, and the one way to end it is to give it back to
||| the `withFrozen` that made it.
public export
Bytes : (0 r : Type) -> (0 n : Nat) -> Type
Bytes r n = Frozen r [<n] Bits8

||| A buffer's byte at an index, read in the world's order.
byteOf : Buffer -> Index [<n] -> IO Bits8
byteOf buf [<i] = getBits8 buf (cast (finToNat i))

||| The first `n` bytes of a buffer, read once from the world, so that what
||| parses them after is pure; thawed, they are the linear array
||| `withFrozen` freezes.
export
bufferBytes : Buffer -> (n : Nat) -> IO (Array [<n] Bits8)
bufferBytes buf n = tabulateIO [<n] (byteOf buf)

------------------------------------------------------------------------------
-- Views
------------------------------------------------------------------------------

||| A view of a handle's bytes, from `start` up to `end`, the half-open
||| range: two offsets and nothing they reach. The end is never before the
||| start, so an empty view is one whose ends are equal.
public export
record Span (0 r : Type) (0 n : Nat) where
  constructor MkSpan
  start : Nat
  end : Nat
  0 ordered : LTE start end
  0 within : LTE end n

||| The `k` bytes from `s`, onto `acc`, the last read first; the handle
||| given back.
collect : (1 _ : Bytes r n) -> (s, k : Nat) -> (0 _ : LTE (s + k) n) -> List Bits8 ->
          Res (List Bits8) (const (Bytes r n))
collect bytes s Z _ acc = acc # bytes
collect bytes s (S k) fits acc =
  let 0 last = replace {p = \m => LTE m n} (sym (plusSuccRightSucc s k)) fits in
  let b # bytes = Frozen.read bytes [<natToFinLT (s + k) {prf = last}] in
  collect bytes s k (lteSuccLeft last) (b :: acc)

||| A span's bytes, copied out of the handle, for a value that must outlive
||| it; the handle given back.
export
copy : (1 _ : Bytes r n) -> Span r n -> Res (List Bits8) (const (Bytes r n))
copy bytes (MkSpan start end ordered within) =
  collect bytes start (minus end start)
    (replace {p = \m => LTE m n} (sym (trans (plusCommutative start (minus end start)) (plusMinusLte start end ordered))) within)
    []
