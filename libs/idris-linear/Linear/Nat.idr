-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Linear naturals: a natural whose every successor is used exactly once,
||| as upstream's `Data.Linear.LNat` has them.
module Linear.Nat

import Linear.Notation

%default total

public export
data LNat : Type where
  Zero : LNat
  Succ : LNat -@ LNat

||| A natural number lifted into a linear natural.
export
fromNat : Nat -> LNat
fromNat n = go n Zero
  where
    go : Nat -> LNat -@ LNat
    go Z acc = acc
    go (S k) acc = go k (Succ acc)

||| A linear natural consumed into a natural number.
export
toNat : LNat -@ Nat
toNat n = go Z n
  where
    go : Nat -> LNat -@ Nat
    go acc Zero = acc
    go acc (Succ k) = go (S acc) k

||| Sum of two linear naturals, consuming both and reusing each `Succ` cell
||| of the first in place.
export
add : LNat -@ LNat -@ LNat
add Zero n = n
add (Succ m) n = add m (Succ n)
