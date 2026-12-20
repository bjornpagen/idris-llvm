-- SPDX-License-Identifier: 0BSD
module Capture

import public Observe

%default total

public export
record Snapshot (n : Nat) where
  constructor Keep
  original : Packet Bool n
  later : Fin n -> Bool
  0 faithful : (i : Fin n) -> later i = pick i original

export
capture : Packet Bool n -> Snapshot n
capture xs = Keep xs (\i => pick i xs) (\i => Refl)

export
nested : (0 f : Nat -> Type) -> (f n -> f n) -> f n -> f n -> Packet (f n) 4
nested f invert p changed = Cons p (Cons changed (Cons (invert changed) (Cons p Empty)))
