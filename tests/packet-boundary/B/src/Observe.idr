-- SPDX-License-Identifier: 0BSD
module Observe

import public Sequence
import public Data.Fin

%default total

export
first : Packet a (S n) -> a
first (Cons x _) = x

export
second : Packet a (S (S n)) -> a
second (Cons _ xs) = first xs

export
size : Packet a n -> Nat
size Empty = Z
size (Cons _ xs) = S (size xs)

export
pick : Fin n -> Packet a n -> a
pick FZ (Cons x _) = x
pick (FS i) (Cons _ xs) = pick i xs

public export
data Front : {0 k : Nat} -> Packet a k -> Type where
  Done : Front Empty
  More : (x : a) -> (xs : Packet a n) -> Front (Cons x xs)

export
observedTag : Nat
observedTag = privateEquationTag

export
splitPacket : (xs : Packet a n) -> Front xs
splitPacket xs = casePacket Front Done More xs
