-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The shape that first showed the bug: `compare` on an `Either` nested
||| five deep holding pairs, base only, which the stock Idris takes past
||| 7 GiB to compile.
module Either

S : Type
S = Either Bool (Either (Bool, (Bool, Bool)) (Either (Bool, Bool) (Either Bool (Either (Bool, Bool) (Bool, Bool)))))

cmp : S -> S -> Ordering
cmp a b = compare a b
