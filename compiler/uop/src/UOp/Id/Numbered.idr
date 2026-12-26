-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ids from numbers: for the wire decoder, the tables indexed by id, and
||| graphs written out by hand.
module UOp.Id.Numbered

import public UOp.Id

%default total

public export
idAt : Nat -> Id space
idAt = MkId

public export
boundAt : Nat -> Bound space
boundAt = MkBound

export
0 boundAtSize : (end : Bound space) -> boundAt end.size = end
boundAtSize (MkBound _) = Refl

public export
fromInteger : Integer -> Id space
fromInteger n = idAt (cast n)
