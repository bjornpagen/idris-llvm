-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ids from numbers: for the wire decoder, the tables indexed by id, and
||| graphs written out by hand.
module UOp.Id.Numbered

import public UOp.Id

%default total

public export
idAtRaw : Bits32 -> Id space
idAtRaw = MkId

public export
boundAtRaw : Bits32 -> Bound space
boundAtRaw = MkBound

public export
idAt : Nat -> Id space
idAt = MkId . cast

public export
boundAt : Nat -> Bound space
boundAt = MkBound . cast

export
0 boundAtRawLimit : (end : Bound space) -> boundAtRaw end.limit = end
boundAtRawLimit (MkBound _) = Refl

public export
fromInteger : Integer -> Id space
fromInteger n = idAtRaw (cast n)
