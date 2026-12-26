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
fromInteger : Integer -> Id space
fromInteger n = idAt (cast n)
