-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Names of the declarations of a function graph.
module UOp.Id

import Data.Vect
import Decidable.Equality
import UOp.Types

%default total

||| Instructions and block arguments share one numbering. Regions have another,
||| and so do the functions of a module.
public export
data IdSpace = Definitions | Regions | Functions

||| Only `allot` and `UOp.Id.Numbered` make one.
export
data Id : IdSpace -> Type where
  MkId : Nat -> Id space

||| Where a numbering ends. It names nothing, so it is no id.
export
data Bound : IdSpace -> Type where
  MkBound : Nat -> Bound space

public export
UOpId, RegionId, FnId : Type
UOpId = Id Definitions
RegionId = Id Regions
FnId = Id Functions

public export
(.ordinal) : Id space -> Nat
(.ordinal) (MkId n) = n

public export
(.size) : Bound space -> Nat
(.size) (MkBound n) = n

public export
emptyBound : Bound space
emptyBound = MkBound 0

||| The next id, and the numbering that now holds it.
public export
allot : Bound space -> (Id space, Bound space)
allot end = (MkId end.size, MkBound (S end.size))

||| The next `n` ids, in order.
public export
allotAll : (n : Nat) -> Bound space -> (Vect n (Id space), Bound space)
allotAll Z end = ([], end)
allotAll (S n) end =
  let (u, next) = allot end
      (us, rest) = allotAll n next
  in (u :: us, rest)

||| The smallest bound above both.
public export
widen : Bound space -> Id space -> Bound space
widen end u = MkBound (max end.size (S u.ordinal))

||| The smallest bound above `end` and every key.
public export
spanning : (a -> Id space) -> (end : Bound space) -> List a -> Bound space
spanning key = foldl (\end, x => widen end (key x))

public export
within : Bound space -> Id space -> Bool
within end u = u.ordinal < end.size

public export
Eq (Id space) where
  a == b = a.ordinal == b.ordinal

public export
Ord (Id space) where
  compare a b = compare a.ordinal b.ordinal

public export
DecEq (Id space) where
  decEq (MkId a) (MkId b) = case decNat a b of
    Yes same => Yes (cong MkId same)
    No apart => No (\same => apart (cong (.ordinal) same))

export
Show (Id space) where
  showPrec d u = showPrec d u.ordinal

||| What a table can be indexed by.
public export
interface Key k where
  slot : k -> Nat

||| How many slots a table for these keys has.
public export
interface Key k => Extent end k | end where
  slots : end -> Nat

public export Key Nat where slot n = n
public export Key (Id space) where slot = (.ordinal)
public export Extent Nat Nat where slots n = n
public export Extent (Bound space) (Id space) where slots = (.size)

export
0 ordinalInjective : {a, b : Id space} -> a.ordinal = b.ordinal -> a = b
ordinalInjective {a = MkId _} {b = MkId _} Refl = Refl
