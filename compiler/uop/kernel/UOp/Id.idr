-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Names of the declarations of a function graph.
module UOp.Id

import Data.Vect
import Decidable.Equality

%default total

||| Instructions and block arguments share one numbering. Regions have another,
||| and so do the functions of a module.
public export
data IdSpace = Definitions | Regions | Functions

||| Only `allot` and `UOp.Id.Numbered` make one. Backed by unboxed `Bits32`
||| (`0 .. 2^32 - 1`): negative ids are unrepresentable and compiler ids carry
||| zero `TBig` reference-count traffic.
export
data Id : IdSpace -> Type where
  MkId : Bits32 -> Id space

||| Where a numbering ends. It names nothing, so it is no id.
export
data Bound : IdSpace -> Type where
  MkBound : Bits32 -> Bound space

public export
UOpId, RegionId, FnId : Type
UOpId = Id Definitions
RegionId = Id Regions
FnId = Id Functions

public export
(.raw) : Id space -> Bits32
(.raw) (MkId n) = n

public export
(.limit) : Bound space -> Bits32
(.limit) (MkBound n) = n

public export
(.ordinal) : Id space -> Nat
(.ordinal) (MkId n) = cast n

public export
(.size) : Bound space -> Nat
(.size) (MkBound n) = cast n

public export
emptyBound : Bound space
emptyBound = MkBound 0

||| The next id, and the numbering that now holds it.
public export
allot : Bound space -> (Id space, Bound space)
allot (MkBound n) = (MkId n, MkBound (n + 1))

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
widen (MkBound n) (MkId i) = MkBound (max n (i + 1))

||| The smallest bound above `end` and every key.
public export
spanning : (a -> Id space) -> (end : Bound space) -> List a -> Bound space
spanning key = foldl (\end, x => widen end (key x))

public export
within : Bound space -> Id space -> Bool
within (MkBound n) (MkId i) = i < n

public export
Eq (Id space) where
  a == b = a.raw == b.raw

public export
Ord (Id space) where
  compare a b = compare a.raw b.raw

public export
DecEq (Id space) where
  decEq (MkId a) (MkId b) = case decEq a b of
    Yes same => Yes (cong MkId same)
    No apart => No (\same => apart (cong (.raw) same))

public export
decEqBound : (a, b : Bound space) -> Dec (a = b)
decEqBound (MkBound a) (MkBound b) = case decEq a b of
  Yes same => Yes (cong MkBound same)
  No apart => No (\same => apart (cong (.limit) same))

export
Show (Id space) where
  showPrec d u = showPrec d u.raw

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
0 rawInjective : {a, b : Id space} -> a.raw = b.raw -> a = b
rawInjective {a = MkId _} {b = MkId _} Refl = Refl
