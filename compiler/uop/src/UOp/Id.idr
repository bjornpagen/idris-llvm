-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Names of the declarations of a function graph.
module UOp.Id

import Data.Vect
import Decidable.Equality

%default total

0 eqNatSound : (m, n : Nat) -> (m == n) = True -> m = n
eqNatSound Z     Z     _  = Refl
eqNatSound Z     (S _) eq = absurd eq
eqNatSound (S _) Z     eq = absurd eq
eqNatSound (S m) (S n) eq = cong S (eqNatSound m n eq)

0 eqNatSelf : (n : Nat) -> (n == n) = True
eqNatSelf Z     = Refl
eqNatSelf (S n) = eqNatSelf n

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
  decEq (MkId a) (MkId b) with (a == b) proof eq
    _ | True  = Yes (cong MkId (eqNatSound a b eq))
    _ | False = No (\same => absurd (trans (sym eq) (replace {p = \k => (a == k) = True} (cong (.ordinal) same) (eqNatSelf a))))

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

||| An id bound to an erased graph/world/scope owner so ids from two distinct
||| graphs with identical counters or shapes cannot be mixed at typecheck time.
export
data ScopedId : {0 ownerTy : Type} -> (0 owner : ownerTy) -> IdSpace -> Type where
  BindId : Id space -> ScopedId owner space

export
data ScopedBound : {0 ownerTy : Type} -> (0 owner : ownerTy) -> IdSpace -> Type where
  BindBound : Bound space -> ScopedBound owner space

public export
(.rawId) : ScopedId owner space -> Id space
(.rawId) (BindId u) = u

public export
(.rawBound) : ScopedBound owner space -> Bound space
(.rawBound) (BindBound b) = b

public export
emptyScopedBound : ScopedBound owner space
emptyScopedBound = BindBound emptyBound

public export
allotScoped : ScopedBound owner space -> (ScopedId owner space, ScopedBound owner space)
allotScoped (BindBound b) = let (u, next) = allot b in (BindId u, BindBound next)

public export
scopedWithin : ScopedBound owner space -> ScopedId owner space -> Bool
scopedWithin (BindBound b) (BindId u) = within b u

public export
Eq (ScopedId owner space) where
  a == b = a.rawId == b.rawId

public export
Ord (ScopedId owner space) where
  compare a b = compare a.rawId b.rawId

public export
DecEq (ScopedId owner space) where
  decEq (BindId a) (BindId b) = case decEq a b of
    Yes same => Yes (cong BindId same)
    No apart => No (\same => apart (cong (.rawId) same))

export
0 eqScopedOrdinal : {a, b : ScopedId owner space} -> a.rawId.ordinal = b.rawId.ordinal -> a = b
eqScopedOrdinal {a = BindId _} {b = BindId _} eq = cong BindId (ordinalInjective eq)
