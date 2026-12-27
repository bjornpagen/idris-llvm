-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased downstream compile-time controls for `UOp.Pass.InlineUtil` (R6).
module UOp.Proofs.Pass.InlineUtil

import Data.List
import UOp.Arena
import UOp.Pass.InlineUtil

%default total

0 eqNatSelfL : (n : Nat) -> (n == n) = True
eqNatSelfL Z = Refl
eqNatSelfL (S n) = eqNatSelfL n

-- 1. Any two distinct concrete Cons cells are both admitted (nested depth 2).
public export
0 twoConcreteConsAdmitted :
  (fn : FnId) -> (u0, u1 : UOpId) ->
  (diff : (u1.ordinal == u0.ordinal) = False) ->
  (admitConOpening (fn, u1) [(fn, u0)] = True,
   mergeSpecPatPositional
     (mergeSpecPatPositional (baseOriginOf fn 1).pat (baseOriginOf fn 1).slotPaths [Just (10, 1, 2, (fn, u0))])
     (extendSlotPositional (baseOriginOf fn 1).slotPaths [Just (10, 1, 2, (fn, u0))])
     [Nothing, Just (10, 1, 2, (fn, u1))]
   = [PCtor 10 1 [PAny, PCtor 10 1 [PAny, PAny]]])
twoConcreteConsAdmitted fn u0 u1 diff =
  (rewrite eqNatSelfL fn.ordinal in rewrite diff in Refl, Refl)

-- 2. Any recursive backedge reusing the same OrigConId is rejected.
public export
0 backedgeRejected : (site : OrigConId) -> admitConOpening site [site] = False
backedgeRejected (f, u) =
  rewrite eqNatSelfL f.ordinal in rewrite eqNatSelfL u.ordinal in Refl

-- 3. L inner and R inner specialized to Inner.K yield distinct, order-independent SpecKeys.
public export
0 distinctLRKeys :
  (fn : FnId) -> (u0, u1 : UOpId) ->
  let b  = baseOriginOf fn 1
      wL = mergeSpecPatPositional
             (mergeSpecPatPositional b.pat b.slotPaths [Just (1, 0, 1, (fn, u0))])
             (extendSlotPositional b.slotPaths [Just (1, 0, 1, (fn, u0))])
             [Just (2, 0, 0, (fn, u1))]
      wR = mergeSpecPatPositional
             (mergeSpecPatPositional b.pat b.slotPaths [Just (1, 1, 1, (fn, u0))])
             (extendSlotPositional b.slotPaths [Just (1, 1, 1, (fn, u0))])
             [Just (2, 0, 0, (fn, u1))]
  in (eqPats wL wR = False, wL = [PCtor 1 0 [PCtor 2 0 []]], wR = [PCtor 1 1 [PCtor 2 0 []]])
distinctLRKeys _ _ _ = (Refl, Refl, Refl)

-- 4. Single outer Wrap with two independent inner sum fields produces both nested ctors.
public export
0 nestedWrapAdmitted :
  (fn : FnId) -> (u0, u1, u2 : UOpId) ->
  let b  = baseOriginOf fn 1
      p1 = mergeSpecPatPositional b.pat b.slotPaths [Just (3, 0, 2, (fn, u0))]
      s1 = extendSlotPositional b.slotPaths [Just (3, 0, 2, (fn, u0))]
  in mergeSpecPatPositional p1 s1 [Just (4, 1, 0, (fn, u1)), Just (5, 2, 0, (fn, u2))]
     = [PCtor 3 0 [PCtor 4 1 [], PCtor 5 2 []]]
nestedWrapAdmitted _ _ _ _ = Refl

failing "Mismatch between"
  0 negBackedgeAdmitted : (site : OrigConId) -> admitConOpening site [site] = True
  negBackedgeAdmitted site = rewrite backedgeRejected site in Refl

-- 5. Negative extents are always rejected; zero extents admit empty arrays.
public export
0 negExtentRejected : (u : UOpId) -> fitsExtents (const (Just (-1))) 16 [u] = False
negExtentRejected _ = Refl

public export
0 zeroExtentAdmitted : (u : UOpId) -> fitsExtents (const (Just 0)) 16 [u] = True
zeroExtentAdmitted _ = Refl

failing "Mismatch between"
  0 negNegativeExtentAdmitted : (u : UOpId) -> fitsExtents (const (Just (-1))) 16 [u] = True
  negNegativeExtentAdmitted _ = Refl
