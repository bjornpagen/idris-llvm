-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked Perceus RC conservation, FBIP zero-allocation reuse,
||| erased-premise soundness, and eager totality/hash-cons purity invariants.
|||
||| Live cells with `rc = 0` and out-of-bounds heap focus addresses are
||| unrepresentable by construction via `CellSlot` and the zipper `HeapState`.
module UOp.Proof.Memory

import Data.Nat
import UOp.Effects
import UOp.Op

%default total

-- 1. Small-Step Perceus Heap Model (Zipper over arbitrary finite heaps)

||| Ownership state of a heap cell slot (`Live k` has `rc = S k >= 1`).
public export
data CellSlot = Live Nat | Token | Freed

public export
slotRc : CellSlot -> Nat
slotRc (Live k) = S k
slotRc Token    = 0
slotRc Freed    = 0

public export
slotLive : CellSlot -> Nat
slotLive (Live _) = 1
slotLive Token    = 0
slotLive Freed    = 0

public export
countLiveSlots : List CellSlot -> Nat
countLiveSlots []        = 0
countLiveSlots (s :: ss) = slotLive s + countLiveSlots ss

||| Multi-cell Perceus heap focused on one cell plus exact fresh allocation count.
public export
record HeapState where
  constructor MkHeapState
  before      : List CellSlot
  focus       : CellSlot
  after       : List CellSlot
  freshAllocs : Nat

public export
liveCells : HeapState -> Nat
liveCells h = countLiveSlots h.before + slotLive h.focus + countLiveSlots h.after

public export
focusRc : HeapState -> Nat
focusRc h = slotRc h.focus

public export
data IsLive : HeapState -> Type where
  MkIsLive : IsLive (MkHeapState bs (Live k) as fa)

public export
data IsUnique : HeapState -> Type where
  MkIsUnique : IsUnique (MkHeapState bs (Live 0) as fa)

public export
stepDup : HeapState -> HeapState
stepDup (MkHeapState bs (Live k) as fa) = MkHeapState bs (Live (S k)) as fa
stepDup h = h

public export
stepDrop : HeapState -> HeapState
stepDrop (MkHeapState bs (Live (S k)) as fa) = MkHeapState bs (Live k) as fa
stepDrop (MkHeapState bs (Live Z)     as fa) = MkHeapState bs Freed as fa
stepDrop (MkHeapState bs Token        as fa) = MkHeapState bs Freed as fa
stepDrop (MkHeapState bs Freed        as fa) = MkHeapState bs Freed as fa

public export
stepResetUnique : HeapState -> HeapState
stepResetUnique (MkHeapState bs (Live Z)     as fa) = MkHeapState bs Token as fa
stepResetUnique (MkHeapState bs (Live (S k)) as fa) = MkHeapState bs (Live k) as fa
stepResetUnique h = h

||| `OpReuse` reclaims a `Token` in place with zero fresh allocations;
||| otherwise (shared fallback) it allocates a fresh `Live 0` cell.
public export
stepReuse : HeapState -> HeapState
stepReuse (MkHeapState bs Token as fa) = MkHeapState bs (Live 0) as fa
stepReuse (MkHeapState bs s     as fa) = MkHeapState (s :: bs) (Live 0) as (S fa)

public export
stepAlloc : HeapState -> HeapState
stepAlloc (MkHeapState bs s as fa) = MkHeapState (s :: bs) (Live 0) as (S fa)

0 plusSuccR : (a, b : Nat) -> a + S b = S (a + b)
plusSuccR Z     _ = Refl
plusSuccR (S a) b = cong S (plusSuccR a b)

0 plusZeroR : (a : Nat) -> a + 0 = a
plusZeroR Z     = Refl
plusZeroR (S a) = cong S (plusZeroR a)

-- 2. Perceus RC Conservation & FBIP Reuse Theorems

||| `Dup` followed by `Drop` on a live cell leaves the heap identical
||| (`rc` and `liveCells` unchanged).
public export
0 dupDropCancel : (h : HeapState) -> (0 _ : IsLive h) -> stepDrop (stepDup h) = h
dupDropCancel (MkHeapState _ (Live _) _ _) MkIsLive = Refl

||| FBIP zero-allocation reuse: `Reset` on a unique (`rc = 1`) cell followed by
||| `Reuse` preserves `liveCells` exactly, allocates 0 fresh cells, and leaves `rc = 1`.
public export
0 fbipZeroNetAlloc : (h : HeapState) -> (0 _ : IsUnique h) ->
                     (liveCells (stepReuse (stepResetUnique h)) = liveCells h,
                      (stepReuse (stepResetUnique h)).freshAllocs = h.freshAllocs,
                      focusRc (stepReuse (stepResetUnique h)) = 1)
fbipZeroNetAlloc (MkHeapState _ (Live Z) _ _) MkIsUnique = (Refl, Refl, Refl)

||| `Drop` on a unique (`rc = 1`) cell strictly decreases `liveCells` by 1 and
||| leaves 0 dangling reference count.
public export
0 uniqueDropFreesCell : (h : HeapState) -> (0 _ : IsUnique h) ->
                      (S (liveCells (stepDrop h)) = liveCells h,
                       focusRc (stepDrop h) = 0)
uniqueDropFreesCell (MkHeapState bs (Live Z) as fa) MkIsUnique =
  let eq : (S ((countLiveSlots bs + 0) + countLiveSlots as)
            = (countLiveSlots bs + 1) + countLiveSlots as)
      eq = rewrite plusZeroR (countLiveSlots bs) in
           rewrite plusSuccR (countLiveSlots bs) 0 in
           rewrite plusZeroR (countLiveSlots bs) in Refl
  in (eq, Refl)

-- 3. Erased-Premise Soundness & Eager Totality / Hash-Cons Purity

||| Transitive `refersTo` closure flags checked before trusting an erased proof.
public export
record ClosureProps where
  constructor MkClosureProps
  isTotal            : Bool
  isCovering         : Bool
  isStrictlyPositive : Bool
  hasEscapeHatch     : Bool

public export
trustPremise : ClosureProps -> Bool
trustPremise p =
  p.isTotal && p.isCovering && p.isStrictlyPositive && not p.hasEscapeHatch

public export
guardRequired : ClosureProps -> Bool
guardRequired p = not (trustPremise p)

||| Every untrusted closure unconditionally requires a runtime guard (never UB).
public export
0 untrustedAlwaysGuarded : (p : ClosureProps) -> trustPremise p = False -> guardRequired p = True
untrustedAlwaysGuarded p eq = rewrite eq in Refl

||| Any closure containing an escape hatch is NEVER trusted.
public export
0 escapeHatchNeverTrusted : (p : ClosureProps) -> p.hasEscapeHatch = True -> trustPremise p = False
escapeHatchNeverTrusted (MkClosureProps False _     _     True) Refl = Refl
escapeHatchNeverTrusted (MkClosureProps True  False _     True) Refl = Refl
escapeHatchNeverTrusted (MkClosureProps True  True  False True) Refl = Refl
escapeHatchNeverTrusted (MkClosureProps True  True  True  True) Refl = Refl

||| Converse: a trusted erased premise entails all four closure invariants.
public export
0 trustedClosureSound : (p : ClosureProps) -> trustPremise p = True ->
                        (p.isTotal = True, p.isCovering = True,
                         p.isStrictlyPositive = True, p.hasEscapeHatch = False)
trustedClosureSound (MkClosureProps True True True False) Refl = (Refl, Refl, Refl, Refl)
trustedClosureSound (MkClosureProps False _    _    _    ) prf = absurd prf
trustedClosureSound (MkClosureProps True  False _   _    ) prf = absurd prf
trustedClosureSound (MkClosureProps True  True False _   ) prf = absurd prf
trustedClosureSound (MkClosureProps True  True True True ) prf = absurd prf

||| Totality clears `diverge` (`mustprogress`) but NEVER clears `crash`:
||| eager crashing computations remain non-eliminable.
public export
0 totalityPreservesCrash : (e : Effects) -> e.crash = True ->
                           canEliminate ({ diverge := False } e) = False
totalityPreservesCrash (MkEffects False True _ _ _) Refl = Refl
totalityPreservesCrash (MkEffects True  True _ _ _) Refl = Refl

||| Heap projections share the statement spine with constructors and RC operations.
||| A field read needs a live owner even though it neither allocates nor writes.
public export
0 hashConsPurityBoundary :
  (opCanHashCons OpCon = False,
   opCanHashCons OpReuse = False,
   opCanHashCons OpReset = False,
   opCanHashCons OpDup = False,
   opCanHashCons OpDrop = False,
   opCanHashCons OpField = False,
   opCanHashCons OpTag = False,
   opCanHashCons OpArrayIndex = False,
   opCanHashCons OpArrayView = False,
   opAllocates OpField = False,
   opWritesMemory OpField = False)
hashConsPurityBoundary = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)
