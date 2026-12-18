-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked Apple Silicon DMP pointer-first ordering, 8-byte alignment
||| advancement, and pointer-niche / odd-small-BigInt disjointness theorems.
|||
||| Directly licenses untagged raw-address heap references (Apple Silicon DMP),
||| zero-tag pointer niches, odd-tagged small BigInts (`2*k + 1`), and
||| non-overlapping 8-byte-aligned field packing without runtime tag checks.
module UOp.Proof.Layout

import Data.Fin
import Data.Nat
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Types

%default total

-- 1. 8-Byte-Aligned Valid Heap Addresses & Pointer-Niche Disjointness

||| An 8-byte-aligned non-null heap cell address (`a >= 8` and `8 | a`).
public export
record ValidHeapAddr (a : Nat) where
  constructor MkValidHeapAddr
  0 ge8      : LTE 8 a
  0 aligned8 : Aligned8 a

||| Count-free niche / immediate word encodings that share a 64-bit word with
||| raw heap pointers: small niche tags `< 8` (including null `0` and sentinel
||| `1`) or odd-tagged 63-bit immediate BigInts (`2 * k + 1`).
public export
data NicheAtom : Nat -> Type where
  SmallTag    : (k : Nat) -> (0 lt8 : LTE (S k) 8) -> NicheAtom k
  OddSmallInt : (k : Nat) -> NicheAtom (2 * k + 1)

0 plusSuccR : (a, b : Nat) -> a + S b = S (a + b)
plusSuccR Z     _ = Refl
plusSuccR (S a) b = cong S (plusSuccR a b)

0 oddTwoKPlusOne : (k : Nat) -> isEvenNat (2 * k + 1) = False
oddTwoKPlusOne Z = Refl
oddTwoKPlusOne (S k) =
  let step : (S (k + (S k + 0)) + 1 = S (S ((k + (k + 0)) + 1)))
      step = rewrite plusSuccR k (k + 0) in Refl
  in rewrite step in oddTwoKPlusOne k

0 evenQTimes8 : (q : Nat) -> isEvenNat (q * 8) = True
evenQTimes8 Z     = Refl
evenQTimes8 (S q) = evenQTimes8 q

||| An odd-tagged small BigInt (`2 * k + 1`) can NEVER collide with any
||| 8-byte-aligned heap address (`8 * q`).
public export
0 smallTagDisjointFromAlignedPtr : (k, q : Nat) -> 2 * k + 1 = 8 * q -> Void
smallTagDisjointFromAlignedPtr k q eq =
  let eqEven : (isEvenNat (2 * k + 1) = isEvenNat (q * 8))
      eqEven = cong isEvenNat (trans eq (multCommutative 8 q))
      contra : (False = True)
      contra = trans (sym (oddTwoKPlusOne k)) (trans eqEven (evenQTimes8 q))
  in absurd contra

||| Null (`0`) can NEVER equal a valid heap address (`a >= 8`).
public export
0 nullDisjointFromValidHeap : (a : Nat) -> LTE 8 a -> a = 0 -> Void
nullDisjointFromValidHeap Z ge8 Refl = absurd ge8

||| Every pointer-niche tag (`< 8`) and every odd-tagged small BigInt
||| (`2 * k + 1`) is provably disjoint from every valid 8-byte-aligned heap address.
public export
0 nicheAtomDisjointFromValidHeap : (w : Nat) -> NicheAtom w -> ValidHeapAddr w -> Void
nicheAtomDisjointFromValidHeap k (SmallTag k lt8) (MkValidHeapAddr ge8 _) =
  succNotLTEpred (transitive lt8 ge8)
nicheAtomDisjointFromValidHeap _ (OddSmallInt k) (MkValidHeapAddr _ (MkMultipleOf q eq)) =
  smallTagDisjointFromAlignedPtr k q (trans (sym eq) (multCommutative q 8))

||| Guard-page pure-atom niches (`k < 4096`) can NEVER collide with any
||| OS-mapped heap address (`a >= 4096`, both 4 KiB and 16 KiB targets).
public export
0 guardPageNicheDisjoint : (k, a : Nat) -> LTE (S k) 4096 -> LTE 4096 a -> k = a -> Void
guardPageNicheDisjoint k _ lt ge Refl = succNotLTEpred (transitive lt ge)

-- 2. Scoped Fin-Indexed DMP Pointer-First Ordering Directly Over `UOp.Pass.Layout`

||| Every payload constructor layout places every DMP pointer slot index `i`
||| strictly before every scalar slot index `j` (`Fin`-indexed: out-of-bounds
||| indices are unrepresentable).
public export
0 ctorSlotsPtrFirstOrdered :
  (cl : CtorLayout) -> (i, j : Fin (length (ctorFields cl))) ->
  (atFin (ctorFields cl) i).isDmpPtr = True ->
  (atFin (ctorFields cl) j).isDmpPtr = False ->
  LTE (S (finToNat i)) (finToNat j)
ctorSlotsPtrFirstOrdered cl = slotsPtrFirstOrdered (ctorFields cl) (ctorFieldsPtrFirst cl)

||| Full DMP layout partition soundness directly over `UOp.Pass.Layout`'s real
||| 5-bucket sorter and physical field packer: exact field count is preserved
||| (`length slots = length xs`), AND for every valid `Fin (length slots)` pair
||| `(i, j)`, every DMP pointer slot lies strictly before every scalar slot.
public export
0 dmpLayoutPartitionSound :
  (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
  (xs : List (Nat, Ty)) ->
  ( length (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots = length xs
  , (i, j : Fin (length (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots)) ->
    (atFin (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots i).isDmpPtr = True ->
    (atFin (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots j).isDmpPtr = False ->
    LTE (S (finToNat i)) (finToNat j) )
dmpLayoutPartitionSound rm p cur ma xs =
  ( trans (packFieldsWithLength rm p cur ma (sortFieldsWithReprs rm p xs))
          (sortFieldsWithReprsLength rm p xs)
  , slotsPtrFirstOrdered (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots
      (packFieldsWithPtrFirst rm p cur ma (sortFieldsWithReprs rm p xs)
        (sortFieldsWithReprsPtrFirst rm p xs))
  )

-- 3. 8-Byte-Aligned Offset Advancement & Non-Overlap

public export
alignUp8 : Nat -> Nat
alignUp8 n = alignUp n A8

0 alignUp8AddQ8 : (q, sz : Nat) -> alignUp8 (q * 8 + sz) = q * 8 + alignUp8 sz
alignUp8AddQ8 Z     _  = Refl
alignUp8AddQ8 (S q) sz =
  trans (cong alignUp8 (sym (plusAssociative 8 (q * 8) sz)))
        (trans (cong (8 +) (alignUp8AddQ8 q sz))
               (plusAssociative 8 (q * 8) (alignUp8 sz)))

0 multDistR8 : (a, b : Nat) -> (a + b) * 8 = a * 8 + b * 8
multDistR8 Z     _ = Refl
multDistR8 (S a) b = rewrite multDistR8 a b in plusAssociative 8 (a * 8) (b * 8)

||| Advancing an 8-byte-aligned offset `off` by `alignUp8 sz` preserves 8-byte
||| alignment, guarantees non-overlapping monotonic bounds
||| `off <= off + sz <= alignUp8 (off + sz)`, and commutes with `alignUp8`.
public export
0 alignedAdvancePreservesAlign :
  (off, sz : Nat) -> Aligned8 off ->
  (Aligned8 (off + alignUp8 sz),
   Aligned8 (alignUp8 (off + sz)),
   LTE off (off + sz),
   LTE (off + sz) (alignUp8 (off + sz)),
   alignUp8 (off + sz) = off + alignUp8 sz)
alignedAdvancePreservesAlign off sz (MkMultipleOf q eq) =
  ( MkMultipleOf (q + ceilDiv8 sz)
      (rewrite multDistR8 q (ceilDiv8 sz) in rewrite eq in Refl)
  , alignUpAligned (off + sz) A8
  , lteAddRight off
  , alignUpGe (off + sz) A8
  , rewrite sym eq in alignUp8AddQ8 q sz
  )
