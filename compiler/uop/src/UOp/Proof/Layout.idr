-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked Apple Silicon DMP pointer-first ordering, 8-byte alignment
||| advancement, and pointer-niche / odd-small-BigInt disjointness theorems.
|||
||| Directly licenses untagged raw-address heap references (Apple Silicon DMP),
||| zero-tag pointer niches, odd-tagged small BigInts (`2*k + 1`), and
||| non-overlapping 8-byte-aligned field packing without runtime tag checks.
module UOp.Proof.Layout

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

plusSuccR : (a, b : Nat) -> a + S b = S (a + b)
plusSuccR Z     _ = Refl
plusSuccR (S a) b = cong S (plusSuccR a b)

plusZeroR : (a : Nat) -> a + 0 = a
plusZeroR Z     = Refl
plusZeroR (S a) = cong S (plusZeroR a)

oddTwoKPlusOne : (k : Nat) -> isEvenNat (2 * k + 1) = False
oddTwoKPlusOne Z = Refl
oddTwoKPlusOne (S k) =
  let step : (S (k + (S k + 0)) + 1 = S (S ((k + (k + 0)) + 1)))
      step = rewrite plusSuccR k (k + 0) in Refl
  in rewrite step in oddTwoKPlusOne k

evenQTimes8 : (q : Nat) -> isEvenNat (q * 8) = True
evenQTimes8 Z     = Refl
evenQTimes8 (S q) = evenQTimes8 q

||| An odd-tagged small BigInt (`2 * k + 1`) can NEVER collide with any
||| 8-byte-aligned heap address (`8 * q`).
public export
smallTagDisjointFromAlignedPtr : (k, q : Nat) -> 2 * k + 1 = 8 * q -> Void
smallTagDisjointFromAlignedPtr k q eq =
  let eqEven : (isEvenNat (2 * k + 1) = isEvenNat (q * 8))
      eqEven = cong isEvenNat (trans eq (multCommutative 8 q))
      contra : (False = True)
      contra = trans (sym (oddTwoKPlusOne k)) (trans eqEven (evenQTimes8 q))
  in absurd contra

||| Null (`0`) can NEVER equal a valid heap address (`a >= 8`).
public export
nullDisjointFromValidHeap : (a : Nat) -> LTE 8 a -> a = 0 -> Void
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
guardPageNicheDisjoint : (k, a : Nat) -> LTE (S k) 4096 -> LTE 4096 a -> k = a -> Void
guardPageNicheDisjoint k _ lt ge Refl = succNotLTEpred (transitive lt ge)

-- 2. Apple Silicon DMP Pointer-First Partition & Positional Ordering

allBoolNth : (xs : List a) -> (i : Nat) -> AllBool p xs -> listNth i xs = Just x -> p x = True
allBoolNth []        _     ABNil          eq = absurd eq
allBoolNth (_ :: _)  Z     (ABCons px _)  Refl = px
allBoolNth (_ :: xs) (S i) (ABCons _ pxs) eq = allBoolNth xs i pxs eq

nthAppendMustBeInR : (ps, ss : List a) -> (i : Nat) ->
                     AllBool p ps -> listNth i (ps ++ ss) = Just x -> p x = False ->
                     LTE (length ps) i
nthAppendMustBeInR []        _  _     ABNil          _  _ = LTEZero
nthAppendMustBeInR (_ :: _)  _  Z     (ABCons px _)  Refl fx = absurd (trans (sym px) fx)
nthAppendMustBeInR (_ :: ps) ss (S i) (ABCons _ pps) eq fx =
  LTESucc (nthAppendMustBeInR ps ss i pps eq fx)

nthAppendMustBeInL : (ps, ss : List a) -> (i : Nat) ->
                     AllBool q ss -> listNth i (ps ++ ss) = Just x -> q x = False ->
                     LTE (S i) (length ps)
nthAppendMustBeInL []        ss i     qss eq fx =
  absurd (trans (sym (allBoolNth ss i qss eq)) fx)
nthAppendMustBeInL (_ :: _)  _  Z     _   _  _  = LTESucc LTEZero
nthAppendMustBeInL (_ :: ps) ss (S i) qss eq fx =
  LTESucc (nthAppendMustBeInL ps ss i qss eq fx)

dmpPtrsAllPtr : (xs : List (Nat, Ty)) ->
                AllBool (\ft => isDmpPtrTy (Builtin.snd ft)) (dmpPtrFields xs)
dmpPtrsAllPtr [] = ABNil
dmpPtrsAllPtr ((_, t) :: rest) with (isDmpPtrTy t) proof pt
  _ | True  = ABCons pt (dmpPtrsAllPtr rest)
  _ | False = dmpPtrsAllPtr rest

dmpScalarsAllNotPtr : (xs : List (Nat, Ty)) ->
                      AllBool (\ft => not (isDmpPtrTy (Builtin.snd ft))) (dmpScalarFields xs)
dmpScalarsAllNotPtr [] = ABNil
dmpScalarsAllNotPtr ((_, t) :: rest) with (isDmpPtrTy t) proof pt
  _ | True  = dmpScalarsAllNotPtr rest
  _ | False = ABCons (rewrite pt in Refl) (dmpScalarsAllNotPtr rest)

dmpCountPreserved : (xs : List (Nat, Ty)) ->
                    length (dmpPtrFields xs) + length (dmpScalarFields xs) = length xs
dmpCountPreserved [] = Refl
dmpCountPreserved ((_, t) :: rest) with (isDmpPtrTy t)
  _ | True  = cong S (dmpCountPreserved rest)
  _ | False = rewrite plusSuccR (length (dmpPtrFields rest)) (length (dmpScalarFields rest)) in
              cong S (dmpCountPreserved rest)

||| Apple Silicon DMP partition theorem: splitting fields into `(managed, scalar)`
||| preserves exact field multiset count (`length managed + length scalar = length all`),
||| AND every managed heap-pointer field index `i` lies strictly before every
||| scalar field index `j` (`i < j`).
public export
dmpPartitionOrdered :
  (xs : List (Nat, Ty)) ->
  (length (dmpPtrFields xs) + length (dmpScalarFields xs) = length xs,
   (i, j : Nat) -> (f1, f2 : (Nat, Ty)) ->
   listNth i (dmpSortFields xs) = Just f1 -> isDmpPtrTy (Builtin.snd f1) = True ->
   listNth j (dmpSortFields xs) = Just f2 -> isDmpPtrTy (Builtin.snd f2) = False ->
   LTE (S i) j)
dmpPartitionOrdered xs =
  ( dmpCountPreserved xs
  , \i, j, f1, f2, eq1, p1, eq2, p2 =>
      let ltCut : LTE (S i) (length (dmpPtrFields xs))
          ltCut = nthAppendMustBeInL (dmpPtrFields xs) (dmpScalarFields xs) i
                    (dmpScalarsAllNotPtr xs) eq1 (rewrite p1 in Refl)
          geCut : LTE (length (dmpPtrFields xs)) j
          geCut = nthAppendMustBeInR (dmpPtrFields xs) (dmpScalarFields xs) j
                    (dmpPtrsAllPtr xs) eq2 p2
      in transitive ltCut geCut
  )

-- 3. 8-Byte-Aligned Offset Advancement & Non-Overlap

public export
alignUp8 : Nat -> Nat
alignUp8 n = alignUp n A8

alignUp8AddQ8 : (q, sz : Nat) -> alignUp8 (q * 8 + sz) = q * 8 + alignUp8 sz
alignUp8AddQ8 Z     _  = Refl
alignUp8AddQ8 (S q) sz =
  trans (cong alignUp8 (sym (plusAssociative 8 (q * 8) sz)))
        (trans (cong (8 +) (alignUp8AddQ8 q sz))
               (plusAssociative 8 (q * 8) (alignUp8 sz)))

multDistR8 : (a, b : Nat) -> (a + b) * 8 = a * 8 + b * 8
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
