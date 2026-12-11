-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Proof-carrying target-aware physical ADT layouts: zero-word atoms,
||| pure-atom guard-page enums, 256-niche pointer sums, Apple Silicon DMP
||| managed-pointer-first + descending-alignment scalar sorting, and
||| machine-checked alignment / non-overlap invariants.
module UOp.Pass.Layout

import Data.List
import Data.Nat
import UOp.Bits
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

-- Constants matching runtime/Header & core/Mem/Layout.cpp

public export
cellHeaderBytes : Nat
cellHeaderBytes = 8

public export
wordBytes : Nat
wordBytes = 8

public export
builderBytes : Nat
builderBytes = 32

public export
maxPureAtomNiches : Nat
maxPureAtomNiches = 4095

public export
maxCellPointerNiches : Nat
maxCellPointerNiches = 256

-- Erased decidability (zero runtime unary proof allocation)

||| Decidable predicate carrying an ERASED (`0`) witness so runtime decisions
||| never allocate unary proof chains.
public export
data ErasedDec : Type -> Type where
  EYes : (0 prf : p) -> ErasedDec p
  ENo  : (0 contra : p -> Void) -> ErasedDec p

public export
decLTE : (m, n : Nat) -> ErasedDec (LTE m n)
decLTE Z     _     = EYes LTEZero
decLTE (S _) Z     = ENo succNotLTEzero
decLTE (S m) (S n) =
  case decLTE m n of
    EYes p => EYes (LTESucc p)
    ENo  c => ENo (\case LTESucc p => c p)

-- Closed power-of-two field alignments (illegal alignments 0, 3, 5, ... are unrepresentable)

public export
data Align = A1 | A2 | A4 | A8

public export
Eq Align where
  A1 == A1 = True
  A2 == A2 = True
  A4 == A4 = True
  A8 == A8 = True
  _  == _  = False

public export
Show Align where
  show A1 = "1"
  show A2 = "2"
  show A4 = "4"
  show A8 = "8"

public export
alignBytes : Align -> Nat
alignBytes A1 = 1
alignBytes A2 = 2
alignBytes A4 = 4
alignBytes A8 = 8

public export
maxAlign : Align -> Align -> Align
maxAlign A8 _  = A8
maxAlign _  A8 = A8
maxAlign A4 _  = A4
maxAlign _  A4 = A4
maxAlign A2 _  = A2
maxAlign _  A2 = A2
maxAlign A1 A1 = A1

public export
maxOf : Nat -> Nat -> Nat
maxOf a b = if a <= b then b else a

-- Structural ceiling division & exact divisibility witnesses

public export
ceilDiv2 : Nat -> Nat
ceilDiv2 Z         = 0
ceilDiv2 (S Z)     = 1
ceilDiv2 (S (S k)) = S (ceilDiv2 k)

public export
ceilDiv4 : Nat -> Nat
ceilDiv4 Z                 = 0
ceilDiv4 (S Z)             = 1
ceilDiv4 (S (S Z))         = 1
ceilDiv4 (S (S (S Z)))     = 1
ceilDiv4 (S (S (S (S k)))) = S (ceilDiv4 k)

public export
ceilDiv8 : Nat -> Nat
ceilDiv8 Z                                 = 0
ceilDiv8 (S Z)                             = 1
ceilDiv8 (S (S Z))                         = 1
ceilDiv8 (S (S (S Z)))                     = 1
ceilDiv8 (S (S (S (S Z))))                 = 1
ceilDiv8 (S (S (S (S (S Z)))))             = 1
ceilDiv8 (S (S (S (S (S (S Z))))))         = 1
ceilDiv8 (S (S (S (S (S (S (S Z)))))))     = 1
ceilDiv8 (S (S (S (S (S (S (S (S k)))))))) = S (ceilDiv8 k)

public export
ceilDivAlign : Nat -> Align -> Nat
ceilDivAlign n A1 = n
ceilDivAlign n A2 = ceilDiv2 n
ceilDivAlign n A4 = ceilDiv4 n
ceilDivAlign n A8 = ceilDiv8 n

public export
alignUp : Nat -> Align -> Nat
alignUp n a = ceilDivAlign n a * alignBytes a

||| Machine-checked divisibility witness: `n` is an exact multiple of `k`.
public export
data MultipleOf : (k : Nat) -> (n : Nat) -> Type where
  MkMultipleOf : (0 q : Nat) -> (0 prf : q * k = n) -> MultipleOf k n

public export
Aligned8 : Nat -> Type
Aligned8 = MultipleOf 8

public export
zeroAligned8 : Aligned8 0
zeroAligned8 = MkMultipleOf 0 Refl

public export
eightAligned8 : Aligned8 8
eightAligned8 = MkMultipleOf 1 Refl

public export
maxOfAligned8 : {a, b : Nat} -> Aligned8 a -> Aligned8 b -> Aligned8 (maxOf a b)
maxOfAligned8 pa pb with (a <= b)
  _ | True  = pb
  _ | False = pa

||| Universal theorem: `alignUp n a` is ALWAYS an exact multiple of `alignBytes a`.
public export
alignUpAligned : (n : Nat) -> (a : Align) -> MultipleOf (alignBytes a) (alignUp n a)
alignUpAligned n a = MkMultipleOf (ceilDivAlign n a) Refl

multOneRightL : (n : Nat) -> n * 1 = n
multOneRightL Z     = Refl
multOneRightL (S k) = cong S (multOneRightL k)

ceilDiv2Ge : (n : Nat) -> LTE n (ceilDiv2 n * 2)
ceilDiv2Ge Z         = LTEZero
ceilDiv2Ge (S Z)     = LTESucc LTEZero
ceilDiv2Ge (S (S k)) = LTESucc (LTESucc (ceilDiv2Ge k))

ceilDiv4Ge : (n : Nat) -> LTE n (ceilDiv4 n * 4)
ceilDiv4Ge Z                 = LTEZero
ceilDiv4Ge (S Z)             = LTESucc LTEZero
ceilDiv4Ge (S (S Z))         = LTESucc (LTESucc LTEZero)
ceilDiv4Ge (S (S (S Z)))     = LTESucc (LTESucc (LTESucc LTEZero))
ceilDiv4Ge (S (S (S (S k)))) = LTESucc (LTESucc (LTESucc (LTESucc (ceilDiv4Ge k))))

ceilDiv8Ge : (n : Nat) -> LTE n (ceilDiv8 n * 8)
ceilDiv8Ge Z                                 = LTEZero
ceilDiv8Ge (S Z)                             = LTESucc LTEZero
ceilDiv8Ge (S (S Z))                         = LTESucc (LTESucc LTEZero)
ceilDiv8Ge (S (S (S Z)))                     = LTESucc (LTESucc (LTESucc LTEZero))
ceilDiv8Ge (S (S (S (S Z))))                 = LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))
ceilDiv8Ge (S (S (S (S (S Z)))))             = LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))
ceilDiv8Ge (S (S (S (S (S (S Z))))))         = LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))
ceilDiv8Ge (S (S (S (S (S (S (S Z)))))))     = LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))))
ceilDiv8Ge (S (S (S (S (S (S (S (S k)))))))) =
  LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (ceilDiv8Ge k))))))))

||| Universal theorem: `alignUp n a` never moves backward (`n <= alignUp n a`).
public export
alignUpGe : (n : Nat) -> (a : Align) -> LTE n (alignUp n a)
alignUpGe n A1 = rewrite multOneRightL n in reflexive
alignUpGe n A2 = ceilDiv2Ge n
alignUpGe n A4 = ceilDiv4Ge n
alignUpGe n A8 = ceilDiv8Ge n

-- Type size & alignment calculation (mirrors core/Mem/Layout.cpp)

public export
record SizeAlign where
  constructor MkSizeAlign
  byteSize : Nat
  align    : Align

public export
Eq SizeAlign where
  a == b = a.byteSize == b.byteSize && a.align == b.align

public export
Show SizeAlign where
  show sa = "(" ++ show sa.byteSize ++ ", align=" ++ show sa.align ++ ")"

public export
widthSizeAlign : Width -> SizeAlign
widthSizeAlign W8  = MkSizeAlign 1 A1
widthSizeAlign W16 = MkSizeAlign 2 A2
widthSizeAlign W32 = MkSizeAlign 4 A4
widthSizeAlign W64 = MkSizeAlign 8 A8

public export
scalarSizeAlign : Ty -> SizeAlign
scalarSizeAlign TUnit      = MkSizeAlign 0 A1
scalarSizeAlign TBool      = MkSizeAlign 1 A1
scalarSizeAlign (TInt w _) = widthSizeAlign w
scalarSizeAlign TF16       = MkSizeAlign 2 A2
scalarSizeAlign TBF16      = MkSizeAlign 2 A2
scalarSizeAlign TF32       = MkSizeAlign 4 A4
scalarSizeAlign TChar      = MkSizeAlign 4 A4
scalarSizeAlign TBuilder   = MkSizeAlign builderBytes A8
scalarSizeAlign _          = MkSizeAlign wordBytes A8

mutual
  public export
  tySizeAlign : Ty -> SizeAlign
  tySizeAlign (TProd elems) = prodSizeAlign elems 0 A1
  tySizeAlign t             = scalarSizeAlign t

  public export
  prodSizeAlign : List Ty -> Nat -> Align -> SizeAlign
  prodSizeAlign [] off maxAl = MkSizeAlign (alignUp off maxAl) maxAl
  prodSizeAlign (t :: ts) off maxAl =
    let sa = tySizeAlign t
        off' = alignUp off sa.align + sa.byteSize
    in prodSizeAlign ts off' (maxAlign maxAl sa.align)

||| Universal theorem: every Apple Silicon DMP heap pointer type is word-sized `(8, A8)`.
public export
dmpPtrIsWordSized : (t : Ty) -> isDmpPtrTy t = True -> tySizeAlign t = MkSizeAlign 8 A8
dmpPtrIsWordSized (TSum _)      _ = Refl
dmpPtrIsWordSized (TArray _ _)  _ = Refl
dmpPtrIsWordSized (TLArray _ _) _ = Refl
dmpPtrIsWordSized TStr          _ = Refl
dmpPtrIsWordSized TBig          _ = Refl
dmpPtrIsWordSized (TIORef _)    _ = Refl
dmpPtrIsWordSized (TIOArray _)  _ = Refl
dmpPtrIsWordSized (TClosure _)  _ = Refl
dmpPtrIsWordSized (TMemo _)     _ = Refl
dmpPtrIsWordSized TBuffer       _ = Refl
dmpPtrIsWordSized TUnit         p = absurd p
dmpPtrIsWordSized TBool         p = absurd p
dmpPtrIsWordSized (TInt _ _)    p = absurd p
dmpPtrIsWordSized TF64          p = absurd p
dmpPtrIsWordSized TChar         p = absurd p
dmpPtrIsWordSized TBuilder      p = absurd p
dmpPtrIsWordSized THandle       p = absurd p
dmpPtrIsWordSized (TProd _)     p = absurd p
dmpPtrIsWordSized (THolePtr _)  p = absurd p
dmpPtrIsWordSized TReuseTok     p = absurd p
dmpPtrIsWordSized (TForeign _)  p = absurd p
dmpPtrIsWordSized TF32          p = absurd p
dmpPtrIsWordSized TF16          p = absurd p
dmpPtrIsWordSized TBF16         p = absurd p

-- DMP managed-pointer-first + scalars-descending-by-alignment field sorting

public export
scalarsWithAlign : Align -> List (Nat, Ty) -> List (Nat, Ty)
scalarsWithAlign _ [] = []
scalarsWithAlign a ((i, t) :: rest) =
  if not (isDmpPtrTy t) && (tySizeAlign t).align == a
    then (i, t) :: scalarsWithAlign a rest
    else scalarsWithAlign a rest

public export
sortScalarsDesc : List (Nat, Ty) -> List (Nat, Ty)
sortScalarsDesc xs =
     scalarsWithAlign A8 xs
  ++ scalarsWithAlign A4 xs
  ++ scalarsWithAlign A2 xs
  ++ scalarsWithAlign A1 xs

||| Stable Apple Silicon DMP layout permutation:
||| 8-byte managed heap pointers first, followed by scalars descending by alignment
||| (`A8`, `A4`, `A2`, `A1`), preserving each field's `logicalIdx`.
public export
sortFieldsDmp : List (Nat, Ty) -> List (Nat, Ty)
sortFieldsDmp xs = dmpPtrFields xs ++ sortScalarsDesc xs

-- Proofs on `sortFieldsDmp`

allBoolAppend : AllBool p xs -> AllBool p ys -> AllBool p (xs ++ ys)
allBoolAppend ABNil         qy = qy
allBoolAppend (ABCons px r) qy = ABCons px (allBoolAppend r qy)

scalarsWithAlignNotPtr : (a : Align) -> (xs : List (Nat, Ty)) ->
                         AllBool (\ft => not (isDmpPtrTy (Builtin.snd ft))) (scalarsWithAlign a xs)
scalarsWithAlignNotPtr _ [] = ABNil
scalarsWithAlignNotPtr a ((_, t) :: rest) with (isDmpPtrTy t) proof pt
  _ | True  = scalarsWithAlignNotPtr a rest
  _ | False with ((tySizeAlign t).align == a)
    _ | True  = ABCons (rewrite pt in Refl) (scalarsWithAlignNotPtr a rest)
    _ | False = scalarsWithAlignNotPtr a rest

dmpPtrFieldsAllPtr : (xs : List (Nat, Ty)) ->
                     AllBool (\ft => isDmpPtrTy (Builtin.snd ft)) (dmpPtrFields xs)
dmpPtrFieldsAllPtr [] = ABNil
dmpPtrFieldsAllPtr ((_, t) :: rest) with (isDmpPtrTy t) proof pt
  _ | True  = ABCons pt (dmpPtrFieldsAllPtr rest)
  _ | False = dmpPtrFieldsAllPtr rest

ptrFirstConcat : AllBool (\ft => isDmpPtrTy (Builtin.snd ft)) ps ->
                 AllBool (\ft => not (isDmpPtrTy (Builtin.snd ft))) ss ->
                 PtrFirstOrdered (ps ++ ss)
ptrFirstConcat ABNil           okS = PFScalarsOnly okS
ptrFirstConcat (ABCons okP rs) okS = PFPtrCons okP (ptrFirstConcat rs okS)

||| Universal theorem: `sortFieldsDmp` places EVERY DMP pointer strictly before
||| EVERY scalar field.
public export
sortFieldsPtrFirst : (xs : List (Nat, Ty)) -> PtrFirstOrdered (sortFieldsDmp xs)
sortFieldsPtrFirst xs =
  ptrFirstConcat (dmpPtrFieldsAllPtr xs)
    (allBoolAppend (scalarsWithAlignNotPtr A8 xs)
      (allBoolAppend (scalarsWithAlignNotPtr A4 xs)
        (allBoolAppend (scalarsWithAlignNotPtr A2 xs)
          (scalarsWithAlignNotPtr A1 xs))))

lenAppendL : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lenAppendL []        _  = Refl
lenAppendL (_ :: xs) ys = cong S (lenAppendL xs ys)

plusSuccRL : (a, b : Nat) -> a + S b = S (a + b)
plusSuccRL Z     _ = Refl
plusSuccRL (S a) b = cong S (plusSuccRL a b)

bucketsTotalLen : (xs : List (Nat, Ty)) ->
                  length (dmpPtrFields xs)
                  + (length (scalarsWithAlign A8 xs)
                     + (length (scalarsWithAlign A4 xs)
                        + (length (scalarsWithAlign A2 xs)
                           + length (scalarsWithAlign A1 xs)))) = length xs
bucketsTotalLen [] = Refl
bucketsTotalLen ((_, t) :: rest) with (isDmpPtrTy t)
  _ | True = cong S (bucketsTotalLen rest)
  _ | False with ((tySizeAlign t).align)
    _ | A8 =
      rewrite plusSuccRL (length (dmpPtrFields rest))
                (length (scalarsWithAlign A8 rest)
                 + (length (scalarsWithAlign A4 rest)
                    + (length (scalarsWithAlign A2 rest)
                       + length (scalarsWithAlign A1 rest)))) in
      cong S (bucketsTotalLen rest)
    _ | A4 =
      rewrite plusSuccRL (length (scalarsWithAlign A8 rest))
                (length (scalarsWithAlign A4 rest)
                 + (length (scalarsWithAlign A2 rest)
                    + length (scalarsWithAlign A1 rest))) in
      rewrite plusSuccRL (length (dmpPtrFields rest))
                (length (scalarsWithAlign A8 rest)
                 + (length (scalarsWithAlign A4 rest)
                    + (length (scalarsWithAlign A2 rest)
                       + length (scalarsWithAlign A1 rest)))) in
      cong S (bucketsTotalLen rest)
    _ | A2 =
      rewrite plusSuccRL (length (scalarsWithAlign A4 rest))
                (length (scalarsWithAlign A2 rest)
                 + length (scalarsWithAlign A1 rest)) in
      rewrite plusSuccRL (length (scalarsWithAlign A8 rest))
                (length (scalarsWithAlign A4 rest)
                 + (length (scalarsWithAlign A2 rest)
                    + length (scalarsWithAlign A1 rest))) in
      rewrite plusSuccRL (length (dmpPtrFields rest))
                (length (scalarsWithAlign A8 rest)
                 + (length (scalarsWithAlign A4 rest)
                    + (length (scalarsWithAlign A2 rest)
                       + length (scalarsWithAlign A1 rest)))) in
      cong S (bucketsTotalLen rest)
    _ | A1 =
      rewrite plusSuccRL (length (scalarsWithAlign A2 rest))
                (length (scalarsWithAlign A1 rest)) in
      rewrite plusSuccRL (length (scalarsWithAlign A4 rest))
                (length (scalarsWithAlign A2 rest)
                 + length (scalarsWithAlign A1 rest)) in
      rewrite plusSuccRL (length (scalarsWithAlign A8 rest))
                (length (scalarsWithAlign A4 rest)
                 + (length (scalarsWithAlign A2 rest)
                    + length (scalarsWithAlign A1 rest))) in
      rewrite plusSuccRL (length (dmpPtrFields rest))
                (length (scalarsWithAlign A8 rest)
                 + (length (scalarsWithAlign A4 rest)
                    + (length (scalarsWithAlign A2 rest)
                       + length (scalarsWithAlign A1 rest)))) in
      cong S (bucketsTotalLen rest)

||| Universal theorem: `sortFieldsDmp` preserves exact field count (no dropped or duplicated fields).
public export
sortFieldsPreservesLength : (xs : List (Nat, Ty)) -> length (sortFieldsDmp xs) = length xs
sortFieldsPreservesLength xs =
  rewrite lenAppendL (dmpPtrFields xs) (sortScalarsDesc xs) in
  rewrite lenAppendL (scalarsWithAlign A8 xs)
            (scalarsWithAlign A4 xs ++ scalarsWithAlign A2 xs ++ scalarsWithAlign A1 xs) in
  rewrite lenAppendL (scalarsWithAlign A4 xs)
            (scalarsWithAlign A2 xs ++ scalarsWithAlign A1 xs) in
  rewrite lenAppendL (scalarsWithAlign A2 xs) (scalarsWithAlign A1 xs) in
  bucketsTotalLen xs

-- Physical field slots & erased non-overlap / pointer-first invariants

||| Physical field layout slot inside a heap cell.
||| Carries erased (`0`) proof that `byteOffset` is an exact multiple of `alignBytes align`.
public export
record FieldSlot where
  constructor MkFieldSlot
  logicalIdx : Nat
  byteOffset : Nat
  byteSize   : Nat
  align      : Align
  isDmpPtr   : Bool
  ty         : Ty
  0 aligned  : MultipleOf (alignBytes align) byteOffset

public export
Eq FieldSlot where
  a == b = a.logicalIdx == b.logicalIdx
        && a.byteOffset == b.byteOffset
        && a.byteSize   == b.byteSize
        && a.align      == b.align
        && a.isDmpPtr   == b.isDmpPtr
        && a.ty         == b.ty

public export
Show FieldSlot where
  show s = "slot(logical=" ++ show s.logicalIdx
        ++ ", off=" ++ show s.byteOffset
        ++ ", sz=" ++ show s.byteSize
        ++ ", align=" ++ show s.align
        ++ ", ptr=" ++ show s.isDmpPtr
        ++ ", ty=" ++ show s.ty ++ ")"

||| Half-open interval validity witness over `[cursor, endOff)`:
||| every slot starts at or after `cursor`, every adjacent pair is strictly
||| disjoint (`s.byteOffset + s.byteSize <= next.byteOffset`), and all slots
||| finish within `endOff`.
public export
data SlotsValid : (cursor : Nat) -> (endOff : Nat) -> List FieldSlot -> Type where
  SVNil  : (0 fits : LTE cursor endOff) -> SlotsValid cursor endOff []
  SVCons : (0 afterCur : LTE cursor s.byteOffset) ->
           SlotsValid (s.byteOffset + s.byteSize) endOff rest ->
           SlotsValid cursor endOff (s :: rest)

public export
slotsValidWeakenEnd : SlotsValid cur e1 xs -> LTE e1 e2 -> SlotsValid cur e2 xs
slotsValidWeakenEnd (SVNil fits)      le = SVNil (transitive fits le)
slotsValidWeakenEnd (SVCons after rs) le = SVCons after (slotsValidWeakenEnd rs le)

||| Proof that every slot in a list is a non-pointer scalar field.
public export
data SlotsScalarOnly : List FieldSlot -> Type where
  SSNil  : SlotsScalarOnly []
  SSCons : (0 isScalar : not s.isDmpPtr = True) -> SlotsScalarOnly xs -> SlotsScalarOnly (s :: xs)

||| Proof that every `isDmpPtr = True` slot strictly precedes every scalar slot.
public export
data SlotsPtrFirst : List FieldSlot -> Type where
  SPFScalars : SlotsScalarOnly xs -> SlotsPtrFirst xs
  SPFPtrCons : (0 isPtr : s.isDmpPtr = True) -> SlotsPtrFirst xs -> SlotsPtrFirst (s :: xs)

-- Packing ordered fields into physical slots + universal soundness theorems

public export
record PackResult where
  constructor MkPackResult
  endOff   : Nat
  maxAlign : Align
  slots    : List FieldSlot

public export
packFields : Nat -> Align -> List (Nat, Ty) -> PackResult
packFields cur maxAl [] = MkPackResult cur maxAl []
packFields cur maxAl ((li, t) :: rest) =
  let sa : SizeAlign
      sa = tySizeAlign t
      slot = MkFieldSlot li (alignUp cur sa.align) sa.byteSize sa.align (isDmpPtrTy t) t (alignUpAligned cur sa.align)
      res = packFields (alignUp cur sa.align + sa.byteSize) (maxAlign maxAl sa.align) rest
  in MkPackResult res.endOff res.maxAlign (slot :: res.slots)

||| Universal theorem: `packFields` produces strictly header-safe, pairwise
||| non-overlapping, in-bounds `FieldSlot`s.
public export
packFieldsValid : (cur : Nat) -> (ma : Align) -> (fs : List (Nat, Ty)) ->
                  SlotsValid cur (packFields cur ma fs).endOff (packFields cur ma fs).slots
packFieldsValid cur _ [] = SVNil reflexive
packFieldsValid cur ma ((li, t) :: rest) =
  SVCons (alignUpGe cur (tySizeAlign t).align)
         (packFieldsValid (alignUp cur (tySizeAlign t).align + (tySizeAlign t).byteSize)
                          (maxAlign ma (tySizeAlign t).align)
                          rest)

packScalarsAllNotPtr : (cur : Nat) -> (ma : Align) -> (fs : List (Nat, Ty)) ->
                       AllBool (\ft => not (isDmpPtrTy (Builtin.snd ft))) fs ->
                       SlotsScalarOnly (packFields cur ma fs).slots
packScalarsAllNotPtr _ _ [] ABNil = SSNil
packScalarsAllNotPtr cur ma ((li, t) :: rest) (ABCons okHead okRest) =
  SSCons okHead
         (packScalarsAllNotPtr (alignUp cur (tySizeAlign t).align + (tySizeAlign t).byteSize)
                               (maxAlign ma (tySizeAlign t).align)
                               rest okRest)

||| Universal theorem: packing a DMP-ordered field list preserves `SlotsPtrFirst`.
public export
packFieldsPtrFirst : (cur : Nat) -> (ma : Align) -> (fs : List (Nat, Ty)) ->
                     PtrFirstOrdered fs ->
                     SlotsPtrFirst (packFields cur ma fs).slots
packFieldsPtrFirst cur ma fs (PFScalarsOnly okS) =
  SPFScalars (packScalarsAllNotPtr cur ma fs okS)
packFieldsPtrFirst cur ma ((li, t) :: rest) (PFPtrCons okPtr pfRest) =
  SPFPtrCons okPtr
             (packFieldsPtrFirst (alignUp cur (tySizeAlign t).align + (tySizeAlign t).byteSize)
                                 (maxAlign ma (tySizeAlign t).align)
                                 rest pfRest)

-- Sum & constructor layout representations (illegal states unrepresentable)

||| Coarse 4-way layout kind matching `core/Layout.h` `SumLayoutKind`.
public export
data SumLayoutKind = ZeroWord | Single | Niched | Tagged

public export
Eq SumLayoutKind where
  ZeroWord == ZeroWord = True
  Single   == Single   = True
  Niched   == Niched   = True
  Tagged   == Tagged   = True
  _        == _        = False

public export
Show SumLayoutKind where
  show ZeroWord = "ZeroWord"
  show Single   = "Single"
  show Niched   = "Niched"
  show Tagged   = "Tagged"

||| Exact discriminant representation carrying ONLY the fields valid for each
||| layout case plus erased (`0`) range bounds.
public export
data SumRepr : Type where
  SLZeroWord : SumRepr
  SLPureEnum : (nicheCount : Nat) ->
               {auto 0 nonTrivial : LTE 2 nicheCount} ->
               {auto 0 fitsGuardPage : LTE nicheCount 4095} ->
               SumRepr
  SLSingle   : SumRepr
  SLPtrNiche : (untaggedCtor : Nat) -> (firstNiche : Nat) -> (nicheCount : Nat) ->
               {auto 0 hasAtom : LTE 1 nicheCount} ->
               {auto 0 fitsNiche : LTE nicheCount 256} ->
               SumRepr
  SLTagged   : (tagWidth : Width) -> SumRepr

public export
Eq SumRepr where
  SLZeroWord             == SLZeroWord             = True
  SLPureEnum c1          == SLPureEnum c2          = c1 == c2
  SLSingle               == SLSingle               = True
  SLPtrNiche u1 f1 c1    == SLPtrNiche u2 f2 c2    = u1 == u2 && f1 == f2 && c1 == c2
  SLTagged w1            == SLTagged w2            = w1 == w2
  _                      == _                      = False

public export
Show SumRepr where
  show SLZeroWord           = "SLZeroWord"
  show (SLPureEnum c)       = "SLPureEnum(" ++ show c ++ ")"
  show SLSingle             = "SLSingle"
  show (SLPtrNiche u f c)   = "SLPtrNiche(untagged=" ++ show u ++ ", first=" ++ show f ++ ", count=" ++ show c ++ ")"
  show (SLTagged w)         = "SLTagged(u" ++ show w ++ ")"

public export
sumLayoutKind : SumRepr -> SumLayoutKind
sumLayoutKind SLZeroWord         = ZeroWord
sumLayoutKind (SLPureEnum _)     = Niched
sumLayoutKind SLSingle           = Single
sumLayoutKind (SLPtrNiche _ _ _) = Niched
sumLayoutKind (SLTagged _)       = Tagged

||| Constructor physical representation: atoms carry zero fields; payload
||| constructors carry erased proofs of 8-byte alignment, header-safe
||| non-overlapping field intervals, and DMP pointer-first ordering.
public export
data CtorRepr : Type where
  CRAtomZero   : CtorRepr
  CRAtomNiched : CtorRepr
  CRAtomHeader : CtorRepr
  CRPayload    : (totalBytes : Nat) ->
                 (align : Align) ->
                 (ptrFieldCount : Nat) ->
                 (fields : List FieldSlot) ->
                 {0 aligned8 : Aligned8 totalBytes} ->
                 {0 noOverlap : SlotsValid 8 totalBytes fields} ->
                 {0 ptrFirst : SlotsPtrFirst fields} ->
                 CtorRepr

public export
record CtorLayout where
  constructor MkCtorLayout
  ctorId : Nat
  repr   : CtorRepr

public export
ctorIsAtom : CtorLayout -> Bool
ctorIsAtom cl = case cl.repr of
  CRPayload _ _ _ _ => False
  _                 => True

public export
ctorTotalBytes : CtorLayout -> Nat
ctorTotalBytes cl = case cl.repr of
  CRAtomZero        => 0
  CRAtomNiched      => 0
  CRAtomHeader      => cellHeaderBytes
  CRPayload tb _ _ _ => tb

public export
0 ctorTotalAligned8 : (cl : CtorLayout) -> Aligned8 (ctorTotalBytes cl)
ctorTotalAligned8 (MkCtorLayout _ CRAtomZero)                         = zeroAligned8
ctorTotalAligned8 (MkCtorLayout _ CRAtomNiched)                       = zeroAligned8
ctorTotalAligned8 (MkCtorLayout _ CRAtomHeader)                       = eightAligned8
ctorTotalAligned8 (MkCtorLayout _ (CRPayload _ _ _ _ {aligned8 = p})) = p

public export
ctorAlign : CtorLayout -> Align
ctorAlign cl = case cl.repr of
  CRAtomZero        => A1
  CRAtomNiched      => A8
  CRAtomHeader      => A8
  CRPayload _ a _ _ => a

public export
ctorPtrFieldCount : CtorLayout -> Nat
ctorPtrFieldCount cl = case cl.repr of
  CRPayload _ _ pc _ => pc
  _                  => 0

public export
ctorFields : CtorLayout -> List FieldSlot
ctorFields cl = case cl.repr of
  CRPayload _ _ _ fs => fs
  _                  => []

public export
findLogicalField : Nat -> CtorLayout -> Maybe FieldSlot
findLogicalField li cl = go (ctorFields cl)
  where
    go : List FieldSlot -> Maybe FieldSlot
    go [] = Nothing
    go (s :: ss) = if s.logicalIdx == li then Just s else go ss

public export
record SumLayoutInfo where
  constructor MkSumLayoutInfo
  sumId         : Nat
  repr          : SumRepr
  maxCellBytes  : Nat
  ctors         : List CtorLayout
  0 maxAligned8 : Aligned8 maxCellBytes

public export
sumKind : SumLayoutInfo -> SumLayoutKind
sumKind info = sumLayoutKind info.repr

public export
findCtor : Nat -> SumLayoutInfo -> Maybe CtorLayout
findCtor cid info = go info.ctors
  where
    go : List CtorLayout -> Maybe CtorLayout
    go [] = Nothing
    go (c :: cs) = if c.ctorId == cid then Just c else go cs

public export
record LayoutTable where
  constructor MkLayoutTable
  target : HwTarget
  sums   : List SumLayoutInfo

public export
findSum : Nat -> LayoutTable -> Maybe SumLayoutInfo
findSum sid tbl = go tbl.sums
  where
    go : List SumLayoutInfo -> Maybe SumLayoutInfo
    go [] = Nothing
    go (s :: ss) = if s.sumId == sid then Just s else go ss

public export
tySize : Ty -> Nat
tySize t = (tySizeAlign t).byteSize

public export
tyAlign : Ty -> Align
tyAlign t = (tySizeAlign t).align

-- Layout computation (mirrors core/Mem/Layout.cpp)

indexList : Nat -> List a -> List (Nat, a)
indexList _ []        = []
indexList i (x :: xs) = (i, x) :: indexList (S i) xs

countCtorKinds : Nat -> List (List Ty) -> (Nat, Nat, Nat)
countCtorKinds _ [] = (0, 0, 0)
countCtorKinds i (fs :: rest) =
  let (p, a, sole) = countCtorKinds (S i) rest
  in case fs of
       [] => (p, S a, sole)
       _  => (S p, a, i)

tagWidthForCount : Nat -> Width
tagWidthForCount n =
  if n <= 256 then W8
  else if n <= 65536 then W16
  else W32

classifySumRepr : Nat -> Nat -> Nat -> Nat -> SumRepr
classifySumRepr numCtors payloadCtors atomCtors solePayload =
  if numCtors == 0 || (numCtors == 1 && atomCtors == 1) then SLZeroWord
  else if payloadCtors == 0 then
    case (decLTE 2 atomCtors, decLTE atomCtors maxPureAtomNiches) of
      (EYes p2, EYes pMax) => SLPureEnum atomCtors {nonTrivial = p2} {fitsGuardPage = pMax}
      _                    => SLTagged (tagWidthForCount numCtors)
  else if numCtors == 1 then SLSingle
  else if payloadCtors == 1 then
    case (decLTE 1 atomCtors, decLTE atomCtors maxCellPointerNiches) of
      (EYes p1, EYes pMax) => SLPtrNiche solePayload 0 atomCtors {hasAtom = p1} {fitsNiche = pMax}
      _                    => SLTagged (tagWidthForCount numCtors)
  else SLTagged (tagWidthForCount numCtors)

buildCtorLayout : SumRepr -> Nat -> List Ty -> CtorLayout
buildCtorLayout srepr cid [] =
  let crepr = case srepr of
        SLZeroWord       => CRAtomZero
        SLPureEnum _     => CRAtomNiched
        SLPtrNiche _ _ _ => CRAtomNiched
        SLSingle         => CRAtomHeader
        SLTagged _       => CRAtomHeader
  in MkCtorLayout cid crepr
buildCtorLayout _ cid logical@(_ :: _) =
  let indexed : List (Nat, Ty)
      indexed = indexList 0 logical
      ordered : List (Nat, Ty)
      ordered = sortFieldsDmp indexed
      ptrCnt  : Nat
      ptrCnt  = length (dmpPtrFields indexed)
      packed  : PackResult
      packed  = packFields cellHeaderBytes A8 ordered
      0 pAl8  : Aligned8 (alignUp packed.endOff A8)
      pAl8    = alignUpAligned packed.endOff A8
      0 pVal  : SlotsValid 8 (alignUp packed.endOff A8) packed.slots
      pVal    = slotsValidWeakenEnd (packFieldsValid cellHeaderBytes A8 ordered) (alignUpGe packed.endOff A8)
      0 pPtr  : SlotsPtrFirst packed.slots
      pPtr    = packFieldsPtrFirst cellHeaderBytes A8 ordered (sortFieldsPtrFirst indexed)
  in MkCtorLayout cid (CRPayload (alignUp packed.endOff A8) packed.maxAlign ptrCnt packed.slots
                         {aligned8 = pAl8} {noOverlap = pVal} {ptrFirst = pPtr})

buildCtorLayouts : SumRepr -> Nat -> List (List Ty) -> List CtorLayout
buildCtorLayouts _ _ [] = []
buildCtorLayouts sr i (fs :: rest) =
  buildCtorLayout sr i fs :: buildCtorLayouts sr (S i) rest

record AlignedBytes where
  constructor MkAlignedBytes
  bytes      : Nat
  0 aligned8 : Aligned8 bytes

foldMaxCellBytes : AlignedBytes -> List CtorLayout -> AlignedBytes
foldMaxCellBytes acc [] = acc
foldMaxCellBytes (MkAlignedBytes b p) (cl :: rest) =
  foldMaxCellBytes (MkAlignedBytes (maxOf b (ctorTotalBytes cl))
                                   (maxOfAligned8 p (ctorTotalAligned8 cl)))
                   rest

public export
computeSumLayout : Nat -> List (List Ty) -> SumLayoutInfo
computeSumLayout sid ctorsList =
  let numCtors = length ctorsList
      (payloadCtors, atomCtors, solePayload) = countCtorKinds 0 ctorsList
      srepr = classifySumRepr numCtors payloadCtors atomCtors solePayload
      ctorLayouts = buildCtorLayouts srepr 0 ctorsList
      initMax : AlignedBytes
      initMax = case srepr of
        SLZeroWord   => MkAlignedBytes 0 zeroAligned8
        SLPureEnum _ => MkAlignedBytes 0 zeroAligned8
        _            => MkAlignedBytes cellHeaderBytes eightAligned8
  in case foldMaxCellBytes initMax ctorLayouts of
       MkAlignedBytes maxB maxP => MkSumLayoutInfo sid srepr maxB ctorLayouts maxP

||| Compute target-aware proof-carrying physical layouts for every sum declared in `mod`.
public export
computeLayouts : UIRModule -> HwTarget -> LayoutTable
computeLayouts mod tgt =
  MkLayoutTable tgt (map (\(sid, cs) => computeSumLayout sid cs) mod.sums)
