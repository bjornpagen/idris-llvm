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

-- Monomorphic total Red-Black maps & sets (`NatMap`, `NatSet`, `StrMap`)
-- Zero interface dictionary overhead, O(log N) lookup/insert/update.

public export
data RBColor = RBRed | RBBlack

public export
data NatMap : Type -> Type where
  NME : NatMap v
  NMT : RBColor -> NatMap v -> Nat -> v -> NatMap v -> NatMap v

public export
nmEmpty : NatMap v
nmEmpty = NME

public export
nmIsEmpty : NatMap v -> Bool
nmIsEmpty NME = True
nmIsEmpty _   = False

public export
nmLookup : Nat -> NatMap v -> Maybe v
nmLookup _ NME = Nothing
nmLookup k (NMT _ l nk nv r) =
  if k < nk then nmLookup k l
  else if k > nk then nmLookup k r
  else Just nv

nmBalance : RBColor -> NatMap v -> Nat -> v -> NatMap v -> NatMap v
nmBalance RBBlack (NMT RBRed (NMT RBRed a x vx b) y vy c) z vz d =
  NMT RBRed (NMT RBBlack a x vx b) y vy (NMT RBBlack c z vz d)
nmBalance RBBlack (NMT RBRed a x vx (NMT RBRed b y vy c)) z vz d =
  NMT RBRed (NMT RBBlack a x vx b) y vy (NMT RBBlack c z vz d)
nmBalance RBBlack a x vx (NMT RBRed (NMT RBRed b y vy c) z vz d) =
  NMT RBRed (NMT RBBlack a x vx b) y vy (NMT RBBlack c z vz d)
nmBalance RBBlack a x vx (NMT RBRed b y vy (NMT RBRed c z vz d)) =
  NMT RBRed (NMT RBBlack a x vx b) y vy (NMT RBBlack c z vz d)
nmBalance col l k v r = NMT col l k v r

nmBlacken : NatMap v -> NatMap v
nmBlacken (NMT _ l k v r) = NMT RBBlack l k v r
nmBlacken NME             = NME

nmIns : Nat -> v -> NatMap v -> NatMap v
nmIns k v NME = NMT RBRed NME k v NME
nmIns k v (NMT col l nk nv r) =
  if k < nk then nmBalance col (nmIns k v l) nk nv r
  else if k > nk then nmBalance col l nk nv (nmIns k v r)
  else NMT col l k v r

public export
nmInsert : Nat -> v -> NatMap v -> NatMap v
nmInsert k v t = nmBlacken (nmIns k v t)

nmAddGo : Nat -> Nat -> NatMap Nat -> NatMap Nat
nmAddGo k d NME = NMT RBRed NME k d NME
nmAddGo k d (NMT col l nk nv r) =
  if k < nk then nmBalance col (nmAddGo k d l) nk nv r
  else if k > nk then nmBalance col l nk nv (nmAddGo k d r)
  else NMT col l k (nv + d) r

public export
nmAdd : Nat -> Nat -> NatMap Nat -> NatMap Nat
nmAdd k d t = nmBlacken (nmAddGo k d t)

nmSubGo : Nat -> Nat -> NatMap Nat -> NatMap Nat
nmSubGo k _ NME = NME
nmSubGo k d (NMT col l nk nv r) =
  if k < nk then NMT col (nmSubGo k d l) nk nv r
  else if k > nk then NMT col l nk nv (nmSubGo k d r)
  else NMT col l k (minus nv d) r

public export
nmSub : Nat -> Nat -> NatMap Nat -> NatMap Nat
nmSub = nmSubGo

nmConsGo : Nat -> v -> NatMap (List v) -> NatMap (List v)
nmConsGo k v NME = NMT RBRed NME k [v] NME
nmConsGo k v (NMT col l nk nv r) =
  if k < nk then nmBalance col (nmConsGo k v l) nk nv r
  else if k > nk then nmBalance col l nk nv (nmConsGo k v r)
  else NMT col l k (v :: nv) r

public export
nmCons : Nat -> v -> NatMap (List v) -> NatMap (List v)
nmCons k v t = nmBlacken (nmConsGo k v t)

public export
nmFromList : List (Nat, v) -> NatMap v
nmFromList xs = go xs NME
  where
    go : List (Nat, v) -> NatMap v -> NatMap v
    go [] acc = acc
    go ((k, v) :: rest) acc = go rest (nmInsert k v acc)

public export
nmFromIndexed : Nat -> List v -> NatMap v
nmFromIndexed start xs = go start xs NME
  where
    go : Nat -> List v -> NatMap v -> NatMap v
    go _ [] acc = acc
    go idx (x :: rest) acc = go (S idx) rest (nmInsert idx x acc)

public export
nmToList : NatMap v -> List (Nat, v)
nmToList t = go t []
  where
    go : NatMap v -> List (Nat, v) -> List (Nat, v)
    go NME acc = acc
    go (NMT _ l k v r) acc = go l ((k, v) :: go r acc)

public export
nmValues : NatMap v -> List v
nmValues t = go t []
  where
    go : NatMap v -> List v -> List v
    go NME acc = acc
    go (NMT _ l _ v r) acc = go l (v :: go r acc)

public export
NatSet : Type
NatSet = NatMap ()

public export
nsEmpty : NatSet
nsEmpty = NME

public export
nsIsEmpty : NatSet -> Bool
nsIsEmpty = nmIsEmpty

public export
nsMember : Nat -> NatSet -> Bool
nsMember k s =
  case nmLookup k s of
    Just _  => True
    Nothing => False

public export
nsInsert : Nat -> NatSet -> NatSet
nsInsert k s = nmInsert k () s

public export
nsFromList : List Nat -> NatSet
nsFromList xs = go xs NME
  where
    go : List Nat -> NatSet -> NatSet
    go [] acc = acc
    go (k :: rest) acc = go rest (nsInsert k acc)

public export
data StrMap : Type -> Type where
  SME : StrMap v
  SMT : RBColor -> StrMap v -> String -> v -> StrMap v -> StrMap v

public export
smEmpty : StrMap v
smEmpty = SME

public export
smLookup : String -> StrMap v -> Maybe v
smLookup _ SME = Nothing
smLookup k (SMT _ l nk nv r) =
  case compare k nk of
    LT => smLookup k l
    GT => smLookup k r
    EQ => Just nv

smBalance : RBColor -> StrMap v -> String -> v -> StrMap v -> StrMap v
smBalance RBBlack (SMT RBRed (SMT RBRed a x vx b) y vy c) z vz d =
  SMT RBRed (SMT RBBlack a x vx b) y vy (SMT RBBlack c z vz d)
smBalance RBBlack (SMT RBRed a x vx (SMT RBRed b y vy c)) z vz d =
  SMT RBRed (SMT RBBlack a x vx b) y vy (SMT RBBlack c z vz d)
smBalance RBBlack a x vx (SMT RBRed (SMT RBRed b y vy c) z vz d) =
  SMT RBRed (SMT RBBlack a x vx b) y vy (SMT RBBlack c z vz d)
smBalance RBBlack a x vx (SMT RBRed b y vy (SMT RBRed c z vz d)) =
  SMT RBRed (SMT RBBlack a x vx b) y vy (SMT RBBlack c z vz d)
smBalance col l k v r = SMT col l k v r

smIns : String -> v -> StrMap v -> StrMap v
smIns k v SME = SMT RBRed SME k v SME
smIns k v (SMT col l nk nv r) =
  case compare k nk of
    LT => smBalance col (smIns k v l) nk nv r
    GT => smBalance col l nk nv (smIns k v r)
    EQ => SMT col l k v r

public export
smInsert : String -> v -> StrMap v -> StrMap v
smInsert k v t =
  case smIns k v t of
    SMT _ l nk nv r => SMT RBBlack l nk nv r
    SME             => SME

public export
smFromList : List (String, v) -> StrMap v
smFromList xs = go xs SME
  where
    go : List (String, v) -> StrMap v -> StrMap v
    go [] acc = acc
    go ((k, v) :: rest) acc = go rest (smInsert k v acc)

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
scalarSizeAlign TUnit        = MkSizeAlign 0 A1
scalarSizeAlign TBool        = MkSizeAlign 1 A1
scalarSizeAlign (TInt w _)   = widthSizeAlign w
scalarSizeAlign TF8E4M3      = MkSizeAlign 1 A1
scalarSizeAlign TF8E5M2      = MkSizeAlign 1 A1
scalarSizeAlign (TPacked4 _) = MkSizeAlign 1 A1
scalarSizeAlign TF16         = MkSizeAlign 2 A2
scalarSizeAlign TBF16        = MkSizeAlign 2 A2
scalarSizeAlign TF32         = MkSizeAlign 4 A4
scalarSizeAlign TChar        = MkSizeAlign 4 A4
scalarSizeAlign TBuilder     = MkSizeAlign builderBytes A8
scalarSizeAlign _            = MkSizeAlign wordBytes A8

mutual
  public export
  tySizeAlign : Ty -> SizeAlign
  tySizeAlign (TProd elems) = prodSizeAlign elems 0 A1
  tySizeAlign (TVec n el)   =
    case tySizeAlign el of
      MkSizeAlign esz al =>
        let tot = n * esz
            val = if tot >= 8 then A8
                  else if tot >= 4 then maxAlign A4 al
                  else if tot >= 2 then maxAlign A2 al
                  else al
        in MkSizeAlign tot val
  tySizeAlign t             = scalarSizeAlign t

  public export
  prodSizeAlign : List Ty -> Nat -> Align -> SizeAlign
  prodSizeAlign [] off maxAl = MkSizeAlign (alignUp off maxAl) maxAl
  prodSizeAlign (t :: ts) off maxAl =
    case tySizeAlign t of
      MkSizeAlign bsz al =>
        prodSizeAlign ts (alignUp off al + bsz) (maxAlign maxAl al)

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
dmpPtrIsWordSized TF8E4M3       p = absurd p
dmpPtrIsWordSized TF8E5M2       p = absurd p
dmpPtrIsWordSized (TPacked4 _)  p = absurd p
dmpPtrIsWordSized (TVec _ _)    p = absurd p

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
packStep : (li : Nat) -> (off : Nat) -> (bsz : Nat) -> (al : Align) -> (t : Ty) ->
           (0 alPrf : MultipleOf (alignBytes al) off) -> PackResult -> PackResult
packStep li off bsz al t alPrf (MkPackResult endOff' maxAl' slots') =
  MkPackResult endOff' maxAl' (MkFieldSlot li off bsz al (isDmpPtrTy t) t alPrf :: slots')

packStepValid : (cur, li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
                (0 le : LTE cur off) ->
                (0 p : MultipleOf (alignBytes al) off) ->
                (r : PackResult) ->
                SlotsValid (off + bsz) r.endOff r.slots ->
                SlotsValid cur (packStep li off bsz al t p r).endOff (packStep li off bsz al t p r).slots
packStepValid _ _ _ _ _ _ le _ (MkPackResult _ _ _) rv = SVCons le rv

packStepScalar : (li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
                 (0 okH : not (isDmpPtrTy t) = True) ->
                 (0 p : MultipleOf (alignBytes al) off) ->
                 (r : PackResult) ->
                 SlotsScalarOnly r.slots ->
                 SlotsScalarOnly (packStep li off bsz al t p r).slots
packStepScalar _ _ _ _ _ okH _ (MkPackResult _ _ _) rs = SSCons okH rs

packStepPtr : (li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
              (0 okP : isDmpPtrTy t = True) ->
              (0 p : MultipleOf (alignBytes al) off) ->
              (r : PackResult) ->
              SlotsPtrFirst r.slots ->
              SlotsPtrFirst (packStep li off bsz al t p r).slots
packStepPtr _ _ _ _ _ okP _ (MkPackResult _ _ _) rp = SPFPtrCons okP rp

-- Evaluate tySizeAlign and the recursive PackResult strictly once per field via
-- case + packStep so wide constructors pack in O(K) instead of O(3^K).
public export
packFields : Nat -> Align -> List (Nat, Ty) -> PackResult
packFields cur maxAl [] = MkPackResult cur maxAl []
packFields cur maxAl ((li, t) :: rest) =
  case tySizeAlign t of
    MkSizeAlign bsz al =>
      packStep li (alignUp cur al) bsz al t (alignUpAligned cur al)
        (packFields (alignUp cur al + bsz) (maxAlign maxAl al) rest)

||| Universal theorem: `packFields` produces strictly header-safe, pairwise
||| non-overlapping, in-bounds `FieldSlot`s.
public export
packFieldsValid : (cur : Nat) -> (ma : Align) -> (fs : List (Nat, Ty)) ->
                  SlotsValid cur (packFields cur ma fs).endOff (packFields cur ma fs).slots
packFieldsValid cur _ [] = SVNil reflexive
packFieldsValid cur ma ((li, t) :: rest) with (tySizeAlign t)
  _ | MkSizeAlign bsz al =
    packStepValid cur li (alignUp cur al) bsz al t (alignUpGe cur al) (alignUpAligned cur al)
      (packFields (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packFieldsValid (alignUp cur al + bsz) (maxAlign ma al) rest)

packScalarsAllNotPtr : (cur : Nat) -> (ma : Align) -> (fs : List (Nat, Ty)) ->
                       AllBool (\ft => not (isDmpPtrTy (Builtin.snd ft))) fs ->
                       SlotsScalarOnly (packFields cur ma fs).slots
packScalarsAllNotPtr _ _ [] ABNil = SSNil
packScalarsAllNotPtr cur ma ((li, t) :: rest) (ABCons okHead okRest) with (tySizeAlign t)
  _ | MkSizeAlign bsz al =
    packStepScalar li (alignUp cur al) bsz al t okHead (alignUpAligned cur al)
      (packFields (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packScalarsAllNotPtr (alignUp cur al + bsz) (maxAlign ma al) rest okRest)

||| Universal theorem: packing a DMP-ordered field list preserves `SlotsPtrFirst`.
public export
packFieldsPtrFirst : (cur : Nat) -> (ma : Align) -> (fs : List (Nat, Ty)) ->
                     PtrFirstOrdered fs ->
                     SlotsPtrFirst (packFields cur ma fs).slots
packFieldsPtrFirst cur ma fs (PFScalarsOnly okS) =
  SPFScalars (packScalarsAllNotPtr cur ma fs okS)
packFieldsPtrFirst cur ma ((li, t) :: rest) (PFPtrCons okPtr pfRest) with (tySizeAlign t)
  _ | MkSizeAlign bsz al =
    packStepPtr li (alignUp cur al) bsz al t okPtr (alignUpAligned cur al)
      (packFields (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packFieldsPtrFirst (alignUp cur al + bsz) (maxAlign ma al) rest pfRest)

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
  ctorMap       : NatMap CtorLayout
  0 maxAligned8 : Aligned8 maxCellBytes

public export
sumKind : SumLayoutInfo -> SumLayoutKind
sumKind info = sumLayoutKind info.repr

public export
findCtor : Nat -> SumLayoutInfo -> Maybe CtorLayout
findCtor cid info = nmLookup cid info.ctorMap

public export
record LayoutTable where
  constructor MkLayoutTable
  target : HwTarget
  sums   : List SumLayoutInfo
  sumMap : NatMap SumLayoutInfo

public export
findSum : Nat -> LayoutTable -> Maybe SumLayoutInfo
findSum sid tbl = nmLookup sid tbl.sumMap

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

finishCtorLayout : Nat -> (ordered : List (Nat, Ty)) -> Nat ->
                   (packed : PackResult) ->
                   (0 eqP : packed = packFields 8 A8 ordered) ->
                   (0 pOrd : PtrFirstOrdered ordered) ->
                   CtorLayout
finishCtorLayout cid ordered ptrCnt (MkPackResult endOff' maxAl' slots') eqP pOrd =
  let 0 rawVal : SlotsValid 8 (packFields 8 A8 ordered).endOff (packFields 8 A8 ordered).slots
      rawVal = packFieldsValid 8 A8 ordered
      0 valEnd : SlotsValid 8 endOff' slots'
      valEnd = replace {p = \pr => SlotsValid 8 pr.endOff pr.slots} (sym eqP) rawVal
      0 pVal : SlotsValid 8 (alignUp endOff' A8) slots'
      pVal   = slotsValidWeakenEnd valEnd (alignUpGe endOff' A8)
      0 rawPtr : SlotsPtrFirst (packFields 8 A8 ordered).slots
      rawPtr = packFieldsPtrFirst 8 A8 ordered pOrd
      0 pPtr : SlotsPtrFirst slots'
      pPtr   = replace {p = \pr => SlotsPtrFirst pr.slots} (sym eqP) rawPtr
  in MkCtorLayout cid (CRPayload (alignUp endOff' A8) maxAl' ptrCnt slots'
                         {aligned8 = alignUpAligned endOff' A8} {noOverlap = pVal} {ptrFirst = pPtr})

buildCtorLayoutOrdered : Nat -> (ordered : List (Nat, Ty)) -> Nat ->
                         (0 pOrd : PtrFirstOrdered ordered) -> CtorLayout
buildCtorLayoutOrdered cid ordered ptrCnt pOrd =
  finishCtorLayout cid ordered ptrCnt (packFields 8 A8 ordered) Refl pOrd

buildCtorLayoutIndexed : Nat -> (indexed : List (Nat, Ty)) -> CtorLayout
buildCtorLayoutIndexed cid indexed =
  buildCtorLayoutOrdered cid (sortFieldsDmp indexed) (length (dmpPtrFields indexed)) (sortFieldsPtrFirst indexed)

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
  buildCtorLayoutIndexed cid (indexList 0 logical)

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

initMaxForRepr : SumRepr -> AlignedBytes
initMaxForRepr SLZeroWord     = MkAlignedBytes 0 zeroAligned8
initMaxForRepr (SLPureEnum _) = MkAlignedBytes 0 zeroAligned8
initMaxForRepr _              = MkAlignedBytes cellHeaderBytes eightAligned8

indexCtors : List CtorLayout -> NatMap CtorLayout -> NatMap CtorLayout
indexCtors [] acc = acc
indexCtors (c :: cs) acc = indexCtors cs (nmInsert c.ctorId c acc)

public export
computeSumLayout : Nat -> List (List Ty) -> SumLayoutInfo
computeSumLayout sid ctorsList =
  let numCtors = length ctorsList
      (payloadCtors, atomCtors, solePayload) = countCtorKinds 0 ctorsList
      srepr = classifySumRepr numCtors payloadCtors atomCtors solePayload
      ctorLayouts = buildCtorLayouts srepr 0 ctorsList
      cMap = indexCtors ctorLayouts nmEmpty
  in case foldMaxCellBytes (initMaxForRepr srepr) ctorLayouts of
       MkAlignedBytes maxB maxP => MkSumLayoutInfo sid srepr maxB ctorLayouts cMap maxP

indexSums : List SumLayoutInfo -> NatMap SumLayoutInfo -> NatMap SumLayoutInfo
indexSums [] acc = acc
indexSums (s :: ss) acc = indexSums ss (nmInsert s.sumId s acc)

||| Compute target-aware proof-carrying physical layouts for every sum declared in `mod`.
public export
computeLayouts : UIRModule -> HwTarget -> LayoutTable
computeLayouts mod tgt =
  let sumList = map (\(sid, cs) => computeSumLayout sid cs) mod.sums
  in MkLayoutTable tgt sumList (indexSums sumList nmEmpty)
