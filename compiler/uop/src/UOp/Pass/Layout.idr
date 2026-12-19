-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Proof-carrying target-aware physical ADT layouts: zero-word atoms,
||| pure-atom guard-page enums, 256-niche pointer sums, Apple Silicon DMP
||| managed-pointer-first + descending-alignment scalar sorting, and
||| machine-checked alignment / non-overlap invariants.
module UOp.Pass.Layout

import Array
import Concurrent.Parallel
import Data.DPair
import Data.Fin
import Data.List
import Data.Nat
import Data.SortedMap as SM
import Linear.ST
import UOp.Bits
import UOp.ExtSym
import UOp.HashName
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Types
import UOp.Arena

%default total

-- Frozen O(1) dense Nat-keyed lookup table built via Linear.ST

||| Frozen O(1) dense `Nat`-keyed lookup table built via `Linear.ST`.
||| Capacity lives once in the frozen 1D vector's `Extents`, so array length
||| and bounds check can never disagree.
public export
data DenseIndex : Type -> Type where
  MkDenseIndex : {0 cap : Nat} -> (slots : Vector cap (Maybe a)) -> DenseIndex a

public export
denseLookup : Nat -> DenseIndex a -> Maybe a
denseLookup k (MkDenseIndex slots) =
  case shape slots of
    [<cap] =>
      case checkIndex cap k of
        Just fi => slots !! [<fi]
        Nothing => Nothing

public export
denseFromKeyed : (a -> Nat) -> List a -> DenseIndex a
denseFromKeyed _ [] = MkDenseIndex (fill [<0] Nothing)
denseFromKeyed keyOf xs =
  let cap = foldl (\m, x => max m (S (keyOf x))) 0 xs
      arr : Vector cap (Maybe a)
      arr = runST (\s => do
        a <- newSTArray {s} cap (the (Maybe a) Nothing)
        _ <- forEachST xs (\x => writeSTArrayNat a (keyOf x) (Just x))
        freezeSTArray a)
  in MkDenseIndex arr

-- Sum names are external identities. Only their declaration positions
-- bound storage. Names in the first n positions use a direct lookup,
-- and every other name occupies one entry in the ordered map.
export
data KeyIndex : Type -> Type where
  Keys : {0 n : Nat} -> Vector n (Maybe a) -> SM.SortedMap Nat a -> KeyIndex a

export
lookupKey : Nat -> KeyIndex a -> Maybe a
lookupKey k (Keys rows other) = case shape rows of
  [<n] => case checkIndex n k of
    Just i => index1 rows i
    Nothing => SM.lookup k other

-- The ordinal passed to project belongs to this declaration list, even
-- when the external name is too large to be a machine array index.
indexKeys : (xs : List a) -> (a -> Nat) ->
            ((i : Nat) -> (0 inside : LT i (length xs)) -> a -> b) -> KeyIndex b
indexKeys xs name project = runST (\s => do
  let n = length xs
  rows <- newSTArray {s} n (the (Maybe b) Nothing)
  other <- newSTRef (the (SM.SortedMap Nat b) SM.empty)
  let put : (i : Nat) -> (rest : List a) -> (0 fills : i + length rest = length xs) -> ST s ()
      put _ [] _ = pure ()
      put i (x :: rest) fills = do
        let 0 next = trans (plusSuccRightSucc i (length rest)) fills
        let k = name x
            v = project i (replace {p = LTE (S i)} next (lteAddRight (S i))) x
        if k < n then writeSTArrayNat rows k (Just v)
                 else modifySTRef other (SM.insert k v)
        put (S i) rest next
  put 0 xs Refl
  pure (Keys !(freezeSTArray rows) !(readSTRef other)))

export
keyIndex : (a -> Nat) -> List a -> KeyIndex a
keyIndex name xs = indexKeys xs name (\_, _, x => x)

export
ranks : (a -> Nat) -> List a -> KeyIndex Nat
ranks name xs = indexKeys xs name (\i, _, _ => i)

-- Monomorphic total Red-Black string map (`StrMap`)
-- Zero interface dictionary overhead, O(log N) lookup/insert.

public export
data RBColor = RBRed | RBBlack

public export
data StrMap : Type -> Type where
  SME : StrMap v
  SMT : RBColor -> StrMap v -> Bits64 -> String -> v -> StrMap v -> StrMap v

public export
smEmpty : StrMap v
smEmpty = SME

smLookupHash : Bits64 -> String -> StrMap v -> Maybe v
smLookupHash _ _ SME = Nothing
smLookupHash hk k (SMT _ l nh nk nv r) =
  if hk < nh then smLookupHash hk k l
  else if hk > nh then smLookupHash hk k r
  else case compare k nk of
    LT => smLookupHash hk k l
    GT => smLookupHash hk k r
    EQ => Just nv

public export
smLookup : String -> StrMap v -> Maybe v
smLookup k t = smLookupHash (hashName64 k) k t

smBalance : RBColor -> StrMap v -> Bits64 -> String -> v -> StrMap v -> StrMap v
smBalance RBBlack (SMT RBRed (SMT RBRed a hx x vx b) hy y vy c) hz z vz d =
  SMT RBRed (SMT RBBlack a hx x vx b) hy y vy (SMT RBBlack c hz z vz d)
smBalance RBBlack (SMT RBRed a hx x vx (SMT RBRed b hy y vy c)) hz z vz d =
  SMT RBRed (SMT RBBlack a hx x vx b) hy y vy (SMT RBBlack c hz z vz d)
smBalance RBBlack a hx x vx (SMT RBRed (SMT RBRed b hy y vy c) hz z vz d) =
  SMT RBRed (SMT RBBlack a hx x vx b) hy y vy (SMT RBBlack c hz z vz d)
smBalance RBBlack a hx x vx (SMT RBRed b hy y vy (SMT RBRed c hz z vz d)) =
  SMT RBRed (SMT RBBlack a hx x vx b) hy y vy (SMT RBBlack c hz z vz d)
smBalance col l hk k v r = SMT col l hk k v r

smIns : Bits64 -> String -> v -> StrMap v -> StrMap v
smIns hk k v SME = SMT RBRed SME hk k v SME
smIns hk k v (SMT col l nh nk nv r) =
  if hk < nh then smBalance col (smIns hk k v l) nh nk nv r
  else if hk > nh then smBalance col l nh nk nv (smIns hk k v r)
  else case compare k nk of
    LT => smBalance col (smIns hk k v l) nh nk nv r
    GT => smBalance col l nh nk nv (smIns hk k v r)
    EQ => SMT col l hk k v r

public export
smInsert : String -> v -> StrMap v -> StrMap v
smInsert k v t =
  case smIns (hashName64 k) k v t of
    SMT _ l nh nk nv r => SMT RBBlack l nh nk nv r
    SME                => SME

smInsWith : (v -> v -> v) -> Bits64 -> String -> v -> StrMap v -> StrMap v
smInsWith _ hk k v SME = SMT RBRed SME hk k v SME
smInsWith f hk k v (SMT col l nh nk nv r) =
  if hk < nh then smBalance col (smInsWith f hk k v l) nh nk nv r
  else if hk > nh then smBalance col l nh nk nv (smInsWith f hk k v r)
  else case compare k nk of
    LT => smBalance col (smInsWith f hk k v l) nh nk nv r
    GT => smBalance col l nh nk nv (smInsWith f hk k v r)
    EQ => SMT col l nh nk (f v nv) r

public export
smInsertWith : (v -> v -> v) -> String -> v -> StrMap v -> StrMap v
smInsertWith f k v t =
  case smInsWith f (hashName64 k) k v t of
    SMT _ l nh nk nv r => SMT RBBlack l nh nk nv r
    SME                => SME

-- Physical cell header, word, builder, and niche constants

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

-- Type size & alignment calculation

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
scalarSizeAlign (TFin b)     = widthSizeAlign (finBoundWidth b)
scalarSizeAlign TBuilder     = MkSizeAlign builderBytes A8
scalarSizeAlign _            = MkSizeAlign wordBytes A8

-- A native struct member occupies its entire allocation even when the
-- enclosing object is packed. Preserve natural alignment inside a product.
-- Only the address of the whole object uses the word-aligned storage ABI.
record NativeSize where
  constructor Storage
  bytes : Nat
  mask : Nat

padNative : Nat -> Nat -> Nat
padNative off mask = divNatNZ (off + mask) (S mask) ItIsSucc * S mask

nativeScalar : SizeAlign -> NativeSize
nativeScalar sa = Storage sa.byteSize (minus (alignBytes sa.align) 1)

-- With no vector alignment override, the allocation and ABI alignment
-- are the first power of two covering the stored bytes. Each doubling
-- advances by at least one byte.
vectorSize : Nat -> NativeSize
vectorSize bytes = grow bytes 1
  where
    grow : Nat -> Nat -> NativeSize
    grow Z a = Storage a (minus a 1)
    grow (S k) a = if a >= bytes then Storage a (minus a 1) else grow k (a + a)

mutual
  nativeSize : (Nat -> SizeAlign) -> Ty -> NativeSize
  nativeSize atSum (TSum sid) = nativeScalar (atSum sid)
  nativeSize atSum (TProd []) = Storage 1 0
  nativeSize atSum (TProd elems) = productSize atSum elems 0 0
  nativeSize _ (TVec n TBool) = vectorSize (divNatNZ (n + 7) 8 ItIsSucc)
  nativeSize atSum (TVec n el) = vectorSize (n * max 1 (nativeSize atSum el).bytes)
  nativeSize _ t = nativeScalar (scalarSizeAlign t)

  -- An omitted standalone unit or zero-word sum still has an i8 member
  -- in an SSA aggregate. An empty product is itself represented by i8.
  productSize : (Nat -> SizeAlign) -> List Ty -> Nat -> Nat -> NativeSize
  productSize _ [] off mask = Storage (padNative off mask) mask
  productSize atSum (t :: ts) off mask =
    case nativeSize atSum t of
      Storage sz m => productSize atSum ts (padNative off m + max 1 sz) (max mask m)

public export
sizeAlignUsing : (Nat -> SizeAlign) -> Ty -> SizeAlign
sizeAlignUsing atSum t = case nativeSize atSum t of
  Storage sz mask => MkSizeAlign sz (case mask of 0 => A1; 1 => A2; 3 => A4; _ => A8)

public export
tySizeAlign : Ty -> SizeAlign
tySizeAlign = sizeAlignUsing (const (MkSizeAlign wordBytes A8))

||| Universal theorem: every Apple Silicon DMP heap pointer type is word-sized `(8, A8)`.
public export
0 dmpPtrIsWordSized : (t : Ty) -> isDmpPtrTy t = True -> tySizeAlign t = MkSizeAlign 8 A8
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
dmpPtrIsWordSized (TProd _)     p = absurd p
dmpPtrIsWordSized (THolePtr _)  p = absurd p
dmpPtrIsWordSized TReuseTok     p = absurd p
dmpPtrIsWordSized TF32          p = absurd p
dmpPtrIsWordSized TF16          p = absurd p
dmpPtrIsWordSized TBF16         p = absurd p
dmpPtrIsWordSized TF8E4M3       p = absurd p
dmpPtrIsWordSized TF8E5M2       p = absurd p
dmpPtrIsWordSized (TPacked4 _)  p = absurd p
dmpPtrIsWordSized (TVec _ _)    p = absurd p
dmpPtrIsWordSized (TFin _)      p = absurd p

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

||| Bounds-checked slot indexing (`Fin (length xs)` makes out-of-bounds unrepresentable).
public export
atFin : (xs : List a) -> Fin (length xs) -> a
atFin (x :: _)  FZ     = x
atFin (_ :: xs) (FS i) = atFin xs i

0 notTrueFalse : {b : Bool} -> not b = True -> b = False
notTrueFalse {b = False} _ = Refl
notTrueFalse {b = True}  p = absurd p

0 slotsScalarAtFin : (slots : List FieldSlot) -> SlotsScalarOnly slots ->
                     (i : Fin (length slots)) -> (atFin slots i).isDmpPtr = False
slotsScalarAtFin []        SSNil          i      = absurd i
slotsScalarAtFin (_ :: _)  (SSCons sc _)  FZ     = notTrueFalse sc
slotsScalarAtFin (_ :: ss) (SSCons _ scs) (FS i) = slotsScalarAtFin ss scs i

||| Scoped Fin-indexed pointer-first ordering directly over `SlotsPtrFirst`:
||| for any valid slot indices `i, j : Fin (length slots)`, if slot `i` is a DMP
||| pointer and slot `j` is a scalar, then `finToNat i < finToNat j`.
public export
0 slotsPtrFirstOrdered :
  (slots : List FieldSlot) -> SlotsPtrFirst slots ->
  (i, j : Fin (length slots)) ->
  (atFin slots i).isDmpPtr = True ->
  (atFin slots j).isDmpPtr = False ->
  LTE (S (finToNat i)) (finToNat j)
slotsPtrFirstOrdered slots (SPFScalars scs) i _ pi _ =
  absurd (trans (sym pi) (slotsScalarAtFin slots scs i))
slotsPtrFirstOrdered (_ :: _)  (SPFPtrCons hp _)    _      FZ     _  sj =
  absurd (trans (sym hp) sj)
slotsPtrFirstOrdered (_ :: _)  (SPFPtrCons _  _)    FZ     (FS _) _  _  =
  LTESucc LTEZero
slotsPtrFirstOrdered (_ :: ss) (SPFPtrCons _  rest) (FS i) (FS j) pi sj =
  LTESucc (slotsPtrFirstOrdered ss rest i j pi sj)

-- Packing ordered fields into physical slots + universal soundness theorems

public export
record PackResult where
  constructor MkPackResult
  endOff   : Nat
  maxAlign : Align
  slots    : List FieldSlot

-- Sum & constructor layout representations (illegal states unrepresentable)

||| Coarse 4-way sum layout classification.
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
  SLZeroWord      : SumRepr
  SLPureEnum      : (nicheCount : Nat) ->
                    {auto 0 nonTrivial : LTE 2 nicheCount} ->
                    {auto 0 fitsGuardPage : LTE nicheCount 4095} ->
                    SumRepr
  SLNullPtrOption : (atomCtor : Nat) -> (payloadCtor : Nat) ->
                    (payloadIdx : Nat) -> (payloadTy : Ty) ->
                    SumRepr
  SLScalarNiche   : (atomCtor : Nat) -> (payloadCtor : Nat) ->
                    (payloadIdx : Nat) -> (payloadTy : Ty) ->
                    (nicheWidth : Width) -> (payloadHi : Integer) ->
                    SumRepr
  SLScalarEither  : (ty0 : Ty) -> (idx0 : Nat) -> (hi0 : Integer) ->
                    (ty1 : Ty) -> (idx1 : Nat) ->
                    (packWidth : Width) -> (totalHi : Integer) ->
                    SumRepr
  SLBitPacked     : (slots : List (Nat, Ty, Nat, Nat)) ->
                    (packWidth : Width) -> (totalBits : Nat) ->
                    SumRepr
  SLInlineProd    : (slots : List (Nat, Ty)) -> (sizeAlign : SizeAlign) ->
                    SumRepr
  SLInlineOption  : (atomCtor : Nat) -> (payloadCtor : Nat) ->
                    (slots : List (Nat, Ty)) -> (sizeAlign : SizeAlign) ->
                    SumRepr
  SLInlineEither  : (ty0 : Ty) -> (idx0 : Nat) ->
                    (ty1 : Ty) -> (idx1 : Nat) ->
                    (sizeAlign : SizeAlign) ->
                    SumRepr
  SLSingle        : SumRepr
  SLPtrNiche      : (untaggedCtor : Nat) -> (nicheCount : Nat) ->
                    {auto 0 hasAtom : LTE 1 nicheCount} ->
                    {auto 0 fitsNiche : LTE nicheCount 256} ->
                    SumRepr
  -- Every header-backed discriminant occupies the entire i32 info word.
  SLTagged        : SumRepr

public export
Eq SumRepr where
  SLZeroWord                 == SLZeroWord                 = True
  SLPureEnum c1              == SLPureEnum c2              = c1 == c2
  SLNullPtrOption a1 p1 i1 t1 == SLNullPtrOption a2 p2 i2 t2 =
    a1 == a2 && p1 == p2 && i1 == i2 && t1 == t2
  SLScalarNiche a1 p1 i1 t1 w1 h1 == SLScalarNiche a2 p2 i2 t2 w2 h2 =
    a1 == a2 && p1 == p2 && i1 == i2 && t1 == t2 && w1 == w2 && h1 == h2
  SLScalarEither t1 i1 h1 u1 j1 w1 th1 == SLScalarEither t2 i2 h2 u2 j2 w2 th2 =
    t1 == t2 && i1 == i2 && h1 == h2 && u1 == u2 && j1 == j2 && w1 == w2 && th1 == th2
  SLBitPacked s1 w1 b1 == SLBitPacked s2 w2 b2 =
    s1 == s2 && w1 == w2 && b1 == b2
  SLInlineProd s1 sa1        == SLInlineProd s2 sa2        = s1 == s2 && sa1 == sa2
  SLInlineOption a1 p1 s1 sa1 == SLInlineOption a2 p2 s2 sa2 =
    a1 == a2 && p1 == p2 && s1 == s2 && sa1 == sa2
  SLInlineEither t1 i1 u1 j1 sa1 == SLInlineEither t2 i2 u2 j2 sa2 =
    t1 == t2 && i1 == i2 && u1 == u2 && j1 == j2 && sa1 == sa2
  SLSingle                   == SLSingle                   = True
  SLPtrNiche u1 c1           == SLPtrNiche u2 c2           = u1 == u2 && c1 == c2
  SLTagged                   == SLTagged                   = True
  _                          == _                          = False

public export
Show SumRepr where
  show SLZeroWord                  = "SLZeroWord"
  show (SLPureEnum c)              = "SLPureEnum(" ++ show c ++ ")"
  show (SLNullPtrOption a p i t)   = "SLNullPtrOption(atom=" ++ show a ++ ", payload=" ++ show p ++ ", idx=" ++ show i ++ ", ty=" ++ showTy t ++ ")"
  show (SLScalarNiche a p i t w h) = "SLScalarNiche(atom=" ++ show a ++ ", payload=" ++ show p ++ ", idx=" ++ show i ++ ", ty=" ++ showTy t ++ ", w=" ++ show w ++ ", hi=" ++ show h ++ ")"
  show (SLScalarEither _ _ h0 _ _ w th) = "SLScalarEither(hi0=" ++ show h0 ++ ", total=" ++ show th ++ ", w=" ++ show w ++ ")"
  show (SLBitPacked s w b)         = "SLBitPacked(fields=" ++ show (length s) ++ ", bits=" ++ show b ++ ", w=" ++ show w ++ ")"
  show (SLInlineProd s sa)         = "SLInlineProd(fields=" ++ show (length s) ++ ", bytes=" ++ show sa.byteSize ++ ")"
  show (SLInlineOption a p s sa)   = "SLInlineOption(atom=" ++ show a ++ ", payload=" ++ show p ++ ", fields=" ++ show (length s) ++ ", bytes=" ++ show sa.byteSize ++ ")"
  show (SLInlineEither _ _ _ _ sa) = "SLInlineEither(bytes=" ++ show sa.byteSize ++ ")"
  show SLSingle                    = "SLSingle"
  show (SLPtrNiche u c)            = "SLPtrNiche(untagged=" ++ show u ++ ", count=" ++ show c ++ ")"
  show SLTagged                    = "SLTagged"

public export
immediateLimit : SumRepr -> Nat
immediateLimit SLZeroWord = 1
immediateLimit (SLPureEnum n) = n
immediateLimit (SLPtrNiche u n) = atomLimit u n
immediateLimit _ = 0

public export
enumBits : Nat -> Nat
enumBits n = if n <= 256 then 8 else 16

public export
sumHasHeapCell : SumRepr -> Bool
sumHasHeapCell SLSingle         = True
sumHasHeapCell (SLPtrNiche _ _) = True
sumHasHeapCell SLTagged         = True
sumHasHeapCell _                = False

public export
sumIsInlineAggregate : SumRepr -> Bool
sumIsInlineAggregate (SLInlineProd _ _)         = True
sumIsInlineAggregate (SLInlineOption _ _ _ _)   = True
sumIsInlineAggregate (SLInlineEither _ _ _ _ _) = True
sumIsInlineAggregate _                          = False

public export
sumLayoutKind : SumRepr -> SumLayoutKind
sumLayoutKind SLZeroWord                 = ZeroWord
sumLayoutKind (SLPureEnum _)             = Niched
sumLayoutKind (SLNullPtrOption _ _ _ _)       = Niched
sumLayoutKind (SLScalarNiche _ _ _ _ _ _)     = Niched
sumLayoutKind (SLScalarEither _ _ _ _ _ _ _)  = Niched
sumLayoutKind (SLBitPacked _ _ _)             = Single
sumLayoutKind (SLInlineProd _ _)              = Single
sumLayoutKind (SLInlineOption _ _ _ _)   = Niched
sumLayoutKind (SLInlineEither _ _ _ _ _) = Tagged
sumLayoutKind SLSingle                   = Single
sumLayoutKind (SLPtrNiche _ _)           = Niched
sumLayoutKind SLTagged                   = Tagged

||| Constructor physical representation: atoms carry zero data; payload
||| constructors carry erased proofs of 8-byte alignment, header-safe
||| non-overlapping field intervals, and DMP pointer-first ordering.
public export
data CtorRepr : Type where
  CRAtomZero   : (zeroFields : List Ty) -> CtorRepr
  CRAtomNiched : (zeroFields : List Ty) -> CtorRepr
  CRAtomHeader : (zeroFields : List Ty) -> CtorRepr
  CRInline     : (fields : List Ty) -> CtorRepr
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
  CRInline _        => False
  CRPayload _ _ _ _ => False
  _                 => True

public export
ctorTotalBytes : CtorLayout -> Nat
ctorTotalBytes cl = case cl.repr of
  CRAtomZero _       => 0
  CRAtomNiched _     => 0
  CRAtomHeader _     => cellHeaderBytes
  CRInline _         => 0
  CRPayload tb _ _ _ => tb

public export
0 ctorTotalAligned8 : (cl : CtorLayout) -> Aligned8 (ctorTotalBytes cl)
ctorTotalAligned8 (MkCtorLayout _ (CRAtomZero _))                     = zeroAligned8
ctorTotalAligned8 (MkCtorLayout _ (CRAtomNiched _))                   = zeroAligned8
ctorTotalAligned8 (MkCtorLayout _ (CRAtomHeader _))                   = eightAligned8
ctorTotalAligned8 (MkCtorLayout _ (CRInline _))                       = zeroAligned8
ctorTotalAligned8 (MkCtorLayout _ (CRPayload _ _ _ _ {aligned8 = p})) = p

public export
ctorAlign : CtorLayout -> Align
ctorAlign cl = case cl.repr of
  CRAtomZero _      => A1
  CRAtomNiched _    => A8
  CRAtomHeader _    => A8
  CRInline _        => A1
  CRPayload _ a _ _ => a

public export
ctorPtrFieldCount : CtorLayout -> Nat
ctorPtrFieldCount cl = case cl.repr of
  CRPayload _ _ pc _ => pc
  _                  => 0

-- A zero-word expression can perform work. Preserve its argument and projection
-- in the logical graph, even when the whole constructor needs no storage.
zeroSlots : Nat -> List Ty -> List FieldSlot
zeroSlots _ []        = []
zeroSlots i (t :: ts) = MkFieldSlot i 0 0 A1 False t (MkMultipleOf 0 Refl) :: zeroSlots (S i) ts

indexFields : Nat -> List a -> List (Nat, a)
indexFields _ []        = []
indexFields i (x :: xs) = (i, x) :: indexFields (S i) xs

0 zeroSlotsIndex : (i : Nat) -> (fs : List Ty) ->
                   map (\s => (s.logicalIdx, s.ty)) (zeroSlots i fs) = indexFields i fs
zeroSlotsIndex _ []        = Refl
zeroSlotsIndex i (t :: ts) = cong ((i, t) ::) (zeroSlotsIndex (S i) ts)

0 zeroStorage : (i : Nat) -> (fs : List Ty) -> SlotsValid 0 0 (zeroSlots i fs)
zeroStorage _ []        = SVNil LTEZero
zeroStorage i (_ :: ts) = SVCons LTEZero (zeroStorage (S i) ts)

0 zeroSlotsScalar : (i : Nat) -> (fs : List Ty) -> SlotsScalarOnly (zeroSlots i fs)
zeroSlotsScalar _ []        = SSNil
zeroSlotsScalar i (_ :: ts) = SSCons Refl (zeroSlotsScalar (S i) ts)

public export
ctorFields : CtorLayout -> List FieldSlot
ctorFields cl = case cl.repr of
  CRPayload _ _ _ fs => fs
  CRAtomZero fs      => zeroSlots 0 fs
  CRAtomNiched fs    => zeroSlots 0 fs
  CRAtomHeader fs    => zeroSlots 0 fs
  CRInline fs        => zeroSlots 0 fs

public export
0 ctorFieldsPtrFirst : (cl : CtorLayout) -> SlotsPtrFirst (ctorFields cl)
ctorFieldsPtrFirst (MkCtorLayout _ (CRPayload _ _ _ _ {ptrFirst})) = ptrFirst
ctorFieldsPtrFirst (MkCtorLayout _ (CRAtomZero fs))                = SPFScalars (zeroSlotsScalar 0 fs)
ctorFieldsPtrFirst (MkCtorLayout _ (CRAtomNiched fs))              = SPFScalars (zeroSlotsScalar 0 fs)
ctorFieldsPtrFirst (MkCtorLayout _ (CRAtomHeader fs))              = SPFScalars (zeroSlotsScalar 0 fs)
ctorFieldsPtrFirst (MkCtorLayout _ (CRInline fs))                  = SPFScalars (zeroSlotsScalar 0 fs)

public export
findLogicalField : Nat -> CtorLayout -> Maybe FieldSlot
findLogicalField li cl = go (ctorFields cl)
  where
    go : List FieldSlot -> Maybe FieldSlot
    go [] = Nothing
    go (s :: ss) = if s.logicalIdx == li then Just s else go ss

-- Unknown tags can reuse a cell or choose sized release only if every
-- possible allocated constructor has the same physical size.
uniformBytes : List CtorLayout -> Maybe Nat
uniformBytes [] = Nothing
uniformBytes (cl :: rest) =
  if ctorIsAtom cl then uniformBytes rest else
    let bytes = ctorTotalBytes cl in
    if all (\c => ctorIsAtom c || ctorTotalBytes c == bytes) rest
      then Just bytes else Nothing

public export
record SumLayoutInfo where
  constructor MkSumLayoutInfo
  sumId         : Nat
  repr          : SumRepr
  maxCellBytes  : Nat
  needsRC       : Bool
  ctors         : List CtorLayout
  ctorIdx       : DenseIndex CtorLayout
  uniformCellBytes : Maybe Nat
  0 maxAligned8 : Aligned8 maxCellBytes

public export
mkSumLayoutInfo : (sumId : Nat) -> (repr : SumRepr) -> (maxCellBytes : Nat) ->
                  (needsRC : Bool) ->
                  (ctors : List CtorLayout) -> (0 maxAligned8 : Aligned8 maxCellBytes) ->
                  SumLayoutInfo
mkSumLayoutInfo sid sr maxB rc cls maxP =
  MkSumLayoutInfo sid sr maxB rc cls (denseFromKeyed (.ctorId) cls) (uniformBytes cls) maxP

public export
sumKind : SumLayoutInfo -> SumLayoutKind
sumKind info = sumLayoutKind info.repr

public export
findCtor : Nat -> SumLayoutInfo -> Maybe CtorLayout
findCtor cid info = denseLookup cid info.ctorIdx

public export
record LayoutTable where
  constructor MkLayoutTable
  target : HwTarget
  sums   : List SumLayoutInfo
  sumCount : Nat
  0 covers : sumCount = length sums
  sumIdx : KeyIndex (Subset Nat (\i => LT i sumCount))
  bySlot : Vector sumCount SumLayoutInfo

public export
mkLayoutTable : HwTarget -> List SumLayoutInfo -> LayoutTable
mkLayoutTable tgt xs =
  MkLayoutTable tgt xs (length xs) Refl
    (indexKeys xs (.sumId) (\i, inside, _ => Element i inside)) (Array.fromList xs)

export
sumPosition : Nat -> (tbl : LayoutTable) -> Maybe (Subset Nat (\i => LT i (sumCount tbl)))
sumPosition sid tbl = lookupKey sid tbl.sumIdx

export
sumSlot : Nat -> LayoutTable -> Maybe Nat
sumSlot sid tbl = map (\(Element i _) => i) (sumPosition sid tbl)

export
sumAtSlot : Nat -> LayoutTable -> Maybe SumLayoutInfo
sumAtSlot i tbl = map (index1 tbl.bySlot) (checkIndex tbl.sumCount i)

public export
findSum : Nat -> LayoutTable -> Maybe SumLayoutInfo
findSum sid tbl = do
  Element i inside <- sumPosition sid tbl
  pure (index1 tbl.bySlot (natToFinLT i {prf = inside}))

public export
tySize : Ty -> Nat
tySize t = (tySizeAlign t).byteSize

public export
extentOffset : Nat -> Nat
extentOffset axis = cellHeaderBytes + wordBytes * S axis

||| The length is also the extent for rank one. Higher ranks store
||| their extents after the count.
public export
denseArrayHeader : Nat -> Nat
denseArrayHeader rank = extentOffset (if rank > 1 then rank else 0)

-- A dense array owns its dimensions. A linear array carries a count
-- only when release must walk the element slots.
public export
arrayHeaderBytes : Ty -> Nat
arrayHeaderBytes (TArray rank _) = denseArrayHeader rank
arrayHeaderBytes (TLArray _ t) = if isManagedTy t then extentOffset 0 else cellHeaderBytes
arrayHeaderBytes t = if hasStoredExtent t then extentOffset 0 else cellHeaderBytes

public export
allocationLimit : (headerBytes, elementBytes : Nat) -> Integer
allocationLimit hdr bytes =
  (9223372036854775807 - cast hdr) `div` cast (max 1 bytes)

public export
denseArrayLimit : (rank, elementBytes : Nat) -> Integer
denseArrayLimit rank = allocationLimit (denseArrayHeader rank)

public export
tyAlign : Ty -> Align
tyAlign t = (tySizeAlign t).align

public export
sumReprIsUnboxed : SumRepr -> Bool
sumReprIsUnboxed SLZeroWord                 = True
sumReprIsUnboxed (SLPureEnum _)                  = True
sumReprIsUnboxed (SLScalarNiche _ _ _ _ _ _)     = True
sumReprIsUnboxed (SLScalarEither _ _ _ _ _ _ _)  = True
sumReprIsUnboxed (SLBitPacked _ _ _)             = True
sumReprIsUnboxed (SLInlineProd _ _)              = True
sumReprIsUnboxed (SLInlineOption _ _ _ _)   = True
sumReprIsUnboxed (SLInlineEither _ _ _ _ _) = True
sumReprIsUnboxed _                          = False

public export
sumIsUnboxed : SumLayoutInfo -> Bool
sumIsUnboxed si = sumReprIsUnboxed si.repr

public export
sumReprSizeAlign : SumRepr -> SizeAlign
sumReprSizeAlign SLZeroWord                  = MkSizeAlign 0 A1
sumReprSizeAlign (SLPureEnum n)              = if enumBits n == 8 then MkSizeAlign 1 A1 else MkSizeAlign 2 A2
sumReprSizeAlign (SLNullPtrOption _ _ _ _)       = MkSizeAlign wordBytes A8
sumReprSizeAlign (SLScalarNiche _ _ _ _ w _)     = widthSizeAlign w
sumReprSizeAlign (SLScalarEither _ _ _ _ _ w _)  = widthSizeAlign w
sumReprSizeAlign (SLBitPacked _ w _)             = widthSizeAlign w
sumReprSizeAlign (SLInlineProd _ sa)             = sa
sumReprSizeAlign (SLInlineOption _ _ _ sa)   = sa
sumReprSizeAlign (SLInlineEither _ _ _ _ sa) = sa
sumReprSizeAlign _                           = MkSizeAlign wordBytes A8

public export
tySizeAlignWithReprs : (Nat -> Maybe SumRepr) -> Ty -> SizeAlign
tySizeAlignWithReprs rm = sizeAlignUsing (\sid => maybe (MkSizeAlign wordBytes A8) sumReprSizeAlign (rm sid))

public export
layoutTySizeAlign : LayoutTable -> Ty -> SizeAlign
layoutTySizeAlign tbl = tySizeAlignWithReprs (\sid => map (.repr) (findSum sid tbl))

public export
layoutTySize : LayoutTable -> Ty -> Nat
layoutTySize tbl t = (layoutTySizeAlign tbl t).byteSize

public export
layoutTyAlign : LayoutTable -> Ty -> Align
layoutTyAlign tbl t = (layoutTySizeAlign tbl t).align

-- A zero-word field can be omitted in a constructor. An addressable
-- reference or array slot instead holds the one-byte SSA value.
public export
record SlotLayout where
  constructor MkSlotLayout
  slotStride : Nat
  slotAlignment : Align
  0 nonEmpty : NonZero slotStride

public export
byteSlot : SlotLayout
byteSlot = MkSlotLayout 1 A1 ItIsSucc

public export
slotLayout : LayoutTable -> Ty -> SlotLayout
slotLayout lays el = case layoutTySizeAlign lays el of
  MkSizeAlign 0 _ => byteSlot
  MkSizeAlign (S n) al => MkSlotLayout (S n) al ItIsSucc

public export
slotAlign : SlotLayout -> Nat
slotAlign slot = alignBytes slot.slotAlignment

public export
refBytes : SlotLayout -> Nat
refBytes slot = cellHeaderBytes + slot.slotStride

-- Retaining these immutable leaves cannot share an in-place descendant.
export
immutableLeaf : Ty -> Bool
immutableLeaf TBig = True
immutableLeaf TStr = True
immutableLeaf _ = False

public export
isHeapDmpPtrWithReprs : (Nat -> Maybe SumRepr) -> Ty -> Bool
isHeapDmpPtrWithReprs rm t =
  if not (isDmpPtrTy t) then False
  else case t of
    TSum sid =>
      case rm sid of
        Just sr => not (sumReprIsUnboxed sr)
        Nothing => True
    _ => True

-- Generalized DMP pointer-first ordering and packing proofs over two-pass `isPtr`

public export
data AllBool : {0 a : Type} -> (p : a -> Bool) -> List a -> Type where
  ABNil  : AllBool p []
  ABCons : {0 a : Type} -> {0 p : a -> Bool} -> {0 x : a} -> {0 xs : List a} ->
           (0 ok : p x = True) -> AllBool p xs -> AllBool p (x :: xs)

public export
data PredPtrFirst : (p : Ty -> Bool) -> List (Nat, Ty) -> Type where
  PPFScalars : AllBool (\ft => not (p (Builtin.snd ft))) xs -> PredPtrFirst p xs
  PPFPtrCons : {0 p : Ty -> Bool} -> {0 x : (Nat, Ty)} -> {0 xs : List (Nat, Ty)} ->
               (0 ok : p (Builtin.snd x) = True) -> PredPtrFirst p xs -> PredPtrFirst p (x :: xs)

public export
predPtrFields : (Ty -> Bool) -> List (Nat, Ty) -> List (Nat, Ty)
predPtrFields _ [] = []
predPtrFields p ((i, t) :: rest) =
  if p t then (i, t) :: predPtrFields p rest else predPtrFields p rest

public export
predScalarsWithAlign : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> Align -> List (Nat, Ty) -> List (Nat, Ty)
predScalarsWithAlign _  _ _ [] = []
predScalarsWithAlign rm p a ((i, t) :: rest) =
  if not (p t) && (tySizeAlignWithReprs rm t).align == a
    then (i, t) :: predScalarsWithAlign rm p a rest
    else predScalarsWithAlign rm p a rest

public export
sortFieldsWithReprs : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> List (Nat, Ty) -> List (Nat, Ty)
sortFieldsWithReprs rm p xs =
     predPtrFields p xs
  ++ predScalarsWithAlign rm p A8 xs
  ++ predScalarsWithAlign rm p A4 xs
  ++ predScalarsWithAlign rm p A2 xs
  ++ predScalarsWithAlign rm p A1 xs

0 allBoolApp : AllBool q xs -> AllBool q ys -> AllBool q (xs ++ ys)
allBoolApp ABNil         qy = qy
allBoolApp (ABCons px r) qy = ABCons px (allBoolApp r qy)

0 predPtrsSound : (p : Ty -> Bool) -> (xs : List (Nat, Ty)) ->
                  AllBool (\ft => p (Builtin.snd ft)) (predPtrFields p xs)
predPtrsSound _ [] = ABNil
predPtrsSound p ((_, t) :: rest) with (p t) proof pt
  _ | True  = ABCons pt (predPtrsSound p rest)
  _ | False = predPtrsSound p rest

0 predScalarsNotPtr : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (a : Align) -> (xs : List (Nat, Ty)) ->
                      AllBool (\ft => not (p (Builtin.snd ft))) (predScalarsWithAlign rm p a xs)
predScalarsNotPtr _ _ _ [] = ABNil
predScalarsNotPtr rm p a ((_, t) :: rest) with (p t) proof pt
  _ | True  = predScalarsNotPtr rm p a rest
  _ | False with ((tySizeAlignWithReprs rm t).align == a)
    _ | True  = ABCons (rewrite pt in Refl) (predScalarsNotPtr rm p a rest)
    _ | False = predScalarsNotPtr rm p a rest

0 predPtrFirstConcat : AllBool (\ft => p (Builtin.snd ft)) ps ->
                       AllBool (\ft => not (p (Builtin.snd ft))) ss ->
                       PredPtrFirst p (ps ++ ss)
predPtrFirstConcat ABNil           okS = PPFScalars okS
predPtrFirstConcat (ABCons okP rs) okS = PPFPtrCons okP (predPtrFirstConcat rs okS)

public export
0 sortFieldsWithReprsPtrFirst : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (xs : List (Nat, Ty)) ->
                                PredPtrFirst p (sortFieldsWithReprs rm p xs)
sortFieldsWithReprsPtrFirst rm p xs =
  predPtrFirstConcat (predPtrsSound p xs)
    (allBoolApp (predScalarsNotPtr rm p A8 xs)
      (allBoolApp (predScalarsNotPtr rm p A4 xs)
        (allBoolApp (predScalarsNotPtr rm p A2 xs)
          (predScalarsNotPtr rm p A1 xs))))

0 lenAppLayout : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lenAppLayout []        _  = Refl
lenAppLayout (_ :: xs) ys = cong S (lenAppLayout xs ys)

0 plusSuccRL : (a, b : Nat) -> a + S b = S (a + b)
plusSuccRL Z     _ = Refl
plusSuccRL (S a) b = cong S (plusSuccRL a b)

0 bucketSumLength :
  (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (xs : List (Nat, Ty)) ->
  length (predPtrFields p xs)
    + (length (predScalarsWithAlign rm p A8 xs)
      + (length (predScalarsWithAlign rm p A4 xs)
        + (length (predScalarsWithAlign rm p A2 xs)
          + length (predScalarsWithAlign rm p A1 xs)))) = length xs
bucketSumLength _  _ [] = Refl
bucketSumLength rm p ((_, t) :: rest) with (p t)
  _ | True = cong S (bucketSumLength rm p rest)
  _ | False with ((tySizeAlignWithReprs rm t).align)
    _ | A8 =
      rewrite plusSuccRL (length (predPtrFields p rest))
                (length (predScalarsWithAlign rm p A8 rest)
                  + (length (predScalarsWithAlign rm p A4 rest)
                    + (length (predScalarsWithAlign rm p A2 rest)
                      + length (predScalarsWithAlign rm p A1 rest)))) in
      cong S (bucketSumLength rm p rest)
    _ | A4 =
      rewrite plusSuccRL (length (predScalarsWithAlign rm p A8 rest))
                (length (predScalarsWithAlign rm p A4 rest)
                  + (length (predScalarsWithAlign rm p A2 rest)
                    + length (predScalarsWithAlign rm p A1 rest))) in
      rewrite plusSuccRL (length (predPtrFields p rest))
                (length (predScalarsWithAlign rm p A8 rest)
                  + (length (predScalarsWithAlign rm p A4 rest)
                    + (length (predScalarsWithAlign rm p A2 rest)
                      + length (predScalarsWithAlign rm p A1 rest)))) in
      cong S (bucketSumLength rm p rest)
    _ | A2 =
      rewrite plusSuccRL (length (predScalarsWithAlign rm p A4 rest))
                (length (predScalarsWithAlign rm p A2 rest)
                  + length (predScalarsWithAlign rm p A1 rest)) in
      rewrite plusSuccRL (length (predScalarsWithAlign rm p A8 rest))
                (length (predScalarsWithAlign rm p A4 rest)
                  + (length (predScalarsWithAlign rm p A2 rest)
                    + length (predScalarsWithAlign rm p A1 rest))) in
      rewrite plusSuccRL (length (predPtrFields p rest))
                (length (predScalarsWithAlign rm p A8 rest)
                  + (length (predScalarsWithAlign rm p A4 rest)
                    + (length (predScalarsWithAlign rm p A2 rest)
                      + length (predScalarsWithAlign rm p A1 rest)))) in
      cong S (bucketSumLength rm p rest)
    _ | A1 =
      rewrite plusSuccRL (length (predScalarsWithAlign rm p A2 rest))
                (length (predScalarsWithAlign rm p A1 rest)) in
      rewrite plusSuccRL (length (predScalarsWithAlign rm p A4 rest))
                (length (predScalarsWithAlign rm p A2 rest)
                  + length (predScalarsWithAlign rm p A1 rest)) in
      rewrite plusSuccRL (length (predScalarsWithAlign rm p A8 rest))
                (length (predScalarsWithAlign rm p A4 rest)
                  + (length (predScalarsWithAlign rm p A2 rest)
                    + length (predScalarsWithAlign rm p A1 rest))) in
      rewrite plusSuccRL (length (predPtrFields p rest))
                (length (predScalarsWithAlign rm p A8 rest)
                  + (length (predScalarsWithAlign rm p A4 rest)
                    + (length (predScalarsWithAlign rm p A2 rest)
                      + length (predScalarsWithAlign rm p A1 rest)))) in
      cong S (bucketSumLength rm p rest)

||| Universal length-preservation theorem for the real 5-bucket layout sorter.
public export
0 sortFieldsWithReprsLength :
  (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (xs : List (Nat, Ty)) ->
  length (sortFieldsWithReprs rm p xs) = length xs
sortFieldsWithReprsLength rm p xs =
  rewrite lenAppLayout (predPtrFields p xs)
            (predScalarsWithAlign rm p A8 xs
              ++ predScalarsWithAlign rm p A4 xs
              ++ predScalarsWithAlign rm p A2 xs
              ++ predScalarsWithAlign rm p A1 xs) in
  rewrite lenAppLayout (predScalarsWithAlign rm p A8 xs)
            (predScalarsWithAlign rm p A4 xs
              ++ predScalarsWithAlign rm p A2 xs
              ++ predScalarsWithAlign rm p A1 xs) in
  rewrite lenAppLayout (predScalarsWithAlign rm p A4 xs)
            (predScalarsWithAlign rm p A2 xs
              ++ predScalarsWithAlign rm p A1 xs) in
  rewrite lenAppLayout (predScalarsWithAlign rm p A2 xs)
            (predScalarsWithAlign rm p A1 xs) in
  bucketSumLength rm p xs

public export
packStepWith : (p : Ty -> Bool) -> (li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
               (0 alPrf : MultipleOf (alignBytes al) off) -> PackResult -> PackResult
packStepWith p li off bsz al t alPrf (MkPackResult endOff' maxAl' slots') =
  MkPackResult endOff' maxAl' (MkFieldSlot li off bsz al (p t) t alPrf :: slots')

public export
packFieldsWith : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> Nat -> Align -> List (Nat, Ty) -> PackResult
packFieldsWith _  _ cur maxAl [] = MkPackResult cur maxAl []
packFieldsWith rm p cur maxAl ((li, t) :: rest) =
  case tySizeAlignWithReprs rm t of
    MkSizeAlign bsz al =>
      packStepWith p li (alignUp cur al) bsz al t (alignUpAligned cur al)
        (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign maxAl al) rest)

0 packStepWithLength : (p : Ty -> Bool) -> (li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
                       (0 prf : MultipleOf (alignBytes al) off) -> (r : PackResult) ->
                       length (packStepWith p li off bsz al t prf r).slots = S (length r.slots)
packStepWithLength _ _ _ _ _ _ _ (MkPackResult _ _ _) = Refl

public export
0 packFieldsWithLength : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                         (fs : List (Nat, Ty)) -> length (packFieldsWith rm p cur ma fs).slots = length fs
packFieldsWithLength _  _ _   _  [] = Refl
packFieldsWithLength rm p cur ma ((li, t) :: rest) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al =
    trans (packStepWithLength p li (alignUp cur al) bsz al t (alignUpAligned cur al)
            (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest))
          (cong S (packFieldsWithLength rm p (alignUp cur al + bsz) (maxAlign ma al) rest))

0 packStepWithValid : (p : Ty -> Bool) -> (cur, li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
                      (0 le : LTE cur off) -> (0 prf : MultipleOf (alignBytes al) off) ->
                      (r : PackResult) -> SlotsValid (off + bsz) r.endOff r.slots ->
                      SlotsValid cur (packStepWith p li off bsz al t prf r).endOff
                                     (packStepWith p li off bsz al t prf r).slots
packStepWithValid _ _ _ _ _ _ _ le _ (MkPackResult _ _ _) rv = SVCons le rv

0 packFieldsWithValid : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                        (fs : List (Nat, Ty)) ->
                        SlotsValid cur (packFieldsWith rm p cur ma fs).endOff
                                       (packFieldsWith rm p cur ma fs).slots
packFieldsWithValid _ _ cur _ [] = SVNil reflexive
packFieldsWithValid rm p cur ma ((li, t) :: rest) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al =
    packStepWithValid p cur li (alignUp cur al) bsz al t (alignUpGe cur al) (alignUpAligned cur al)
      (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packFieldsWithValid rm p (alignUp cur al + bsz) (maxAlign ma al) rest)

0 packStepWithScalar : (p : Ty -> Bool) -> (li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
                       (0 okS : not (p t) = True) -> (0 prf : MultipleOf (alignBytes al) off) ->
                       (r : PackResult) -> SlotsScalarOnly r.slots ->
                       SlotsScalarOnly (packStepWith p li off bsz al t prf r).slots
packStepWithScalar _ _ _ _ _ _ okS _ (MkPackResult _ _ _) rs = SSCons okS rs

0 packStepWithPtr : (p : Ty -> Bool) -> (li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
                    (0 okP : p t = True) -> (0 prf : MultipleOf (alignBytes al) off) ->
                    (r : PackResult) -> SlotsPtrFirst r.slots ->
                    SlotsPtrFirst (packStepWith p li off bsz al t prf r).slots
packStepWithPtr _ _ _ _ _ _ okP _ (MkPackResult _ _ _) rp = SPFPtrCons okP rp

0 packScalarsAllNotPtrWith : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                             (fs : List (Nat, Ty)) -> AllBool (\ft => not (p (Builtin.snd ft))) fs ->
                             SlotsScalarOnly (packFieldsWith rm p cur ma fs).slots
packScalarsAllNotPtrWith _ _ _ _ [] ABNil = SSNil
packScalarsAllNotPtrWith rm p cur ma ((li, t) :: rest) (ABCons okH okR) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al =
    packStepWithScalar p li (alignUp cur al) bsz al t okH (alignUpAligned cur al)
      (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packScalarsAllNotPtrWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest okR)

public export
0 packFieldsWithPtrFirst : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                           (fs : List (Nat, Ty)) -> PredPtrFirst p fs ->
                           SlotsPtrFirst (packFieldsWith rm p cur ma fs).slots
packFieldsWithPtrFirst rm p cur ma fs (PPFScalars okS) =
  SPFScalars (packScalarsAllNotPtrWith rm p cur ma fs okS)
packFieldsWithPtrFirst rm p cur ma ((li, t) :: rest) (PPFPtrCons okP pfR) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al =
    packStepWithPtr p li (alignUp cur al) bsz al t okP (alignUpAligned cur al)
      (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packFieldsWithPtrFirst rm p (alignUp cur al + bsz) (maxAlign ma al) rest pfR)

isZeroWordTy : (Nat -> Bool) -> Ty -> Bool
isZeroWordTy _ TUnit = True
isZeroWordTy z (TSum sid) = z sid
isZeroWordTy _ _ = False

ctorAllZero : (Nat -> Bool) -> List Ty -> Bool
ctorAllZero z = all (isZeroWordTy z)

countCtors : (Nat -> Bool) -> Nat -> List (List Ty) -> (Nat, Nat, Nat)
countCtors _ _ [] = (0, 0, 0)
countCtors z i (fs :: rest) =
  let (p, a, sole) = countCtors z (S i) rest
  in if ctorAllZero z fs then (p, S a, sole) else (S p, a, i)

public export
classifySumWith : (Nat -> Bool) -> List (List Ty) -> SumRepr
classifySumWith _ [] = SLZeroWord
classifySumWith z [fs] = if ctorAllZero z fs then SLZeroWord else SLSingle
classifySumWith z ctorsList =
  let (payloadCtors, atomCtors, solePayload) = countCtors z 0 ctorsList
  in if payloadCtors == 0 then
       case (decLTE 2 atomCtors, decLTE atomCtors maxPureAtomNiches) of
         (EYes p2, EYes pMax) => SLPureEnum atomCtors {nonTrivial = p2} {fitsGuardPage = pMax}
         _                    => SLTagged
     else if payloadCtors == 1 then
       case (decLTE 1 atomCtors, decLTE atomCtors maxCellPointerNiches) of
         (EYes p1, EYes pMax) => SLPtrNiche solePayload atomCtors {hasAtom = p1} {fitsNiche = pMax}
         _                    => SLTagged
     else SLTagged

public export
classifySum : List (List Ty) -> SumRepr
classifySum = classifySumWith (const False)

finishCtorWith : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> Nat ->
                 (ordered : List (Nat, Ty)) -> Nat -> (packed : PackResult) ->
                 (0 eqP : packed = packFieldsWith rm p 8 A8 ordered) ->
                 (0 pOrd : PredPtrFirst p ordered) -> CtorLayout
finishCtorWith rm p cid ordered ptrCnt (MkPackResult endOff' maxAl' slots') eqP pOrd =
  let 0 rawVal : SlotsValid 8 (packFieldsWith rm p 8 A8 ordered).endOff
                              (packFieldsWith rm p 8 A8 ordered).slots
      rawVal = packFieldsWithValid rm p 8 A8 ordered
      0 valEnd : SlotsValid 8 endOff' slots'
      valEnd = replace {p = \pr => SlotsValid 8 pr.endOff pr.slots} (sym eqP) rawVal
      0 pVal : SlotsValid 8 (alignUp endOff' A8) slots'
      pVal   = slotsValidWeakenEnd valEnd (alignUpGe endOff' A8)
      0 rawPtr : SlotsPtrFirst (packFieldsWith rm p 8 A8 ordered).slots
      rawPtr = packFieldsWithPtrFirst rm p 8 A8 ordered pOrd
      0 pPtr : SlotsPtrFirst slots'
      pPtr   = replace {p = \pr => SlotsPtrFirst pr.slots} (sym eqP) rawPtr
  in MkCtorLayout cid (CRPayload (alignUp endOff' A8) maxAl' ptrCnt slots'
                         {aligned8 = alignUpAligned endOff' A8} {noOverlap = pVal} {ptrFirst = pPtr})

buildCtorOrdered : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> Nat ->
                   (ordered : List (Nat, Ty)) -> Nat -> (0 pOrd : PredPtrFirst p ordered) -> CtorLayout
buildCtorOrdered rm p cid ordered ptrCnt pOrd =
  finishCtorWith rm p cid ordered ptrCnt (packFieldsWith rm p 8 A8 ordered) Refl pOrd

buildCtorWith : (Nat -> Bool) -> (Nat -> Maybe SumRepr) -> SumRepr -> Nat -> List Ty -> CtorLayout
buildCtorWith _ _ SLZeroWord cid fs = MkCtorLayout cid (CRAtomZero fs)
buildCtorWith _ _ (SLPureEnum _) cid fs = MkCtorLayout cid (CRAtomNiched fs)
buildCtorWith _ _ (SLNullPtrOption atomCid _ _ _) cid fs =
  if cid == atomCid then MkCtorLayout cid (CRAtomNiched fs) else MkCtorLayout cid (CRInline fs)
buildCtorWith _ _ (SLScalarNiche atomCid _ _ _ _ _) cid fs =
  if cid == atomCid then MkCtorLayout cid (CRAtomNiched fs) else MkCtorLayout cid (CRInline fs)
buildCtorWith _ _ (SLScalarEither _ _ _ _ _ _ _) cid fs = MkCtorLayout cid (CRInline fs)
buildCtorWith _ _ (SLBitPacked _ _ _) cid fs = MkCtorLayout cid (CRInline fs)
buildCtorWith _ _ (SLInlineProd _ _) cid fs = MkCtorLayout cid (CRInline fs)
buildCtorWith _ _ (SLInlineOption atomCid _ _ _) cid fs =
  if cid == atomCid then MkCtorLayout cid (CRAtomNiched fs) else MkCtorLayout cid (CRInline fs)
buildCtorWith _ _ (SLInlineEither _ _ _ _ _) cid fs = MkCtorLayout cid (CRInline fs)
buildCtorWith z rm sr@(SLPtrNiche _ _) cid fs =
  if ctorAllZero z fs then MkCtorLayout cid (CRAtomNiched fs)
  else let indexed = indexFields 0 fs
           isPtr   = isHeapDmpPtrWithReprs rm
       in buildCtorOrdered rm isPtr cid (sortFieldsWithReprs rm isPtr indexed)
            (length (predPtrFields isPtr indexed)) (sortFieldsWithReprsPtrFirst rm isPtr indexed)
buildCtorWith z rm SLSingle cid fs =
  if ctorAllZero z fs then MkCtorLayout cid (CRAtomHeader fs)
  else let indexed = indexFields 0 fs
           isPtr   = isHeapDmpPtrWithReprs rm
       in buildCtorOrdered rm isPtr cid (sortFieldsWithReprs rm isPtr indexed)
            (length (predPtrFields isPtr indexed)) (sortFieldsWithReprsPtrFirst rm isPtr indexed)
buildCtorWith z rm SLTagged cid fs =
  if ctorAllZero z fs then MkCtorLayout cid (CRAtomHeader fs)
  else let indexed = indexFields 0 fs
           isPtr   = isHeapDmpPtrWithReprs rm
       in buildCtorOrdered rm isPtr cid (sortFieldsWithReprs rm isPtr indexed)
            (length (predPtrFields isPtr indexed)) (sortFieldsWithReprsPtrFirst rm isPtr indexed)

0 logicalSlots : (fs : List Ty) ->
                 map (\s => (s.logicalIdx,s.ty)) (ctorFields (buildCtorWith z rm SLZeroWord 0 fs)) =
                   indexFields 0 fs
logicalSlots fs = zeroSlotsIndex 0 fs

buildCtorsWith : (Nat -> Bool) -> (Nat -> Maybe SumRepr) -> SumRepr -> Nat -> List (List Ty) -> List CtorLayout
buildCtorsWith _  _  _  _ []           = []
buildCtorsWith z  rm sr i (fs :: rest) = buildCtorWith z rm sr i fs :: buildCtorsWith z rm sr (S i) rest

record MaxAligned where
  constructor MkMaxAligned
  bytes      : Nat
  0 aligned8 : Aligned8 bytes

initMaxAligned : SumRepr -> MaxAligned
initMaxAligned sr =
  if sumHasHeapCell sr then MkMaxAligned cellHeaderBytes eightAligned8
  else MkMaxAligned 0 zeroAligned8

foldMaxBytes : MaxAligned -> List CtorLayout -> MaxAligned
foldMaxBytes acc [] = acc
foldMaxBytes (MkMaxAligned b p) (cl :: rest) =
  foldMaxBytes (MkMaxAligned (maxOf b (ctorTotalBytes cl)) (maxOfAligned8 p (ctorTotalAligned8 cl))) rest

-- Least fixpoint of zero-word sums: empty sums and single-constructor sums
-- whose fields are all `TUnit` or already zero-word sums need zero storage.
zeroWordMap : List (Nat, List (List Ty)) -> SM.SortedMap Nat ()
zeroWordMap sums = go (length sums) SM.empty
  where
    step : SM.SortedMap Nat () -> List (Nat, List (List Ty)) -> (SM.SortedMap Nat (), Bool)
    step acc [] = (acc, False)
    step acc ((sid, cs) :: rest) =
      let (acc1, ch1) = case SM.lookup sid acc of
            Just () => (acc, False)
            Nothing =>
              let isZ = case cs of
                    [] => True
                    [fs] => all (isZeroWordTy (\s => isJust (SM.lookup s acc))) fs
                    _ => False
              in if isZ then (SM.insert sid () acc, True) else (acc, False)
          (acc2, ch2) = step acc1 rest
      in (acc2, ch1 || ch2)

    go : Nat -> SM.SortedMap Nat () -> SM.SortedMap Nat ()
    go Z acc = acc
    go (S k) acc =
      let (next, changed) = step acc sums
      in if changed then go k next else next

mutual
  sumIdsInTy : Ty -> List Nat -> List Nat
  sumIdsInTy (TSum sid) acc    = sid :: acc
  sumIdsInTy (TProd ts) acc    = sumIdsInTyList ts acc
  sumIdsInTy (TArray _ t) acc  = sumIdsInTy t acc
  sumIdsInTy (TLArray _ t) acc = sumIdsInTy t acc
  sumIdsInTy (TIORef t) acc    = sumIdsInTy t acc
  sumIdsInTy (TIOArray t) acc  = sumIdsInTy t acc
  sumIdsInTy (TMemo t) acc     = sumIdsInTy t acc
  sumIdsInTy (THolePtr t) acc  = sumIdsInTy t acc
  sumIdsInTy (TVec _ t) acc    = sumIdsInTy t acc
  sumIdsInTy _ acc             = acc

  sumIdsInTyList : List Ty -> List Nat -> List Nat
  sumIdsInTyList [] acc        = acc
  sumIdsInTyList (t :: ts) acc = sumIdsInTy t (sumIdsInTyList ts acc)

-- Pin sums whose physical representation must remain a heap cell or single-word
-- slot (CAF globals, foreign/runtime calls, Unique parameters, or pre-existing
-- cell-level ops such as Reset/Reuse/IsUnique/TRMC holes).
collectPinnedInlineSums : UIRModule -> SM.SortedMap Nat ()
collectPinnedInlineSums mod = runST (\s => do
  pinRef <- newSTRef {s} (the (SM.SortedMap Nat ()) SM.empty)
  let pin : Nat -> ST s ()
      pin sid = modifySTRef pinRef (SM.insert sid ())
      pinTy : Ty -> ST s ()
      pinTy t = forEachST (sumIdsInTy t []) pin
  forEachST mod.fns (\fg => do
    defs <- definitionTableST fg
    let pinSrcs : List UOpId -> ST s ()
        pinSrcs = \us => forEachST us (\u => whenJustST !(lookupST defs u) (\d => pinTy (defTy d)))
    unlessST (isUniqueIdentityFn fg) $
      forEachST fg.regions (\r => forEachST r.args (\a =>
        whenST (a.argMode == Unique) (pinTy a.argTy)))
    forEachST fg.nodes (\nd => case nd.instr of
      InstAlloc AllocCaf => pinTy nd.ty >> pinSrcs nd.src
      InstExtCall _ => pinTy nd.ty >> pinSrcs nd.src
      InstReset (TakeFields sid _) => pin sid >> pinSrcs nd.src
      InstReset ReleaseFields => pinSrcs nd.src
      InstReuse sid _ _ => pin sid
      InstIsUnique => pinSrcs nd.src
      InstCon sid _ (OpenFields _ _) => pin sid
      InstHole _ => pinTy nd.ty >> pinSrcs nd.src
      _ => pure ()))
  readSTRef pinRef)

isNonNullPtrRepr : SumRepr -> Bool
isNonNullPtrRepr SLSingle         = True
isNonNullPtrRepr SLTagged         = True
isNonNullPtrRepr (SLPtrNiche 0 _) = True
isNonNullPtrRepr _                = False

isNonNullPtrTy : (Nat -> Maybe SumRepr) -> Ty -> Bool
isNonNullPtrTy _ TStr          = True
isNonNullPtrTy _ TBig          = True
isNonNullPtrTy _ TBuffer       = True
isNonNullPtrTy _ (TArray _ _)  = True
isNonNullPtrTy _ (TLArray _ _) = True
isNonNullPtrTy _ (TIOArray _)  = True
isNonNullPtrTy _ (TIORef _)    = True
isNonNullPtrTy rm (TSum sid)   = maybe False isNonNullPtrRepr (rm sid)
isNonNullPtrTy _ _             = False

-- Two scalar/pointer types share the exact same single-slot LLVM representation
-- when their keys match, enabling `{ i8, L }` two-payload inline sums without
-- bitcasts or type-punning.
widthLlvmKey : Width -> Nat
widthLlvmKey W64 = 2
widthLlvmKey W32 = 3
widthLlvmKey W16 = 4
widthLlvmKey W8  = 5

scalarLlvmKey : (Nat -> Maybe SumRepr) -> Ty -> Maybe Nat
scalarLlvmKey _ TStr             = Just 1
scalarLlvmKey _ TBuffer          = Just 1
scalarLlvmKey _ (TArray _ _)     = Just 1
scalarLlvmKey _ (TLArray _ _)    = Just 1
scalarLlvmKey _ (TIOArray _)     = Just 1
scalarLlvmKey _ (TIORef _)       = Just 1
scalarLlvmKey _ (TInt W64 _)     = Just 2
scalarLlvmKey _ TBig             = Just 2
scalarLlvmKey _ (TInt W32 _)     = Just 3
scalarLlvmKey _ TChar            = Just 3
scalarLlvmKey _ (TInt W16 _)     = Just 4
scalarLlvmKey _ (TInt W8 _)      = Just 5
scalarLlvmKey _ (TFin b)         = Just (widthLlvmKey (finBoundWidth b))
scalarLlvmKey _ TF8E4M3          = Just 5
scalarLlvmKey _ TF8E5M2          = Just 5
scalarLlvmKey _ (TPacked4 _)     = Just 5
scalarLlvmKey _ TBool            = Just 6
scalarLlvmKey _ TF64             = Just 7
scalarLlvmKey _ TF32             = Just 8
scalarLlvmKey _ TF16             = Just 9
scalarLlvmKey _ TBF16            = Just 10
scalarLlvmKey rm (TSum sid)      = case rm sid of
  Just (SLPureEnum n) => Just (if enumBits n == 8 then 5 else 4)
  Just (SLNullPtrOption _ _ _ pty) => Just (if pty == TBig then 2 else 1)
  Just (SLScalarNiche _ _ _ _ w _) => Just (widthLlvmKey w)
  Just (SLScalarEither _ _ _ _ _ w _) => Just (widthLlvmKey w)
  Just (SLBitPacked _ w _) => Just (widthLlvmKey w)
  Just sr => if sumReprIsUnboxed sr then Nothing else Just 1
  Nothing => Just 1
scalarLlvmKey _ _                = Nothing

public export
pow2Nat : Nat -> Integer
pow2Nat Z     = 1
pow2Nat (S k) = 2 * pow2Nat k

public export
scalarRangeOf : (Nat -> Maybe SumRepr) -> Ty -> Maybe (Width, Integer)
scalarRangeOf _ TBool    = Just (W8, 2)
scalarRangeOf _ TChar    = Just (W32, 0x110000)
scalarRangeOf _ (TFin b) =
  let w  = finBoundWidth b
      hi = cast b
  in if hi >= 2 && hi < pow2Width w then Just (w, hi) else Nothing
scalarRangeOf rm (TSum sid) = case rm sid of
  Just (SLPureEnum nc) =>
    let w  = if enumBits nc == 8 then W8 else W16
        hi = cast nc
    in if hi >= 2 && hi < pow2Width w then Just (w, hi) else Nothing
  Just (SLScalarNiche _ _ _ _ w hi) =>
    let totalHi = hi + 1
    in if totalHi < pow2Width w then Just (w, totalHi) else Nothing
  Just (SLScalarEither _ _ _ _ _ w totalHi) =>
    if totalHi < pow2Width w then Just (w, totalHi) else Nothing
  Just (SLBitPacked _ w bits) =>
    if bits < widthBits w then Just (w, pow2Nat bits) else Nothing
  _ => Nothing
scalarRangeOf _ _ = Nothing

ceilLog2 : Integer -> Nat
ceilLog2 hi = go 64 0 1
  where
    go : Nat -> Nat -> Integer -> Nat
    go Z     bits _   = bits
    go (S k) bits cap = if hi <= cap then bits else go k (S bits) (cap * 2)

widthForBits : Nat -> Maybe Width
widthForBits b =
  if b <= 8 then Just W8
  else if b <= 16 then Just W16
  else if b <= 32 then Just W32
  else if b <= 64 then Just W64
  else Nothing

packBitFields : (Nat -> Maybe SumRepr) -> Nat -> List (Nat, Ty) -> Maybe (List (Nat, Ty, Nat, Nat), Nat)
packBitFields _ off [] = Just ([], off)
packBitFields rm off ((li, t) :: rest) = do
  (_, hi) <- scalarRangeOf rm t
  let bw = ceilLog2 hi
  guard (bw >= 1 && off + bw <= 64)
  (ps, totalB) <- packBitFields rm (off + bw) rest
  pure ((li, t, off, bw) :: ps, totalB)

inlineFieldOk : (Nat -> Bool) -> Ty -> Bool
inlineFieldOk isZero t =
  not (isZeroWordTy isZero t)
  && slotElementOk RetainSlot t
  && case t of
       TBuilder   => False
       TProd _    => False
       TVec _ _   => False
       _          => True

tyLeafCount : (Nat -> Nat) -> (Nat -> Bool) -> Ty -> Nat
tyLeafCount sumLeaves isZero t =
  if isZeroWordTy isZero t then 0
  else case t of
    TSum sid => sumLeaves sid
    _ => 1

mutual
  tyNeedsRCWith : (Nat -> Bool) -> Ty -> Bool
  tyNeedsRCWith _ (THolePtr _) = False
  tyNeedsRCWith _ TReuseTok    = False
  tyNeedsRCWith rc (TSum sid)  = rc sid
  tyNeedsRCWith rc (TProd es)  = anyNeedsRC rc es
  tyNeedsRCWith _ t            = isManagedTy t

  anyNeedsRC : (Nat -> Bool) -> List Ty -> Bool
  anyNeedsRC _ [] = False
  anyNeedsRC rc (t :: ts) = tyNeedsRCWith rc t || anyNeedsRC rc ts

-- Bottom-up topological classification of unboxed inline sums and products.
-- Cyclic SCCs stay heap-backed (except `SLNullPtrOption` over a guaranteed
-- non-null heap sum like `SLSingle`/`SLTagged`). Acyclic sums fit up to 24B
-- and 4 scalar leaves directly in registers without heap allocation.
classifyAllSumsWithNotes : OptNotesConfig -> UIRModule -> HwTarget -> (Nat -> Bool) ->
                           (SM.SortedMap Nat SumRepr, SM.SortedMap Nat Bool, List OptNote)
classifyAllSumsWithNotes noteCfg mod tgt isZero =
  let coarse = SM.fromList (map (\(sid, cs) => (sid, classifySumWith isZero cs)) mod.sums)
      allowInline = hwTargetId tgt /= hwTargetId targetWasm64
  in if not allowInline then
       let rcMap = SM.fromList (map (\(sid, _) =>
             let r = fromMaybe SLTagged (SM.lookup sid coarse)
             in (sid, sumHasHeapCell r)) mod.sums)
       in (coarse, rcMap, [])
     else runST (\s => do
       let pinned = collectPinnedInlineSums mod
           n = length mod.sums
       noteLog <- newOptNoteLog {s} noteCfg
       ifST (n == 0) (pure (SM.empty, SM.empty, [])) $ do
         let sidToIdx = buildIdx 0 mod.sums SM.empty
         arr <- newSTVec {s} n
         forEachST mod.sums (\e => do _ <- pushSTVec arr e; pure ())
         adj <- newSTIdTable {s} n (the (List Nat) [])
         forRangeST 0 n (\i => do
           Just (_, cs) <- readSTVec arr i | Nothing => pure ()
           let deps = mapMaybe (\d => SM.lookup d sidToIdx) (concatMap (\fs => sumIdsInTyList fs []) cs)
           writeIdTable adj i deps)
         comps <- strongComponentsST adj
         reprRef <- newSTRef {s} (the (SM.SortedMap Nat SumRepr) SM.empty)
         leafRef <- newSTRef {s} (the (SM.SortedMap Nat Nat) SM.empty)
         rcRef   <- newSTRef {s} (the (SM.SortedMap Nat Bool) SM.empty)
         let recordNote : Nat -> OptOutcome -> ST s ()
             recordNote sid out = emitOptNoteST noteLog PassLayout ("sum#" ++ show sid) (SubjSum sid) out
         forEachST comps (\comp => case comp of
           [i] => do
             deps <- readIdTableOr adj i []
             let isCyclic = elem i deps
             Just (sid, cs) <- readSTVec arr i | Nothing => pure ()
             let isPinned = isJust (SM.lookup sid pinned)
                 fallback = fromMaybe SLTagged (SM.lookup sid coarse)
             ifST (isCyclic || isPinned)
               (do writeSTRef reprRef (SM.insert sid fallback !(readSTRef reprRef))
                   writeSTRef leafRef (SM.insert sid (if fallback == SLZeroWord then 0 else 1) !(readSTRef leafRef))
                   writeSTRef rcRef   (SM.insert sid (sumHasHeapCell fallback) !(readSTRef rcRef))
                   whenST (sumHasHeapCell fallback)
                     (recordNote sid (OptDeclined (if isCyclic then DeclLayoutCyclic else DeclLayoutPinned))))
               (do rm <- readSTRef reprRef
                   lm <- readSTRef leafRef
                   rcm <- readSTRef rcRef
                   let lookupR : Nat -> Maybe SumRepr
                       lookupR k = case SM.lookup k rm of
                         Just r => Just r
                         Nothing => SM.lookup k coarse
                       lookupL : Nat -> Nat
                       lookupL k = fromMaybe 1 (SM.lookup k lm)
                       lookupRC : Nat -> Bool
                       lookupRC k = fromMaybe True (SM.lookup k rcm)
                   let (sr, leaves, needsRc, noteOut) = pickInline isZero lookupR lookupL lookupRC fallback cs
                   writeSTRef reprRef (SM.insert sid sr rm)
                   writeSTRef leafRef (SM.insert sid leaves lm)
                   writeSTRef rcRef   (SM.insert sid needsRc rcm)
                   whenJustST noteOut (recordNote sid))
           _ => do
             -- Multi-node cyclic SCC: heap sums keep coarse layout; a non-pinned
             -- 2-ctor option wrapping a guaranteed non-null `SLSingle`/`SLTagged`
             -- member (e.g. `Maybe Tree` inside `Tree`) still uses null-pointer niche.
             forEachST comp (\i => do
               Just (sid, cs) <- readSTVec arr i | Nothing => pure ()
               let fallback = fromMaybe SLTagged (SM.lookup sid coarse)
                   sr = if isJust (SM.lookup sid pinned) then fallback
                        else pickCyclicNullPtr isZero (\k => SM.lookup k coarse) sid fallback cs
               writeSTRef reprRef (SM.insert sid sr !(readSTRef reprRef))
               writeSTRef leafRef (SM.insert sid (if sr == SLZeroWord then 0 else 1) !(readSTRef leafRef))
               writeSTRef rcRef   (SM.insert sid (sumHasHeapCell sr || case sr of SLNullPtrOption _ _ _ _ => True; _ => False) !(readSTRef rcRef))
               case sr of
                 SLNullPtrOption _ _ _ _ => recordNote sid (OptApplied (AppLayoutUnboxed UnboxNullPtrOption))
                 _ => whenST (sumHasHeapCell sr)
                        (recordNote sid (OptDeclined (if isJust (SM.lookup sid pinned) then DeclLayoutPinned else DeclLayoutCyclic)))))
         notes <- readOptNotesST noteLog
         pure (!(readSTRef reprRef), !(readSTRef rcRef), notes))
  where
    buildIdx : Nat -> List (Nat, List (List Ty)) -> SM.SortedMap Nat Nat -> SM.SortedMap Nat Nat
    buildIdx _ [] acc = acc
    buildIdx k ((s, _) :: rest) acc = buildIdx (S k) rest (SM.insert s k acc)

    nonZeroSlots : (Nat -> Bool) -> List Ty -> List (Nat, Ty)
    nonZeroSlots isZ fs = filter (not . isZeroWordTy isZ . snd) (indexFields 0 fs)

    sortInlineDesc : (Nat -> Maybe SumRepr) -> List (Nat, Ty) -> List (Nat, Ty)
    sortInlineDesc rm xs =
      let byAl = \a => filter (\p => (tySizeAlignWithReprs rm (snd p)).align == a) xs
      in byAl A8 ++ byAl A4 ++ byAl A2 ++ byAl A1

    sortInlineAsc : (Nat -> Maybe SumRepr) -> List (Nat, Ty) -> List (Nat, Ty)
    sortInlineAsc rm xs =
      let byAl = \a => filter (\p => (tySizeAlignWithReprs rm (snd p)).align == a) xs
      in byAl A1 ++ byAl A2 ++ byAl A4 ++ byAl A8

    pickCyclicNullPtr : (Nat -> Bool) -> (Nat -> Maybe SumRepr) -> Nat -> SumRepr -> List (List Ty) -> SumRepr
    pickCyclicNullPtr isZ coarseFn sid fallback [fs0, fs1] =
      case (ctorAllZero isZ fs0, ctorAllZero isZ fs1) of
        (True, False) => case nonZeroSlots isZ fs1 of
          [(idx, TSum inner)] =>
            if inner /= sid && maybe False (\r => r == SLSingle || r == SLTagged) (coarseFn inner)
              then SLNullPtrOption 0 1 idx (TSum inner)
              else fallback
          _ => fallback
        (False, True) => case nonZeroSlots isZ fs0 of
          [(idx, TSum inner)] =>
            if inner /= sid && maybe False (\r => r == SLSingle || r == SLTagged) (coarseFn inner)
              then SLNullPtrOption 1 0 idx (TSum inner)
              else fallback
          _ => fallback
        _ => fallback
    pickCyclicNullPtr _ _ _ fallback _ = fallback

    pickInline : (Nat -> Bool) -> (Nat -> Maybe SumRepr) -> (Nat -> Nat) -> (Nat -> Bool) ->
                 SumRepr -> List (List Ty) -> (SumRepr, Nat, Bool, Maybe OptOutcome)
    pickInline isZ rm lm rcm fallback cs = case fallback of
      SLZeroWord => (SLZeroWord, 0, False, Just (OptApplied (AppLayoutUnboxed UnboxZeroWord)))
      SLPureEnum n => (fallback, 1, False, Just (OptApplied (AppLayoutUnboxed (UnboxPureEnum n))))
      _ => case cs of
        [fs] =>
          let rawNz = nonZeroSlots isZ fs
              nz = sortInlineDesc rm rawNz
              nFields = length nz
              leaves = foldl (\a, p => a + tyLeafCount lm isZ (snd p)) 0 nz
              sa = tySizeAlignWithReprs rm (TProd (map snd nz))
              packed = if nFields >= 2 && nFields <= 8 && all (inlineFieldOk isZ . snd) rawNz
                         then do (ps, totB) <- packBitFields rm 0 rawNz
                                 pw <- widthForBits totB
                                 guard ((widthSizeAlign pw).byteSize < sa.byteSize)
                                 pure (SLBitPacked ps pw totB, (widthSizeAlign pw).byteSize)
                         else Nothing
          in case packed of
               Just (sr, pBytes) => (sr, 1, False, Just (OptApplied (AppLayoutUnboxed (UnboxInlineProd nFields pBytes))))
               Nothing =>
                 if nFields < 2 || nFields > 3 then (fallback, 1, True, Just (OptDeclined (DeclLayoutTooManyFields nFields)))
                 else if leaves > 4 then (fallback, 1, True, Just (OptDeclined (DeclLayoutTooManyLeaves leaves)))
                 else if sa.byteSize > 24 then (fallback, 1, True, Just (OptDeclined (DeclLayoutTooLargeBytes sa.byteSize)))
                 else if not (all (inlineFieldOk isZ . snd) nz) then (fallback, 1, True, Just (OptDeclined DeclLayoutFieldNotInlineable))
                 else (SLInlineProd nz sa, leaves, any (tyNeedsRCWith rcm . snd) nz,
                       Just (OptApplied (AppLayoutUnboxed (UnboxInlineProd nFields sa.byteSize))))
        [fs0, fs1] =>
          case (ctorAllZero isZ fs0, ctorAllZero isZ fs1) of
            (True, False) => tryOption 0 1 (nonZeroSlots isZ fs1)
            (False, True) => tryOption 1 0 (nonZeroSlots isZ fs0)
            (False, False) =>
              case (nonZeroSlots isZ fs0, nonZeroSlots isZ fs1) of
                ([(idx0, ty0)], [(idx1, ty1)]) =>
                  let scalarEither =
                        if inlineFieldOk isZ ty0 && inlineFieldOk isZ ty1
                          then case (scalarRangeOf rm ty0, scalarRangeOf rm ty1) of
                                 (Just (_, hi0), Just (_, hi1)) =>
                                   let totalHi = hi0 + hi1 in
                                   case byteClassForBound totalHi of
                                     BCWord pw => Just (SLScalarEither ty0 idx0 hi0 ty1 idx1 pw totalHi, (widthSizeAlign pw).byteSize)
                                     BCBig     => Nothing
                                 _ => Nothing
                          else Nothing
                  in case scalarEither of
                       Just (sr, eBytes) => (sr, 1, False, Just (OptApplied (AppLayoutUnboxed (UnboxInlineEither eBytes))))
                       Nothing =>
                         let k0 = scalarLlvmKey rm ty0
                             k1 = scalarLlvmKey rm ty1
                             sa = tySizeAlignWithReprs rm (TProd [TBool, ty0])
                         in if not (isJust k0 && k0 == k1) then (fallback, 1, True, Just (OptDeclined DeclLayoutEitherMismatch))
                            else if sa.byteSize > 16 then (fallback, 1, True, Just (OptDeclined (DeclLayoutTooLargeBytes sa.byteSize)))
                            else if not (inlineFieldOk isZ ty0 && inlineFieldOk isZ ty1) then (fallback, 1, True, Just (OptDeclined DeclLayoutFieldNotInlineable))
                            else (SLInlineEither ty0 idx0 ty1 idx1 sa, 2,
                                  tyNeedsRCWith rcm ty0 || tyNeedsRCWith rcm ty1,
                                  Just (OptApplied (AppLayoutUnboxed (UnboxInlineEither sa.byteSize))))
                (nz0, nz1) => (fallback, 1, True, Just (OptDeclined (DeclLayoutTooManyFields (maxOf (length nz0) (length nz1)))))
            _ => (fallback, 1, sumHasHeapCell fallback, Nothing)
        _ => (fallback, 1, sumHasHeapCell fallback, Just (OptDeclined (DeclLayoutTooManyCtors (length cs))))
      where
        tryOption : Nat -> Nat -> List (Nat, Ty) -> (SumRepr, Nat, Bool, Maybe OptOutcome)
        tryOption atomCid payCid nz = case nz of
          [(idx, pty)] =>
            if isNonNullPtrTy rm pty
              then (SLNullPtrOption atomCid payCid idx pty, 1, True, Just (OptApplied (AppLayoutUnboxed UnboxNullPtrOption)))
            else case (if inlineFieldOk isZ pty then scalarRangeOf rm pty else Nothing) of
              Just (nw, hi) => (SLScalarNiche atomCid payCid idx pty nw hi, 1, False,
                                Just (OptApplied (AppLayoutUnboxed (UnboxInlineOption 1 (widthSizeAlign nw).byteSize))))
              Nothing =>
                let leaves = S (tyLeafCount lm isZ pty)
                    sa = tySizeAlignWithReprs rm (TProd [TBool, pty])
                in if leaves > 4 then (fallback, 1, True, Just (OptDeclined (DeclLayoutTooManyLeaves leaves)))
                   else if sa.byteSize > 24 then (fallback, 1, True, Just (OptDeclined (DeclLayoutTooLargeBytes sa.byteSize)))
                   else if not (inlineFieldOk isZ pty) then (fallback, 1, True, Just (OptDeclined DeclLayoutFieldNotInlineable))
                   else (SLInlineOption atomCid payCid nz sa, leaves, tyNeedsRCWith rcm pty,
                         Just (OptApplied (AppLayoutUnboxed (UnboxInlineOption 1 sa.byteSize))))
          _ =>
            let ordNz = sortInlineAsc rm nz
                nFields = length ordNz
                leaves = S (foldl (\a, p => a + tyLeafCount lm isZ (snd p)) 0 ordNz)
                sa = tySizeAlignWithReprs rm (TProd (TBool :: map snd ordNz))
            in if nFields < 1 || nFields > 2 then (fallback, 1, True, Just (OptDeclined (DeclLayoutTooManyFields nFields)))
               else if leaves > 4 then (fallback, 1, True, Just (OptDeclined (DeclLayoutTooManyLeaves leaves)))
               else if sa.byteSize > 24 then (fallback, 1, True, Just (OptDeclined (DeclLayoutTooLargeBytes sa.byteSize)))
               else if not (all (inlineFieldOk isZ . snd) ordNz) then (fallback, 1, True, Just (OptDeclined DeclLayoutFieldNotInlineable))
               else (SLInlineOption atomCid payCid ordNz sa, leaves, any (tyNeedsRCWith rcm . snd) ordNz,
                     Just (OptApplied (AppLayoutUnboxed (UnboxInlineOption nFields sa.byteSize))))

-- First classify every sum (recognizing zero-word atoms and unboxed inline
-- value representations for small non-recursive sums and products). Packing a
-- nested enum, zero-word, or inline sum consults its exact native size and
-- alignment without counting inline aggregates as heap pointers.
public export
computeLayoutsWithNotes : OptNotesConfig -> UIRModule -> HwTarget -> (LayoutTable, List OptNote)
computeLayoutsWithNotes noteCfg mod tgt =
  let zMap = zeroWordMap mod.sums
      isZero = \sid => isJust (SM.lookup sid zMap)
      (reprMap, rcMap, notes) = classifyAllSumsWithNotes noteCfg mod tgt isZero
      reprLookup = \sid => SM.lookup sid reprMap
      sumList    = map (\(sid, cs) =>
                          let sr  = fromMaybe SLTagged (SM.lookup sid reprMap)
                              rc  = fromMaybe (sumHasHeapCell sr) (SM.lookup sid rcMap)
                              cls = buildCtorsWith isZero reprLookup sr 0 cs
                          in case foldMaxBytes (initMaxAligned sr) cls of
                               MkMaxAligned maxB maxP => mkSumLayoutInfo sid sr maxB rc cls maxP)
                       mod.sums
  in (mkLayoutTable tgt sumList, notes)

public export
computeLayouts : UIRModule -> HwTarget -> LayoutTable
computeLayouts mod tgt = Builtin.fst (computeLayoutsWithNotes OptNotesOff mod tgt)
