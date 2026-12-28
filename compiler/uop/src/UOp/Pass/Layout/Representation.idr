-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Physical storage, constructors and the table indexing their ownership facts.
module UOp.Pass.Layout.Representation

import Array
import Concurrent.Parallel
import Data.DPair
import Data.Fin
import Data.List
import Data.Nat
import Data.SortedMap as SM
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

-- Frozen O(1) dense lookup tables

public export
data DenseIndex : (0 key : Type) -> (0 a : Type) -> Type where
  MkDenseIndex : {0 key, a : Type} -> {0 cap : Nat} -> (slots : Vector cap (Maybe a)) -> DenseIndex key a

public export
denseLookup : {0 key, a : Type} -> Key key => key -> DenseIndex key a -> Maybe a
denseLookup k (MkDenseIndex slots) = case shape slots of
  [<cap] => checkIndex cap (slot k) >>= \fi => slots !! [<fi]

public export
denseFromKeyed : {0 key, a : Type} -> Key key => (a -> key) -> List a -> DenseIndex key a
denseFromKeyed _ [] = MkDenseIndex (fill [<0] Nothing)
denseFromKeyed keyOf xs =
  let cap = foldl (\m, x => max m (S (slot (keyOf x)))) 0 xs
      arr : Vector cap (Maybe a)
      arr = runST (\s => do
        a <- newSTArray {s} cap (the (Maybe a) Nothing)
        _ <- forEachST xs (\x => writeSTArrayNat a (slot (keyOf x)) (Just x))
        freezeSTArray a)
  in MkDenseIndex arr

export
data KeyIndex : Type -> Type where
  Keys : {0 n : Nat} -> Vector n (Maybe a) -> SM.SortedMap Nat a -> KeyIndex a

export
lookupKey : Nat -> KeyIndex a -> Maybe a
lookupKey k (Keys rows other) = case shape rows of
  [<n] => case checkIndex n k of
    Just i => index1 rows i
    Nothing => SM.lookup k other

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
            k = name x
            v = project i (replace {p = LTE (S i)} next (lteAddRight (S i))) x
        if k < n then writeSTArrayNat rows k (Just v)
                 else modifySTRef other (SM.insert k v)
        put (S i) rest next
  put 0 xs Refl
  pure (Keys !(freezeSTArray rows) !(readSTRef other)))

export keyIndex : (a -> Nat) -> List a -> KeyIndex a
keyIndex name xs = indexKeys xs name (\_, _, x => x)

export ranks : (a -> Nat) -> List a -> KeyIndex Nat
ranks name xs = indexKeys xs name (\i, _, _ => i)

-- Physical ABI constants shared by planning and emission.

public export
cellHeaderBytes : Nat
cellHeaderBytes = 8

public export
ctorTagOffset : Nat
ctorTagOffset = 4

public export
strHeaderBytes : Nat
strHeaderBytes = 24

public export
wordBytes : Nat
wordBytes = 8

public export
builderBytes : Nat
builderBytes = 32

public export
moduleTypeEnvOf : UIRModule -> TypeEnv
moduleTypeEnvOf m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums)

-- Closed power-of-two alignments & O(1) alignment arithmetic

public export
data Align = A1 | A2 | A4 | A8

public export
alignBytes : Align -> Nat
alignBytes A1 = 1
alignBytes A2 = 2
alignBytes A4 = 4
alignBytes A8 = 8

public export
Eq Align where
  a == b = alignBytes a == alignBytes b

public export
Show Align where
  show = show . alignBytes

public export
maxAlign : Align -> Align -> Align
maxAlign A8 _ = A8
maxAlign _ A8 = A8
maxAlign A4 _ = A4
maxAlign _ A4 = A4
maxAlign A2 _ = A2
maxAlign _ A2 = A2
maxAlign A1 A1 = A1

public export
maxOf : Nat -> Nat -> Nat
maxOf = maximum

public export
data MultipleOf : Nat -> Nat -> Type where
  MkMultipleOf : {0 k, n : Nat} -> (0 q : Nat) -> (0 prf : q * k = n) -> MultipleOf k n

public export Aligned8 : Nat -> Type
Aligned8 = MultipleOf 8

public export 0 zeroAligned8 : Aligned8 0
zeroAligned8 = MkMultipleOf 0 Refl

public export 0 eightAligned8 : Aligned8 8
eightAligned8 = MkMultipleOf 1 Refl

0 maxIsRight : (x, y : Nat) -> LTE x y -> maxOf x y = y
maxIsRight Z     _     _           = Refl
maxIsRight (S _) Z     p           = absurd p
maxIsRight (S x) (S y) (LTESucc p) = cong S (maxIsRight x y p)

public export
0 maxOfAligned8 : {a, b : Nat} -> Aligned8 a -> Aligned8 b -> Aligned8 (maxOf a b)
maxOfAligned8 {a} {b} pa pb = case decLTE a b of
  EYes le => replace {p = Aligned8} (sym (maxIsRight a b le)) pb
  ENo nle => replace {p = Aligned8} (sym (trans (maximumCommutative a b)
                    (maxIsRight b a (lteSuccLeft (notLTEImpliesGT nle))))) pa

0 minusStepLe : (n, d, m : Nat) -> LTE n (d + m) -> LTE (minus n d) m
minusStepLe Z     _     _ _            = LTEZero
minusStepLe (S k) Z     _ le           = le
minusStepLe (S k) (S d) m (LTESucc le) = minusStepLe k d m le

0 plusLeFromMinus : (n, d, m : Nat) -> LTE (minus n d) m -> LTE n (d + m)
plusLeFromMinus n     Z     _ le = rewrite sym (minusZeroRight n) in le
plusLeFromMinus Z     (S _) _ _  = LTEZero
plusLeFromMinus (S k) (S d) m le = LTESucc (plusLeFromMinus k d m le)

-- Dividing by S d leaves at most d bytes. Adding d before division
-- therefore covers the original extent, with no second runtime path.
0 divCovers : (m, n, d : Nat) -> LTE n m -> LTE n (d + div' m n d * S d)
divCovers Z Z _ _ = LTEZero
divCovers Z (S _) _ le = absurd le
divCovers (S m) n d le with (lte n d) proof small
  _ | True = rewrite plusZeroRightNeutral d in lteBoolSound n d small
  _ | False =
    let 0 upper : LTE m (d + m)
        upper = rewrite plusCommutative d m in lteAddRight m
    in rewrite sym (plusSuccRightSucc d (d + div' m (minus n (S d)) d * S d)) in
       plusLeFromMinus n (S d) _ (divCovers m (minus n (S d)) d
         (minusStepLe n (S d) m (transitive le (LTESucc upper))))

padNative : Nat -> Nat -> Nat
padNative n d = divNatNZ (n + d) (S d) ItIsSucc * S d

public export
alignUp : Nat -> Align -> Nat
alignUp n A1 = n
alignUp n A2 = padNative n 1
alignUp n A4 = padNative n 3
alignUp n A8 = padNative n 7

0 padAligned : (n, d : Nat) -> MultipleOf (S d) (padNative n d)
padAligned n d = MkMultipleOf (divNatNZ (n + d) (S d) ItIsSucc) Refl

public export
0 alignUpAligned : (n : Nat) -> (a : Align) -> MultipleOf (alignBytes a) (alignUp n a)
alignUpAligned n A1 = MkMultipleOf n (multOneRightNeutral n)
alignUpAligned n A2 = padAligned n 1
alignUpAligned n A4 = padAligned n 3
alignUpAligned n A8 = padAligned n 7

0 padGe : (n, d : Nat) -> LTE n (padNative n d)
padGe n d =
  let 0 cancel = trans (cong (\m => minus m d) (plusCommutative n d)) (minusPlus {n} d)
  in replace {p = \k => LTE k (padNative n d)} cancel
             (minusStepLe (n + d) d (padNative n d) (divCovers (n + d) (n + d) d reflexive))

public export
0 alignUpGe : (n : Nat) -> (a : Align) -> LTE n (alignUp n a)
alignUpGe n A1 = reflexive
alignUpGe n A2 = padGe n 1
alignUpGe n A4 = padGe n 3
alignUpGe n A8 = padGe n 7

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

record NativeSize where
  constructor Storage
  bytes : Nat
  mask  : Nat

nativeScalar : SizeAlign -> NativeSize
nativeScalar sa = Storage sa.byteSize (minus (alignBytes sa.align) 1)

vectorSize : Nat -> NativeSize
vectorSize bytes = grow 64 1
  where
    grow : Nat -> Nat -> NativeSize
    grow Z a = Storage a (minus a 1)
    grow (S k) a = if a >= bytes then Storage a (minus a 1) else grow k (a + a)

mutual
  nativeSize : (Nat -> SizeAlign) -> Ty -> NativeSize
  nativeSize atSum (TSum sid) = nativeScalar (atSum sid)
  nativeSize _ (TProd []) = Storage 1 0
  nativeSize atSum (TProd elems) = productSize atSum elems 0 0
  nativeSize _ (TVec n TBool) = vectorSize (divNatNZ (n + 7) 8 ItIsSucc)
  nativeSize atSum (TVec n el) = vectorSize (n * max 1 (nativeSize atSum el).bytes)
  nativeSize _ t = nativeScalar (scalarSizeAlign t)

  productSize : (Nat -> SizeAlign) -> List Ty -> Nat -> Nat -> NativeSize
  productSize _ [] off mask = Storage (padNative off mask) mask
  productSize atSum (t :: ts) off mask =
    case nativeSize atSum t of
      Storage sz m => productSize atSum ts (padNative off m + max 1 sz) (max mask m)

public export
sizeAlignUsing : (Nat -> SizeAlign) -> Ty -> SizeAlign
sizeAlignUsing atSum t = case nativeSize atSum t of
  Storage sz mask => MkSizeAlign sz (case mask of
    0 => A1
    1 => A2
    3 => A4
    _ => A8)

public export
tySizeAlign : Ty -> SizeAlign
tySizeAlign = sizeAlignUsing (const (MkSizeAlign wordBytes A8))

-- Physical field slots & erased non-overlap / pointer-first invariants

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
  a == b = a.logicalIdx == b.logicalIdx && a.byteOffset == b.byteOffset
        && a.byteSize == b.byteSize && a.align == b.align
        && a.isDmpPtr == b.isDmpPtr && a.ty == b.ty

public export
data SlotsValid : (cursor : Nat) -> (endOff : Nat) -> List FieldSlot -> Type where
  SVNil  : (0 fits : LTE cursor endOff) -> SlotsValid cursor endOff []
  SVCons : {0 rs : List FieldSlot} -> (0 afterCur : LTE cursor s.byteOffset) ->
           SlotsValid (s.byteOffset + s.byteSize) endOff rs ->
           SlotsValid cursor endOff (s :: rs)

public export
0 slotsValidWeakenEnd : SlotsValid cur e1 xs -> LTE e1 e2 -> SlotsValid cur e2 xs
slotsValidWeakenEnd (SVNil fits)      le = SVNil (transitive fits le)
slotsValidWeakenEnd (SVCons after rs) le = SVCons after (slotsValidWeakenEnd rs le)

public export
data SlotsScalarOnly : List FieldSlot -> Type where
  SSNil  : SlotsScalarOnly []
  SSCons : (0 isScalar : not s.isDmpPtr = True) -> SlotsScalarOnly xs -> SlotsScalarOnly (s :: xs)

public export
data SlotsPtrFirst : List FieldSlot -> Type where
  SPFScalars : SlotsScalarOnly xs -> SlotsPtrFirst xs
  SPFPtrCons : (0 isPtr : s.isDmpPtr = True) -> SlotsPtrFirst xs -> SlotsPtrFirst (s :: xs)

public export
atFin : (xs : List a) -> Fin (length xs) -> a
atFin (x :: _)  FZ     = x
atFin (_ :: xs) (FS i) = atFin xs i

public export
record PackResult where
  constructor MkPackResult
  endOff   : Nat
  maxAlign : Align
  slots    : List FieldSlot

-- Sum & constructor layout representations

public export
data SumLayoutKind = ZeroWord | Single | Niched | Tagged

public export
Show SumLayoutKind where
  show ZeroWord = "ZeroWord"
  show Single = "Single"
  show Niched = "Niched"
  show Tagged = "Tagged"

public export
data SumRepr : Type where
  SLZeroWord      : SumRepr
  SLPureEnum      : (nicheCount : Nat) ->
                    {auto 0 nonTrivial : LTE 2 nicheCount} ->
                    {auto 0 fitsGuardPage : LTE nicheCount 4095} -> SumRepr
  SLNullPtrOption : (atomCtor, payloadCtor, payloadIdx : Nat) -> (payloadTy : Ty) -> SumRepr
  SLScalarNiche   : (atomCtor, payloadCtor, payloadIdx : Nat) -> (payloadTy : Ty) ->
                    (nicheWidth : Width) -> (payloadHi : Integer) -> SumRepr
  SLScalarEither  : (ty0 : Ty) -> (idx0 : Nat) -> (hi0 : Integer) ->
                    (ty1 : Ty) -> (idx1 : Nat) -> (packWidth : Width) -> (totalHi : Integer) -> SumRepr
  SLBitPacked     : (slots : List (Nat, Ty, Nat, Nat)) -> (packWidth : Width) -> (totalBits : Nat) -> SumRepr
  SLInlineProd    : (slots : List (Nat, Ty)) -> (sizeAlign : SizeAlign) -> SumRepr
  SLInlineOption  : (atomCtor, payloadCtor : Nat) -> (slots : List (Nat, Ty)) -> (sizeAlign : SizeAlign) -> SumRepr
  SLInlineEither  : (ty0 : Ty) -> (idx0 : Nat) -> (ty1 : Ty) -> (idx1 : Nat) -> (sizeAlign : SizeAlign) -> SumRepr
  SLSingle        : SumRepr
  SLPtrNiche      : (untaggedCtor, nicheCount : Nat) ->
                    {auto 0 hasAtom : LTE 1 nicheCount} ->
                    {auto 0 fitsNiche : LTE nicheCount 256} -> SumRepr
  SLTagged        : SumRepr

public export
Eq SumRepr where
  SLZeroWord == SLZeroWord = True
  SLPureEnum c1 == SLPureEnum c2 = c1 == c2
  SLNullPtrOption a1 p1 i1 t1 == SLNullPtrOption a2 p2 i2 t2 = a1 == a2 && p1 == p2 && i1 == i2 && t1 == t2
  SLScalarNiche a1 p1 i1 t1 w1 h1 == SLScalarNiche a2 p2 i2 t2 w2 h2 = a1 == a2 && p1 == p2 && i1 == i2 && t1 == t2 && w1 == w2 && h1 == h2
  SLScalarEither t1 i1 h1 u1 j1 w1 th1 == SLScalarEither t2 i2 h2 u2 j2 w2 th2 = t1 == t2 && i1 == i2 && h1 == h2 && u1 == u2 && j1 == j2 && w1 == w2 && th1 == th2
  SLBitPacked s1 w1 b1 == SLBitPacked s2 w2 b2 = s1 == s2 && w1 == w2 && b1 == b2
  SLInlineProd s1 sa1 == SLInlineProd s2 sa2 = s1 == s2 && sa1 == sa2
  SLInlineOption a1 p1 s1 sa1 == SLInlineOption a2 p2 s2 sa2 = a1 == a2 && p1 == p2 && s1 == s2 && sa1 == sa2
  SLInlineEither t1 i1 u1 j1 sa1 == SLInlineEither t2 i2 u2 j2 sa2 = t1 == t2 && i1 == i2 && u1 == u2 && j1 == j2 && sa1 == sa2
  SLSingle == SLSingle = True
  SLPtrNiche u1 c1 == SLPtrNiche u2 c2 = u1 == u2 && c1 == c2
  SLTagged == SLTagged = True
  _ == _ = False

public export
Show SumRepr where
  show SLZeroWord = "SLZeroWord"
  show (SLPureEnum c) = "SLPureEnum(" ++ show c ++ ")"
  show (SLNullPtrOption a p i t) = "SLNullPtrOption(" ++ show a ++ "," ++ show p ++ "," ++ show i ++ "," ++ showTy t ++ ")"
  show (SLScalarNiche a p i t w h) = "SLScalarNiche(" ++ show a ++ "," ++ show p ++ "," ++ show i ++ "," ++ showTy t ++ "," ++ show w ++ "," ++ show h ++ ")"
  show (SLScalarEither _ _ h0 _ _ w th) = "SLScalarEither(" ++ show h0 ++ "," ++ show th ++ "," ++ show w ++ ")"
  show (SLBitPacked s w b) = "SLBitPacked(" ++ show (length s) ++ "," ++ show b ++ "," ++ show w ++ ")"
  show (SLInlineProd s sa) = "SLInlineProd(" ++ show (length s) ++ "," ++ show sa.byteSize ++ ")"
  show (SLInlineOption a p s sa) = "SLInlineOption(" ++ show a ++ "," ++ show p ++ "," ++ show (length s) ++ "," ++ show sa.byteSize ++ ")"
  show (SLInlineEither _ _ _ _ sa) = "SLInlineEither(" ++ show sa.byteSize ++ ")"
  show SLSingle = "SLSingle"
  show (SLPtrNiche u c) = "SLPtrNiche(" ++ show u ++ "," ++ show c ++ ")"
  show SLTagged = "SLTagged"

public export
immediateLimit : SumRepr -> Nat
immediateLimit SLZeroWord       = 1
immediateLimit (SLPureEnum n)   = n
immediateLimit (SLPtrNiche u n) = atomLimit u n
immediateLimit _                = 0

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
sumLayoutKind (SLNullPtrOption _ _ _ _)  = Niched
sumLayoutKind (SLScalarNiche _ _ _ _ _ _) = Niched
sumLayoutKind (SLScalarEither _ _ _ _ _ _ _) = Niched
sumLayoutKind (SLBitPacked _ _ _)        = Single
sumLayoutKind (SLInlineProd _ _)         = Single
sumLayoutKind (SLInlineOption _ _ _ _)   = Niched
sumLayoutKind (SLInlineEither _ _ _ _ _) = Tagged
sumLayoutKind SLSingle                   = Single
sumLayoutKind (SLPtrNiche _ _)           = Niched
sumLayoutKind SLTagged                   = Tagged

public export
data CtorRepr : Type where
  CRAtomZero   : (zeroFields : List Ty) -> CtorRepr
  CRAtomNiched : (zeroFields : List Ty) -> CtorRepr
  CRAtomHeader : (zeroFields : List Ty) -> CtorRepr
  CRInline     : (fields : List Ty) -> CtorRepr
  CRPayload    : (totalBytes : Nat) -> (align : Align) -> (ptrFieldCount : Nat) ->
                 (fields : List FieldSlot) ->
                 {byField : KeyIndex FieldSlot} ->
                 {0 indexed : byField = keyIndex (.logicalIdx) (reverse fields)} ->
                 {0 aligned8 : Aligned8 totalBytes} ->
                 {0 noOverlap : SlotsValid 8 totalBytes fields} ->
                 {0 ptrFirst : SlotsPtrFirst fields} -> CtorRepr

public export
record CtorLayout where
  constructor MkCtorLayout
  ctorId : Nat
  repr   : CtorRepr

public export
ctorIsAtom : CtorLayout -> Bool
ctorIsAtom cl = case cl.repr of
  CRInline _ => False
  CRPayload _ _ _ _ => False
  _ => True

public export
ctorTotalBytes : CtorLayout -> Nat
ctorTotalBytes cl = case cl.repr of
  CRAtomZero _ => 0
  CRAtomNiched _ => 0
  CRAtomHeader _ => cellHeaderBytes
  CRInline _ => 0
  CRPayload tb _ _ _ => tb

public export
0 ctorTotalAligned8 : (cl : CtorLayout) -> Aligned8 (ctorTotalBytes cl)
ctorTotalAligned8 (MkCtorLayout _ (CRAtomZero _))                     = zeroAligned8
ctorTotalAligned8 (MkCtorLayout _ (CRAtomNiched _))                   = zeroAligned8
ctorTotalAligned8 (MkCtorLayout _ (CRAtomHeader _))                   = eightAligned8
ctorTotalAligned8 (MkCtorLayout _ (CRInline _))                       = zeroAligned8
ctorTotalAligned8 (MkCtorLayout _ (CRPayload _ _ _ _ {aligned8 = p})) = p

-- Niched atoms (guard-page / pointer niches) are NOT heap-pointer aligned.
public export
ctorAlign : CtorLayout -> Align
ctorAlign cl = case cl.repr of
  CRAtomHeader _    => A8
  CRPayload _ a _ _ => a
  _                 => A1

public export
ctorPtrFieldCount : CtorLayout -> Nat
ctorPtrFieldCount cl = case cl.repr of
  CRPayload _ _ pc _ => pc
  _ => 0

zeroSlots : Nat -> List Ty -> List FieldSlot
zeroSlots _ []        = []
zeroSlots i (t :: ts) = MkFieldSlot i 0 0 A1 False t (MkMultipleOf 0 Refl) :: zeroSlots (S i) ts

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
ctorFieldsPtrFirst (MkCtorLayout _ (CRAtomZero fs))   = SPFScalars (zeroSlotsScalar 0 fs)
ctorFieldsPtrFirst (MkCtorLayout _ (CRAtomNiched fs)) = SPFScalars (zeroSlotsScalar 0 fs)
ctorFieldsPtrFirst (MkCtorLayout _ (CRAtomHeader fs)) = SPFScalars (zeroSlotsScalar 0 fs)
ctorFieldsPtrFirst (MkCtorLayout _ (CRInline fs))     = SPFScalars (zeroSlotsScalar 0 fs)

public export
findLogicalField : Nat -> CtorLayout -> Maybe FieldSlot
findLogicalField li cl = case cl.repr of
  CRPayload _ _ _ _ {byField} => lookupKey li byField
  _ => listNth li (ctorFields cl)

public export
record SumLayoutInfo where
  constructor MkSumLayoutInfo
  sumId            : Nat
  repr             : SumRepr
  maxCellBytes     : Nat
  needsRC          : Bool
  releasesFields   : Bool
  ctors            : List CtorLayout
  ctorIdx          : DenseIndex Nat CtorLayout
  uniformCellBytes : Maybe Nat
  0 maxAligned8    : Aligned8 maxCellBytes

-- Unified recursive RC-tracking (all-scalar TProd returns False, matching isTrackedLayoutTy).
mutual
  export
  managedTyWith : (Nat -> Maybe Bool) -> Ty -> Bool
  managedTyWith _ (THolePtr _) = False
  managedTyWith _ TReuseTok    = False
  managedTyWith needs (TSum sid) = maybe True id (needs sid)
  managedTyWith needs (TProd es) = anyManagedWith needs es
  managedTyWith _ t            = isManagedTy t

  anyManagedWith : (Nat -> Maybe Bool) -> List Ty -> Bool
  anyManagedWith _ [] = False
  anyManagedWith needs (t :: ts) = managedTyWith needs t || anyManagedWith needs ts

export
managedSlotWith : (Nat -> Maybe Bool) -> FieldSlot -> Bool
managedSlotWith needs slot = slot.byteSize /= 0 && managedTyWith needs slot.ty

public export sumKind : SumLayoutInfo -> SumLayoutKind
sumKind info = sumLayoutKind info.repr

public export findCtor : Nat -> SumLayoutInfo -> Maybe CtorLayout
findCtor cid info = denseLookup cid info.ctorIdx

public export
record LayoutTable where
  constructor MkLayoutTable
  target   : HwTarget
  sums     : List SumLayoutInfo
  sumCount : Nat
  0 covers : sumCount = length sums
  sumIdx   : KeyIndex (Subset Nat (\i => LT i sumCount))
  bySlot   : Vector sumCount SumLayoutInfo
  image    : ImageKind

public export
mkLayoutTableForImage : ImageKind -> HwTarget -> List SumLayoutInfo -> LayoutTable
mkLayoutTableForImage img tgt xs =
  MkLayoutTable tgt xs (length xs) Refl
    (indexKeys xs (.sumId) (\i, inside, _ => Element i inside)) (Array.fromList xs) img

export sumPosition : Nat -> (tbl : LayoutTable) -> Maybe (Subset Nat (\i => LT i (sumCount tbl)))
sumPosition sid tbl = lookupKey sid tbl.sumIdx

export sumSlot : Nat -> LayoutTable -> Maybe Nat
sumSlot sid tbl = map (\(Element i _) => i) (sumPosition sid tbl)

||| Sum-indexed vector sealed to the exact `LayoutTable` that constructed it.
||| Another table of equal `sumCount` cannot be substituted.
export
data SealedSumVec : (0 tbl : LayoutTable) -> (0 a : Type) -> Type where
  MkSealedSumVec : (owner : LayoutTable) -> Vector (sumCount owner) a -> SealedSumVec owner a

export
sealSumVec : (tbl : LayoutTable) -> Vector (sumCount tbl) a -> SealedSumVec tbl a
sealSumVec = MkSealedSumVec

export
sealedSumTable : SealedSumVec tbl a -> LayoutTable
sealedSumTable (MkSealedSumVec owner _) = owner

export
sumSlotFin : Nat -> (tbl : LayoutTable) -> Maybe (Fin (sumCount tbl))
sumSlotFin sid tbl = sumSlot sid tbl >>= checkIndex (sumCount tbl)

export
lookupSealedSum : SealedSumVec tbl a -> Nat -> Maybe a
lookupSealedSum (MkSealedSumVec owner vec) sid =
  map (index1 vec) (sumSlotFin sid owner)

-- O(1) lookup via checkIndex (avoids unary O(i) Data.Fin.natToFinLT).
public export
findSum : Nat -> LayoutTable -> Maybe SumLayoutInfo
findSum sid tbl = map (index1 tbl.bySlot) (sumSlotFin sid tbl)

public export tySize : Ty -> Nat
tySize t = (tySizeAlign t).byteSize

public export extentOffset : Nat -> Nat
extentOffset axis = cellHeaderBytes + wordBytes * S axis

public export denseArrayHeader : Nat -> Nat
denseArrayHeader rank = extentOffset (if rank > 1 then rank else 0)

public export
arrayHeaderBytes : Ty -> Nat
arrayHeaderBytes (TArray rank _) = denseArrayHeader rank
arrayHeaderBytes (TLArray _ t) = if isManagedTy t then extentOffset 0 else cellHeaderBytes
arrayHeaderBytes t = if hasStoredExtent t then extentOffset 0 else cellHeaderBytes

public export
allocationLimit : (headerBytes, elementBytes : Nat) -> Integer
allocationLimit hdr bytes = (9223372036854775807 - cast hdr) `div` cast (max 1 bytes)

public export
denseArrayLimit : (rank, elementBytes : Nat) -> Integer
denseArrayLimit rank = allocationLimit (denseArrayHeader rank)

public export
sumReprIsUnboxed : SumRepr -> Bool
sumReprIsUnboxed (SLNullPtrOption _ _ _ _) = False
sumReprIsUnboxed sr = not (sumHasHeapCell sr)

public export
sumReprSizeAlign : SumRepr -> SizeAlign
sumReprSizeAlign SLZeroWord                  = MkSizeAlign 0 A1
sumReprSizeAlign (SLPureEnum n)              = if enumBits n == 8 then MkSizeAlign 1 A1 else MkSizeAlign 2 A2
sumReprSizeAlign (SLNullPtrOption _ _ _ _)   = MkSizeAlign wordBytes A8
sumReprSizeAlign (SLScalarNiche _ _ _ _ w _) = widthSizeAlign w
sumReprSizeAlign (SLScalarEither _ _ _ _ _ w _) = widthSizeAlign w
sumReprSizeAlign (SLBitPacked _ w _)         = widthSizeAlign w
sumReprSizeAlign (SLInlineProd _ sa)         = sa
sumReprSizeAlign (SLInlineOption _ _ _ sa)   = sa
sumReprSizeAlign (SLInlineEither _ _ _ _ sa) = sa
sumReprSizeAlign _                           = MkSizeAlign wordBytes A8

public export
tySizeAlignWithReprs : (Nat -> Maybe SumRepr) -> Ty -> SizeAlign
tySizeAlignWithReprs rm = sizeAlignUsing (\sid => maybe (MkSizeAlign wordBytes A8) sumReprSizeAlign (rm sid))

||| True natural byte alignment without clamping >8B SIMD vector alignments to A8.
public export
vectorAlignBytes : LayoutTable -> Ty -> Nat
vectorAlignBytes tbl t =
  let atSum = \sid => maybe (MkSizeAlign wordBytes A8) sumReprSizeAlign (map (.repr) (findSum sid tbl))
  in S (nativeSize atSum t).mask

public export
record SlotLayout where
  constructor MkSlotLayout
  slotStride    : Nat
  slotAlignment : Align
  0 nonEmpty    : NonZero slotStride

public export byteSlot : SlotLayout
byteSlot = MkSlotLayout 1 A1 ItIsSucc

public export
slotLayout : LayoutTable -> Ty -> SlotLayout
slotLayout lays el = case tySizeAlignWithReprs (\sid => map (\si => si.repr) (findSum sid lays)) el of
  MkSizeAlign 0 _ => byteSlot
  MkSizeAlign (S n) al => MkSlotLayout (S n) al ItIsSucc

public export slotAlign : SlotLayout -> Nat
slotAlign slot = alignBytes slot.slotAlignment

public export refBytes : SlotLayout -> Nat
refBytes slot = cellHeaderBytes + slot.slotStride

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
    TSum sid => maybe True (not . sumReprIsUnboxed) (rm sid)
    _ => True

-- Unified ownership, RC-tracking, drop-kind & cell-size queries (single source of truth)

public export dropKindForTy : Ty -> DropKind
dropKindForTy TReuseTok = DropMaybeToken
dropKindForTy _         = DropFull

public export data ValOwnKind = VOUnmanaged | VOOwned | VOBorrowed | VOBorrowedView

public export
Eq ValOwnKind where
  VOUnmanaged == VOUnmanaged = True
  VOOwned == VOOwned = True
  VOBorrowed == VOBorrowed = True
  VOBorrowedView == VOBorrowedView = True
  _ == _ = False

public export
isTrackedLayoutTy : Ty -> LayoutTable -> Bool
isTrackedLayoutTy t layouts = managedTyWith (\sid => map (.needsRC) (findSum sid layouts)) t

export
requiresCredit : LayoutTable -> Ty -> Bool
requiresCredit layouts ty = isStrictlyLinearTy ty || isTrackedLayoutTy ty layouts

public export
cellBytes : SumLayoutInfo -> Nat -> Maybe Nat
cellBytes si cid = do
  guard (sumHasHeapCell si.repr)
  cl <- findCtor cid si
  guard (not (ctorIsAtom cl))
  Just (ctorTotalBytes cl)
