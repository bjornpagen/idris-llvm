-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single target-indexed physical ADT layout, unified ownership/RC predicates,
||| non-circular constructor tag inference, and pre-ownership column-splitting law.
module UOp.Pass.Layout

import Array
import Concurrent.Parallel
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List1
import Data.List.Quantifiers
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import public UOp.HashName
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.OptNotes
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

-- Physical ABI constants (single source of truth for A5, A6, A7)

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
Eq Align where
  A1 == A1 = True
  A2 == A2 = True
  A4 == A4 = True
  A8 == A8 = True
  _ == _ = False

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
0 alignBytesNZ : (a : Align) -> NonZero (alignBytes a)
alignBytesNZ A1 = ItIsSucc
alignBytesNZ A2 = ItIsSucc
alignBytesNZ A4 = ItIsSucc
alignBytesNZ A8 = ItIsSucc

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

0 maxIsLeft : (x, y : Nat) -> Not (LTE x y) -> maxOf x y = x
maxIsLeft Z     _     np = void (np LTEZero)
maxIsLeft (S _) Z     _  = Refl
maxIsLeft (S x) (S y) np = cong S (maxIsLeft x y (\p => np (LTESucc p)))

public export
0 maxOfAligned8 : {a, b : Nat} -> Aligned8 a -> Aligned8 b -> Aligned8 (maxOf a b)
maxOfAligned8 {a} {b} pa pb = case decLTE a b of
  EYes le => replace {p = Aligned8} (sym (maxIsRight a b le)) pb
  ENo nle => replace {p = Aligned8} (sym (maxIsLeft a b nle)) pa

0 multOneRightL : (n : Nat) -> n * 1 = n
multOneRightL Z     = Refl
multOneRightL (S k) = cong S (multOneRightL k)

ceilAux : Nat -> Nat -> Nat -> Nat
ceilAux Z     _ _ = 0
ceilAux (S f) d n = case n of
  Z   => 0
  S _ => S (ceilAux f d (minus n d))

0 minusStepLe : (n, d, m : Nat) -> LTE n (d + m) -> LTE (minus n d) m
minusStepLe Z     _     _ _            = LTEZero
minusStepLe (S k) Z     _ le           = le
minusStepLe (S k) (S d) m (LTESucc le) = minusStepLe k d m le

0 plusLeFromMinus : (n, d, m : Nat) -> LTE (minus n d) m -> LTE n (d + m)
plusLeFromMinus n     Z     _ le = rewrite sym (minusZeroRight n) in le
plusLeFromMinus Z     (S _) _ _  = LTEZero
plusLeFromMinus (S k) (S d) m le = LTESucc (plusLeFromMinus k d m le)

0 ceilAuxGe : (f, d, n : Nat) -> LTE n (f * d) -> LTE n (ceilAux f d n * d)
ceilAuxGe Z     _ _ le = le
ceilAuxGe (S _) _ Z _  = LTEZero
ceilAuxGe (S f) d (S k) le =
  plusLeFromMinus (S k) d (ceilAux f d (minus (S k) d) * d)
    (ceilAuxGe f d (minus (S k) d) (minusStepLe (S k) d (f * d) le))

0 leSelfMultPos : (n, d : Nat) -> NonZero d -> LTE n (n * d)
leSelfMultPos Z     _     _        = LTEZero
leSelfMultPos (S k) (S d) ItIsSucc =
  LTESucc (transitive (leSelfMultPos k (S d) ItIsSucc)
                      (rewrite plusCommutative d (k * S d) in lteAddRight (k * S d)))

ceilSlow : Nat -> Align -> Nat
ceilSlow n a = ceilAux n (alignBytes a) n

0 ceilSlowGe : (n : Nat) -> (a : Align) -> LTE n (ceilSlow n a * alignBytes a)
ceilSlowGe n a = ceilAuxGe n (alignBytes a) n (leSelfMultPos n (alignBytes a) (alignBytesNZ a))

-- O(1) runtime path via primitive division; dead-at-runtime structural fallback
-- provides constructive `MultipleOf` and `LTE` proofs with zero axioms or holes.
fastAlign : Nat -> Align -> Nat
fastAlign n a = divNatNZ (n + minus (alignBytes a) 1) (alignBytes a) (alignBytesNZ a)

alignUpStep : Nat -> Align -> Nat
alignUpStep n a =
  let m = fastAlign n a * alignBytes a
  in if lte n m then m else ceilSlow n a * alignBytes a

public export
alignUp : Nat -> Align -> Nat
alignUp n A1 = n
alignUp n A2 = alignUpStep n A2
alignUp n A4 = alignUpStep n A4
alignUp n A8 = alignUpStep n A8

0 alignUpStepAligned : (n : Nat) -> (a : Align) -> MultipleOf (alignBytes a) (alignUpStep n a)
alignUpStepAligned n a with (lte n (fastAlign n a * alignBytes a))
  _ | True  = MkMultipleOf (fastAlign n a) Refl
  _ | False = MkMultipleOf (ceilSlow n a) Refl

public export
0 alignUpAligned : (n : Nat) -> (a : Align) -> MultipleOf (alignBytes a) (alignUp n a)
alignUpAligned n A1 = MkMultipleOf n (multOneRightL n)
alignUpAligned n A2 = alignUpStepAligned n A2
alignUpAligned n A4 = alignUpStepAligned n A4
alignUpAligned n A8 = alignUpStepAligned n A8

0 alignUpStepGe : (n : Nat) -> (a : Align) -> LTE n (alignUpStep n a)
alignUpStepGe n a with (lte n (fastAlign n a * alignBytes a)) proof eq
  _ | True  = lteBoolSound n (fastAlign n a * alignBytes a) eq
  _ | False = ceilSlowGe n a

public export
0 alignUpGe : (n : Nat) -> (a : Align) -> LTE n (alignUp n a)
alignUpGe n A1 = reflexive
alignUpGe n A2 = alignUpStepGe n A2
alignUpGe n A4 = alignUpStepGe n A4
alignUpGe n A8 = alignUpStepGe n A8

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

padNative : Nat -> Nat -> Nat
padNative off mask = divNatNZ (off + mask) (S mask) ItIsSucc * S mask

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

logicalFields : List FieldSlot -> KeyIndex FieldSlot
logicalFields fs = keyIndex (.logicalIdx) (reverse fs)

public export
data CtorRepr : Type where
  CRAtomZero   : (zeroFields : List Ty) -> CtorRepr
  CRAtomNiched : (zeroFields : List Ty) -> CtorRepr
  CRAtomHeader : (zeroFields : List Ty) -> CtorRepr
  CRInline     : (fields : List Ty) -> CtorRepr
  CRPayload    : (totalBytes : Nat) -> (align : Align) -> (ptrFieldCount : Nat) ->
                 (fields : List FieldSlot) ->
                 {byField : KeyIndex FieldSlot} ->
                 {0 indexed : byField = logicalFields fields} ->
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

uniformBytes : List CtorLayout -> Maybe Nat
uniformBytes [] = Nothing
uniformBytes (cl :: rest) =
  if ctorIsAtom cl then uniformBytes rest else
    let bytes = ctorTotalBytes cl in
    if allList (\c => ctorIsAtom c || ctorTotalBytes c == bytes) rest
      then Just bytes else Nothing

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
data WasmRootClosureError
  = WasmMissingRootFn FnId
  | WasmMissingRootSum FnId Nat
  | WasmMissingNestedSum Nat Nat
  | WasmVisitOutOfBounds Nat

public export
Eq WasmRootClosureError where
  WasmMissingRootFn a == WasmMissingRootFn b = a == b
  WasmMissingRootSum f1 s1 == WasmMissingRootSum f2 s2 = f1 == f2 && s1 == s2
  WasmMissingNestedSum c1 s1 == WasmMissingNestedSum c2 s2 = c1 == c2 && s1 == s2
  WasmVisitOutOfBounds a == WasmVisitOutOfBounds b = a == b
  _ == _ = False

export
Show WasmRootClosureError where
  show (WasmMissingRootFn fid)    = "missing Wasm root function " ++ show fid
  show (WasmMissingRootSum f sid) = "missing Wasm root sum " ++ show sid ++ " in fn " ++ show f
  show (WasmMissingNestedSum c s) = "missing nested Wasm sum " ++ show s ++ " referenced by sum " ++ show c
  show (WasmVisitOutOfBounds s)   = "Wasm root closure visit out of bounds at slot " ++ show s

public export
record LayoutTable where
  constructor MkLayoutTable
  target         : HwTarget
  sums           : List SumLayoutInfo
  sumCount       : Nat
  0 covers       : sumCount = length sums
  sumIdx         : KeyIndex (Subset Nat (\i => LT i sumCount))
  bySlot         : Vector sumCount SumLayoutInfo
  image          : ImageKind
  wasmClosureErr : Maybe WasmRootClosureError

public export
mkLayoutTableForImage : ImageKind -> Maybe WasmRootClosureError -> HwTarget -> List SumLayoutInfo -> LayoutTable
mkLayoutTableForImage img werr tgt xs =
  MkLayoutTable tgt xs (length xs) Refl
    (indexKeys xs (.sumId) (\i, inside, _ => Element i inside)) (Array.fromList xs) img werr

public export
mkLayoutTable : HwTarget -> List SumLayoutInfo -> LayoutTable
mkLayoutTable tgt xs = mkLayoutTableForImage ProgramImage Nothing tgt xs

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
sumReprIsUnboxed SLZeroWord                   = True
sumReprIsUnboxed (SLPureEnum _)               = True
sumReprIsUnboxed (SLScalarNiche _ _ _ _ _ _)  = True
sumReprIsUnboxed (SLScalarEither _ _ _ _ _ _ _) = True
sumReprIsUnboxed (SLBitPacked _ _ _)          = True
sumReprIsUnboxed (SLInlineProd _ _)           = True
sumReprIsUnboxed (SLInlineOption _ _ _ _)     = True
sumReprIsUnboxed (SLInlineEither _ _ _ _ _)   = True
sumReprIsUnboxed _                            = False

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

-- Canonical non-circular KnownTag & constructor tag inference
-- (NEVER scans unguarded InstField statements!)

public export
record KnownTag where
  constructor MkKnownTag
  sumId, ctorId   : Nat
  sumInfo         : SumLayoutInfo
  ctor            : CtorLayout
  0 sameSum       : sumId = sumInfo.sumId
  0 sameCtor      : ctorId = ctor.ctorId
  0 heapPayloadOk : not (ctorIsAtom ctor) = True
  0 cellBytesOk   : LTE UOp.Pass.Layout.cellHeaderBytes (ctorTotalBytes ctor)

public export
mkKnownTag : LayoutTable -> Nat -> Nat -> Maybe KnownTag
mkKnownTag layouts sid cid = do
  si <- findSum sid layouts
  guard (si.maxCellBytes /= 0)
  cl <- findCtor cid si
  case (decNat sid si.sumId, decNat cid cl.ctorId, decideBool (ctorIsAtom cl), decLTE cellHeaderBytes (ctorTotalBytes cl)) of
    (Yes hs, Yes hc, IsFalse na, EYes cb) =>
      Just (MkKnownTag sid cid si cl hs hc (rewrite na in Refl) cb)
    _ => Nothing

public export
knownCtorIdWithCountST : Nat -> Maybe Nat -> (UOpId -> ST s (Maybe UOpNode)) -> (RegionId -> ST s (Maybe RegionNode)) ->
                         Nat -> RegionId -> UOpId -> ST s (Maybe Nat)
knownCtorIdWithCountST numCtors singleCtor nodeAt regionAt maxSteps start val = do
  case map (.instr) !(nodeAt val) of
    Just (InstCon _ cid _)   => pure (Just cid)
    Just (InstReuse _ cid _) => pure (Just cid)
    _ => case singleCtor of
      Just only => pure (Just only)
      Nothing => ascend SS.empty maxSteps start
  where
    atParent : RegionId -> RegionId -> ST s (Maybe Nat)
    atParent pr cur = do
      Just parent <- regionAt pr | Nothing => pure Nothing
      Just cand <- nodeAt parent.term | Nothing => pure Nothing
      let (_, [sc], InstSwitch arms defR) = viewNode cand | _ => pure Nothing
      Just tagNd <- nodeAt sc | Nothing => pure Nothing
      let (_, [x], InstTag) = viewNode tagNd | _ => pure Nothing
      ifST (x == val) (pure (armCtor numCtors cur arms defR)) (pure Nothing)

    ascend : SS.SortedSet RegionId -> Nat -> RegionId -> ST s (Maybe Nat)
    ascend _ Z _ = pure Nothing
    ascend seen (S k) cur =
      if SS.contains cur seen then pure Nothing else do
        Just rn <- regionAt cur | Nothing => pure Nothing
        let Just pr = rn.parent | Nothing => pure Nothing
        Nothing <- atParent pr cur | Just cid => pure (Just cid)
        ascend (SS.insert cur seen) k pr

||| Proven constructor tag from direct producer, single-ctor sum, or dominating
||| switch arm on `InstTag x` ONLY. Never infers a tag from unguarded `InstField`.
public export
knownCtorIdST : SumLayoutInfo -> (UOpId -> ST s (Maybe UOpNode)) -> (RegionId -> ST s (Maybe RegionNode)) ->
                Nat -> RegionId -> UOpId -> ST s (Maybe Nat)
knownCtorIdST si =
  knownCtorIdWithCountST (length si.ctors)
    (case si.ctors of
      [only] => Just only.ctorId
      _ => Nothing)

-- Single-source physical helpers for A7 emitters (retiring emit-time recomputation)

public export
nullOptionIsInt64 : Ty -> Bool
nullOptionIsInt64 TBig = True
nullOptionIsInt64 _    = False

public export
pow2Nat : Nat -> Integer
pow2Nat Z     = 1
pow2Nat (S k) = 2 * pow2Nat k

public export
scalarRangeOf : (Nat -> Maybe SumRepr) -> Ty -> Maybe (Width, Integer)
scalarRangeOf _ TBool    = Just (W8, 2)
scalarRangeOf _ TChar    = Just (W32, 0x110000)
scalarRangeOf _ (TFin b) =
  if isValidFinBound b then Just (finBoundWidth b, cast b) else Nothing
scalarRangeOf rm (TSum sid) = case rm sid of
  Just (SLPureEnum nc) =>
    let w = if enumBits nc == 8 then W8 else W16
        hi = cast nc
    in if hi >= 2 && hi < pow2Width w then Just (w, hi) else Nothing
  Just (SLScalarNiche _ _ _ _ w hi) =>
    if hi + 1 < pow2Width w then Just (w, hi + 1) else Nothing
  Just (SLScalarEither _ _ _ _ _ w totalHi) =>
    if totalHi < pow2Width w then Just (w, totalHi) else Nothing
  Just (SLBitPacked _ w bits) =>
    if bits < widthBits w then Just (w, pow2Nat bits) else Nothing
  _ => Nothing
scalarRangeOf _ _ = Nothing

public export
intRangeForTy : LayoutTable -> Ty -> Maybe (Width, Integer)
intRangeForTy tbl = scalarRangeOf (\sid => map (.repr) (findSum sid tbl))

||| Whether a pointer-niched sum can never be represented by `nullPtr`.
||| In `ScalarOps` / `Constants`, tag `0` is `nullPtr`: when `payload == 0`,
||| tag `0` is the heap payload (non-null) and atoms occupy `1..atoms`; when
||| `payload > 0`, tag `0` is an atom encoded as `nullPtr`.
public export
isNonNullPtrRepr : SumRepr -> Bool
isNonNullPtrRepr SLSingle             = True
isNonNullPtrRepr SLTagged             = True
isNonNullPtrRepr (SLPtrNiche Z _)     = True
isNonNullPtrRepr (SLPtrNiche (S _) _) = False
isNonNullPtrRepr _                    = False

public export
record PtrPhysicalFacts where
  constructor MkPtrPhysicalFacts
  nonNull          : Bool
  align            : Nat
  elemAlign        : Nat
  derefBytes       : Nat
  ownedHeaderBytes : Nat
  hasView          : Bool

-- Non-recursive conservative alignment for `SLSingle`.
singleMinAlign : List CtorLayout -> Maybe (Nat, Nat)
singleMinAlign [] = Nothing
singleMinAlign (c :: cs) =
  let minB = foldl min (ctorTotalBytes c) (map ctorTotalBytes cs)
      minA = foldl (\a, x => min a (alignBytes (ctorAlign x))) (max wordBytes (alignBytes (ctorAlign c))) cs
  in Just (minA, minB)

-- Non-recursive conservative pointer alignment for `SLNullPtrOption`'s payload.
nullOptInnerAlign : LayoutTable -> Ty -> Maybe Nat
nullOptInnerAlign _ TBig = Nothing
nullOptInnerAlign tbl (TArray _ el) = Just (min wordBytes (slotAlign (slotLayout tbl el)))
nullOptInnerAlign tbl (TLArray _ el) = Just (min wordBytes (slotAlign (slotLayout tbl el)))
nullOptInnerAlign tbl (TSum inner) = do
  si <- findSum inner tbl
  case si.repr of
    SLPtrNiche _ _            => Just 0
    SLNullPtrOption _ _ _ _   => Just 0
    SLSingle                  => map fst (singleMinAlign si.ctors)
    SLTagged                  => Just wordBytes
    _                         => Nothing
nullOptInnerAlign _ TStr         = Just wordBytes
nullOptInnerAlign _ TBuffer      = Just wordBytes
nullOptInnerAlign _ (TIOArray _) = Just wordBytes
nullOptInnerAlign _ (TIORef _)   = Just wordBytes
nullOptInnerAlign _ _            = Nothing

public export
ptrFactsForTy : LayoutTable -> Ty -> Maybe PtrPhysicalFacts
ptrFactsForTy tbl t = case t of
  TStr         => Just (MkPtrPhysicalFacts True wordBytes 1 strHeaderBytes strHeaderBytes False)
  TBuffer      => let hdr = arrayHeaderBytes TBuffer
                  in Just (MkPtrPhysicalFacts True wordBytes 1 hdr hdr False)
  TIOArray el  => let sa = slotAlign (slotLayout tbl el)
                      hdr = arrayHeaderBytes (TIOArray el)
                  in Just (MkPtrPhysicalFacts True wordBytes sa hdr hdr False)
  TArray r el  => let sa = slotAlign (slotLayout tbl el)
                  in Just (MkPtrPhysicalFacts True (min wordBytes sa) sa 0 (denseArrayHeader r) True)
  TLArray r el => let sa = slotAlign (slotLayout tbl el)
                  in Just (MkPtrPhysicalFacts True (min wordBytes sa) sa 0 (arrayHeaderBytes (TLArray r el)) True)
  TIORef el    => let sa = slotAlign (slotLayout tbl el)
                      rb = refBytes (slotLayout tbl el)
                  in Just (MkPtrPhysicalFacts True wordBytes sa rb rb False)
  TReuseTok    => Just (MkPtrPhysicalFacts False wordBytes 0 0 0 False)
  TSum sid     => do
    si <- findSum sid tbl
    case si.repr of
      SLSingle => map (\(minA, minB) => MkPtrPhysicalFacts True minA 0 minB minB False) (singleMinAlign si.ctors)
      SLTagged =>
        -- Static atom globals in SLTagged are 8-byte `staticHeaderConst` cells; include ALL ctors.
        let minB = case map ctorTotalBytes si.ctors of
                     []        => cellHeaderBytes
                     (b :: bs) => max cellHeaderBytes (foldl min b bs)
        in Just (MkPtrPhysicalFacts True wordBytes 0 minB minB False)
      sr@(SLPtrNiche _ _) =>
        Just (MkPtrPhysicalFacts (isNonNullPtrRepr sr) 0 0 0 0 False)
      SLNullPtrOption _ _ _ pty =>
        map (\a => MkPtrPhysicalFacts False a 0 0 0 False) (nullOptInnerAlign tbl pty)
      _ => Nothing
  _ => Nothing

-- Backend accumulation eligibility (replaces LLVM quirk hardcoded in FrameCycles)
public export
canAccumulateOnTarget : HwTarget -> LayoutTable -> Ty -> Bool
canAccumulateOnTarget tgt lays ty =
  if hwBackend tgt /= BackendCpu then False else case ty of
    TStr => False
    TBuffer => False
    TIOArray _ => False
    TIORef _ => False
    TArray _ _ => False
    TLArray _ _ => False
    TReuseTok => False
    TBuilder => False
    TProd (_ :: _) => False
    TSum sid => case map (.repr) (findSum sid lays) of
      Just SLZeroWord => True
      Just (SLPureEnum _) => True
      Just (SLScalarNiche _ _ _ _ _ _) => True
      Just (SLScalarEither _ _ _ _ _ _ _) => True
      Just (SLBitPacked _ _ _) => True
      Just (SLNullPtrOption _ _ _ TBig) => True
      _ => False
    _ => True

-- Pre-ownership Column-Splitting Law (A6 -> A5 `SoAUnboxPlan` / `ArraysFuse`)

public export
flatProductElemStride : Maybe LayoutTable -> Ty -> Nat
flatProductElemStride (Just lt) (TSum sid) =
  maybe (tySize (TSum sid)) (\sl => max 1 (sumReprSizeAlign sl.repr).byteSize) (findSum sid lt)
flatProductElemStride _ ty = tySize ty

public export
columnSplitLimitOk : Maybe LayoutTable -> Ty -> Ty -> List Ty -> Bool
columnSplitLimitOk place arr el cols =
  let orig = allocationLimit (arrayHeaderBytes arr) (flatProductElemStride place el)
      colArr = \c => case arr of
        TArray r _ => TArray r c
        TLArray r _ => TLArray r c
        _ => arr
  in allList (\c => allocationLimit (arrayHeaderBytes (colArr c)) (flatProductElemStride place c) >= orig) cols

public export
columnSplitUnpinned : Maybe LayoutTable -> Ty -> Bool
columnSplitUnpinned (Just lt) (TSum sid) = maybe False (Prelude.Basics.not . (.needsRC)) (findSum sid lt)
columnSplitUnpinned _ _ = True

public export
columnSplitScalarOk : List Ty -> Bool
columnSplitScalarOk = allList (\c => Prelude.Basics.not (UOp.Types.isManagedTy c))

public export
record ColumnSplitLaw (0 hw : HwTarget) (0 place : Maybe LayoutTable)
                      (0 arr : Ty) (0 el : Ty) (0 cols : List Ty) where
  constructor MkColumnSplitLaw
  0 nonEmptyCols    : NonEmpty cols
  0 preservesLim    : columnSplitLimitOk place arr el cols = True
  0 elementUnpinned : columnSplitUnpinned place el = True
  0 scalarCols      : columnSplitScalarOk cols = True

public export
checkColumnSplitLaw : (hw : HwTarget) -> (place : Maybe LayoutTable) ->
                      (arr, el : Ty) -> (cols : List Ty) ->
                      Maybe (ColumnSplitLaw hw place arr el cols)
checkColumnSplitLaw _ _ _ _ [] = Nothing
checkColumnSplitLaw hw place arr el cols@(_ :: _) =
  case (decideBool (columnSplitLimitOk place arr el cols),
        decideBool (columnSplitUnpinned place el),
        decideBool (columnSplitScalarOk cols)) of
    (IsTrue l, IsTrue u, IsTrue s) => Just (MkColumnSplitLaw IsNonEmpty l u s)
    _ => Nothing

-- Shared aligned 4-bucket sorter (reused by FrameTransform)

export
partitionByAlign : (a -> Align) -> List a -> List a
partitionByAlign alignOf xs = go xs [] [] [] []
  where
    go : List a -> List a -> List a -> List a -> List a -> List a
    go [] a8 a4 a2 a1 = reverseOnto (reverseOnto (reverseOnto (reverse a1) a2) a4) a8
    go (x :: rest) a8 a4 a2 a1 = case alignOf x of
      A8 => go rest (x :: a8) a4 a2 a1
      A4 => go rest a8 (x :: a4) a2 a1
      A2 => go rest a8 a4 (x :: a2) a1
      A1 => go rest a8 a4 a2 (x :: a1)

-- Single-pass indexed 5-bucket layout partition & packing proofs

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

public export data FieldBucket = BPtr | BScalar Align

public export
fieldKey : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> (Nat, Ty) -> FieldBucket
fieldKey rm p (_, t) = if p t then BPtr else BScalar (tySizeAlignWithReprs rm t).align

0 fieldKeyIsPtr : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (ft : (Nat, Ty)) ->
                  fieldKey rm p ft = BPtr -> p (Builtin.snd ft) = True
fieldKeyIsPtr rm p (_, t) with (p t)
  _ | True  = \_ => Refl
  _ | False = \case Refl impossible

0 fieldKeyNotPtr : {0 al : Align} -> (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (ft : (Nat, Ty)) ->
                   fieldKey rm p ft = BScalar al -> not (p (Builtin.snd ft)) = True
fieldKeyNotPtr rm p (_, t) with (p t)
  _ | True  = \case Refl impossible
  _ | False = \_ => Refl

public export
0 allBoolApp : AllBool q xs -> AllBool q ys -> AllBool q (xs ++ ys)
allBoolApp ABNil ys = ys
allBoolApp (ABCons px rs) ys = ABCons px (allBoolApp rs ys)

0 lenConsMid : (xs, ys : List a) -> (x : a) -> length (xs ++ (x :: ys)) = S (length (xs ++ ys))
lenConsMid []        _  _ = Refl
lenConsMid (_ :: xs) ys x = cong S (lenConsMid xs ys x)

0 lenAppLift : (xs : List a) -> {0 ys, zs : List a} ->
               length ys = S (length zs) -> length (xs ++ ys) = S (length (xs ++ zs))
lenAppLift []        eq = eq
lenAppLift (_ :: xs) eq = cong S (lenAppLift xs eq)

public export
0 predPtrFirstConcat : AllBool (\ft => p (Builtin.snd ft)) ps ->
                       AllBool (\ft => not (p (Builtin.snd ft))) ss ->
                       PredPtrFirst p (ps ++ ss)
predPtrFirstConcat ABNil           okS = PPFScalars okS
predPtrFirstConcat (ABCons okP rs) okS = PPFPtrCons okP (predPtrFirstConcat rs okS)

public export
record FieldBuckets (0 rm : Nat -> Maybe SumRepr) (0 p : Ty -> Bool) (0 xs : List (Nat, Ty)) where
  constructor MkFieldBuckets
  ptrs, a8s, a4s, a2s, a1s : List (Nat, Ty)
  0 lenOk  : length (ptrs ++ a8s ++ a4s ++ a2s ++ a1s) = length xs
  0 ptrAll : AllBool (\ft => p (Builtin.snd ft)) ptrs
  0 a8All  : AllBool (\ft => not (p (Builtin.snd ft))) a8s
  0 a4All  : AllBool (\ft => not (p (Builtin.snd ft))) a4s
  0 a2All  : AllBool (\ft => not (p (Builtin.snd ft))) a2s
  0 a1All  : AllBool (\ft => not (p (Builtin.snd ft))) a1s

consBucket : {0 rm : Nat -> Maybe SumRepr} -> {0 p : Ty -> Bool} -> {0 xs : List (Nat, Ty)} ->
             (ft : (Nat, Ty)) -> (bk : FieldBucket) -> (0 isB : fieldKey rm p ft = bk) ->
             FieldBuckets rm p xs -> FieldBuckets rm p (ft :: xs)
consBucket {rm} {p} ft BPtr eq (MkFieldBuckets ps a8 a4 a2 a1 ln bp b8 b4 b2 b1) =
  MkFieldBuckets (ft :: ps) a8 a4 a2 a1 (cong S ln) (ABCons (fieldKeyIsPtr rm p ft eq) bp) b8 b4 b2 b1
consBucket {rm} {p} ft (BScalar A8) eq (MkFieldBuckets ps a8 a4 a2 a1 ln bp b8 b4 b2 b1) =
  MkFieldBuckets ps (ft :: a8) a4 a2 a1
    (trans (lenConsMid ps (a8 ++ a4 ++ a2 ++ a1) ft) (cong S ln))
    bp (ABCons (fieldKeyNotPtr rm p ft eq) b8) b4 b2 b1
consBucket {rm} {p} ft (BScalar A4) eq (MkFieldBuckets ps a8 a4 a2 a1 ln bp b8 b4 b2 b1) =
  MkFieldBuckets ps a8 (ft :: a4) a2 a1
    (trans (lenAppLift ps (lenConsMid a8 (a4 ++ a2 ++ a1) ft)) (cong S ln))
    bp b8 (ABCons (fieldKeyNotPtr rm p ft eq) b4) b2 b1
consBucket {rm} {p} ft (BScalar A2) eq (MkFieldBuckets ps a8 a4 a2 a1 ln bp b8 b4 b2 b1) =
  MkFieldBuckets ps a8 a4 (ft :: a2) a1
    (trans (lenAppLift ps (lenAppLift a8 (lenConsMid a4 (a2 ++ a1) ft))) (cong S ln))
    bp b8 b4 (ABCons (fieldKeyNotPtr rm p ft eq) b2) b1
consBucket {rm} {p} ft (BScalar A1) eq (MkFieldBuckets ps a8 a4 a2 a1 ln bp b8 b4 b2 b1) =
  MkFieldBuckets ps a8 a4 a2 (ft :: a1)
    (trans (lenAppLift ps (lenAppLift a8 (lenAppLift a4 (lenConsMid a2 a1 ft)))) (cong S ln))
    bp b8 b4 b2 (ABCons (fieldKeyNotPtr rm p ft eq) b1)

public export
partitionFields : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (xs : List (Nat, Ty)) -> FieldBuckets rm p xs
partitionFields _  _ []        = MkFieldBuckets [] [] [] [] [] Refl ABNil ABNil ABNil ABNil ABNil
partitionFields rm p (x :: xs) = consBucket x (fieldKey rm p x) Refl (partitionFields rm p xs)

public export
sortFieldsWithReprs : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> List (Nat, Ty) -> List (Nat, Ty)
sortFieldsWithReprs rm p xs = case partitionFields rm p xs of
  MkFieldBuckets ps a8 a4 a2 a1 _ _ _ _ _ _ => ps ++ a8 ++ a4 ++ a2 ++ a1

public export
packFieldsWith : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> Nat -> Align -> List (Nat, Ty) -> PackResult
packFieldsWith _  _ cur maxAl [] = MkPackResult cur maxAl []
packFieldsWith rm p cur maxAl ((li, t) :: rest) =
  case tySizeAlignWithReprs rm t of
    MkSizeAlign bsz al =>
      let slot = MkFieldSlot li (alignUp cur al) bsz al (p t) t (alignUpAligned cur al)
          r    = packFieldsWith rm p (slot.byteOffset + bsz) (maxAlign maxAl al) rest
      in MkPackResult r.endOff r.maxAlign (slot :: r.slots)

0 packFieldsWithValid : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                        (fs : List (Nat, Ty)) ->
                        SlotsValid cur (packFieldsWith rm p cur ma fs).endOff (packFieldsWith rm p cur ma fs).slots
packFieldsWithValid _  _ cur _  [] = SVNil reflexive
packFieldsWithValid rm p cur ma ((_, t) :: rest) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al = SVCons (alignUpGe cur al) (packFieldsWithValid rm p (alignUp cur al + bsz) (maxAlign ma al) rest)

0 packScalarsAllNotPtrWith : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                             (fs : List (Nat, Ty)) -> AllBool (\ft => not (p (Builtin.snd ft))) fs ->
                             SlotsScalarOnly (packFieldsWith rm p cur ma fs).slots
packScalarsAllNotPtrWith _  _ _   _  [] ABNil = SSNil
packScalarsAllNotPtrWith rm p cur ma ((_, t) :: rest) (ABCons okH okR) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al = SSCons okH (packScalarsAllNotPtrWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest okR)

public export
0 packFieldsWithPtrFirst : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                           (fs : List (Nat, Ty)) -> PredPtrFirst p fs ->
                           SlotsPtrFirst (packFieldsWith rm p cur ma fs).slots
packFieldsWithPtrFirst rm p cur ma fs (PPFScalars okS) = SPFScalars (packScalarsAllNotPtrWith rm p cur ma fs okS)
packFieldsWithPtrFirst rm p cur ma ((_, t) :: rest) (PPFPtrCons okP pfR) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al = SPFPtrCons okP (packFieldsWithPtrFirst rm p (alignUp cur al + bsz) (maxAlign ma al) rest pfR)

-- Sum classification & bottom-up layout construction

isZeroWordTy : (Nat -> Bool) -> Ty -> Bool
isZeroWordTy _ TUnit      = True
isZeroWordTy z (TSum sid) = z sid
isZeroWordTy _ _          = False

ctorAllZero : (Nat -> Bool) -> List Ty -> Bool
ctorAllZero z = allList (isZeroWordTy z)

countCtors : (Nat -> Bool) -> Nat -> List (List Ty) -> (Nat, Nat, Nat)
countCtors _ _ [] = (0, 0, 0)
countCtors z i (fs :: rest) =
  let (p, a, sole) = countCtors z (S i) rest
  in if ctorAllZero z fs then (p, S a, sole) else (S p, a, i)

classifySumWith : (Nat -> Bool) -> List (List Ty) -> SumRepr
classifySumWith _ [] = SLZeroWord
classifySumWith z [fs] = if ctorAllZero z fs then SLZeroWord else SLSingle
classifySumWith z ctorsList =
  let (payloadCtors, atomCtors, solePayload) = countCtors z 0 ctorsList
  in if payloadCtors == 0 then
       case (decLTE 2 atomCtors, decLTE atomCtors 4095) of
         (EYes p2, EYes pMax) => SLPureEnum atomCtors {nonTrivial = p2} {fitsGuardPage = pMax}
         _ => SLTagged
     else if payloadCtors == 1 then
       case (decLTE 1 atomCtors, decLTE atomCtors 256) of
         (EYes p1, EYes pMax) => SLPtrNiche solePayload atomCtors {hasAtom = p1} {fitsNiche = pMax}
         _ => SLTagged
     else SLTagged

buildCtorPayload : (Nat -> Maybe SumRepr) -> Nat -> List Ty -> CtorLayout
buildCtorPayload rm cid fs =
  let isPtr = isHeapDmpPtrWithReprs rm
  in case partitionFields rm isPtr (indexFrom 0 fs) of
       MkFieldBuckets ps a8 a4 a2 a1 _ bp b8 b4 b2 b1 =>
         finish (packFieldsWith rm isPtr 8 A8 (ps ++ (a8 ++ a4 ++ a2 ++ a1))) (length ps)
           (packFieldsWithValid rm isPtr 8 A8 (ps ++ (a8 ++ a4 ++ a2 ++ a1)))
           (packFieldsWithPtrFirst rm isPtr 8 A8 (ps ++ (a8 ++ a4 ++ a2 ++ a1))
             (predPtrFirstConcat bp (allBoolApp b8 (allBoolApp b4 (allBoolApp b2 b1)))))
  where
    finish : (pr : PackResult) -> Nat -> (0 _ : SlotsValid 8 pr.endOff pr.slots) -> (0 _ : SlotsPtrFirst pr.slots) -> CtorLayout
    finish pr nPtrs noOv pf =
      MkCtorLayout cid (CRPayload (alignUp pr.endOff A8) pr.maxAlign nPtrs pr.slots
        {byField = logicalFields pr.slots} {indexed = Refl}
        {aligned8 = alignUpAligned pr.endOff A8}
        {noOverlap = slotsValidWeakenEnd noOv (alignUpGe pr.endOff A8)}
        {ptrFirst = pf})

buildCtorWith : (Nat -> Bool) -> (Nat -> Maybe SumRepr) -> SumRepr -> Nat -> List Ty -> CtorLayout
buildCtorWith _ _ SLZeroWord cid fs = MkCtorLayout cid (CRAtomZero fs)
buildCtorWith _ _ (SLPureEnum _) cid fs = MkCtorLayout cid (CRAtomNiched fs)
buildCtorWith z rm (SLPtrNiche _ _) cid fs =
  if ctorAllZero z fs then MkCtorLayout cid (CRAtomNiched fs) else buildCtorPayload rm cid fs
buildCtorWith z rm sr cid fs = case sr of
  SLNullPtrOption a _ _ _ => MkCtorLayout cid (if cid == a then CRAtomNiched fs else CRInline fs)
  SLScalarNiche a _ _ _ _ _ => MkCtorLayout cid (if cid == a then CRAtomNiched fs else CRInline fs)
  SLInlineOption a _ _ _ => MkCtorLayout cid (if cid == a then CRAtomNiched fs else CRInline fs)
  SLSingle => if ctorAllZero z fs then MkCtorLayout cid (CRAtomHeader fs) else buildCtorPayload rm cid fs
  SLTagged => if ctorAllZero z fs then MkCtorLayout cid (CRAtomHeader fs) else buildCtorPayload rm cid fs
  _ => MkCtorLayout cid (CRInline fs)

buildCtorsWith : (Nat -> Bool) -> (Nat -> Maybe SumRepr) -> SumRepr -> Nat -> List (List Ty) -> List CtorLayout
buildCtorsWith _ _ _ _ [] = []
buildCtorsWith z rm sr i (fs :: rest) = buildCtorWith z rm sr i fs :: buildCtorsWith z rm sr (S i) rest

record MaxAligned where
  constructor MkMaxAligned
  bytes      : Nat
  0 aligned8 : Aligned8 bytes

foldMaxBytes : MaxAligned -> List CtorLayout -> MaxAligned
foldMaxBytes acc [] = acc
foldMaxBytes (MkMaxAligned b p) (cl :: rest) =
  foldMaxBytes (MkMaxAligned (maxOf b (ctorTotalBytes cl)) (maxOfAligned8 p (ctorTotalAligned8 cl))) rest

splitSumDeps : KeyIndex Nat -> List Nat -> (List Nat, Maybe Nat)
splitSumDeps _ [] = ([], Nothing)
splitSumDeps slots (sid :: rest) =
  let (resolved, miss) = splitSumDeps slots rest
  in case lookupKey sid slots of
       Just j  => (j :: resolved, miss)
       Nothing => (resolved, Just sid)

export
orderedSumsST : List (Nat, a) -> (a -> List Nat) ->
                ST s (KeyIndex Nat, STVec s (Nat, a), STIdTable Nat s (List Nat), STIdTable Nat s (Maybe Nat), List (List Nat))
orderedSumsST entries deps = do
  let n = length entries
      slots = ranks fst entries
  arr <- newSTVec n
  adj <- newSTIdTable n (the (List Nat) [])
  miss <- newSTIdTable n (the (Maybe Nat) Nothing)
  forEachST entries (\e => do
    i <- pushSTVec arr e
    let (resolved, firstMiss) = splitSumDeps slots (deps (snd e))
    writeIdTable adj i resolved
    writeIdTable miss i firstMiss)
  pure (slots, arr, adj, miss, !(strongComponentsST adj))

export collectSumIds : Ty -> List Nat -> List Nat
collectSumIds t acc = fromMaybe acc (inspectTy (Undeclared (const True)) (\s, xs => Just (s :: xs)) t acc)

export collectSumIdsList : List Ty -> List Nat -> List Nat
collectSumIdsList ts acc = fromMaybe acc (inspectFields (Undeclared (const True)) (\s, xs => Just (s :: xs)) ts acc)

-- ONE LayoutPlan Issuer (A6 -> A7 & A4, HQ 06:20 UTC joint ruling).
-- Separates 4 distinct meanings: MissingSumId, CyclicByValueSum, HeapBoxed/HeapNullable,
-- and valid recursive runtime releaseSccs. Private constructor; no selectable deps fn.

public export
data LayoutPlanError
  = MissingSumId Nat Nat          -- (referencingSumId, missingTargetSumId)
  | CyclicByValueSum (List1 Nat)  -- illegal by-value inline cycle
  | IncompletePlan Nat Nat        -- (expectedSumCount, observedSlotOrIndex)

public export
Eq LayoutPlanError where
  MissingSumId a b == MissingSumId c d = a == c && b == d
  CyclicByValueSum xs == CyclicByValueSum ys = forget xs == forget ys
  IncompletePlan a b == IncompletePlan c d = a == c && b == d
  _ == _ = False

public export
data SumEdgeKind = ByValueInline | HeapBoxed | HeapNullable

public export
Eq SumEdgeKind where
  ByValueInline == ByValueInline = True
  HeapBoxed     == HeapBoxed     = True
  HeapNullable  == HeapNullable  = True
  _ == _ = False

public export
record SumGraphEntry (0 tbl : LayoutTable) where
  constructor MkSumGraphEntry
  sumId            : Nat
  slot             : Fin tbl.sumCount
  edgeKind         : SumEdgeKind
  inlineRank       : Nat                           -- strict: child.inlineRank < parent.inlineRank on every byValueFields edge
  byValueFields    : List (Fin tbl.sumCount)       -- deduplicated by-value inline descent targets (nested TProd/TVec only)
  valueBranches    : List (List (Fin tbl.sumCount)) -- outer = mutually exclusive alternatives; inner = simultaneous value slots w/ multiplicity
  helperReach      : List (Fin tbl.sumCount)       -- deduplicated heap-cell sum helpers reached when releasing a value of this sum
  mutReach         : List (Fin tbl.sumCount)       -- subset of helperReach reached through TIORef/TIOArray
  helperEdges      : List (Fin tbl.sumCount)       -- deduplicated managed-slot direct helper call edges (heap-cell sums only)
  mutHelperTargets : List (Fin tbl.sumCount)       -- subset of helperEdges reached through TIORef/TIOArray (zero silent False)
  releaseGroup     : Nat                           -- dense SCC id in Managed Helper Graph (helperEdges)

public export
record LayoutPlanMetrics where
  constructor MkLayoutPlanMetrics
  examinedSlots : Nat
  clearedBits   : Nat
  coverComps    : Nat
  helperOutSize : Nat

export
data LayoutPlan : (0 tbl : LayoutTable) -> Type where
  EmptyPlan : {0 tbl : LayoutTable} -> (0 zero : tbl.sumCount = 0) -> LayoutPlan tbl
  MkLayoutPlan : {0 tbl : LayoutTable} ->
                 (entries : Vector tbl.sumCount (SumGraphEntry tbl)) ->
                 (leafFirst : List (Fin tbl.sumCount)) ->
                 (topDown : List (Fin tbl.sumCount)) ->
                 (evalOrder : List (Fin tbl.sumCount)) ->
                 (releaseSccs : List (List (Fin tbl.sumCount))) ->
                 (visitedEdges : Nat) ->
                 (metrics : LayoutPlanMetrics) ->
                 (0 completeSlots : (i : Fin tbl.sumCount) -> Elem i leafFirst) ->
                 (0 strictInline : (i : Fin tbl.sumCount) ->
                    All (\c => LT (index1 entries c).inlineRank (index1 entries i).inlineRank)
                        (index1 entries i).byValueFields) ->
                 LayoutPlan tbl

mutual
  ||| Collect sum IDs inside `Ty` preserving field multiplicity.
  ||| When `withContainers` is `True`, recurses into heap containers for ownership/release;
  ||| when `False`, collects only by-value inline edges (`TProd`/`TVec`).
  collectSumRefs : Bool -> Ty -> List Nat
  collectSumRefs _  (TSum sid)     = [sid]
  collectSumRefs wc (TProd es)     = collectSumRefsList wc es
  collectSumRefs wc (TVec _ el)    = collectSumRefs wc el
  collectSumRefs True (TArray _ el)  = collectSumRefs True el
  collectSumRefs True (TLArray _ el) = collectSumRefs True el
  collectSumRefs True (TIOArray el)  = collectSumRefs True el
  collectSumRefs True (TIORef el)    = collectSumRefs True el
  collectSumRefs _ _               = []

  collectSumRefsList : Bool -> List Ty -> List Nat
  collectSumRefsList _  []        = []
  collectSumRefsList wc (e :: es) = collectSumRefs wc e ++ collectSumRefsList wc es

inlineFieldTys : SumRepr -> List Ty
inlineFieldTys (SLBitPacked ps _ _)      = map (\(_, t, _, _) => t) ps
inlineFieldTys (SLInlineProd ps _)       = map snd ps
inlineFieldTys (SLInlineOption _ _ ps _) = map snd ps
inlineFieldTys (SLInlineEither t0 _ t1 _ _) = [t0, t1]
inlineFieldTys _                         = []

classifyEdgeKind : SumRepr -> SumEdgeKind
classifyEdgeKind (SLNullPtrOption _ _ _ _) = HeapNullable
classifyEdgeKind sr = if sumReprIsUnboxed sr then ByValueInline else HeapBoxed

dedupNats : List Nat -> List Nat
dedupNats = go SS.empty
  where
    go : SS.SortedSet Nat -> List Nat -> List Nat
    go _ [] = []
    go seen (x :: xs) = if SS.contains x seen then go seen xs else x :: go (SS.insert x seen) xs

rawByValueDeps : SumLayoutInfo -> List Nat
rawByValueDeps si = case classifyEdgeKind si.repr of
  ByValueInline => dedupNats (concatMap (collectSumRefs False) (inlineFieldTys si.repr))
  _ => []

-- Outer list = mutually exclusive alternatives; inner list = simultaneous value slots (multiplicity preserved).
rawValueBranches : SumLayoutInfo -> List (List Nat)
rawValueBranches si = case si.repr of
  SLZeroWord                  => []
  SLPureEnum _                => []
  SLBitPacked ps _ _          => [concatMap (collectSumRefs True . (\(_, t, _, _) => t)) ps]
  SLInlineProd ps _           => [concatMap (collectSumRefs True . snd) ps]
  SLInlineOption _ _ ps _     => [concatMap (collectSumRefs True . snd) ps]
  SLInlineEither t0 _ t1 _ _  => [collectSumRefs True t0, collectSumRefs True t1]
  SLNullPtrOption _ _ _ pty   => [collectSumRefs True pty]
  _                           => map (concatMap (collectSumRefs True . (.ty)) . ctorFields) si.ctors

resolveTarget : (tbl : LayoutTable) -> Nat -> Nat -> Either LayoutPlanError (Fin tbl.sumCount)
resolveTarget tbl owner target = case sumSlot target tbl >>= checkIndex tbl.sumCount of
  Just fi => Right fi
  Nothing => Left (MissingSumId owner target)

resolveSlot : (tbl : LayoutTable) -> Nat -> Either LayoutPlanError (Fin tbl.sumCount)
resolveSlot tbl i = case checkIndex tbl.sumCount i of
  Just fi => Right fi
  Nothing => Left (IncompletePlan tbl.sumCount i)

allSlots : (n : Nat) -> List (Fin n)
allSlots Z = []
allSlots (S k) = FZ :: map FS (allSlots k)

0 mapElem : (f : a -> b) -> Elem x xs -> Elem (f x) (map f xs)
mapElem f Here = Here
mapElem f (There e) = There (mapElem f e)

0 allSlotsCovers : (n : Nat) -> (i : Fin n) -> Elem i (allSlots n)
allSlotsCovers Z i = absurd i
allSlotsCovers (S _) FZ = Here
allSlotsCovers (S k) (FS j) = There (mapElem FS (allSlotsCovers k j))

checkStrict : {0 tbl : LayoutTable} -> (rows : Vector tbl.sumCount (SumGraphEntry tbl)) ->
              (ss : List (Fin tbl.sumCount)) ->
              Either LayoutPlanError
                (Subset () (\_ =>
                  All (\i => All (\c => LT (index1 rows c).inlineRank (index1 rows i).inlineRank)
                                 (index1 rows i).byValueFields) ss))
checkStrict _ [] = Right (Element () [])
checkStrict rows (i :: is) = do
  Element () row <- checkChildren (index1 rows i).byValueFields
  Element () rest <- checkStrict rows is
  Right (Element () (row :: rest))
  where
    checkChildren : (cs : List (Fin tbl.sumCount)) ->
                    Either LayoutPlanError
                      (Subset () (\_ =>
                        All (\c => LT (index1 rows c).inlineRank (index1 rows i).inlineRank) cs))
    checkChildren [] = Right (Element () [])
    checkChildren (c :: cs) = case decLTE (S (index1 rows c).inlineRank) (index1 rows i).inlineRank of
      EYes lt => case checkChildren cs of
        Left e => Left e
        Right (Element () rest) => Right (Element () (lt :: rest))
      ENo _   => Left (CyclicByValueSum ((index1 rows i).sumId ::: [(index1 rows c).sumId]))

data SlotWitness : {0 lim : Nat} -> (0 xs : List (Fin lim)) -> Type where
  MkSlotWitness : (slot : Fin lim) -> (0 here : Elem slot xs) -> SlotWitness xs

verifyInv : {0 lim : Nat} -> {0 xs : List (Fin lim)} ->
            Vector lim (Maybe (SlotWitness xs)) -> (ss : List (Fin lim)) -> Nat ->
            (Nat, Either (Fin lim) (Subset () (\_ => All (\i => Elem i xs) ss)))
verifyInv _ [] comps = (comps, Right (Element () []))
verifyInv inv (i :: is) comps = case index1 inv i of
  Nothing => (S comps, Left i)
  Just (MkSlotWitness j prf) => case decEq j i of
    No _ => (S comps, Left i)
    Yes eq =>
      let (tot, restE) = verifyInv inv is (S comps)
      in (tot, case restE of
                 Left m => Left m
                 Right (Element () rest) => Right (Element () (rewrite sym eq in prf :: rest)))

export
0 finLT : {0 lim : Nat} -> (f : Fin lim) -> LT (finToNat f) lim
finLT FZ     = LTESucc LTEZero
finLT (FS x) = LTESucc (finLT x)

record RawSumRow (0 tbl : LayoutTable) where
  constructor MkRawSumRow
  rawSlot     : Fin tbl.sumCount
  rawSumId    : Nat
  rawKind     : SumEdgeKind
  rawBv       : List (Fin tbl.sumCount)
  rawBranches : List (List (Fin tbl.sumCount))

partitionEdgeOrder : {0 lim : Nat} -> List (Fin lim) -> (Fin lim -> SumEdgeKind) -> List (Fin lim)
partitionEdgeOrder xs kindOf = go xs [] [] []
  where
    go : List (Fin lim) -> List (Fin lim) -> List (Fin lim) -> List (Fin lim) -> List (Fin lim)
    go [] b nl il = reverse b ++ reverse nl ++ reverse il
    go (fi :: rest) b nl il = case kindOf fi of
      HeapBoxed     => go rest (fi :: b) nl il
      HeapNullable  => go rest b (fi :: nl) il
      ByValueInline => go rest b nl (fi :: il)

markSlotST : {0 lim : Nat} -> STBitSet s -> STVec s (Fin lim) -> STRef s Nat -> Fin lim -> ST s ()
markSlotST bs touch examRef t = do
  modifySTRef examRef S
  let idx = finToNat t
  already <- testBitST bs idx
  unlessST already $ do
    setBitST bs idx
    ignore (pushSTVec touch t)

drainTouchedST : {0 lim : Nat} -> STBitSet s -> STVec s (Fin lim) -> STRef s Nat -> ST s (List (Fin lim))
drainTouchedST bs touch clearRef = do
  xs <- toListSTVec touch
  forEachST xs (\t => do
    clearBitST bs (finToNat t)
    modifySTRef clearRef S)
  clearSTVec touch
  pure $ case xs of
    []  => []
    [x] => [x]
    _   => sortBy (\a, b => compare (finToNat a) (finToNat b)) xs

export
buildLayoutPlan : (tbl : LayoutTable) -> Either LayoutPlanError (LayoutPlan tbl)
buildLayoutPlan tbl with (tbl.sumCount) proof eqCount
  _ | Z = Right (EmptyPlan eqCount)
  _ | S k = do
      let s0 : Fin tbl.sumCount = replace {p = Fin} (sym eqCount) FZ
          slots = allSlots tbl.sumCount
      -- Resolve EVERY referenced sum ID upfront (no mapMaybe dropping missing IDs).
      raw <- traverse (\fi => do
        let si = index1 tbl.bySlot fi
            brRaw = rawValueBranches si
        bv <- traverse (resolveTarget tbl si.sumId) (rawByValueDeps si)
        br <- traverse (traverse (resolveTarget tbl si.sumId)) brRaw
        Right (MkRawSumRow fi si.sumId (classifyEdgeKind si.repr) bv br)) slots
      let inlineSccs = runST (\s => do
            bvAdj <- newSTIdTable {s} tbl.sumCount (the (List Nat) [])
            forEachST raw (\row => writeIdTable bvAdj (finToNat row.rawSlot) (map finToNat row.rawBv))
            strongComponentsST bvAdj)
      ordered <- checkInlineSccs [] inlineSccs
      let leafFirst = reverse ordered
          topDown   = ordered
          (dupFound, rankArr, invVec) : (Bool, Vector tbl.sumCount Nat, Vector tbl.sumCount (Maybe (SlotWitness leafFirst))) = runST (\s => do
            a <- newSTArray {s} tbl.sumCount (the Nat 0)
            inv <- newSTArray {s} tbl.sumCount (the (Maybe (SlotWitness leafFirst)) Nothing)
            dupRef <- newSTRef False
            let indexLeaf : (ys : List (Fin tbl.sumCount)) ->
                            (0 lift : {x : Fin tbl.sumCount} -> Elem x ys -> Elem x leafFirst) ->
                            Nat -> ST s ()
                indexLeaf [] _ _ = pure ()
                indexLeaf (fi :: rest) lift r = do
                  existing <- readSTArray inv (finToNat fi) {ok = finLT fi}
                  case existing of
                    Just _  => writeSTRef dupRef True
                    Nothing => do
                      writeSTArray inv (finToNat fi) {ok = finLT fi} (Just (MkSlotWitness fi (lift Here)))
                      writeSTArrayNat a (finToNat fi) r
                  indexLeaf rest (\p => lift (There p)) (S r)
            indexLeaf leafFirst id 0
            pure (!(readSTRef dupRef), !(freezeSTArray a), !(freezeSTArray inv)))
          (coverComps, covRes) = verifyInv invVec (allSlots tbl.sumCount) 0
      case (dupFound, covRes) of
        (True, _) => Left (IncompletePlan tbl.sumCount coverComps)
        (False, Left missing) => Left (IncompletePlan tbl.sumCount (finToNat missing))
        (False, Right (Element () covOk)) => do
          let evalOrder = partitionEdgeOrder leafFirst (\fi => classifyEdgeKind (index1 tbl.bySlot fi).repr)
              ((hrVec, mrVec), (heVec, meVec), (relSccsRaw, edgeTotal, metrics)) = runST (\s => do
                hrArr <- newSTArray {s} tbl.sumCount (the (List (Fin tbl.sumCount)) [])
                mrArr <- newSTArray {s} tbl.sumCount (the (List (Fin tbl.sumCount)) [])
                heArr <- newSTArray {s} tbl.sumCount (the (List (Fin tbl.sumCount)) [])
                meArr <- newSTArray {s} tbl.sumCount (the (List (Fin tbl.sumCount)) [])
                rlAdj <- newSTIdTable {s} tbl.sumCount (the (List Nat) [])
                rBS <- newSTBitSet {s} tbl.sumCount
                mBS <- newSTBitSet {s} tbl.sumCount
                rTouch <- newSTVec {s} (min tbl.sumCount 32)
                mTouch <- newSTVec {s} (min tbl.sumCount 32)
                eRef <- newSTRef (the Nat 0)
                examRef <- newSTRef (the Nat 0)
                clearRef <- newSTRef (the Nat 0)
                outRef <- newSTRef (the Nat 0)
                let rcOf = \sid => map (.needsRC) (findSum sid tbl)
                    collectTy : Bool -> Ty -> ST s ()
                    collectTyList : Bool -> List Ty -> ST s ()
                    collectTy inMut (TSum sid) = whenJustST (sumPosition sid tbl) (\(Element sl ok) => do
                      hrs <- readSTArray hrArr sl {ok}
                      mrs <- readSTArray mrArr sl {ok}
                      forEachST hrs (\t => do
                        markSlotST rBS rTouch examRef t
                        whenST inMut (markSlotST mBS mTouch examRef t))
                      forEachST mrs (markSlotST mBS mTouch examRef))
                    collectTy inMut (TProd es)     = collectTyList inMut es
                    collectTy inMut (TVec _ el)    = collectTy inMut el
                    collectTy inMut (TArray _ el)  = collectTy inMut el
                    collectTy inMut (TLArray _ el) = collectTy inMut el
                    collectTy _     (TIORef el)    = collectTy True el
                    collectTy _     (TIOArray el)  = collectTy True el
                    collectTy _     _              = pure ()
                    collectTyList _ [] = pure ()
                    collectTyList inMut (t :: ts) = collectTy inMut t >> collectTyList inMut ts
                -- Pass 1: helperReach & mutReach in HeapBoxed -> HeapNullable -> ByValueInline leaf-first order.
                forEachST evalOrder (\fi => do
                  let si = index1 tbl.bySlot fi
                  ifST (not si.needsRC) (pure ()) $
                    ifST (sumHasHeapCell si.repr) (markSlotST rBS rTouch examRef fi) $
                      case si.repr of
                        SLNullPtrOption _ _ _ pty => collectTy False pty
                        _ => collectTyList False (inlineFieldTys si.repr)
                  hrs <- drainTouchedST rBS rTouch clearRef
                  mrs <- drainTouchedST mBS mTouch clearRef
                  writeSTArrayNat hrArr (finToNat fi) hrs
                  writeSTArrayNat mrArr (finToNat fi) mrs
                  modifySTRef eRef (+ length hrs)
                  modifySTRef outRef (+ (length hrs + length mrs)))
                -- Pass 2: exact Managed Helper Graph edges (heap-cell sums, managed slots only).
                forEachST raw (\row => do
                  let si = index1 tbl.bySlot row.rawSlot
                  whenST (sumHasHeapCell si.repr) $
                    forEachST si.ctors (\cl =>
                      forEachST (ctorFields cl) (\sl =>
                        whenST (managedSlotWith rcOf sl) (collectTy False sl.ty)))
                  hes <- drainTouchedST rBS rTouch clearRef
                  mes <- drainTouchedST mBS mTouch clearRef
                  writeSTArrayNat heArr (finToNat row.rawSlot) hes
                  writeSTArrayNat meArr (finToNat row.rawSlot) mes
                  writeIdTable rlAdj (finToNat row.rawSlot) (map finToNat hes)
                  modifySTRef eRef (+ (length row.rawBv + length hes))
                  modifySTRef outRef (+ (length hes + length mes)))
                sccs <- strongComponentsST rlAdj
                hrV <- freezeSTArray hrArr
                mrV <- freezeSTArray mrArr
                heV <- freezeSTArray heArr
                meV <- freezeSTArray meArr
                eTot <- readSTRef eRef
                ex <- readSTRef examRef
                cl <- readSTRef clearRef
                os <- readSTRef outRef
                pure ((hrV, mrV), (heV, meV), (sccs, eTot, MkLayoutPlanMetrics ex cl coverComps os)))
          releaseSccs <- traverse (traverse (resolveSlot tbl)) relSccsRaw
          let entries : Vector tbl.sumCount (SumGraphEntry tbl)
              entries = runST (\s => do
                relArr <- newSTArray {s} tbl.sumCount (the Nat 0)
                _ <- foldListST (\g, comp => forEachST comp (\m => writeSTArrayNat relArr (finToNat m) g) >> pure (S g)) 0 releaseSccs
                a <- newSTArray {s} tbl.sumCount (MkSumGraphEntry 0 s0 HeapBoxed 0 [] [] [] [] [] [] 0)
                forEachST raw (\row => do
                  rel <- readSTArray relArr (finToNat row.rawSlot) {ok = finLT row.rawSlot}
                  writeSTArrayNat a (finToNat row.rawSlot)
                    (MkSumGraphEntry row.rawSumId row.rawSlot row.rawKind (index1 rankArr row.rawSlot)
                       row.rawBv row.rawBranches (index1 hrVec row.rawSlot) (index1 mrVec row.rawSlot)
                       (index1 heVec row.rawSlot) (index1 meVec row.rawSlot) rel))
                freezeSTArray a)
          Element () strictOk <- checkStrict entries (allSlots tbl.sumCount)
          Right (MkLayoutPlan entries leafFirst topDown evalOrder releaseSccs edgeTotal metrics
                   (\i => indexAll (allSlotsCovers tbl.sumCount i) covOk)
                   (\i => indexAll (allSlotsCovers tbl.sumCount i) strictOk))
  where
    checkInlineSccs : List (Fin tbl.sumCount) -> List (List Nat) -> Either LayoutPlanError (List (Fin tbl.sumCount))
    checkInlineSccs acc [] = Right acc
    checkInlineSccs acc ([] :: rest) = checkInlineSccs acc rest
    checkInlineSccs acc ([i] :: rest) = do
      fi <- resolveSlot tbl i
      let si = index1 tbl.bySlot fi
      if elem si.sumId (rawByValueDeps si)
        then Left (CyclicByValueSum (si.sumId ::: []))
        else checkInlineSccs (fi :: acc) rest
    checkInlineSccs _ ((i :: j :: more) :: _) =
      let toSid = \m => maybe m (\fi => (index1 tbl.bySlot fi).sumId) (checkIndex tbl.sumCount m)
      in Left (CyclicByValueSum (toSid i ::: map toSid (j :: more)))

export
layoutPlanEntry : LayoutPlan tbl -> Fin tbl.sumCount -> SumGraphEntry tbl
layoutPlanEntry (EmptyPlan zero) i = absurd (replace {p = Fin} zero i)
layoutPlanEntry (MkLayoutPlan entries _ _ _ _ _ _ _ _) i = index1 entries i

export
layoutPlanLookup : (tbl : LayoutTable) -> LayoutPlan tbl -> Nat -> Maybe (SumGraphEntry tbl)
layoutPlanLookup tbl plan sid = do
  fi <- sumSlot sid tbl >>= checkIndex tbl.sumCount
  Just (layoutPlanEntry plan fi)

export
layoutPlanLeafFirst : LayoutPlan tbl -> List (Fin tbl.sumCount)
layoutPlanLeafFirst (EmptyPlan _) = []
layoutPlanLeafFirst (MkLayoutPlan _ lf _ _ _ _ _ _ _) = lf

export
layoutPlanTopDown : LayoutPlan tbl -> List (Fin tbl.sumCount)
layoutPlanTopDown (EmptyPlan _) = []
layoutPlanTopDown (MkLayoutPlan _ _ td _ _ _ _ _ _) = td

export
layoutPlanEvalOrder : LayoutPlan tbl -> List (Fin tbl.sumCount)
layoutPlanEvalOrder (EmptyPlan _) = []
layoutPlanEvalOrder (MkLayoutPlan _ _ _ eo _ _ _ _ _) = eo

export
layoutPlanReleaseSccs : LayoutPlan tbl -> List (List (Fin tbl.sumCount))
layoutPlanReleaseSccs (EmptyPlan _) = []
layoutPlanReleaseSccs (MkLayoutPlan _ _ _ _ rs _ _ _ _) = rs

export
layoutPlanVisitedEdges : LayoutPlan tbl -> Nat
layoutPlanVisitedEdges (EmptyPlan _) = 0
layoutPlanVisitedEdges (MkLayoutPlan _ _ _ _ _ ve _ _ _) = ve

export
layoutPlanMetrics : LayoutPlan tbl -> LayoutPlanMetrics
layoutPlanMetrics (EmptyPlan _) = MkLayoutPlanMetrics 0 0 0 0
layoutPlanMetrics (MkLayoutPlan _ _ _ _ _ _ ms _ _) = ms

export
0 layoutPlanComplete : (p : LayoutPlan tbl) -> (i : Fin tbl.sumCount) -> Elem i (layoutPlanLeafFirst p)
layoutPlanComplete (EmptyPlan zero) i = absurd (replace {p = Fin} zero i)
layoutPlanComplete (MkLayoutPlan _ _ _ _ _ _ _ cov _) i = cov i

export
0 layoutPlanStrictDescent : (p : LayoutPlan tbl) -> (i : Fin tbl.sumCount) ->
  All (\c => LT (layoutPlanEntry p c).inlineRank (layoutPlanEntry p i).inlineRank)
      (layoutPlanEntry p i).byValueFields
layoutPlanStrictDescent (EmptyPlan zero) i = absurd (replace {p = Fin} zero i)
layoutPlanStrictDescent (MkLayoutPlan _ _ _ _ _ _ _ _ strict) i = strict i

||| Bottom-up `SealedSumVec` builder that runs `step` exactly once per distinct
||| sum slot in `LayoutPlan` leaf-first order (zero diamond blowup), returning
||| the sealed vector paired with the exact number of slot evaluations.
export
buildSealedSumVecWithCount : (tbl : LayoutTable) -> (plan : LayoutPlan tbl) ->
                             (defaultVal : a) ->
                             (step : (Nat -> Maybe a) -> SumLayoutInfo -> Either e a) ->
                             Either e (SealedSumVec tbl a, Nat)
buildSealedSumVecWithCount tbl plan defaultVal step = runST (\s => do
  arr <- newSTArray {s} tbl.sumCount defaultVal
  seen <- newSTBitSet {s} tbl.sumCount
  errRef <- newSTRef (the (Maybe e) Nothing)
  cntRef <- newSTRef (the Nat 0)
  forEachST (layoutPlanLeafFirst plan) (\fi =>
    whenST (isNothing !(readSTRef errRef)) $ do
      let si = index1 tbl.bySlot fi
      deps <- foldListST (\acc, c =>
        ifST !(testBitST seen (finToNat c))
          (pure (((index1 tbl.bySlot c).sumId, !(readSTArray arr (finToNat c) {ok = finLT c})) :: acc))
          (pure acc)) [] (layoutPlanEntry plan fi).byValueFields
      modifySTRef cntRef S
      case step (\sid => List.lookup sid deps) si of
        Left e  => writeSTRef errRef (Just e)
        Right v => do
          writeSTArrayNat arr (finToNat fi) v
          setBitST seen (finToNat fi))
  Nothing <- readSTRef errRef | Just e => pure (Left e)
  pure (Right (sealSumVec tbl !(freezeSTArray arr), !(readSTRef cntRef))))

mutual
  ||| Admission-boundary closed-type check against a `LayoutTable`.
  public export
  checkClosedTy : LayoutTable -> Ty -> Either VerifyError ()
  checkClosedTy tbl (TSum sid) =
    maybe (Left (ErrOpenType (TSum sid))) (const (Right ())) (findSum sid tbl)
  checkClosedTy tbl (TVec _ el)    = checkClosedTy tbl el
  checkClosedTy tbl (TProd es)     = checkClosedTyList tbl es
  checkClosedTy tbl (TArray _ el)  = checkClosedTy tbl el
  checkClosedTy tbl (TLArray _ el) = checkClosedTy tbl el
  checkClosedTy tbl (TIOArray el)  = checkClosedTy tbl el
  checkClosedTy tbl (TIORef el)    = checkClosedTy tbl el
  checkClosedTy tbl (THolePtr el)  = checkClosedTy tbl el
  checkClosedTy _   _              = Right ()

  checkClosedTyList : LayoutTable -> List Ty -> Either VerifyError ()
  checkClosedTyList _ [] = Right ()
  checkClosedTyList tbl (t :: ts) = checkClosedTy tbl t >> checkClosedTyList tbl ts

||| Verify that every type in `fg` (return, params, region PHIs, node results,
||| frame reads, and `CAtom` / `InstCon` / `InstReuse` / `InstField` / `TakeFields`
||| sum IDs) is closed in `tbl`.
public export
checkFnClosedTys : LayoutTable -> FnGraph -> Either VerifyError ()
checkFnClosedTys tbl fg = do
  checkClosedTy tbl fg.retTy
  checkClosedTyList tbl (map fst fg.params)
  traverse_ (\rn => checkClosedTyList tbl (map (.argTy) rn.args)) fg.regions
  traverse_ checkNode fg.nodes
  where
    checkNode : UOpNode -> Either VerifyError ()
    checkNode nd = do
      checkClosedTy tbl nd.ty
      case nd.instr of
        InstConst (CAtom sid _)      => checkClosedTy tbl (TSum sid)
        InstCon sid _ _              => checkClosedTy tbl (TSum sid)
        InstReuse sid _ _            => checkClosedTy tbl (TSum sid)
        InstField sid _ _            => checkClosedTy tbl (TSum sid)
        InstReset (TakeFields sid _) => checkClosedTy tbl (TSum sid)
        _                            => Right ()

||| Admission-boundary closed-type check bound to a sealed sum vector.
public export
checkFnClosedTysIn : SealedSumVec tbl a -> FnGraph -> Either VerifyError ()
checkFnClosedTysIn vec = checkFnClosedTys (sealedSumTable vec)

collectPinnedInlineSums : UIRModule -> SM.SortedMap Nat ()
collectPinnedInlineSums mod = runST (\s => do
  pinRef <- newSTRef {s} (the (SM.SortedMap Nat ()) SM.empty)
  let pin : Nat -> ST s ()
      pin sid = modifySTRef pinRef (SM.insert sid ())
      pinTy : Ty -> ST s ()
      pinTy t = forEachST (collectSumIds t []) pin
      needsDef : UOpNode -> Bool
      needsDef nd = case nd.instr of
        InstAlloc AllocCaf => True
        InstExtCall _ => True
        InstReset _ => True
        InstIsUnique => True
        InstHole _ => True
        _ => False
  forEachST mod.fns (\fg => do
    unlessST (isUniqueIdentityFn fg) $
      forEachST fg.regions (\r => forEachST r.args (\a =>
        whenST (a.argMode == Unique) (pinTy a.argTy)))
    mDefs <- ifST (any needsDef fg.nodes) (Just <$> definitionTableST fg) (pure Nothing)
    let pinSrcs : List UOpId -> ST s ()
        pinSrcs us = whenJustST mDefs (\defs => forEachST us (\u => whenJustST !(lookupST defs u) (pinTy . defTy)))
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

-- On Wasm64, resolve and pin every sum transitively reachable from exported
-- root signatures (arguments, success and failure shapes, including nested,
-- shared, and recursive sums) to Wasm-wire-legal coarse layouts without
-- disabling compaction for unrelated internal sums (HQ 16:17 / 16:32 UTC).
-- Missing root functions, missing root/nested sums, or out-of-bounds visits
-- return an explicit `WasmRootClosureError` instead of silently dropping seeds.
resolveWasmRootClosureST : UIRModule -> KeyIndex Nat -> STVec s (Nat, List (List Ty)) ->
                           STIdTable Nat s (List Nat) -> STIdTable Nat s (Maybe Nat) ->
                           ST s (Either WasmRootClosureError (SM.SortedMap Nat ()))
resolveWasmRootClosureST mod slots arr adj missing = do
  let fnMap = foldl (\m, fg => SM.insert fg.fnId fg m) (the (SM.SortedMap FnId FnGraph) SM.empty) mod.fns
  case collectSeeds fnMap [] (forget mod.roots) of
    Left err => pure (Left err)
    Right [] => pure (Right SM.empty)
    Right seeds => do
      Right visited <- visitOnceCheckedST (length mod.sums) seeds (\i => readIdTableOr adj i [])
        | Left bad => pure (Left (WasmVisitOutOfBounds bad))
      pinRef <- newSTRef {s} (the (SM.SortedMap Nat ()) SM.empty)
      errRef <- newSTRef {s} (the (Maybe WasmRootClosureError) Nothing)
      forRangeST 0 (length mod.sums) (\i =>
        whenST !(memberVisited visited i) $
          whenJustST !(readSTVec arr i) (\(sid, _) => do
            mMiss <- readIdTableOr missing i Nothing
            case mMiss of
              Just missSid => modifySTRef errRef (\e => e <|> Just (WasmMissingNestedSum sid missSid))
              Nothing      => modifySTRef pinRef (SM.insert sid ())))
      Nothing <- readSTRef errRef | Just err => pure (Left err)
      Right <$> readSTRef pinRef
  where
    resolveSids : FnId -> List Nat -> List Nat -> Either WasmRootClosureError (List Nat)
    resolveSids _ [] acc = Right acc
    resolveSids f (s :: ss) acc = case lookupKey s slots of
      Nothing => Left (WasmMissingRootSum f s)
      Just i  => resolveSids f ss (i :: acc)

    collectSeeds : SM.SortedMap FnId FnGraph -> List Nat -> List FnId ->
                   Either WasmRootClosureError (List Nat)
    collectSeeds _ acc [] = Right acc
    collectSeeds fnMap acc (fid :: rest) = case SM.lookup fid fnMap of
      Nothing => Left (WasmMissingRootFn fid)
      Just fg => do
        let sids = collectSumIds fg.retTy (collectSumIdsList (map fst fg.params) [])
        acc' <- resolveSids fid sids acc
        collectSeeds fnMap acc' rest

||| Total Wasm64 root-closure check over a module's declared sum universe.
public export
wasmRootPinnedSums : UIRModule -> Either WasmRootClosureError (List Nat)
wasmRootPinnedSums mod = runST (\s => do
  (slots, arr, adj, missing, _) <- orderedSumsST {s} mod.sums (concatMap (\fs => reverse (collectSumIdsList fs [])))
  map (map SM.keys) (resolveWasmRootClosureST mod slots arr adj missing))

isNonNullPtrTy : (Nat -> Maybe SumRepr) -> Ty -> Bool
isNonNullPtrTy _ TStr = True
isNonNullPtrTy _ TBig = True
isNonNullPtrTy _ TBuffer = True
isNonNullPtrTy _ (TArray _ _) = True
isNonNullPtrTy _ (TLArray _ _) = True
isNonNullPtrTy _ (TIOArray _) = True
isNonNullPtrTy _ (TIORef _) = True
isNonNullPtrTy rm (TSum sid) = maybe False isNonNullPtrRepr (rm sid)
isNonNullPtrTy _ _ = False

-- Distinct key per physical + ownership representation.
-- Managed TBig (11) NEVER shares a key with unmanaged TInt W64 (2).
-- Unknown TSum returns Nothing (fail closed).
widthLlvmKey : Width -> Nat
widthLlvmKey W64 = 2
widthLlvmKey W32 = 3
widthLlvmKey W16 = 4
widthLlvmKey W8 = 5

scalarLlvmKey : (Nat -> Maybe SumRepr) -> Ty -> Maybe Nat
scalarLlvmKey _ TStr             = Just 1
scalarLlvmKey _ TBuffer          = Just 1
scalarLlvmKey _ (TArray _ _)     = Just 1
scalarLlvmKey _ (TLArray _ _)    = Just 1
scalarLlvmKey _ (TIOArray _)     = Just 1
scalarLlvmKey _ (TIORef _)       = Just 1
scalarLlvmKey _ (TInt W64 _)     = Just 2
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
scalarLlvmKey _ TBig             = Just 11
scalarLlvmKey rm (TSum sid)      = rm sid >>= \sr => case sr of
  SLPureEnum n => Just (if enumBits n == 8 then 5 else 4)
  SLNullPtrOption _ _ _ pty => Just (if pty == TBig then 11 else 1)
  SLScalarNiche _ _ _ _ w _ => Just (widthLlvmKey w)
  SLScalarEither _ _ _ _ _ w _ => Just (widthLlvmKey w)
  SLBitPacked _ w _ => Just (widthLlvmKey w)
  _ => if sumReprIsUnboxed sr then Nothing else Just 1
scalarLlvmKey _ _ = Nothing

ceilLog2 : Integer -> Maybe Nat
ceilLog2 hi = go 64 0 1
  where
    go : Nat -> Nat -> Integer -> Maybe Nat
    go Z     bits cap = if hi <= cap then Just bits else Nothing
    go (S k) bits cap = if hi <= cap then Just bits else go k (S bits) (cap * 2)

widthForBits : Nat -> Maybe Width
widthForBits b =
  if b <= 8 then Just W8 else if b <= 16 then Just W16
  else if b <= 32 then Just W32 else if b <= 64 then Just W64 else Nothing

inlineFieldOk : (Nat -> Bool) -> Ty -> Bool
inlineFieldOk isZero t =
  not (isZeroWordTy isZero t) && slotElementOk RetainSlot t && case t of
    TBuilder => False
    TProd _ => False
    TVec _ _ => False
    _ => True

packBitFields : (Nat -> Maybe SumRepr) -> Nat -> List (Nat, Ty) -> Maybe (List (Nat, Ty, Nat, Nat), Nat)
packBitFields _ off [] = Just ([], off)
packBitFields rm off ((li, t) :: rest) = do
  (_, hi) <- scalarRangeOf rm t
  bw <- ceilLog2 hi
  guard (bw >= 1 && off + bw <= 64)
  (ps, totalB) <- packBitFields rm (off + bw) rest
  pure ((li, t, off, bw) :: ps, totalB)

tyLeafCount : (Nat -> Nat) -> (Nat -> Bool) -> Ty -> Nat
tyLeafCount sumLeaves isZero t =
  if isZeroWordTy isZero t then 0
  else case t of
    TSum sid => sumLeaves sid
    _ => 1

-- Pure classification separated from diagnostic note emission so
-- `layoutsIgnoreNotes : fst (computeLayoutsWithNotes cfg m tgt) = computeLayouts m tgt`
-- holds definitionally.
-- On `LibraryImage _` targeting `BackendWasm64`, resolves the transitive root
-- closure once and returns `Left err` directly on any missing root/nested sum
-- or out-of-bounds visit. `ProgramImage` never pins Wasm wire roots.
classifyAllSumsForImage : ImageKind -> UIRModule -> HwTarget ->
                          Either WasmRootClosureError (SM.SortedMap Nat SumRepr, SM.SortedMap Nat Bool)
classifyAllSumsForImage img mod tgt = runST (\s => do
  (slots, arr, adj, missing, comps) <- orderedSumsST {s} mod.sums (concatMap (\fs => reverse (collectSumIdsList fs [])))
  let zero : SM.SortedMap Nat SumRepr -> Nat -> Bool
      zero rs sid = SM.lookup sid rs == Just SLZeroWord
  coarse <- foldListST (\rs => foldListST (\seen, i => do
    Just (sid, cs) <- readSTVec arr i | Nothing => pure seen
    pure (SM.insert sid (classifySumWith (zero seen) cs) seen)) rs) SM.empty comps
  let basePinned = collectPinnedInlineSums mod
  pinnedRes <- case (img, hwBackend tgt) of
    (LibraryImage _, BackendWasm64) => do
      res <- resolveWasmRootClosureST mod slots arr adj missing
      pure $ case res of
        Right rootPinned => Right (foldl (\m, k => SM.insert k () m) basePinned (SM.keys rootPinned))
        Left err         => Left err
    _ => pure (Right basePinned)
  Right pinned <- pure pinnedRes | Left err => pure (Left err)
  ifST (null comps) (pure (Right (coarse, map sumHasHeapCell coarse))) $ do
    let isZero = zero coarse
    chosen <- newSTRef {s} (the (SM.SortedMap Nat (SumRepr, Nat, Bool)) SM.empty)
    let choose : Nat -> (SumRepr, Nat, Bool) -> ST s ()
        choose sid c = modifySTRef chosen (SM.insert sid c)
    forEachST comps (\comp => case comp of
      [i] => do
        deps <- readIdTableOr adj i []
        Just (sid, cs) <- readSTVec arr i | Nothing => pure ()
        let fallback = fromMaybe SLTagged (SM.lookup sid coarse)
        ifST (elem i deps || isJust (SM.lookup sid pinned))
          (choose sid (fallback, if fallback == SLZeroWord then 0 else 1, sumHasHeapCell fallback))
          (do sums <- readSTRef chosen
              let lookupR = \k => map fst (SM.lookup k sums) <|> SM.lookup k coarse
                  lookupL = \k => maybe 1 (fst . snd) (SM.lookup k sums)
                  lookupRC = \k => maybe True (snd . snd) (SM.lookup k sums)
              choose sid (pickInline isZero lookupR lookupL lookupRC fallback cs))
      _ => forEachST comp (\i => do
        Just (sid, cs) <- readSTVec arr i | Nothing => pure ()
        let fallback = fromMaybe SLTagged (SM.lookup sid coarse)
            sr = if isJust (SM.lookup sid pinned) then fallback
                 else pickCyclicNullPtr isZero (\k => SM.lookup k coarse) sid fallback cs
        choose sid (sr, if sr == SLZeroWord then 0 else 1,
                    sumHasHeapCell sr || case sr of
                      SLNullPtrOption _ _ _ _ => True
                      _ => False)))
    sums <- readSTRef chosen
    pure (Right (map fst sums, map (snd . snd) sums)))
  where
    nonZeroSlots : (Nat -> Bool) -> List Ty -> List (Nat, Ty)
    nonZeroSlots isZ fs = filter (not . isZeroWordTy isZ . snd) (indexFrom 0 fs)

    pickCyclicNullPtr : (Nat -> Bool) -> (Nat -> Maybe SumRepr) -> Nat -> SumRepr -> List (List Ty) -> SumRepr
    pickCyclicNullPtr isZ coarseFn sid fallback cs = fromMaybe fallback $ do
      [fs0, fs1] <- pure cs | _ => Nothing
      (atomC, payC, fs) <- case (ctorAllZero isZ fs0, ctorAllZero isZ fs1) of
        (True, False) => Just (the Nat 0, the Nat 1, fs1)
        (False, True) => Just (1, 0, fs0)
        _ => Nothing
      [(idx, TSum inner)] <- pure (nonZeroSlots isZ fs) | _ => Nothing
      guard (inner /= sid && maybe False (\r => r == SLSingle || r == SLTagged) (coarseFn inner))
      pure (SLNullPtrOption atomC payC idx (TSum inner))

    pickInline : (Nat -> Bool) -> (Nat -> Maybe SumRepr) -> (Nat -> Nat) -> (Nat -> Bool) ->
                 SumRepr -> List (List Ty) -> (SumRepr, Nat, Bool)
    pickInline isZ rm lm rcm fallback cs = case fallback of
      SLZeroWord => (SLZeroWord, 0, False)
      SLPureEnum n => (fallback, 1, False)
      _ => case cs of
        [fs] =>
          let rawNz = nonZeroSlots isZ fs
              nz = sortFieldsWithReprs rm (const False) rawNz
              sa = tySizeAlignWithReprs rm (TProd (map snd nz))
              packed = do
                guard (length nz >= 2 && length nz <= 8 && allList (inlineFieldOk isZ . snd) rawNz)
                (ps, totB) <- packBitFields rm 0 rawNz
                pw <- widthForBits totB
                guard ((widthSizeAlign pw).byteSize < sa.byteSize)
                pure (SLBitPacked ps pw totB)
          in case packed of
               Just sr => (sr, 1, False)
               Nothing => aggregate [] nz (SLInlineProd nz)
        [fs0, fs1] => case (ctorAllZero isZ fs0, ctorAllZero isZ fs1) of
          (True, False) => tryOption 0 1 (nonZeroSlots isZ fs1)
          (False, True) => tryOption 1 0 (nonZeroSlots isZ fs0)
          (False, False) => case (nonZeroSlots isZ fs0, nonZeroSlots isZ fs1) of
            ([(idx0, ty0)], [(idx1, ty1)]) =>
              let scalarEither = do
                    guard (inlineFieldOk isZ ty0 && inlineFieldOk isZ ty1)
                    (_, hi0) <- scalarRangeOf rm ty0
                    (_, hi1) <- scalarRangeOf rm ty1
                    BCWord pw <- pure (byteClassForBound (hi0 + hi1)) | BCBig => Nothing
                    pure (SLScalarEither ty0 idx0 hi0 ty1 idx1 pw (hi0 + hi1))
              in case scalarEither of
                   Just sr => (sr, 1, False)
                   Nothing =>
                     let k0 = scalarLlvmKey rm ty0
                         k1 = scalarLlvmKey rm ty1
                         sa = tySizeAlignWithReprs rm (TProd [TBool, ty0])
                     in if isJust k0 && k0 == k1 && sa.byteSize <= 16 &&
                           inlineFieldOk isZ ty0 && inlineFieldOk isZ ty1
                          then (SLInlineEither ty0 idx0 ty1 idx1 sa, 2,
                                managedTyWith (\k => Just (rcm k)) ty0 || managedTyWith (\k => Just (rcm k)) ty1)
                          else (fallback, 1, True)
            _ => (fallback, 1, True)
          _ => (fallback, 1, sumHasHeapCell fallback)
        _ => (fallback, 1, sumHasHeapCell fallback)
      where
        aggregate : List Ty -> List (Nat, Ty) -> (SizeAlign -> SumRepr) -> (SumRepr, Nat, Bool)
        aggregate tag slots repr =
          let tys = map snd slots
              sa = tySizeAlignWithReprs rm (TProd (tag ++ tys))
              leaves = foldl (\n, t => n + tyLeafCount lm isZ t) (length tag) tys
              width = length tag + length tys
          in if width >= 2 && width <= 3 && leaves <= hwResultLeaves tgt &&
                sa.byteSize <= 24 && allList (inlineFieldOk isZ) tys
               then (repr sa, leaves, anyManagedWith (\k => Just (rcm k)) tys)
               else (fallback, 1, True)

        tryOption : Nat -> Nat -> List (Nat, Ty) -> (SumRepr, Nat, Bool)
        tryOption atomCid payCid nz =
          let MkFieldBuckets _ a8 a4 a2 a1 _ _ _ _ _ _ = partitionFields rm (const False) nz
              ordNz = a1 ++ a2 ++ a4 ++ a8
              option = aggregate [TBool] ordNz (SLInlineOption atomCid payCid ordNz)
          in case nz of
               [(idx, pty)] =>
                 if isNonNullPtrTy rm pty then (SLNullPtrOption atomCid payCid idx pty, 1, True)
                 else case (if inlineFieldOk isZ pty then scalarRangeOf rm pty else Nothing) of
                   Just (nw, hi) => (SLScalarNiche atomCid payCid idx pty nw hi, 1, False)
                   Nothing => option
               _ => option

buildSumLayouts : UIRModule -> SM.SortedMap Nat SumRepr -> SM.SortedMap Nat Bool -> List SumLayoutInfo
buildSumLayouts mod reprMap rcMap =
  let reprLookup = \sid => SM.lookup sid reprMap
      isZero = \sid => reprLookup sid == Just SLZeroWord
      initMax = \sr => if sumHasHeapCell sr then MkMaxAligned cellHeaderBytes eightAligned8
                       else MkMaxAligned 0 zeroAligned8
  in map (\(sid, cs) =>
    let sr = fromMaybe SLTagged (reprLookup sid)
        rc = fromMaybe (sumHasHeapCell sr) (SM.lookup sid rcMap)
        cls = buildCtorsWith isZero reprLookup sr 0 cs
    in case foldMaxBytes (initMax sr) cls of
         MkMaxAligned maxB maxP =>
           MkSumLayoutInfo sid sr maxB rc
             (sumHasHeapCell sr && anyList (anyList (managedSlotWith (flip SM.lookup rcMap)) . ctorFields) cls)
             cls (denseFromKeyed (.ctorId) cls) (uniformBytes cls) maxP) mod.sums

coarseFallbackMaps : UIRModule -> (SM.SortedMap Nat SumRepr, SM.SortedMap Nat Bool)
coarseFallbackMaps mod = runST (\s => do
  (_, arr, _, _, comps) <- orderedSumsST {s} mod.sums (concatMap (\fs => reverse (collectSumIdsList fs [])))
  let zero : SM.SortedMap Nat SumRepr -> Nat -> Bool
      zero rs sid = SM.lookup sid rs == Just SLZeroWord
  coarse <- foldListST (\rs => foldListST (\seen, i => do
    Just (sid, cs) <- readSTVec arr i | Nothing => pure seen
    pure (SM.insert sid (classifySumWith (zero seen) cs) seen)) rs) SM.empty comps
  pure (coarse, map sumHasHeapCell coarse))

emitLayoutNotes : OptNotesConfig -> LayoutTable -> List OptNote
emitLayoutNotes noteCfg tbl = runST (\s => do
  log <- newOptNoteLog {s} noteCfg
  forEachST tbl.sums (\si =>
    let nm = "sum#" ++ show si.sumId
        out = case si.repr of
          SLZeroWord => Just (OptApplied (AppLayoutUnboxed UnboxZeroWord))
          SLPureEnum n => Just (OptApplied (AppLayoutUnboxed (UnboxPureEnum n)))
          SLNullPtrOption _ _ _ _ => Just (OptApplied (AppLayoutUnboxed UnboxNullPtrOption))
          SLBitPacked s w _ => Just (OptApplied (AppLayoutUnboxed (UnboxInlineProd (length s) (widthSizeAlign w).byteSize)))
          SLInlineProd s sa => Just (OptApplied (AppLayoutUnboxed (UnboxInlineProd (length s) sa.byteSize)))
          SLInlineOption _ _ s sa => Just (OptApplied (AppLayoutUnboxed (UnboxInlineOption (length s) sa.byteSize)))
          SLInlineEither _ _ _ _ sa => Just (OptApplied (AppLayoutUnboxed (UnboxInlineEither sa.byteSize)))
          SLScalarNiche _ _ _ _ w _ => Just (OptApplied (AppLayoutUnboxed (UnboxInlineOption 1 (widthSizeAlign w).byteSize)))
          SLScalarEither _ _ _ _ _ w _ => Just (OptApplied (AppLayoutUnboxed (UnboxInlineEither (widthSizeAlign w).byteSize)))
          _ => Nothing
    in whenJustST out (emitOptNoteST log PassLayout nm (SubjSum si.sumId)))
  readOptNotesST log)

||| Image-indexed layout selection: returns `Left err` directly when a Wasm64
||| `LibraryImage` fails root-closure resolution, excluding closure errors by
||| construction from every returned `LayoutTable`.
public export
computeLayoutsForImage : ImageKind -> UIRModule -> HwTarget -> Either WasmRootClosureError LayoutTable
computeLayoutsForImage img mod tgt = do
  (reprMap, rcMap) <- classifyAllSumsForImage img mod tgt
  Right (mkLayoutTableForImage img Nothing tgt (buildSumLayouts mod reprMap rcMap))

public export
computeLayoutsWithNotesForImage : ImageKind -> OptNotesConfig -> UIRModule -> HwTarget ->
                                  Either WasmRootClosureError (LayoutTable, List OptNote)
computeLayoutsWithNotesForImage img noteCfg mod tgt = do
  tbl <- computeLayoutsForImage img mod tgt
  Right (if not (optNotesEnabled noteCfg) then (tbl, []) else (tbl, emitLayoutNotes noteCfg tbl))

public export
computeLayouts : UIRModule -> HwTarget -> LayoutTable
computeLayouts mod tgt =
  let img = case hwBackend tgt of
              BackendWasm64 => LibraryImage []
              _             => ProgramImage
  in case computeLayoutsForImage img mod tgt of
       Right tbl => tbl
       Left err  =>
         let (reprMap, rcMap) = coarseFallbackMaps mod
         in mkLayoutTableForImage img (Just err) tgt (buildSumLayouts mod reprMap rcMap)

public export
computeLayoutsWithNotes : OptNotesConfig -> UIRModule -> HwTarget -> (LayoutTable, List OptNote)
computeLayoutsWithNotes noteCfg mod tgt =
  let tbl = computeLayouts mod tgt in
  if not (optNotesEnabled noteCfg) then (tbl, [])
  else (tbl, emitLayoutNotes noteCfg tbl)
