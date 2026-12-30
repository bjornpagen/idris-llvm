-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Select physical representations, pack fields and pin externally observed sums.
module UOp.Pass.Layout

import Array
import Concurrent.Parallel
import Data.DPair
import Data.Fin
import Data.List
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Contract
import UOp.ExtSym
import public UOp.HashName
import UOp.Op
import UOp.Pass.Inline.Graph
import public UOp.Pass.Layout.Representation
import public UOp.Pass.Layout.Plan
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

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
  0 cellBytesOk   : LTE UOp.Pass.Layout.Representation.cellHeaderBytes (ctorTotalBytes ctor)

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
knownCtorIdWithTagST : Nat -> Maybe Nat ->
                       (UOpId -> ST s (Maybe UOpNode)) ->
                       (UOpId -> ST s (Maybe UOpId)) ->
                       (RegionId -> ST s (Maybe RegionNode)) ->
                       Nat -> RegionId -> UOpId -> ST s (Maybe Nat)
knownCtorIdWithTagST numCtors singleCtor nodeAt tagSubject regionAt maxSteps start val = do
  case map (.instr) !(nodeAt val) of
    Just (InstCon _ cid _)   => pure (Just cid)
    Just (InstReuse _ cid _) => pure (Just cid)
    _ => case singleCtor of
      Just only => pure (Just only)
      Nothing => ascend SS.empty maxSteps start
  where
    tagOfSc : UOpId -> ST s (Maybe UOpId)
    tagOfSc sc = case !(nodeAt sc) of
      Just tagNd => pure $ case viewNode tagNd of
        (_, [x], InstTag) => Just x
        _ => Nothing
      Nothing => tagSubject sc

    atParent : RegionId -> RegionId -> ST s (Maybe Nat)
    atParent pr cur = do
      Just parent <- regionAt pr | Nothing => pure Nothing
      Just cand <- nodeAt parent.term | Nothing => pure Nothing
      let (_, [sc], InstSwitch arms defR) = viewNode cand | _ => pure Nothing
      Just x <- tagOfSc sc | Nothing => pure Nothing
      ifST (x == val) (pure (armCtor numCtors cur arms defR)) (pure Nothing)

    ascend : SS.SortedSet RegionId -> Nat -> RegionId -> ST s (Maybe Nat)
    ascend _ Z _ = pure Nothing
    ascend seen (S k) cur =
      if SS.contains cur seen then pure Nothing else do
        Just rn <- regionAt cur | Nothing => pure Nothing
        let Just pr = rn.parent | Nothing => pure Nothing
        Nothing <- atParent pr cur | Just cid => pure (Just cid)
        ascend (SS.insert cur seen) k pr

public export
knownCtorIdWithCountST : Nat -> Maybe Nat -> (UOpId -> ST s (Maybe UOpNode)) -> (RegionId -> ST s (Maybe RegionNode)) ->
                         Nat -> RegionId -> UOpId -> ST s (Maybe Nat)
knownCtorIdWithCountST numCtors singleCtor nodeAt =
  knownCtorIdWithTagST numCtors singleCtor nodeAt (const (pure Nothing))

||| Proven constructor tag from direct producer, single-ctor sum, or dominating
||| switch arm on `InstTag x` (or a frame-transported `InstTag x`) ONLY.
||| Never infers a tag from unguarded `InstField`.
public export
knownCtorIdWithTagMapST : SumLayoutInfo ->
                          (UOpId -> ST s (Maybe UOpNode)) ->
                          (UOpId -> ST s (Maybe UOpId)) ->
                          (RegionId -> ST s (Maybe RegionNode)) ->
                          Nat -> RegionId -> UOpId -> ST s (Maybe Nat)
knownCtorIdWithTagMapST si =
  knownCtorIdWithTagST (length si.ctors)
    (case si.ctors of
      [only] => Just only.ctorId
      _ => Nothing)

||| Proven constructor tag from direct producer, single-ctor sum, or dominating
||| switch arm on `InstTag x` ONLY. Never infers a tag from unguarded `InstField`.
public export
knownCtorIdST : SumLayoutInfo -> (UOpId -> ST s (Maybe UOpNode)) -> (RegionId -> ST s (Maybe RegionNode)) ->
                Nat -> RegionId -> UOpId -> ST s (Maybe Nat)
knownCtorIdST si nodeAt = knownCtorIdWithTagMapST si nodeAt (const (pure Nothing))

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
  nonNull    : Bool
  align      : Nat
  derefBytes : Nat

-- Non-recursive conservative alignment for `SLSingle`.
singleMinAlign : List CtorLayout -> Maybe (Nat, Nat)
singleMinAlign [] = Nothing
singleMinAlign (c :: cs) =
  let minB = foldl min (ctorTotalBytes c) (map ctorTotalBytes cs)
      minA = foldl (\a, x => min a (alignBytes (ctorAlign x))) (max wordBytes (alignBytes (ctorAlign c))) cs
  in Just (minA, minB)

arrayPointerAlign : LayoutTable -> Ty -> Nat
arrayPointerAlign tbl el = min wordBytes (slotAlign (slotLayout tbl el))

-- Non-recursive conservative pointer alignment for `SLNullPtrOption`'s payload.
nullOptInnerAlign : LayoutTable -> Ty -> Maybe Nat
nullOptInnerAlign _ TBig = Nothing
nullOptInnerAlign tbl (TArray _ el) = Just (arrayPointerAlign tbl el)
nullOptInnerAlign tbl (TLArray _ el) = Just (arrayPointerAlign tbl el)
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
  TStr         => Just (MkPtrPhysicalFacts True wordBytes strHeaderBytes)
  TBuffer      => Just (MkPtrPhysicalFacts True wordBytes (arrayHeaderBytes t))
  TIOArray _   => Just (MkPtrPhysicalFacts True wordBytes (arrayHeaderBytes t))
  TArray _ el  => Just (MkPtrPhysicalFacts True (arrayPointerAlign tbl el) 0)
  TLArray _ el => Just (MkPtrPhysicalFacts True (arrayPointerAlign tbl el) 0)
  TIORef el    => Just (MkPtrPhysicalFacts True wordBytes (refBytes (slotLayout tbl el)))
  TReuseTok    => Just (MkPtrPhysicalFacts False wordBytes 0)
  TSum sid     => do
    si <- findSum sid tbl
    case si.repr of
      SLSingle => map (\(minA, minB) => MkPtrPhysicalFacts True minA minB) (singleMinAlign si.ctors)
      SLTagged =>
        -- Static atom globals in SLTagged are 8-byte `staticHeaderConst` cells; include ALL ctors.
        let minB = case map ctorTotalBytes si.ctors of
                     []        => cellHeaderBytes
                     (b :: bs) => max cellHeaderBytes (foldl min b bs)
        in Just (MkPtrPhysicalFacts True wordBytes minB)
      sr@(SLPtrNiche _ _) =>
        Just (MkPtrPhysicalFacts (isNonNullPtrRepr sr) 0 0)
      SLNullPtrOption _ _ _ pty =>
        map (\a => MkPtrPhysicalFacts False a 0) (nullOptInnerAlign tbl pty)
      _ => Nothing
  _ => Nothing

-- Backend accumulation eligibility (replaces LLVM quirk hardcoded in FrameCycles)
public export
canAccumulateOnTarget : HwTarget -> LayoutTable -> Ty -> Bool
canAccumulateOnTarget tgt lays ty =
  if hwBackend tgt /= BackendCpu then False else case ty of
    TStr => False; TBuffer => False; TIOArray _ => False; TIORef _ => False
    TArray _ _ => False; TLArray _ _ => False; TReuseTok => False; TBuilder => False
    TProd (_ :: _) => False
    TSum sid => case map (.repr) (findSum sid lays) of
      Just SLZeroWord => True; Just (SLPureEnum _) => True
      Just (SLScalarNiche _ _ _ _ _ _) => True; Just (SLScalarEither _ _ _ _ _ _ _) => True
      Just (SLBitPacked _ _ _) => True; Just (SLNullPtrOption _ _ _ TBig) => True
      _ => False
    _ => True

public export
flatProductElemStride : Maybe LayoutTable -> Ty -> Nat
flatProductElemStride (Just lt) (TSum sid) =
  maybe (tySize (TSum sid)) (\sl => max 1 (sumReprSizeAlign sl.repr).byteSize) (findSum sid lt)
flatProductElemStride _ ty = tySize ty

-- Shared aligned 4-bucket sorter (reused by FrameCycles)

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
        {byField = keyIndex (.logicalIdx) (reverse pr.slots)} {indexed = Refl}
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


public export
data WasmRootClosureError
  = WasmMissingRootFn FnId | WasmMissingRootSum FnId Nat
  | WasmMissingNestedSum Nat Nat | WasmVisitOutOfBounds Nat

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

isNonNullPtrTy : (Nat -> Maybe SumRepr) -> Ty -> Bool
isNonNullPtrTy _ TStr = True; isNonNullPtrTy _ TBig = True; isNonNullPtrTy _ TBuffer = True
isNonNullPtrTy _ (TArray _ _) = True; isNonNullPtrTy _ (TLArray _ _) = True
isNonNullPtrTy _ (TIOArray _) = True; isNonNullPtrTy _ (TIORef _) = True
isNonNullPtrTy rm (TSum sid) = maybe False isNonNullPtrRepr (rm sid)
isNonNullPtrTy _ _ = False

-- Distinct key per physical + ownership representation.
-- Managed TBig (11) NEVER shares a key with unmanaged TInt W64 (2).
-- Unknown TSum returns Nothing (fail closed).
widthLlvmKey : Width -> Nat
widthLlvmKey W64 = 2; widthLlvmKey W32 = 3; widthLlvmKey W16 = 4; widthLlvmKey W8 = 5

scalarLlvmKey : (Nat -> Maybe SumRepr) -> Ty -> Maybe Nat
scalarLlvmKey _ TStr = Just 1; scalarLlvmKey _ TBuffer = Just 1
scalarLlvmKey _ (TArray _ _) = Just 1; scalarLlvmKey _ (TLArray _ _) = Just 1
scalarLlvmKey _ (TIOArray _) = Just 1; scalarLlvmKey _ (TIORef _) = Just 1
scalarLlvmKey _ (TInt W64 _) = Just 2; scalarLlvmKey _ (TInt W32 _) = Just 3; scalarLlvmKey _ TChar = Just 3
scalarLlvmKey _ (TInt W16 _) = Just 4; scalarLlvmKey _ (TInt W8 _) = Just 5
scalarLlvmKey _ (TFin b) = Just (widthLlvmKey (finBoundWidth b))
scalarLlvmKey _ TF8E4M3 = Just 5; scalarLlvmKey _ TF8E5M2 = Just 5; scalarLlvmKey _ (TPacked4 _) = Just 5
scalarLlvmKey _ TBool = Just 6; scalarLlvmKey _ TF64 = Just 7; scalarLlvmKey _ TF32 = Just 8
scalarLlvmKey _ TF16 = Just 9; scalarLlvmKey _ TBF16 = Just 10; scalarLlvmKey _ TBig = Just 11
scalarLlvmKey rm (TSum sid) = rm sid >>= \sr => case sr of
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

-- Pure classification separated from diagnostic note emission.
-- On `LibraryImage _` targeting `BackendWasm64`, resolves the transitive root
-- closure once and returns `Left err` directly on any missing root/nested sum
-- or out-of-bounds visit. `ProgramImage` never pins Wasm wire roots.
wasmWireLegalRepr : SumRepr -> Bool
wasmWireLegalRepr SLZeroWord = True
wasmWireLegalRepr (SLPureEnum _) = True
wasmWireLegalRepr SLSingle = True
wasmWireLegalRepr SLTagged = True
wasmWireLegalRepr (SLPtrNiche sole atom) = sole == atom
wasmWireLegalRepr _ = False

forceFallibleIds : List (Nat, SumRole) -> SM.SortedMap Nat ()
forceFallibleIds = foldl (\m, (sid, role) => case role of
  RoleFallible _ _ => SM.insert sid () m
  RoleNominal _    => m) SM.empty

classifyOrderedST : UIRModule -> HwTarget ->
                    STVec s (Nat, List (List Ty)) -> STIdTable Nat s (List Nat) ->
                    List (List Nat) -> SM.SortedMap Nat () -> SM.SortedMap Nat () -> SM.SortedMap Nat () ->
                    ST s (SM.SortedMap Nat SumRepr, SM.SortedMap Nat Bool)
classifyOrderedST mod tgt arr adj comps pinned wasmPinned forceTagged = do
  let zero : SM.SortedMap Nat SumRepr -> Nat -> Bool
      zero rs sid = SM.lookup sid rs == Just SLZeroWord
  coarse <- foldListST (\rs => foldListST (\seen, i => do
    Just (sid, cs) <- readSTVec arr i | Nothing => pure seen
    let raw = if isJust (SM.lookup sid forceTagged) then SLTagged
              else classifySumWith (zero seen) cs
        sr = if isJust (SM.lookup sid wasmPinned) && not (wasmWireLegalRepr raw)
               then SLTagged else raw
    pure (SM.insert sid sr seen)) rs) SM.empty comps
  ifST (null comps) (pure (coarse, map sumHasHeapCell coarse)) $ do
    let isZero = zero coarse
    chosen <- newSTRef {s} (the (SM.SortedMap Nat (SumRepr, Nat, Bool)) SM.empty)
    let choose : Nat -> (SumRepr, Nat, Bool) -> ST s ()
        choose sid c = modifySTRef chosen (SM.insert sid c)
    forEachST comps (\comp => case comp of
      [i] => do
        deps <- readIdTableOr adj i []
        Just (sid, cs) <- readSTVec arr i | Nothing => pure ()
        let fallback = fromMaybe SLTagged (SM.lookup sid coarse)
        ifST (elem i deps || isJust (SM.lookup sid pinned) || isJust (SM.lookup sid wasmPinned) || isJust (SM.lookup sid forceTagged))
          (choose sid (fallback, if fallback == SLZeroWord then 0 else 1, sumHasHeapCell fallback))
          (do sums <- readSTRef chosen
              let lookupR = \k => map fst (SM.lookup k sums) <|> SM.lookup k coarse
                  lookupL = \k => maybe 1 (fst . snd) (SM.lookup k sums)
                  lookupRC = \k => maybe True (snd . snd) (SM.lookup k sums)
              choose sid (pickInline isZero lookupR lookupL lookupRC fallback cs))
      _ => forEachST comp (\i => do
        Just (sid, cs) <- readSTVec arr i | Nothing => pure ()
        let fallback = fromMaybe SLTagged (SM.lookup sid coarse)
            sr = if isJust (SM.lookup sid pinned) || isJust (SM.lookup sid wasmPinned) || isJust (SM.lookup sid forceTagged)
                   then fallback
                   else pickCyclicNullPtr isZero (\k => SM.lookup k coarse) sid fallback cs
        choose sid (sr, if sr == SLZeroWord then 0 else 1,
                    sumHasHeapCell sr || case sr of
                      SLNullPtrOption _ _ _ _ => True
                      _ => False)))
    sums <- readSTRef chosen
    pure (map fst sums, map (snd . snd) sums)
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
               then (repr sa, leaves, anyList (managedTyWith (Just . rcm)) tys)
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

classifyProgramSums : UIRModule -> HwTarget -> (SM.SortedMap Nat SumRepr, SM.SortedMap Nat Bool)
classifyProgramSums mod tgt = runST (\s => do
  (_, arr, adj, _, comps) <- orderedSumsST {s} mod.sums (concatMap (\fs => reverse (collectSumIdsList fs [])))
  classifyOrderedST mod tgt arr adj comps (collectPinnedInlineSums mod) SM.empty SM.empty)

classifyAllSumsForImage : ImageKind -> List (Nat, SumRole) -> UIRModule -> HwTarget ->
                          Either WasmRootClosureError (SM.SortedMap Nat SumRepr, SM.SortedMap Nat Bool)
classifyAllSumsForImage ProgramImage _ mod tgt = Right (classifyProgramSums mod tgt)
classifyAllSumsForImage (LibraryImage contract) roles mod tgt = runST (\s => do
  (slots, arr, adj, missing, comps) <- orderedSumsST {s} mod.sums (concatMap (\fs => reverse (collectSumIdsList fs [])))
  let basePinned = collectPinnedInlineSums mod
      effectiveRoles = case (hwBackend tgt, roles, contract) of
        (BackendWasm64, [], _ :: _) =>
          let fnMap = foldl (\m, fg => SM.insert fg.fnId fg m) (the (SM.SortedMap FnId FnGraph) SM.empty) mod.fns
              rootFns = mapMaybe (`SM.lookup` fnMap) (forget mod.roots)
          in case admitLibraryContract contract mod.sums rootFns of
               Right adm => contractReachable adm
               Left _    => roles
        _ => roles
      forced = forceFallibleIds effectiveRoles
  case hwBackend tgt of
    BackendWasm64 => do
      res <- resolveWasmRootClosureST mod slots arr adj missing
      case res of
        Left err => pure (Left err)
        Right rootPinned =>
          Right <$> classifyOrderedST mod tgt arr adj comps basePinned rootPinned forced
    _ => Right <$> classifyOrderedST mod tgt arr adj comps basePinned SM.empty forced)

uniformBytes : List CtorLayout -> Maybe Nat
uniformBytes [] = Nothing
uniformBytes (cl :: rest) =
  if ctorIsAtom cl then uniformBytes rest else
    let bytes = ctorTotalBytes cl in
    if allList (\c => ctorIsAtom c || ctorTotalBytes c == bytes) rest
      then Just bytes else Nothing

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
             cls (keyIndex (.ctorId) cls) (uniformBytes cls) maxP) mod.sums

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
computeLayouts : UIRModule -> HwTarget -> LayoutTable
computeLayouts mod tgt =
  let maps = classifyProgramSums mod tgt
  in mkLayoutTableForImage ProgramImage tgt (buildSumLayouts mod (fst maps) (snd maps))

public export
computeLayoutsForImageWithRoles : ImageKind -> List (Nat, SumRole) -> UIRModule -> HwTarget ->
                                  Either WasmRootClosureError LayoutTable
computeLayoutsForImageWithRoles ProgramImage _ mod tgt = Right (computeLayouts mod tgt)
computeLayoutsForImageWithRoles img@(LibraryImage _) roles mod tgt = do
  (reprMap, rcMap) <- classifyAllSumsForImage img roles mod tgt
  Right (mkLayoutTableForImage img tgt (buildSumLayouts mod reprMap rcMap))

public export
computeLayoutsForImage : ImageKind -> UIRModule -> HwTarget -> Either WasmRootClosureError LayoutTable
computeLayoutsForImage img mod tgt = computeLayoutsForImageWithRoles img [] mod tgt

public export
computeLayoutsWithNotesForImage : ImageKind -> OptNotesConfig -> UIRModule -> HwTarget ->
                                  Either WasmRootClosureError (LayoutTable, List OptNote)
computeLayoutsWithNotesForImage img noteCfg mod tgt = do
  tbl <- computeLayoutsForImage img mod tgt
  Right (if not (optNotesEnabled noteCfg) then (tbl, []) else (tbl, emitLayoutNotes noteCfg tbl))

0 rightEq : {0 e, a : Type} -> {0 x, y : a} -> the (Either e a) (Right x) = Right y -> x = y
rightEq Refl = Refl

0 rightPairFst : {0 e, a, b : Type} -> {0 x, x' : a} -> {0 y, y' : b} ->
                 the (Either e (a, b)) (Right (x, y)) = Right (x', y') -> x = x'
rightPairFst Refl = Refl

0 computeLayoutsForImageMeta : (img : ImageKind) -> (roles : List (Nat, SumRole)) -> (mod : UIRModule) ->
                               (tgt : HwTarget) -> (tbl : LayoutTable) ->
                               computeLayoutsForImageWithRoles img roles mod tgt = Right tbl ->
                               (tbl.target = tgt, tbl.image = img)
computeLayoutsForImageMeta ProgramImage _ mod tgt _ eq =
  rewrite sym (rightEq eq) in (Refl, Refl)
computeLayoutsForImageMeta (LibraryImage contract) roles mod tgt tbl eq
  with (classifyAllSumsForImage (LibraryImage contract) roles mod tgt)
  _ | Left _ = absurd eq
  _ | Right (reprMap, rcMap) = rewrite sym (rightEq eq) in (Refl, Refl)

public export
0 computeLayoutsMeta : (img : ImageKind) -> (cfg : OptNotesConfig) -> (mod : UIRModule) ->
                       (tgt : HwTarget) -> (tbl : LayoutTable) -> (notes : List OptNote) ->
                       computeLayoutsWithNotesForImage img cfg mod tgt = Right (tbl, notes) ->
                       (tbl.target = tgt, tbl.image = img)
computeLayoutsMeta img cfg mod tgt tbl notes eq
  with (computeLayoutsForImageWithRoles img [] mod tgt) proof inner
  _ | Left _ = absurd eq
  _ | Right t with (not (optNotesEnabled cfg))
    _ | True  = rewrite sym (rightPairFst eq) in computeLayoutsForImageMeta img [] mod tgt t inner
    _ | False = rewrite sym (rightPairFst eq) in computeLayoutsForImageMeta img [] mod tgt t inner

-- Single transitive reuse-taint authority on final physical graph + exact layout.
public export
data SumUnsizedState = RawSumUnsized | ReusedCtorIds (List Nat)

export
data UnsizedCtors : (0 table : LayoutTable) -> (0 m : UIRModule) -> Type where
  MkUnsizedCtors : (0 owner : LayoutTable) -> List (Nat, SumUnsizedState) -> UnsizedCtors owner m

export
unsizedEntries : UnsizedCtors table m -> List (Nat, SumUnsizedState)
unsizedEntries (MkUnsizedCtors _ entries) = entries

data UnsizedCellST : (0 s : Type) -> Type where
  RawCell : UnsizedCellST s
  ReusedCell : STNatMap s () -> UnsizedCellST s

export
computeUnsizedCtors : (table : LayoutTable) -> (m : UIRModule) -> UnsizedCtors table m
computeUnsizedCtors table m = MkUnsizedCtors table $ runST (\s => do
  unsized <- newSTArray {s} table.sumCount (the (Maybe (UnsizedCellST s)) Nothing)
  depsRef <- newSTRef (the (List (Nat, Maybe Nat, Nat, Nat)) [])
  anyMarkedRef <- newSTRef False
  let findCtorOf : Nat -> Nat -> Maybe CtorLayout
      findCtorOf sid cid = findSum sid table >>= findCtor cid
      markRaw : Nat -> ST s ()
      markRaw sid = whenJustST (sumPosition sid table) (\(Element sl ok) =>
        writeSTArray unsized sl {ok} (Just RawCell) >> writeSTRef anyMarkedRef True)
      markCtor : Nat -> Nat -> ST s ()
      markCtor sid cid = whenJustST (sumPosition sid table) (\(Element sl ok) => do
        case !(readSTArray unsized sl {ok}) of
          Just RawCell => pure ()
          Just (ReusedCell cs) => unlessST !(containsST cs cid) (insertST cs cid () >> writeSTRef anyMarkedRef True)
          Nothing => do
            cs <- newSTNatMap (the Nat 4)
            insertST cs cid ()
            writeSTArray unsized sl {ok} (Just (ReusedCell cs))
            writeSTRef anyMarkedRef True)
  forEachST m.fns (\fg =>
    whenST (any (\nd => nd.op == OpReuse || nd.op == OpAlloc) fg.nodes) $ do
      defs <- definitionTableST fg
      forEachST fg.nodes (\nd => case nd.instr of
        InstReuse sid cid plan =>
          unlessST (keepsTag plan) $ case nd.src of
            tok :: _ => do
              let dstBytes = do
                    cl <- findCtorOf sid cid
                    if ctorIsAtom cl then Nothing else Just (ctorTotalBytes cl)
              orig <- case !(lookupST defs tok) of
                Just (Result rst) => case (rst.instr, rst.src) of
                  (InstReset ReleaseFields, src :: _) => do
                    mSrc <- lookupST defs src
                    pure $ case map defTy mSrc of
                      Just (TSum srcSid) => map (\b => [(srcSid, the (Maybe Nat) Nothing, b)]) (findSum srcSid table >>= (.uniformCellBytes))
                      _ => Nothing
                  (InstReset (TakeFields srcSid srcCid), _) =>
                    pure $ do
                      cl <- findCtorOf srcSid srcCid
                      if ctorIsAtom cl then Nothing else Just [(srcSid, Just srcCid, ctorTotalBytes cl)]
                  _ => pure Nothing
                _ => pure Nothing
              case orig of
                Just srcs@(_ :: _) =>
                  if isJust dstBytes && all (\(_, _, b) => Just b == dstBytes) srcs
                    then forEachST srcs (\(srcSid, mSrcCid, _) =>
                           unlessST (srcSid == sid && mSrcCid == Just cid) (modifySTRef depsRef ((srcSid, mSrcCid, sid, cid) ::)))
                    else markCtor sid cid
                _ => markCtor sid cid
            [] => markCtor sid cid
        InstAlloc _ => case nd.ty of TSum sid => markRaw sid; _ => pure ()
        _ => pure ()))
  whenST !(readSTRef anyMarkedRef) $ do
    deps <- readSTRef depsRef
    offArr <- newSTArray {s} table.sumCount (the Nat 0)
    totalCtors <- foldListST (\off, si => do
      whenJustST (sumPosition si.sumId table) (\(Element sl ok) => writeSTArray offArr sl {ok} off)
      pure (off + length si.ctors)) 0 table.sums
    let findCtorIdx : Nat -> Nat -> List CtorLayout -> Maybe Nat
        findCtorIdx _ _ [] = Nothing
        findCtorIdx i cid (c :: cs) = if c.ctorId == cid then Just i else findCtorIdx (S i) cid cs
        nodeKey : Nat -> Maybe Nat -> ST s (List Nat)
        nodeKey sid mCid = case (sumPosition sid table, findSum sid table) of
          (Just (Element sl ok), Just si) => do
            off <- readSTArray offArr sl {ok}
            pure $ case mCid of
              Nothing  => case length si.ctors of Z => []; S k => map (off +) [0 .. k]
              Just cid => maybe [] (\i => [off + i]) (findCtorIdx 0 cid si.ctors)
          _ => pure []
    adj <- newSTIdTable {s} totalCtors (the (List (Nat, Nat, Nat)) [])
    forEachST deps (\(srcSid, mSrcCid, dstSid, dstCid) => do
      us <- nodeKey srcSid mSrcCid; vs <- nodeKey dstSid (Just dstCid)
      forEachST us (\u => forEachST vs (\v => modifyIdTable adj u ((v, dstSid, dstCid) ::))))
    wlSeeds <- newSTVec 16
    forEachST table.sums (\si => whenJustST (sumPosition si.sumId table) (\(Element sl ok) =>
      case !(readSTArray unsized sl {ok}) of
        Nothing => pure ()
        Just RawCell => nodeKey si.sumId Nothing >>= flip forEachST (\u => ignore (pushSTVec wlSeeds u))
        Just (ReusedCell cs) => forEachST !(toListNatMap cs) (\(cid, _) =>
          nodeKey si.sumId (Just cid) >>= flip forEachST (\u => ignore (pushSTVec wlSeeds u)))))
    seeds <- toListSTVec wlSeeds
    case !(visitOnceCheckedST totalCtors seeds (\u => do
      es <- readIdTableOr adj u []
      forEachST es (\(_, dstSid, dstCid) => markCtor dstSid dstCid)
      pure (map fst es))) of
      Left _  => forEachST table.sums (markRaw . (.sumId))
      Right _ => pure ()
  foldListST (\acc, si => case sumPosition si.sumId table of
    Nothing => pure acc
    Just (Element sl ok) => case !(readSTArray unsized sl {ok}) of
      Nothing => pure acc
      Just RawCell => pure ((si.sumId, RawSumUnsized) :: acc)
      Just (ReusedCell cm) => map (\cs => (si.sumId, ReusedCtorIds (map fst cs)) :: acc) (toListNatMap cm)) [] table.sums)
