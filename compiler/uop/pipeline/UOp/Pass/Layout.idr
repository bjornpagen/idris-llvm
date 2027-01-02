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
import UOp.Pass.Graph
import public UOp.Pass.Layout.Representation
import public UOp.Pass.Layout.Plan
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import UOp.TargetProofs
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

||| A switch tests exactly this value via its tag. The frame verifier
||| may also identify a tag that crossed an activation boundary.
export
switchOnTagST : (UOpId -> ST s (Maybe UOpNode)) ->
                (UOpId -> ST s (Maybe UOpId)) ->
                (RegionId -> ST s (Maybe RegionNode)) ->
                RegionId -> UOpId -> ST s (Maybe (List (Integer, RegionId), RegionId))
switchOnTagST nodeAt tagSubject regionAt pr val = do
  Just parent <- regionAt pr | Nothing => pure Nothing
  Just cand <- nodeAt parent.term | Nothing => pure Nothing
  let (_, [sc], InstSwitch arms defR) = viewNode cand | _ => pure Nothing
  Just x <- (case !(nodeAt sc) of
    Just tagNd => pure $ case viewNode tagNd of
      (_, [x], InstTag) => Just x
      _ => Nothing
    Nothing => tagSubject sc) | Nothing => pure Nothing
  pure (if x == val then Just (arms, defR) else Nothing)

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
    ascend : SS.SortedSet RegionId -> Nat -> RegionId -> ST s (Maybe Nat)
    ascend _ Z _ = pure Nothing
    ascend seen (S k) cur =
      if SS.contains cur seen then pure Nothing else do
        Just rn <- regionAt cur | Nothing => pure Nothing
        let Just pr = rn.parent | Nothing => pure Nothing
        Just (arms, defR) <- switchOnTagST nodeAt tagSubject regionAt pr val
          | Nothing => ascend (SS.insert cur seen) k pr
        Nothing <- pure (armCtor numCtors cur arms defR) | Just cid => pure (Just cid)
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
  Just (ScalarBits w (SDEnum nc)) =>
    let hi = cast nc
    in if hi >= 2 && hi < pow2Width w then Just (w, hi) else Nothing
  Just (ScalarBits w (SDNiche _ _ _ _ hi)) =>
    if hi + 1 < pow2Width w then Just (w, hi + 1) else Nothing
  Just (ScalarBits w (SDEither _ _ _ _ _ totalHi)) =>
    if totalHi < pow2Width w then Just (w, totalHi) else Nothing
  Just (ScalarBits w (SDBitPacked _ bits)) =>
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
isNonNullPtrRepr (HeapCell _ _)                = True
isNonNullPtrRepr (NullablePtr _ _ (PPBoxed u)) = u == 0
isNonNullPtrRepr _                             = False

public export
record PtrPhysicalFacts where
  constructor MkPtrPhysicalFacts
  nonNull    : Bool
  align      : Nat
  derefBytes : Nat

-- Non-recursive conservative alignment for `HeapCell False _`.
singleMinAlign : List CtorLayout -> Maybe (Nat, Nat)
singleMinAlign [] = Nothing
singleMinAlign (c :: cs) =
  let minB = foldl min (ctorTotalBytes c) (map ctorTotalBytes cs)
      minA = foldl (\a, x => min a (alignBytes (ctorAlign x))) (max wordBytes (alignBytes (ctorAlign c))) cs
  in Just (minA, minB)

arrayPointerAlign : LayoutTable -> Ty -> Nat
arrayPointerAlign tbl el = min wordBytes (slotAlign (slotLayout tbl el))

-- Non-recursive conservative pointer alignment for `NullablePtr` direct payload.
nullOptInnerAlign : LayoutTable -> Ty -> Maybe Nat
nullOptInnerAlign _ TBig = Nothing
nullOptInnerAlign tbl (TArray _ el) = Just (arrayPointerAlign tbl el)
nullOptInnerAlign tbl (TLArray _ el) = Just (arrayPointerAlign tbl el)
nullOptInnerAlign tbl (TSum inner) = do
  si <- findSum inner tbl
  case si.repr of
    NullablePtr _ _ _ => Just 0
    HeapCell False _  => map fst (singleMinAlign si.ctors)
    HeapCell True _   => Just wordBytes
    _                 => Nothing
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
      HeapCell False _ => map (\(minA, minB) => MkPtrPhysicalFacts True minA minB) (singleMinAlign si.ctors)
      HeapCell True _ =>
        -- Static atom globals in tagged heap cells are 8-byte `staticHeaderConst` cells; include ALL ctors.
        let minB = case map ctorTotalBytes si.ctors of
                     []        => cellHeaderBytes
                     (b :: bs) => max cellHeaderBytes (foldl min b bs)
        in Just (MkPtrPhysicalFacts True wordBytes minB)
      sr@(NullablePtr _ _ (PPBoxed _)) =>
        Just (MkPtrPhysicalFacts (isNonNullPtrRepr sr) 0 0)
      NullablePtr _ _ (PPDirect _ _ pty) =>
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
      Just Zero                                  => True
      Just (ScalarBits _ _)                      => True
      Just (NullablePtr _ _ (PPDirect _ _ TBig)) => True
      _                                          => False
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

public export
0 allBoolApp : AllBool q xs -> AllBool q ys -> AllBool q (xs ++ ys)
allBoolApp ABNil ys = ys
allBoolApp (ABCons px rs) ys = ABCons px (allBoolApp rs ys)

public export
0 predPtrFirstConcat : AllBool (\ft => p (Builtin.snd ft)) ps ->
                       AllBool (\ft => not (p (Builtin.snd ft))) ss ->
                       PredPtrFirst p (ps ++ ss)
predPtrFirstConcat ABNil           okS = PPFScalars okS
predPtrFirstConcat (ABCons okP rs) okS = PPFPtrCons okP (predPtrFirstConcat rs okS)

public export
record FieldBuckets (0 p : Ty -> Bool) where
  constructor MkFieldBuckets
  ptrs, a8s, a4s, a2s, a1s : List (Nat, Ty)
  0 ptrAll : AllBool (\ft => p (Builtin.snd ft)) ptrs
  0 a8All  : AllBool (\ft => not (p (Builtin.snd ft))) a8s
  0 a4All  : AllBool (\ft => not (p (Builtin.snd ft))) a4s
  0 a2All  : AllBool (\ft => not (p (Builtin.snd ft))) a2s
  0 a1All  : AllBool (\ft => not (p (Builtin.snd ft))) a1s

public export
partitionFields : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> List (Nat, Ty) -> FieldBuckets p
partitionFields _  _ []        = MkFieldBuckets [] [] [] [] [] ABNil ABNil ABNil ABNil ABNil
partitionFields rm p (x :: xs) with (partitionFields rm p xs)
  _ | MkFieldBuckets ps a8 a4 a2 a1 bp b8 b4 b2 b1 with (p (Builtin.snd x)) proof eq
    _ | True  = MkFieldBuckets (x :: ps) a8 a4 a2 a1 (ABCons eq bp) b8 b4 b2 b1
    _ | False =
      let 0 np : (not (p (Builtin.snd x)) = True)
          np = rewrite eq in Refl
      in case (tySizeAlignWithReprs rm (Builtin.snd x)).align of
           A8 => MkFieldBuckets ps (x :: a8) a4 a2 a1 bp (ABCons np b8) b4 b2 b1
           A4 => MkFieldBuckets ps a8 (x :: a4) a2 a1 bp b8 (ABCons np b4) b2 b1
           A2 => MkFieldBuckets ps a8 a4 (x :: a2) a1 bp b8 b4 (ABCons np b2) b1
           A1 => MkFieldBuckets ps a8 a4 a2 (x :: a1) bp b8 b4 b2 (ABCons np b1)

public export
sortFieldsWithReprs : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> List (Nat, Ty) -> List (Nat, Ty)
sortFieldsWithReprs rm p xs = case partitionFields rm p xs of
  MkFieldBuckets ps a8 a4 a2 a1 _ _ _ _ _ => ps ++ a8 ++ a4 ++ a2 ++ a1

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

buildCtorPayload : (Nat -> Maybe SumRepr) -> Nat -> List Ty -> CtorLayout
buildCtorPayload rm cid fs =
  let isPtr = isHeapDmpPtrWithReprs rm
  in case partitionFields rm isPtr (indexFrom 0 fs) of
       MkFieldBuckets ps a8 a4 a2 a1 bp b8 b4 b2 b1 =>
         finish (packFieldsWith rm isPtr 8 A8 (ps ++ (a8 ++ (a4 ++ (a2 ++ a1))))) (length ps)
           (packFieldsWithValid rm isPtr 8 A8 (ps ++ (a8 ++ (a4 ++ (a2 ++ a1)))))
           (packFieldsWithPtrFirst rm isPtr 8 A8 (ps ++ (a8 ++ (a4 ++ (a2 ++ a1))))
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
buildCtorWith _ _ Zero cid fs = MkCtorLayout cid (CRAtomZero fs)
buildCtorWith _ _ (ScalarBits _ (SDEnum _)) cid fs = MkCtorLayout cid (CRAtomNiched fs)
buildCtorWith _ _ (ScalarBits _ (SDNiche a _ _ _ _)) cid fs = MkCtorLayout cid (if cid == a then CRAtomNiched fs else CRInline fs)
buildCtorWith _ _ (ScalarBits _ _) cid fs = MkCtorLayout cid (CRInline fs)
buildCtorWith _ _ (InlineUnion (UTOption a _) _ _) cid fs = MkCtorLayout cid (if cid == a then CRAtomNiched fs else CRInline fs)
buildCtorWith _ _ (InlineUnion _ _ _) cid fs = MkCtorLayout cid (CRInline fs)
buildCtorWith z rm (NullablePtr _ _ (PPBoxed _)) cid fs =
  if ctorAllZero z fs then MkCtorLayout cid (CRAtomNiched fs) else buildCtorPayload rm cid fs
buildCtorWith _ _ (NullablePtr a _ (PPDirect _ _ _)) cid fs = MkCtorLayout cid (if cid == a then CRAtomNiched fs else CRInline fs)
buildCtorWith z rm (HeapCell _ _) cid fs =
  if ctorAllZero z fs then MkCtorLayout cid (CRAtomHeader fs) else buildCtorPayload rm cid fs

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

-- All edges of a closed result convention already agree on the logical
-- field numbers. Keep those instructions and the same product type. Only
-- the representation of the one private sum changes, across every edge.
record ResultUses where
  constructor Uses
  outputs, inputs, blocked : SS.SortedSet Nat

-- Keep the candidate and root indices outside the edge walk. A local
-- predicate closing over their construction can rebuild them for every use.
resultEdges : SS.SortedSet Nat -> SS.SortedSet Nat -> SS.SortedSet (FnId,Nat) ->
              SS.SortedSet FnId -> ResultUses -> FnGraph -> ResultUses
resultEdges candidates scalars exclusive roots u f =
  let args = concatMap (.args) f.regions
      ext = SS.contains f.fnId roots || isGpuKernelFn f
      seed = foldl (\acc,a => embed ext acc a.argTy)
                (foldl (\acc,n => embed False acc n.ty) (embed ext u f.retTy) f.nodes) args
  in if possible f.retTy || anyList (possible . (.argTy)) args || anyList (possible . (.ty)) f.nodes
        then inspect ext f
               (foldl (\acc,n => foldl (\m,x => SM.insertWith (++) x [n] m) acc n.src) SM.empty f.nodes) seed
        else seed
  where
    possible : Ty -> Bool
    possible (TSum sid) = SS.contains sid candidates
    possible _ = False

    embed : Bool -> ResultUses -> Ty -> ResultUses
    embed _ acc (TSum _) = acc
    -- A private reference stores the whole value according to its slot
    -- layout. A scalar payload has no child credit to borrow or release.
    embed False acc (TIORef (TSum i)) =
      if SS.contains i scalars then acc else {blocked $= SS.insert i} acc
    embed _ acc t = { blocked $= \xs => foldl (flip SS.insert) xs (collectSumIds t []) } acc

    inspect : Bool -> FnGraph -> SM.SortedMap UOpId (List UOpNode) -> ResultUses -> ResultUses
    inspect ext f refs init =
      let users = \u => fromMaybe [] (SM.lookup u refs)
          -- A single textual use in a descendant loop may consume the
          -- same shell repeatedly. Require every edge to stay within
          -- the straight-line region producing or receiving that shell.
          field : RegionId -> Nat -> UOpNode -> Bool
          field home i n = case n.instr of
            InstField j 0 _ => home == n.home && i == j
            _ => False
          -- The checked one-operand allocation and two-operand store
          -- take the product itself, in the reference's own representation.
          stored : RegionId -> Nat -> List UOpNode -> Bool
          stored home i [n] = home == n.home && SS.contains i scalars &&
            case (n.instr, n.src) of
              (InstAlloc AllocIORef, [_]) => True
              (InstStore, [_,_]) => True
              _ => False
          stored _ _ _ = False
          receives : RegionId -> Nat -> List UOpNode -> Bool
          receives home i [] = False
          receives home i [n] = field home i n || stored home i [n] || (home == n.home && isJust (directCall n))
          receives home i ns = all (field home i) ns
          -- A load shares the value with its slot. Unboxing must never
          -- discharge a promise to supply an exclusive argument.
          shares : Nat -> UOpNode -> Bool
          shares i n = case directCall n of
            Just call => SS.contains (call.callee,i) exclusive
            Nothing => False
          arg : Bool -> ResultUses -> BlockArg -> ResultUses
          arg root acc a = case a.argTy of
            TSum i => let uses = users a.argId in
                      if root && not ext && (all (field f.root i) uses || stored f.root i uses)
                      then acc else {blocked $= SS.insert i} acc
            _ => acc
          ret : ResultUses -> UOpNode -> ResultUses
          ret acc n = case n.ty of
            TSum i => case (n.instr,users n.nodeId) of
              (InstCon _ 0 FreshCell,[out]) =>
                if not ext && n.home == out.home && out.op == OpReturn then {outputs $= SS.insert i} acc
                else {blocked $= SS.insert i} acc
              (InstCall _ _,ns) => if receives n.home i ns then {inputs $= SS.insert i} acc
                                   else {blocked $= SS.insert i} acc
              (InstLoad,ns) => if SS.contains i scalars && length n.src == 1 &&
                                  receives n.home i ns && not (anyList (shares i) ns)
                                 then acc else {blocked $= SS.insert i} acc
              _ => {blocked $= SS.insert i} acc
            _ => acc
          seed = case f.retTy of
            TSum i => if ext then {blocked $= SS.insert i} init else init
            _ => init
      in foldl ret (foldl (\acc,r => foldl (arg (r.rgnId == f.root)) acc r.args) seed f.regions) f.nodes

privateProducts : UIRModule -> SS.SortedSet Nat
privateProducts m =
  let constructors : (Nat, List (List Ty)) -> Maybe Nat
      constructors (sid,[a :: b :: rest]) =
        if all (not . isStrictlyLinearTy) (a :: b :: rest) then Just sid else Nothing
      constructors _ = Nothing
      ports = concatMap (\f => map (\i => (f.fnId,i)) (mapMaybe uniqueSumId (fromMaybe [] f.rootArgs))) m.fns
      unique = SS.fromList (map snd ports)
      plausible = SS.intersection unique (SS.fromList (mapMaybe constructors m.sums))
      nested = concatMap (\(_,cs) => concatMap (\fs => collectSumIdsList fs []) cs) m.sums
      ids = foldl (flip SS.delete) plausible nested
  in if null (Prelude.toList ids) then SS.empty else
       let scalars = SS.fromList (mapMaybe (\(i,cs) => case cs of
             [fields] => if SS.contains i ids && all isPrimScalarTy fields then Just i else Nothing
             _ => Nothing) m.sums)
           seen = foldl (resultEdges ids scalars (SS.fromList ports) (SS.fromList (forget m.roots))) (Uses SS.empty SS.empty SS.empty) m.fns
       in SS.difference (SS.intersection ids (SS.intersection seen.outputs seen.inputs)) seen.blocked

collectPinnedInlineSums : SS.SortedSet Nat -> UIRModule -> SM.SortedMap Nat ()
collectPinnedInlineSums closed mod = runST (\s => do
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
        whenST (a.argMode == Unique) (case a.argTy of
          TSum i => unlessST (SS.contains i closed) (pin i)
          _ => pinTy a.argTy)))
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
  ScalarBits w _ => Just (widthLlvmKey w)
  NullablePtr _ _ (PPDirect _ _ pty) => Just (if pty == TBig then 11 else 1)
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
wasmWireLegalRepr Zero = True
wasmWireLegalRepr (ScalarBits _ (SDEnum _)) = True
wasmWireLegalRepr (HeapCell _ _) = True
wasmWireLegalRepr (NullablePtr _ lim (PPBoxed u)) = u == lim
wasmWireLegalRepr _ = False

forceFallibleIds : List (Nat, SumRole) -> SM.SortedMap Nat ()
forceFallibleIds = foldl (\m, (sid, role) => case role of
  RoleFallible _ _ => SM.insert sid () m
  RoleNominal _    => m) SM.empty

record LayoutCand where
  constructor MkLayoutCand
  repr    : SumRepr
  leaves  : Nat
  needsRC : Bool
  cost    : (Nat, Nat, Nat, Nat, Nat)  -- (hasHeapCell, managedLeaves, byteSize, alignBytes, tagCost)

pickMinCand : LayoutCand -> List LayoutCand -> LayoutCand
pickMinCand best [] = best
pickMinCand best (c :: cs) = pickMinCand (if c.cost < best.cost then c else best) cs

data SelectMode = CoarseOnly | FullInline HwTarget | CyclicNullPtr Nat (Nat -> Maybe SumRepr)

scalarCand : Width -> ScalarDesc -> Nat -> LayoutCand
scalarCand w desc tagCost =
  let sa = widthSizeAlign w
  in MkLayoutCand (ScalarBits w desc) 1 False (0, 0, sa.byteSize, alignBytes sa.align, tagCost)

ptrCand : Nat -> Nat -> PtrPayload -> Nat -> Nat -> LayoutCand
ptrCand atom lim pay heap tagCost =
  MkLayoutCand (NullablePtr atom lim pay) 1 True (heap, 1, wordBytes, wordBytes, tagCost)

-- Exhaustive 5-family candidate enumeration + lexicographic argmin over
-- (hasHeapCell, managedLeaves, byteSize, alignBytes, tagCost).
selectBestRepr : SelectMode -> (forceTagged : Bool) -> (wasmWire : Bool) ->
                 (Nat -> Bool) -> (Nat -> Maybe SumRepr) -> (Nat -> Nat) -> (Nat -> Bool) ->
                 List (List Ty) -> LayoutCand
selectBestRepr mode forceTagged wasmWire z rm lm rcm cs =
  let (payloadCtors, atomCtors, solePayload) = countCtors z 0 cs
      tagged = MkLayoutCand (HeapCell True (length cs)) 1 True (1, 1, wordBytes, wordBytes, 3)
      fallback = case (forceTagged, cs) of
        (False, [_]) => MkLayoutCand (HeapCell False 1) 1 True (1, 1, wordBytes, wordBytes, 0)
        _            => tagged
      zeroC = case cs of
        []   => [MkLayoutCand Zero 0 False (0, 0, 0, 1, 0)]
        [fs] => if ctorAllZero z fs then [MkLayoutCand Zero 0 False (0, 0, 0, 1, 0)] else []
        _    => []
      enumC = case (cs, payloadCtors == 0, decLTE 2 atomCtors, decLTE atomCtors scalarEnumLimit) of
        (_ :: _ :: _, True, EYes p2, EYes pMax) =>
          [scalarCand (enumWidth atomCtors) (SDEnum atomCtors {nonTrivial = p2} {fitsGuardPage = pMax}) 0]
        _ => []
      boxedC = case (cs, payloadCtors == 1, decLTE 1 atomCtors, decLTE atomCtors 256) of
        (_ :: _ :: _, True, EYes _, EYes _) =>
          [ptrCand (if solePayload == 0 then 1 else 0) (atomLimit solePayload atomCtors) (PPBoxed solePayload) 1 1]
        _ => []
      cands = concat [zeroC, enumC, inlineScalarCands, unionCands, boxedC, directPtrCands, [fallback]]
  in pickMinCand fallback (filter isLegal cands)
  where
    nonZero : List Ty -> List (Nat, Ty)
    nonZero = filter (not . isZeroWordTy z . snd) . indexFrom 0

    optSplit : Maybe (Nat, Nat, List (Nat, Ty))
    optSplit = case cs of
      [fs0, fs1] => case (ctorAllZero z fs0, ctorAllZero z fs1) of
        (True, False) => Just (0, 1, nonZero fs1)
        (False, True) => Just (1, 0, nonZero fs0)
        _             => Nothing
      _ => Nothing

    eithSplit : Maybe (Nat, Ty, Nat, Ty)
    eithSplit = case cs of
      [fs0, fs1] => case (ctorAllZero z fs0, ctorAllZero z fs1, nonZero fs0, nonZero fs1) of
        (False, False, [(i0, t0)], [(i1, t1)]) => Just (i0, t0, i1, t1)
        _ => Nothing
      _ => Nothing

    isHeap : SumRepr -> Bool
    isHeap (HeapCell _ _) = True
    isHeap _              = False

    isLegal : LayoutCand -> Bool
    isLegal c =
      (not forceTagged || (case c.repr of HeapCell True _ => True; _ => False)) &&
      (not wasmWire || wasmWireLegalRepr c.repr) &&
      case (mode, c.repr) of
        (FullInline tgt, InlineUnion _ _ sa) => c.leaves <= hwResultLeaves tgt && sa.byteSize <= 32
        _ => True

    mlOf : Ty -> Nat
    mlOf t = if managedTyWith (Just . rcm) t then tyLeafCount lm z t else 0

    inlineScalarCands : List LayoutCand
    inlineScalarCands = case mode of
      FullInline _ =>
        let packed = maybe [] (\x => [x]) $ do
              [fs] <- pure cs | _ => Nothing
              let rawNz = nonZero fs
              guard (length rawNz >= 2 && length rawNz <= 8 && allList (inlineFieldOk z . snd) rawNz)
              (ps, totB) <- packBitFields rm 0 rawNz
              pw <- widthForBits totB
              pure (scalarCand pw (SDBitPacked ps totB) 1)
            niche = maybe [] (\x => [x]) $ do
              (atomC, payC, [(idx, pty)]) <- optSplit | _ => Nothing
              guard (inlineFieldOk z pty)
              (nw, hi) <- scalarRangeOf rm pty
              pure (scalarCand nw (SDNiche atomC payC idx pty hi) 0)
            eith = maybe [] (\x => [x]) $ do
              (i0, t0, i1, t1) <- eithSplit
              guard (inlineFieldOk z t0 && inlineFieldOk z t1)
              (_, hi0) <- scalarRangeOf rm t0
              (_, hi1) <- scalarRangeOf rm t1
              BCWord pw <- pure (byteClassForBound (hi0 + hi1)) | BCBig => Nothing
              pure (scalarCand pw (SDEither t0 i0 hi0 t1 i1 (hi0 + hi1)) 1)
        in packed ++ niche ++ eith
      _ => []

    aggCand : List Ty -> List (Nat, Ty) -> Nat -> (SizeAlign -> SumRepr) -> List LayoutCand
    aggCand tag slots tagCost mkRepr =
      let tys = map snd slots
          w = length tag + length tys
      in if w >= 2 && w <= 4 && allList (inlineFieldOk z) tys then
           let sa = tySizeAlignWithReprs rm (TProd (tag ++ tys))
               leaves = foldl (\n, t => n + tyLeafCount lm z t) (length tag) tys
               ml = foldl (\n, t => n + mlOf t) 0 tys
           in [MkLayoutCand (mkRepr sa) leaves (anyList (managedTyWith (Just . rcm)) tys)
                            (0, ml, sa.byteSize, alignBytes sa.align, tagCost)]
         else []

    unionCands : List LayoutCand
    unionCands = case mode of
      FullInline _ =>
        let prod = case cs of
              [fs] => case sortFieldsWithReprs rm (const False) (nonZero fs) of
                [(idx, ty)] =>
                  if not (inlineFieldOk z ty) then [] else
                  let fsa = tySizeAlignWithReprs rm ty
                  in [MkLayoutCand (InlineUnion UTNone [(idx, ty)] fsa) (tyLeafCount lm z ty)
                                   (managedTyWith (Just . rcm) ty)
                                   (0, mlOf ty, fsa.byteSize, alignBytes fsa.align, 0)]
                nz => aggCand [] nz 0 (InlineUnion UTNone nz)
              _ => []
            opt = case optSplit of
              Just (atomC, payC, nz) =>
                let MkFieldBuckets _ a8 a4 a2 a1 _ _ _ _ _ = partitionFields rm (const False) nz
                    ordNz = a1 ++ a2 ++ a4 ++ a8
                in aggCand [TBool] ordNz 2 (InlineUnion (UTOption atomC payC) ordNz)
              Nothing => []
            eith = case eithSplit of
              Just (i0, t0, i1, t1) =>
                if not (inlineFieldOk z t0 && inlineFieldOk z t1) then [] else
                let k0 = scalarLlvmKey rm t0
                    k1 = scalarLlvmKey rm t1
                    rc = managedTyWith (Just . rcm) t0 || managedTyWith (Just . rcm) t1
                    mk = \sh, sa, l, ml => MkLayoutCand (InlineUnion (UTEither sh) [(i0, t0), (i1, t1)] sa) l rc
                                                        (0, ml, sa.byteSize, alignBytes sa.align, 2)
                    shared = if isJust k0 && k0 == k1
                               then [mk True (tySizeAlignWithReprs rm (TProd [TBool, t0]))
                                             (1 + max (tyLeafCount lm z t0) (tyLeafCount lm z t1))
                                             (max (mlOf t0) (mlOf t1))]
                               else []
                    disj = [mk False (tySizeAlignWithReprs rm (TProd [TBool, t0, t1]))
                                      (1 + tyLeafCount lm z t0 + tyLeafCount lm z t1)
                                      (mlOf t0 + mlOf t1)]
                in shared ++ disj
              Nothing => []
        in prod ++ opt ++ eith
      _ => []

    directPtrCands : List LayoutCand
    directPtrCands = case mode of
      FullInline _ => maybe [] (\x => [x]) $ do
        (atomC, payC, [(idx, pty)]) <- optSplit | _ => Nothing
        guard (isNonNullPtrTy rm pty)
        pure (ptrCand atomC 0 (PPDirect payC idx pty) 0 0)
      CyclicNullPtr sid coarseFn => maybe [] (\x => [x]) $ do
        (atomC, payC, [(idx, TSum inner)]) <- optSplit | _ => Nothing
        guard (inner /= sid && maybe False isHeap (coarseFn inner))
        pure (ptrCand atomC 0 (PPDirect payC idx (TSum inner)) 0 0)
      CoarseOnly => []

classifyOrderedST : UIRModule -> HwTarget ->
                    STVec s (Nat, List (List Ty)) -> STIdTable Nat s (List Nat) ->
                    List (List Nat) -> SM.SortedMap Nat () -> SM.SortedMap Nat () -> SM.SortedMap Nat () ->
                    ST s (SM.SortedMap Nat SumRepr, SM.SortedMap Nat Bool)
classifyOrderedST _ tgt arr adj comps pinned wasmPinned forceTagged = do
  let zero : SM.SortedMap Nat SumRepr -> Nat -> Bool
      zero rs sid = SM.lookup sid rs == Just Zero
  coarse <- foldListST (\rs => foldListST (\seen, i => do
    Just (sid, cs) <- readSTVec arr i | Nothing => pure seen
    let isForced = isJust (SM.lookup sid forceTagged)
        isWasm   = isJust (SM.lookup sid wasmPinned)
        cand = selectBestRepr CoarseOnly isForced isWasm (zero seen) (const Nothing) (const 1) (const False) cs
    pure (SM.insert sid cand.repr seen)) rs) SM.empty comps
  ifST (null comps) (pure (coarse, map sumHasHeapCell coarse)) $ do
    let isZero = zero coarse
    chosen <- newSTRef {s} (the (SM.SortedMap Nat LayoutCand) SM.empty)
    let choose : Nat -> LayoutCand -> ST s ()
        choose sid c = modifySTRef chosen (SM.insert sid c)
    forEachST comps (\comp => case comp of
      [i] => do
        deps <- readIdTableOr adj i []
        Just (sid, cs) <- readSTVec arr i | Nothing => pure ()
        let isForced = isJust (SM.lookup sid forceTagged)
            isWasm   = isJust (SM.lookup sid wasmPinned)
            isPinned = elem i deps || isJust (SM.lookup sid pinned) || isWasm || isForced
            mode = if isPinned then CoarseOnly else FullInline tgt
        sums <- readSTRef chosen
        let lookupR  = \k => map (.repr) (SM.lookup k sums) <|> SM.lookup k coarse
            lookupL  = \k => maybe 1 (.leaves) (SM.lookup k sums)
            lookupRC = \k => maybe True (.needsRC) (SM.lookup k sums)
        choose sid (selectBestRepr mode isForced isWasm isZero lookupR lookupL lookupRC cs)
      _ => forEachST comp (\i => do
        Just (sid, cs) <- readSTVec arr i | Nothing => pure ()
        let isForced = isJust (SM.lookup sid forceTagged)
            isWasm   = isJust (SM.lookup sid wasmPinned)
            isPinned = isJust (SM.lookup sid pinned) || isWasm || isForced
            mode = if isPinned then CoarseOnly else CyclicNullPtr sid (\k => SM.lookup k coarse)
        choose sid (selectBestRepr mode isForced isWasm isZero (\k => SM.lookup k coarse) (const 1) (const True) cs)))
    sums <- readSTRef chosen
    pure (map (.repr) sums, map (.needsRC) sums)

classifyProgramSums : UIRModule -> HwTarget -> (SM.SortedMap Nat SumRepr, SM.SortedMap Nat Bool)
classifyProgramSums mod tgt = runST (\s => do
  (_, arr, adj, _, comps) <- orderedSumsST {s} mod.sums (concatMap (\fs => reverse (collectSumIdsList fs [])))
  classifyOrderedST mod tgt arr adj comps (collectPinnedInlineSums (if hwResultLeaves tgt > 1 then privateProducts mod else SS.empty) mod) SM.empty SM.empty)

classifyAllSumsForImage : ImageKind -> List (Nat, SumRole) -> UIRModule -> HwTarget ->
                          Either WasmRootClosureError (SM.SortedMap Nat SumRepr, SM.SortedMap Nat Bool)
classifyAllSumsForImage ProgramImage _ mod tgt = Right (classifyProgramSums mod tgt)
classifyAllSumsForImage (LibraryImage contract) roles mod tgt = runST (\s => do
  (slots, arr, adj, missing, comps) <- orderedSumsST {s} mod.sums (concatMap (\fs => reverse (collectSumIdsList fs [])))
  let basePinned = collectPinnedInlineSums SS.empty mod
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
      isZero = \sid => reprLookup sid == Just Zero
      initMax = \sr => if sumHasHeapCell sr then MkMaxAligned cellHeaderBytes eightAligned8
                       else MkMaxAligned 0 zeroAligned8
  in map (\(sid, cs) =>
    let sr = fromMaybe (HeapCell True (length cs)) (reprLookup sid)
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
          Zero => Just (OptApplied (AppLayoutUnboxed UnboxZeroWord))
          ScalarBits _ (SDEnum n) => Just (OptApplied (AppLayoutUnboxed (UnboxPureEnum n)))
          ScalarBits w (SDNiche _ _ _ _ _) => Just (OptApplied (AppLayoutUnboxed (UnboxInlineOption 1 (widthSizeAlign w).byteSize)))
          ScalarBits w (SDEither _ _ _ _ _ _) => Just (OptApplied (AppLayoutUnboxed (UnboxInlineEither (widthSizeAlign w).byteSize)))
          ScalarBits w (SDBitPacked s _) => Just (OptApplied (AppLayoutUnboxed (UnboxInlineProd (length s) (widthSizeAlign w).byteSize)))
          InlineUnion UTNone s sa => Just (OptApplied (AppLayoutUnboxed (UnboxInlineProd (length s) sa.byteSize)))
          InlineUnion (UTOption _ _) s sa => Just (OptApplied (AppLayoutUnboxed (UnboxInlineOption (length s) sa.byteSize)))
          InlineUnion (UTEither _) _ sa => Just (OptApplied (AppLayoutUnboxed (UnboxInlineEither sa.byteSize)))
          NullablePtr _ _ (PPDirect _ _ _) => Just (OptApplied (AppLayoutUnboxed UnboxNullPtrOption))
          NullablePtr _ _ (PPBoxed _) => Nothing
          HeapCell _ _ => Nothing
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
  rows <- newSTArray {s} table.sumCount (the (Maybe (UnsizedCellST s), Maybe (Nat, KeyIndex Nat)) (Nothing, Nothing))
  depsRef <- newSTRef (the (List (Nat, Maybe Nat, Nat, Nat)) [])
  anyMarkedRef <- newSTRef False
  let size : Nat -> Nat -> Maybe Nat
      size sid cid = do
        cl <- findSum sid table >>= findCtor cid
        guard (not (ctorIsAtom cl))
        pure (ctorTotalBytes cl)
      markRaw : Nat -> ST s ()
      markRaw sid = whenJustST (sumPosition sid table) (\(Element sl ok) =>
        writeSTArray rows sl {ok} (Just RawCell, Nothing) >> writeSTRef anyMarkedRef True)
      markCtor : Nat -> Nat -> ST s ()
      markCtor sid cid = whenJustST (sumPosition sid table) (\(Element sl ok) => do
        (status, index) <- readSTArray rows sl {ok}
        case status of
          Just RawCell => pure ()
          Just (ReusedCell cs) => unlessST !(containsST cs cid) (insertST cs cid () >> writeSTRef anyMarkedRef True)
          Nothing => do
            cs <- newSTNatMap (the Nat 4)
            insertST cs cid ()
            writeSTArray rows sl {ok} (Just (ReusedCell cs), index)
            writeSTRef anyMarkedRef True)
  forEachST m.fns (\fg => do
    uses <- foldListST (\acc, nd => case nd.instr of
      InstReuse sid cid plan => pure $ if keepsTag plan then acc else (sid, cid, nd.src) :: acc
      InstAlloc _ => case nd.ty of
        TSum sid => markRaw sid >> pure acc
        _ => pure acc
      _ => pure acc) [] fg.nodes
    unlessST (null uses) $ do
      defs <- definitionTableST fg
      let origin : UOpId -> ST s (Maybe (Nat, Maybe Nat, Nat))
          origin tok = do
            Just (Result rst) <- lookupST defs tok | _ => pure Nothing
            case viewNode rst of
              (_, x :: _, InstReset ReleaseFields) => do
                Just d <- lookupST defs x | _ => pure Nothing
                let TSum sid = defTy d | _ => pure Nothing
                pure (map (\b => (sid, Nothing, b)) (findSum sid table >>= (.uniformCellBytes)))
              (_, _, InstReset (TakeFields sid cid)) => pure (map (\b => (sid, Just cid, b)) (size sid cid))
              _ => pure Nothing
      forEachST uses (\(sid, cid, args) => do
        let tok :: _ = args | _ => markCtor sid cid
        Just (srcSid, tag, bytes) <- origin tok | Nothing => markCtor sid cid
        True <- pure (size sid cid == Just bytes) | False => markCtor sid cid
        unlessST (srcSid == sid && tag == Just cid) (modifySTRef depsRef ((srcSid, tag, sid, cid) ::))))
  whenST !(readSTRef anyMarkedRef) $ do
    deps <- readSTRef depsRef
    -- A uniform reset observes the first tainted tag of its sum.
    extent <- foldListST (\off, (sid, tag, _, _) => do
      Just _ <- pure tag | Nothing => pure off
      Just (Element sl ok) <- pure (sumPosition sid table) | Nothing => pure off
      (status, Nothing) <- readSTArray rows sl {ok} | _ => pure off
      Just si <- pure (findSum sid table) | Nothing => pure off
      writeSTArray rows sl {ok} (status, Just (off, ranks CtorLayout.ctorId si.ctors))
      pure (off + length si.ctors)) table.sumCount deps
    let node : Nat -> Maybe Nat -> ST s (Maybe Nat)
        node sid Nothing = pure (sumSlot sid table)
        node sid (Just cid) = do
          Just (Element sl ok) <- pure (sumPosition sid table) | Nothing => pure Nothing
          (_, Just (off, idx)) <- readSTArray rows sl {ok} | _ => pure Nothing
          pure (map (off +) (lookupKey cid idx))
    adj <- newSTIdTable {s} extent (the (List (Nat, Nat)) [])
    forEachST deps (\(srcSid, tag, sid, cid) => do
      Just u <- node srcSid tag | Nothing => pure ()
      modifyIdTable adj u ((sid, cid) ::))
    wlSeeds <- newSTVec 16
    forEachST table.sums (\si => whenJustST (sumPosition si.sumId table) (\(Element sl ok) => do
      (Just bad, _) <- readSTArray rows sl {ok} | _ => pure ()
      ignore (pushSTVec wlSeeds sl)
      tags <- case bad of RawCell => pure (map ctorId si.ctors); ReusedCell cs => map (map fst) (toListNatMap cs)
      forEachST tags (\cid => whenJustST !(node si.sumId (Just cid)) (\v => ignore (pushSTVec wlSeeds v)))))
    seeds <- toListSTVec wlSeeds
    case !(visitOnceCheckedST extent seeds (\u => do
      es <- readIdTableOr adj u []
      foldListST (\stack, (sid, cid) => do
        markCtor sid cid
        let rest = maybe stack (:: stack) (sumSlot sid table)
        pure (maybe rest (:: rest) !(node sid (Just cid)))) [] es)) of
      Left _  => forEachST table.sums (markRaw . (.sumId))
      Right _ => pure ()
  foldListST (\acc, si => case sumPosition si.sumId table of
    Nothing => pure acc
    Just (Element sl ok) => case fst !(readSTArray rows sl {ok}) of
      Nothing => pure acc
      Just RawCell => pure ((si.sumId, RawSumUnsized) :: acc)
      Just (ReusedCell cm) => map (\cs => (si.sumId, ReusedCtorIds (map fst cs)) :: acc) (toListNatMap cm)) [] table.sums)
