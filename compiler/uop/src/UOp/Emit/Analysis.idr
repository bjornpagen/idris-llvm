-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Read-only backend analyses over canonical UIRM graphs: two-pass proof-carrying
||| target-aware physical ADT layouts (zero-word, pure-enum, 256-niche pointer sums,
||| Apple Silicon DMP pointer-first ordering) and GPU kernel admissibility/extraction.
module UOp.Emit.Analysis

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Rangeify
import UOp.Pass.TailLoop
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- Two-pass target-aware physical ADT layout (reuses UOp.Pass.Layout proof types)

public export
sumReprIsUnboxed : SumRepr -> Bool
sumReprIsUnboxed SLZeroWord     = True
sumReprIsUnboxed (SLPureEnum _) = True
sumReprIsUnboxed _              = False

public export
sumIsUnboxed : SumLayoutInfo -> Bool
sumIsUnboxed si = sumReprIsUnboxed si.repr

public export
sumReprSizeAlign : SumRepr -> SizeAlign
sumReprSizeAlign SLZeroWord     = MkSizeAlign 0 A1
sumReprSizeAlign (SLPureEnum n) = if n <= 256 then MkSizeAlign 1 A1 else MkSizeAlign 2 A2
sumReprSizeAlign _              = MkSizeAlign wordBytes A8

mutual
  public export
  tySizeAlignWithReprs : NatMap SumRepr -> Ty -> SizeAlign
  tySizeAlignWithReprs rm (TProd elems) = prodSizeAlignWithReprs rm elems 0 A1
  tySizeAlignWithReprs rm (TSum sid) =
    case nmLookup sid rm of
      Just sr => sumReprSizeAlign sr
      Nothing => MkSizeAlign wordBytes A8
  tySizeAlignWithReprs _ t = scalarSizeAlign t

  prodSizeAlignWithReprs : NatMap SumRepr -> List Ty -> Nat -> Align -> SizeAlign
  prodSizeAlignWithReprs _  []        off maxAl = MkSizeAlign (alignUp off maxAl) maxAl
  prodSizeAlignWithReprs rm (t :: ts) off maxAl =
    case tySizeAlignWithReprs rm t of
      MkSizeAlign bsz al =>
        prodSizeAlignWithReprs rm ts (alignUp off al + bsz) (maxAlign maxAl al)

mutual
  ||| Table-aware size and alignment matching `LayoutTable::tySize` / `tyAlign` in C++.
  public export
  layoutTySizeAlign : LayoutTable -> Ty -> SizeAlign
  layoutTySizeAlign tbl (TProd elems) = layoutProdSizeAlign tbl elems 0 A1
  layoutTySizeAlign tbl (TSum sid) =
    case findSum sid tbl of
      Just si => sumReprSizeAlign si.repr
      Nothing => MkSizeAlign wordBytes A8
  layoutTySizeAlign _ t = scalarSizeAlign t

  layoutProdSizeAlign : LayoutTable -> List Ty -> Nat -> Align -> SizeAlign
  layoutProdSizeAlign _   []        off maxAl = MkSizeAlign (alignUp off maxAl) maxAl
  layoutProdSizeAlign tbl (t :: ts) off maxAl =
    case layoutTySizeAlign tbl t of
      MkSizeAlign bsz al =>
        layoutProdSizeAlign tbl ts (alignUp off al + bsz) (maxAlign maxAl al)

public export
layoutTySize : LayoutTable -> Ty -> Nat
layoutTySize tbl t = (layoutTySizeAlign tbl t).byteSize

public export
layoutTyAlign : LayoutTable -> Ty -> Align
layoutTyAlign tbl t = (layoutTySizeAlign tbl t).align

public export
isHeapDmpPtrWithReprs : NatMap SumRepr -> Ty -> Bool
isHeapDmpPtrWithReprs rm t =
  if not (isDmpPtrTy t) then False
  else case t of
    TSum sid =>
      case nmLookup sid rm of
        Just sr => not (sumReprIsUnboxed sr)
        Nothing => True
    _ => True

public export
isHeapDmpPtrWith : LayoutTable -> Ty -> Bool
isHeapDmpPtrWith tbl t =
  if not (isDmpPtrTy t) then False
  else case t of
    TSum sid =>
      case findSum sid tbl of
        Just si => not (sumIsUnboxed si)
        Nothing => True
    _ => True

||| Niche integer value assigned to atom constructor `ctorId` in a `Niched` sum.
public export
nicheValueForAtom : SumLayoutInfo -> Nat -> Maybe Nat
nicheValueForAtom si ctorId =
  let firstN = case si.repr of
                 SLPtrNiche _ f _ => f
                 _                => 0
  in go firstN si.ctors
  where
    go : Nat -> List CtorLayout -> Maybe Nat
    go _    []        = Nothing
    go rank (cl :: cs) =
      if ctorIsAtom cl
        then if cl.ctorId == ctorId then Just rank else go (S rank) cs
        else go rank cs

-- Generalized DMP pointer-first ordering and packing proofs over two-pass `isPtr`

data PredPtrFirst : (Ty -> Bool) -> List (Nat, Ty) -> Type where
  PPFScalars : AllBool (\ft => not (p (Builtin.snd ft))) xs -> PredPtrFirst p xs
  PPFPtrCons : p (Builtin.snd x) = True -> PredPtrFirst p xs -> PredPtrFirst p (x :: xs)

predPtrFields : (Ty -> Bool) -> List (Nat, Ty) -> List (Nat, Ty)
predPtrFields _ [] = []
predPtrFields p ((i, t) :: rest) =
  if p t then (i, t) :: predPtrFields p rest else predPtrFields p rest

predScalarsWithAlign : NatMap SumRepr -> (Ty -> Bool) -> Align -> List (Nat, Ty) -> List (Nat, Ty)
predScalarsWithAlign _  _ _ [] = []
predScalarsWithAlign rm p a ((i, t) :: rest) =
  if not (p t) && (tySizeAlignWithReprs rm t).align == a
    then (i, t) :: predScalarsWithAlign rm p a rest
    else predScalarsWithAlign rm p a rest

sortFieldsWithReprs : NatMap SumRepr -> (Ty -> Bool) -> List (Nat, Ty) -> List (Nat, Ty)
sortFieldsWithReprs rm p xs =
     predPtrFields p xs
  ++ predScalarsWithAlign rm p A8 xs
  ++ predScalarsWithAlign rm p A4 xs
  ++ predScalarsWithAlign rm p A2 xs
  ++ predScalarsWithAlign rm p A1 xs

allBoolApp : AllBool q xs -> AllBool q ys -> AllBool q (xs ++ ys)
allBoolApp ABNil         qy = qy
allBoolApp (ABCons px r) qy = ABCons px (allBoolApp r qy)

predPtrsSound : (p : Ty -> Bool) -> (xs : List (Nat, Ty)) ->
                AllBool (\ft => p (Builtin.snd ft)) (predPtrFields p xs)
predPtrsSound _ [] = ABNil
predPtrsSound p ((_, t) :: rest) with (p t) proof pt
  _ | True  = ABCons pt (predPtrsSound p rest)
  _ | False = predPtrsSound p rest

predScalarsNotPtr : (rm : NatMap SumRepr) -> (p : Ty -> Bool) -> (a : Align) -> (xs : List (Nat, Ty)) ->
                    AllBool (\ft => not (p (Builtin.snd ft))) (predScalarsWithAlign rm p a xs)
predScalarsNotPtr _ _ _ [] = ABNil
predScalarsNotPtr rm p a ((_, t) :: rest) with (p t) proof pt
  _ | True  = predScalarsNotPtr rm p a rest
  _ | False with ((tySizeAlignWithReprs rm t).align == a)
    _ | True  = ABCons (rewrite pt in Refl) (predScalarsNotPtr rm p a rest)
    _ | False = predScalarsNotPtr rm p a rest

predPtrFirstConcat : AllBool (\ft => p (Builtin.snd ft)) ps ->
                     AllBool (\ft => not (p (Builtin.snd ft))) ss ->
                     PredPtrFirst p (ps ++ ss)
predPtrFirstConcat ABNil           okS = PPFScalars okS
predPtrFirstConcat (ABCons okP rs) okS = PPFPtrCons okP (predPtrFirstConcat rs okS)

sortFieldsWithReprsPtrFirst : (rm : NatMap SumRepr) -> (p : Ty -> Bool) -> (xs : List (Nat, Ty)) ->
                              PredPtrFirst p (sortFieldsWithReprs rm p xs)
sortFieldsWithReprsPtrFirst rm p xs =
  predPtrFirstConcat (predPtrsSound p xs)
    (allBoolApp (predScalarsNotPtr rm p A8 xs)
      (allBoolApp (predScalarsNotPtr rm p A4 xs)
        (allBoolApp (predScalarsNotPtr rm p A2 xs)
          (predScalarsNotPtr rm p A1 xs))))

packStepWith : (p : Ty -> Bool) -> (li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
               (0 alPrf : MultipleOf (alignBytes al) off) -> PackResult -> PackResult
packStepWith p li off bsz al t alPrf (MkPackResult endOff' maxAl' slots') =
  MkPackResult endOff' maxAl' (MkFieldSlot li off bsz al (p t) t alPrf :: slots')

packFieldsWith : NatMap SumRepr -> (Ty -> Bool) -> Nat -> Align -> List (Nat, Ty) -> PackResult
packFieldsWith _  _ cur maxAl [] = MkPackResult cur maxAl []
packFieldsWith rm p cur maxAl ((li, t) :: rest) =
  case tySizeAlignWithReprs rm t of
    MkSizeAlign bsz al =>
      packStepWith p li (alignUp cur al) bsz al t (alignUpAligned cur al)
        (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign maxAl al) rest)

packStepWithValid : (p : Ty -> Bool) -> (cur, li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
                    (0 le : LTE cur off) -> (0 prf : MultipleOf (alignBytes al) off) ->
                    (r : PackResult) -> SlotsValid (off + bsz) r.endOff r.slots ->
                    SlotsValid cur (packStepWith p li off bsz al t prf r).endOff
                                   (packStepWith p li off bsz al t prf r).slots
packStepWithValid _ _ _ _ _ _ _ le _ (MkPackResult _ _ _) rv = SVCons le rv

packFieldsWithValid : (rm : NatMap SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                      (fs : List (Nat, Ty)) ->
                      SlotsValid cur (packFieldsWith rm p cur ma fs).endOff
                                     (packFieldsWith rm p cur ma fs).slots
packFieldsWithValid _ _ cur _ [] = SVNil reflexive
packFieldsWithValid rm p cur ma ((li, t) :: rest) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al =
    packStepWithValid p cur li (alignUp cur al) bsz al t (alignUpGe cur al) (alignUpAligned cur al)
      (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packFieldsWithValid rm p (alignUp cur al + bsz) (maxAlign ma al) rest)

packStepWithScalar : (p : Ty -> Bool) -> (li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
                     (0 okS : not (p t) = True) -> (0 prf : MultipleOf (alignBytes al) off) ->
                     (r : PackResult) -> SlotsScalarOnly r.slots ->
                     SlotsScalarOnly (packStepWith p li off bsz al t prf r).slots
packStepWithScalar _ _ _ _ _ _ okS _ (MkPackResult _ _ _) rs = SSCons okS rs

packStepWithPtr : (p : Ty -> Bool) -> (li, off, bsz : Nat) -> (al : Align) -> (t : Ty) ->
                  (0 okP : p t = True) -> (0 prf : MultipleOf (alignBytes al) off) ->
                  (r : PackResult) -> SlotsPtrFirst r.slots ->
                  SlotsPtrFirst (packStepWith p li off bsz al t prf r).slots
packStepWithPtr _ _ _ _ _ _ okP _ (MkPackResult _ _ _) rp = SPFPtrCons okP rp

packScalarsAllNotPtrWith : (rm : NatMap SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                           (fs : List (Nat, Ty)) -> AllBool (\ft => not (p (Builtin.snd ft))) fs ->
                           SlotsScalarOnly (packFieldsWith rm p cur ma fs).slots
packScalarsAllNotPtrWith _ _ _ _ [] ABNil = SSNil
packScalarsAllNotPtrWith rm p cur ma ((li, t) :: rest) (ABCons okH okR) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al =
    packStepWithScalar p li (alignUp cur al) bsz al t okH (alignUpAligned cur al)
      (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packScalarsAllNotPtrWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest okR)

packFieldsWithPtrFirst : (rm : NatMap SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                         (fs : List (Nat, Ty)) -> PredPtrFirst p fs ->
                         SlotsPtrFirst (packFieldsWith rm p cur ma fs).slots
packFieldsWithPtrFirst rm p cur ma fs (PPFScalars okS) =
  SPFScalars (packScalarsAllNotPtrWith rm p cur ma fs okS)
packFieldsWithPtrFirst rm p cur ma ((li, t) :: rest) (PPFPtrCons okP pfR) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al =
    packStepWithPtr p li (alignUp cur al) bsz al t okP (alignUpAligned cur al)
      (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packFieldsWithPtrFirst rm p (alignUp cur al + bsz) (maxAlign ma al) rest pfR)

indexFields : Nat -> List a -> List (Nat, a)
indexFields _ []        = []
indexFields i (x :: xs) = (i, x) :: indexFields (S i) xs

countCtors : Nat -> List (List Ty) -> (Nat, Nat, Nat)
countCtors _ [] = (0, 0, 0)
countCtors i (fs :: rest) =
  let (p, a, sole) = countCtors (S i) rest
  in case fs of
       [] => (p, S a, sole)
       _  => (S p, a, i)

tagWidthFor : Nat -> Width
tagWidthFor n =
  if n <= 256 then W8
  else if n <= 65536 then W16
  else W32

classifySum : List (List Ty) -> SumRepr
classifySum ctorsList =
  let numCtors = length ctorsList
      (payloadCtors, atomCtors, solePayload) = countCtors 0 ctorsList
  in if numCtors == 0 || (numCtors == 1 && atomCtors == 1) then SLZeroWord
     else if payloadCtors == 0 then
       case (decLTE 2 atomCtors, decLTE atomCtors maxPureAtomNiches) of
         (EYes p2, EYes pMax) => SLPureEnum atomCtors {nonTrivial = p2} {fitsGuardPage = pMax}
         _                    => SLTagged (tagWidthFor numCtors)
     else if numCtors == 1 then SLSingle
     else if payloadCtors == 1 then
       case (decLTE 1 atomCtors, decLTE atomCtors maxCellPointerNiches) of
         (EYes p1, EYes pMax) => SLPtrNiche solePayload 0 atomCtors {hasAtom = p1} {fitsNiche = pMax}
         _                    => SLTagged (tagWidthFor numCtors)
     else SLTagged (tagWidthFor numCtors)

finishCtorWith : (rm : NatMap SumRepr) -> (p : Ty -> Bool) -> Nat ->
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

buildCtorOrdered : (rm : NatMap SumRepr) -> (p : Ty -> Bool) -> Nat ->
                   (ordered : List (Nat, Ty)) -> Nat -> (0 pOrd : PredPtrFirst p ordered) -> CtorLayout
buildCtorOrdered rm p cid ordered ptrCnt pOrd =
  finishCtorWith rm p cid ordered ptrCnt (packFieldsWith rm p 8 A8 ordered) Refl pOrd

buildCtorWith : NatMap SumRepr -> SumRepr -> Nat -> List Ty -> CtorLayout
buildCtorWith _ srepr cid [] =
  let crepr = case srepr of
        SLZeroWord       => CRAtomZero
        SLPureEnum _     => CRAtomNiched
        SLPtrNiche _ _ _ => CRAtomNiched
        SLSingle         => CRAtomHeader
        SLTagged _       => CRAtomHeader
  in MkCtorLayout cid crepr
buildCtorWith rm _ cid logical@(_ :: _) =
  let indexed = indexFields 0 logical
      isPtr   = isHeapDmpPtrWithReprs rm
  in buildCtorOrdered rm isPtr cid (sortFieldsWithReprs rm isPtr indexed)
       (length (predPtrFields isPtr indexed)) (sortFieldsWithReprsPtrFirst rm isPtr indexed)

buildCtorsWith : NatMap SumRepr -> SumRepr -> Nat -> List (List Ty) -> List CtorLayout
buildCtorsWith _  _  _ []           = []
buildCtorsWith rm sr i (fs :: rest) = buildCtorWith rm sr i fs :: buildCtorsWith rm sr (S i) rest

record MaxAligned where
  constructor MkMaxAligned
  bytes      : Nat
  0 aligned8 : Aligned8 bytes

initMaxAligned : SumRepr -> MaxAligned
initMaxAligned SLZeroWord     = MkMaxAligned 0 zeroAligned8
initMaxAligned (SLPureEnum _) = MkMaxAligned 0 zeroAligned8
initMaxAligned _              = MkMaxAligned cellHeaderBytes eightAligned8

foldMaxBytes : MaxAligned -> List CtorLayout -> MaxAligned
foldMaxBytes acc [] = acc
foldMaxBytes (MkMaxAligned b p) (cl :: rest) =
  foldMaxBytes (MkMaxAligned (maxOf b (ctorTotalBytes cl)) (maxOfAligned8 p (ctorTotalAligned8 cl))) rest

indexCtorsMap : List CtorLayout -> NatMap CtorLayout -> NatMap CtorLayout
indexCtorsMap []        acc = acc
indexCtorsMap (c :: cs) acc = indexCtorsMap cs (nmInsert c.ctorId c acc)

indexSumsMap : List SumLayoutInfo -> NatMap SumLayoutInfo -> NatMap SumLayoutInfo
indexSumsMap []        acc = acc
indexSumsMap (s :: ss) acc = indexSumsMap ss (nmInsert s.sumId s acc)

||| Two-pass proof-carrying target-aware physical ADT layout computation matching
||| `core/UOp/Analysis.cpp::computeLayouts` exactly (Pass 1 classifies sums so
||| Pass 2 sizes unboxed zero-word / pure-enum sum fields accurately without
||| misclassifying them as 8-byte DMP heap pointers).
public export
computeLayouts : UIRModule -> HwTarget -> LayoutTable
computeLayouts mod tgt =
  let classified = map (\(sid, cs) => (sid, classifySum cs, cs)) mod.sums
      reprMap    = nmFromList (map (\(sid, sr, _) => (sid, sr)) classified)
      sumList    = map (\(sid, sr, cs) =>
                          let cls = buildCtorsWith reprMap sr 0 cs
                              cm  = indexCtorsMap cls nmEmpty
                          in case foldMaxBytes (initMaxAligned sr) cls of
                               MkMaxAligned maxB maxP => MkSumLayoutInfo sid sr maxB cls cm maxP)
                       classified
  in MkLayoutTable tgt sumList (indexSumsMap sumList nmEmpty)

||| Human-readable layout dump matching `core/Driver/Cli.cpp::dumpLayoutTable`.
public export
dumpLayoutTable : LayoutTable -> String
dumpLayoutTable lt =
  "=== Physical ADT Layouts (" ++ lt.target.name
  ++ ", DMP=" ++ (if lt.target.hasDmp then "on" else "off") ++ ") ===\n"
  ++ concatMap dumpSum lt.sums
  where
    dumpSlot : FieldSlot -> String
    dumpSlot fs =
      "    off=" ++ show fs.byteOffset ++ " sz=" ++ show fs.byteSize
      ++ " logical=" ++ show fs.logicalIdx
      ++ (if fs.isDmpPtr then " [DMP-ptr] " else " [scalar]  ")
      ++ showTy fs.ty ++ "\n"

    dumpCtor : CtorLayout -> String
    dumpCtor cl =
      "  ctor #" ++ show cl.ctorId ++ (if ctorIsAtom cl then " [atom]" else " [cell]")
      ++ " size=" ++ show (ctorTotalBytes cl) ++ "B align=" ++ show (ctorAlign cl)
      ++ " dmpPtrs=" ++ show (ctorPtrFieldCount cl) ++ "\n"
      ++ concatMap dumpSlot (ctorFields cl)

    dumpSum : SumLayoutInfo -> String
    dumpSum si =
      let (untagged, firstN, niches) : (Nat, Nat, Nat) =
            case si.repr of
              SLZeroWord       => (0, 0, 0)
              SLPureEnum n     => (0, 0, n)
              SLSingle         => (0, 0, 0)
              SLPtrNiche u f n => (u, f, n)
              SLTagged _       => (0, 0, 0)
      in "sum #" ++ show si.sumId ++ " [" ++ show (sumKind si) ++ "] maxCell="
         ++ show si.maxCellBytes ++ "B untagged=" ++ show untagged
         ++ " niches=" ++ show niches ++ " (first=" ++ show firstN ++ ")\n"
         ++ concatMap dumpCtor si.ctors

-- GPU kernel admissibility and read-only extraction (mirrors core/UOp/Analysis.cpp)

||| Disjoint parameter access mode: illegal `isOutput && isReadOnly` is unrepresentable.
public export
data GpuParamAccess = GpuReadOnly | GpuOutput

public export
Eq GpuParamAccess where
  GpuReadOnly == GpuReadOnly = True
  GpuOutput   == GpuOutput   = True
  _           == _           = False

public export
Show GpuParamAccess where
  show GpuReadOnly = "ro"
  show GpuOutput   = "out"

public export
record GpuKernelParam where
  constructor MkGpuKernelParam
  name   : String
  ty     : Ty
  access : GpuParamAccess

public export
Eq GpuKernelParam where
  a == b = a.name == b.name && a.ty == b.ty && a.access == b.access

public export
paramIsOutput : GpuKernelParam -> Bool
paramIsOutput p = p.access == GpuOutput

public export
paramIsReadOnly : GpuKernelParam -> Bool
paramIsReadOnly p = p.access == GpuReadOnly

||| MMA tile dimensions carried ONLY when tensor-core MMA lowering is active.
public export
record MmaTile where
  constructor MkMmaTile
  mmaM : Nat
  mmaN : Nat
  mmaK : Nat

public export
Eq MmaTile where
  a == b = a.mmaM == b.mmaM && a.mmaN == b.mmaN && a.mmaK == b.mmaK

public export
record GpuKernelSpec where
  constructor MkGpuKernelSpec
  name           : String
  hostFnName     : String
  gridX          : Nat
  gridY          : Nat
  gridZ          : Nat
  blockX         : Nat
  blockY         : Nat
  blockZ         : Nat
  sharedMemBytes : Nat
  mmaTile        : Maybe MmaTile
  usesAsyncCopy  : Bool
  usesWarpReduce : Bool
  reduceOp       : AcOp
  params         : List GpuKernelParam
  body           : FnGraph

public export
specUsesTensorMma : GpuKernelSpec -> Bool
specUsesTensorMma s = isJust s.mmaTile

public export
specMmaM : GpuKernelSpec -> Nat
specMmaM s = maybe 0 (.mmaM) s.mmaTile

public export
specMmaN : GpuKernelSpec -> Nat
specMmaN s = maybe 0 (.mmaN) s.mmaTile

public export
specMmaK : GpuKernelSpec -> Nat
specMmaK s = maybe 0 (.mmaK) s.mmaTile

public export
widthBytes : Width -> Nat
widthBytes W8  = 1
widthBytes W16 = 2
widthBytes W32 = 4
widthBytes W64 = 8

public export
scalarElemBytes : Ty -> Nat
scalarElemBytes TBool         = 1
scalarElemBytes (TInt w _)    = widthBytes w
scalarElemBytes TF16          = 2
scalarElemBytes TBF16         = 2
scalarElemBytes TF32          = 4
scalarElemBytes TChar         = 4
scalarElemBytes (TArray _ el) = scalarElemBytes el
scalarElemBytes (TLArray _ el) = scalarElemBytes el
scalarElemBytes _             = 8

isAsciiDigit : Char -> Bool
isAsciiDigit c = c >= '0' && c <= '9'

isAsciiAlnum : Char -> Bool
isAsciiAlnum c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || isAsciiDigit c

public export
sanitizeKernelName : String -> String
sanitizeKernelName raw =
  case go True (unpack raw) of
    [] => "idris_kernel"
    cs => pack cs
  where
    go : Bool -> List Char -> List Char
    go _ [] = []
    go isFirst (c :: cs) =
      if isAsciiAlnum c || c == '_'
        then if isFirst && isAsciiDigit c
               then 'k' :: c :: go False cs
               else c :: go False cs
        else '_' :: go False cs

buildRegionMap : List RegionNode -> NatMap RegionNode
buildRegionMap rs = nmFromList (map (\rn => (rn.rgnId, rn)) rs)

buildNodeMap : List UOpNode -> NatMap UOpNode
buildNodeMap ns = nmFromList (map (\nd => (nd.nodeId, nd)) ns)

isDescendantOf : List RegionNode -> NatMap RegionNode -> RegionId -> RegionId -> Bool
isDescendantOf bound rmap cur anc = go bound cur
  where
    go : List RegionNode -> RegionId -> Bool
    go [] c = c == anc
    go (_ :: rest) c =
      if c == anc then True
      else case nmLookup c rmap of
        Nothing => False
        Just rn => case rn.parent of
          Nothing => False
          Just p  => go rest p

rangeNestingDepth : List RegionNode -> NatMap RegionNode -> RegionId -> Nat
rangeNestingDepth bound rmap start = go bound start 0
  where
    go : List RegionNode -> RegionId -> Nat -> Nat
    go [] _ acc = acc
    go (_ :: rest) c acc =
      case nmLookup c rmap of
        Nothing => acc
        Just rn =>
          let acc' = if rn.kind == RgnRangeBody then S acc else acc
          in case rn.parent of
               Nothing => acc'
               Just p  => go rest p acc'

fitsInt64 : Integer -> Bool
fitsInt64 v = v >= (-9223372036854775808) && v <= 9223372036854775807

constInt64 : NatMap UOpNode -> UOpId -> Maybe Integer
constInt64 nmap uid =
  case nmLookup uid nmap of
    Just nd =>
      if nd.op == OpConst then
        case nd.arg of
          ArgConst (CBits w s raw) =>
            let v = interpBits w s raw
            in if fitsInt64 v then Just v else Nothing
          _ => Nothing
      else Nothing
    Nothing => Nothing

traceRootParamSlot : List UOpNode -> NatMap UOpNode -> RegionId -> UOpId -> Maybe Nat
traceRootParamSlot bound nmap rootRgn start = go bound start
  where
    go : List UOpNode -> UOpId -> Maybe Nat
    go [] _ = Nothing
    go (_ :: rest) cur =
      case nmLookup cur nmap of
        Nothing => Nothing
        Just nd =>
          if nd.op == OpParam && nd.home == rootRgn then
            case nd.arg of
              ArgParamSlot slot _ => Just slot
              _                   => Nothing
          else if nd.op == OpArrayView then
            case nd.src of
              (base :: _) => go rest base
              []          => Nothing
          else Nothing

isGemmReducePattern : FnGraph -> NatMap RegionNode -> UOpNode -> Bool
isGemmReducePattern fg rmap redNd =
  case (redNd.op, redNd.arg) of
    (OpReduce, ArgReduce AcAdd bodyRgn) =>
      if hasFlag redNd.flags nfTensorMma then True
      else if rangeNestingDepth fg.regions rmap redNd.home < 2 then False
      else
        let (hasMul, loads) = foldl (step bodyRgn) (False, 0) fg.nodes
        in hasMul && loads >= 2
    _ => False
  where
    step : RegionId -> (Bool, Nat) -> UOpNode -> (Bool, Nat)
    step bodyRgn (hm, ld) n =
      if not (isDescendantOf fg.regions rmap n.home bodyRgn) then (hm, ld)
      else case (n.op, n.arg) of
        (OpAlu, ArgAlu AluFMul) => (True, ld)
        (OpAlu, ArgAlu AluFma)  => (True, ld)
        (OpAlu, ArgAlu AluMul)  => (True, ld)
        (OpLoad, _)             => (hm, S ld)
        (OpArrayIndex, _)       => (hm, S ld)
        _                       => (hm, ld)

nodeGpuAdmissible : UOpNode -> Bool
nodeGpuAdmissible n =
     gpuOpAllowed n.op
  && isGpuParamTy n.ty
  && (n.op /= OpConst || isGpuScalarTy n.ty)
  && (case n.op of
        OpAlloc => n.arg == ArgAlloc AllocLocal || n.arg == ArgAlloc AllocShared
        _       => True)

||| Verify GPU kernel admissibility matching `UOp.TargetProofs.gpuOpAllowed` +
||| `UOp.TargetProofs.isGpuParamTy` and `core/UOp/Analysis.cpp::isFnGpuAdmissible`.
public export
isFnGpuAdmissible : FnGraph -> Bool
isFnGpuAdmissible fg =
     not (isNil fg.nodes)
  && not (isNil fg.regions)
  && isGpuParamTy fg.retTy
  && all (\(t, _) => isGpuParamTy t) fg.params
  && all nodeGpuAdmissible fg.nodes

record KernelScan where
  constructor MkKernelScan
  hasKernelOp     : Bool
  hasReduce       : Bool
  usesTensorMma   : Bool
  usesWarpReduce  : Bool
  hasAsyncOrLocal : Bool
  reduceOp        : AcOp
  maxDepth        : Nat
  localBytes      : Nat
  ext0            : Maybe Integer
  ext1            : Maybe Integer
  writtenParams   : NatSet

emptyScan : KernelScan
emptyScan = MkKernelScan False False False False False AcAdd 0 0 Nothing Nothing nsEmpty

ceilDivPos : Integer -> Nat -> Nat
ceilDivPos n d =
  if n <= 0 then 1
  else
    let dn : Integer = if d == 0 then 1 else cast d
    in cast ((n + dn - 1) `div` dn)

isArrayTy : Ty -> Bool
isArrayTy (TArray _ _)  = True
isArrayTy (TLArray _ _) = True
isArrayTy _             = False

buildKernelParams : NatSet -> Nat -> List (Ty, OwnershipMode) -> List GpuKernelParam
buildKernelParams _ _ [] = []
buildKernelParams written i ((t, _) :: rest) =
  let mode = if isArrayTy t && nsMember i written then GpuOutput else GpuReadOnly
  in MkGpuKernelParam ("p" ++ show i) t mode :: buildKernelParams written (S i) rest

extractFnKernel : HwTarget -> FnGraph -> Maybe GpuKernelSpec
extractFnKernel tgt fg =
  if not (UOp.Emit.Analysis.isFnGpuAdmissible fg) then Nothing
  else
    let rmap = buildRegionMap fg.regions
        nmap = buildNodeMap fg.nodes
        sc   = foldl (scanNode rmap nmap) emptyScan fg.nodes
    in if not sc.hasKernelOp then Nothing
       else
         let asyncCopy = tgt.hasAsyncCopy && (sc.hasAsyncOrLocal || sc.usesTensorMma)
             mmaOpt    = if sc.usesTensorMma
                           then
                             let m = if tgt.mmaM > 0 then tgt.mmaM else (if tgt.backend == BackendPTX then 16 else 8)
                                 n = if tgt.mmaN > 0 then tgt.mmaN else 8
                                 k = if tgt.mmaK > 0 then tgt.mmaK else (if tgt.backend == BackendPTX then 16 else 8)
                             in Just (MkMmaTile m n k)
                           else Nothing
             shRaw     = if sc.localBytes > 0 then sc.localBytes
                         else if sc.usesTensorMma || sc.usesWarpReduce then 4096 else 0
             sharedMem = if tgt.sharedMemBytes > 0 && shRaw > tgt.sharedMemBytes
                           then tgt.sharedMemBytes else shRaw
             warp      = if tgt.warpWidth >= 32 then tgt.warpWidth else 32
             (bx, by) : (Nat, Nat) =
               if sc.usesTensorMma then (warp, 1)
               else if sc.maxDepth >= 2 && not sc.usesWarpReduce then (16, 16)
               else (warp * 8, 1)
             (gx, gy) : (Nat, Nat) =
               case mmaOpt of
                           Just mt =>
                             let gy' = case sc.ext0 of
                                         Just e  => if e > 0 then ceilDivPos e (if mt.mmaM > 0 then mt.mmaM else 8) else 1
                                         Nothing => 1
                                 gx' = case sc.ext1 of
                                         Just e  => if e > 0 then ceilDivPos e (if mt.mmaN > 0 then mt.mmaN else 8) else 1
                                         Nothing => 1
                             in (gx', gy')
                           Nothing =>
                             let gx' = case sc.ext0 of
                                         Just e  => if e > 0 then ceilDivPos e bx else 1
                                         Nothing => 1
                                 gy' = case sc.ext1 of
                                         Just e  => if e > 0 then ceilDivPos e by else 1
                                         Nothing => 1
                             in (gx', gy')
             kparams   = buildKernelParams sc.writtenParams 0 fg.params
         in Just (MkGpuKernelSpec (sanitizeKernelName fg.fnName) fg.fnName
                    gx gy 1 bx by 1 sharedMem mmaOpt asyncCopy sc.usesWarpReduce sc.reduceOp kparams fg)
  where
    scanNode : NatMap RegionNode -> NatMap UOpNode -> KernelScan -> UOpNode -> KernelScan
    scanNode rmap nmap acc0 n =
      let acc1 = { hasKernelOp     := acc0.hasKernelOp     || hasFlag n.flags nfGpuKernel
                 , usesTensorMma   := acc0.usesTensorMma   || hasFlag n.flags nfTensorMma
                 , hasAsyncOrLocal := acc0.hasAsyncOrLocal || hasFlag n.flags nfAsyncCopy
                 } acc0
      in case (n.op, n.arg) of
        (OpRange, ArgRange ax _) =>
          let d    = rangeNestingDepth fg.regions rmap n.home
              src0 = case n.src of (s0 :: _) => constInt64 nmap s0; [] => Nothing
              e0'  = if d == 0 && isNothing acc1.ext0 then src0 else acc1.ext0
              e1'  = if d == 1 && isNothing acc1.ext1 then src0 else acc1.ext1
          in { hasKernelOp    := True
             , usesWarpReduce := acc1.usesWarpReduce || ax == AxisWarp
             , usesTensorMma  := acc1.usesTensorMma  || ax == AxisTensor
             , maxDepth       := maxOf acc1.maxDepth (S d)
             , ext0           := e0'
             , ext1           := e1'
             } acc1
        (OpReduce, ArgReduce ac _) =>
          { hasKernelOp    := True
          , hasReduce      := True
          , usesWarpReduce := True
          , reduceOp       := if acc1.hasReduce then acc1.reduceOp else ac
          , usesTensorMma  := acc1.usesTensorMma || isGemmReducePattern fg rmap n
          } acc1
        (OpAlloc, ArgAlloc ak) =>
          if ak /= AllocLocal && ak /= AllocShared then acc1
          else
          let cnt : Nat = case n.src of
                            (s0 :: _) => case constInt64 nmap s0 of
                                           Just c  => if c > 0 then cast c else 256
                                           Nothing => 256
                            []        => 256
              bytes = cnt * scalarElemBytes n.ty
              clamped = if bytes > 65536 then 65536 else bytes
          in { hasAsyncOrLocal := True
             , localBytes      := acc1.localBytes + clamped
             } acc1
        (OpStore, _) =>
          case n.src of
            (s0 :: _) =>
              case traceRootParamSlot fg.nodes nmap fg.root s0 of
                Just slot => { writtenParams := nsInsert slot acc1.writtenParams } acc1
                Nothing   => acc1
            [] => acc1
        _ => acc1

||| Read-only extraction of GPU-admissible kernels for Metal M6 and PTX sm_86.
public export
extractGpuKernels : UIRModule -> HwTarget -> List GpuKernelSpec
extractGpuKernels mod tgt = mapMaybe (extractFnKernel tgt) mod.fns
