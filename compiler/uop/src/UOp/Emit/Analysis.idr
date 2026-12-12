-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Read-only backend analyses over canonical UIRM graphs: two-pass proof-carrying
||| target-aware physical ADT layouts (zero-word, pure-enum, 256-niche pointer sums,
||| Apple Silicon DMP pointer-first ordering).
module UOp.Emit.Analysis

import Array
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Pass.Layout
import UOp.TargetProofs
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
  tySizeAlignWithReprs : (Nat -> Maybe SumRepr) -> Ty -> SizeAlign
  tySizeAlignWithReprs rm (TProd elems) = prodSizeAlignWithReprs rm elems 0 A1
  tySizeAlignWithReprs rm (TSum sid) =
    case rm sid of
      Just sr => sumReprSizeAlign sr
      Nothing => MkSizeAlign wordBytes A8
  tySizeAlignWithReprs _ t = scalarSizeAlign t

  prodSizeAlignWithReprs : (Nat -> Maybe SumRepr) -> List Ty -> Nat -> Align -> SizeAlign
  prodSizeAlignWithReprs _  []        off maxAl = MkSizeAlign (alignUp off maxAl) maxAl
  prodSizeAlignWithReprs rm (t :: ts) off maxAl =
    case tySizeAlignWithReprs rm t of
      MkSizeAlign bsz al =>
        prodSizeAlignWithReprs rm ts (alignUp off al + bsz) (maxAlign maxAl al)

mutual
  ||| Table-aware physical size and alignment for every UOp type.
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
isHeapDmpPtrWithReprs : (Nat -> Maybe SumRepr) -> Ty -> Bool
isHeapDmpPtrWithReprs rm t =
  if not (isDmpPtrTy t) then False
  else case t of
    TSum sid =>
      case rm sid of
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
    go _    []         = Nothing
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

predScalarsWithAlign : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> Align -> List (Nat, Ty) -> List (Nat, Ty)
predScalarsWithAlign _  _ _ [] = []
predScalarsWithAlign rm p a ((i, t) :: rest) =
  if not (p t) && (tySizeAlignWithReprs rm t).align == a
    then (i, t) :: predScalarsWithAlign rm p a rest
    else predScalarsWithAlign rm p a rest

sortFieldsWithReprs : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> List (Nat, Ty) -> List (Nat, Ty)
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

predScalarsNotPtr : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (a : Align) -> (xs : List (Nat, Ty)) ->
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

sortFieldsWithReprsPtrFirst : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (xs : List (Nat, Ty)) ->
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

packFieldsWith : (Nat -> Maybe SumRepr) -> (Ty -> Bool) -> Nat -> Align -> List (Nat, Ty) -> PackResult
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

packFieldsWithValid : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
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

packScalarsAllNotPtrWith : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                           (fs : List (Nat, Ty)) -> AllBool (\ft => not (p (Builtin.snd ft))) fs ->
                           SlotsScalarOnly (packFieldsWith rm p cur ma fs).slots
packScalarsAllNotPtrWith _ _ _ _ [] ABNil = SSNil
packScalarsAllNotPtrWith rm p cur ma ((li, t) :: rest) (ABCons okH okR) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al =
    packStepWithScalar p li (alignUp cur al) bsz al t okH (alignUpAligned cur al)
      (packFieldsWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest)
      (packScalarsAllNotPtrWith rm p (alignUp cur al + bsz) (maxAlign ma al) rest okR)

packFieldsWithPtrFirst : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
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

buildCtorWith : (Nat -> Maybe SumRepr) -> SumRepr -> Nat -> List Ty -> CtorLayout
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

buildCtorsWith : (Nat -> Maybe SumRepr) -> SumRepr -> Nat -> List (List Ty) -> List CtorLayout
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

buildReprLookup : List (Nat, SumRepr, List (List Ty)) -> (Nat -> Maybe SumRepr)
buildReprLookup classified =
  let cap = S (foldl (\m, (sid, _, _) => max m sid) 0 classified)
      arr : Array [<cap] (Maybe SumRepr)
      arr = runST (\s => do
        a <- newSTArray {s} cap (the (Maybe SumRepr) Nothing)
        _ <- forEachST classified (\(sid, sr, _) => writeSTArrayNat a sid (Just sr))
        freezeSTArray a)
  in \sid => case checkIndex cap sid of
               Just fi => arr !! [<fi]
               Nothing => Nothing

||| Two-pass proof-carrying target-aware physical ADT layout computation:
||| Pass 1 classifies sums into an O(1) dense `Array` so Pass 2 sizes unboxed
||| zero-word / pure-enum sum fields accurately without misclassifying them as
||| 8-byte DMP heap pointers.
public export
computeLayouts : UIRModule -> HwTarget -> LayoutTable
computeLayouts mod tgt =
  let classified = map (\(sid, cs) => (sid, classifySum cs, cs)) mod.sums
      reprLookup = buildReprLookup classified
      sumList    = map (\(sid, sr, cs) =>
                          let cls = buildCtorsWith reprLookup sr 0 cs
                              cm  = nmFromList (map (\c => (c.ctorId, c)) cls)
                          in case foldMaxBytes (initMaxAligned sr) cls of
                               MkMaxAligned maxB maxP => MkSumLayoutInfo sid sr maxB cls cm maxP)
                       classified
  in MkLayoutTable tgt sumList (nmFromList (map (\s => (s.sumId, s)) sumList))

||| Human-readable physical ADT layout summary for `--dump-layout`.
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
