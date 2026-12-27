-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone erased layout ordering and note-independence laws separated from `UOp.Pass.Layout`.
module UOp.Proofs.Pass.Layout

import Data.Fin
import Data.Nat
import UOp.Arena
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.TargetProofs
import UOp.Types

%default total

0 notTrueFalse : {b : Bool} -> not b = True -> b = False
notTrueFalse {b = False} _ = Refl
notTrueFalse {b = True}  p = absurd p

0 slotsScalarAtFin : (slots : List FieldSlot) -> SlotsScalarOnly slots ->
                     (i : Fin (length slots)) -> (atFin slots i).isDmpPtr = False
slotsScalarAtFin []        SSNil          i      = absurd i
slotsScalarAtFin (_ :: _)  (SSCons sc _)  FZ     = notTrueFalse sc
slotsScalarAtFin (_ :: ss) (SSCons _ scs) (FS i) = slotsScalarAtFin ss scs i

public export
0 slotsPtrFirstOrdered :
  (slots : List FieldSlot) -> SlotsPtrFirst slots ->
  (i, j : Fin (length slots)) ->
  (atFin slots i).isDmpPtr = True ->
  (atFin slots j).isDmpPtr = False ->
  LTE (S (finToNat i)) (finToNat j)
slotsPtrFirstOrdered slots (SPFScalars scs) i _ pi _ =
  absurd (trans (sym pi) (slotsScalarAtFin slots scs i))
slotsPtrFirstOrdered (_ :: _)  (SPFPtrCons hp _)   _      FZ     _  sj = absurd (trans (sym hp) sj)
slotsPtrFirstOrdered (_ :: _)  (SPFPtrCons _  _)   FZ     (FS _) _  _  = LTESucc LTEZero
slotsPtrFirstOrdered (_ :: ss) (SPFPtrCons _ rest) (FS i) (FS j) pi sj =
  LTESucc (slotsPtrFirstOrdered ss rest i j pi sj)

public export
0 sortFieldsWithReprsPtrFirst : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (xs : List (Nat, Ty)) ->
                                PredPtrFirst p (sortFieldsWithReprs rm p xs)
sortFieldsWithReprsPtrFirst rm p xs with (partitionFields rm p xs)
  _ | MkFieldBuckets _ _ _ _ _ _ bp b8 b4 b2 b1 =
    predPtrFirstConcat bp (allBoolApp b8 (allBoolApp b4 (allBoolApp b2 b1)))

public export
0 sortFieldsWithReprsLength : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (xs : List (Nat, Ty)) ->
                              length (sortFieldsWithReprs rm p xs) = length xs
sortFieldsWithReprsLength rm p xs with (partitionFields rm p xs)
  _ | MkFieldBuckets _ _ _ _ _ ln _ _ _ _ _ = ln

public export
0 packFieldsWithLength : (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
                         (fs : List (Nat, Ty)) -> length (packFieldsWith rm p cur ma fs).slots = length fs
packFieldsWithLength _  _ _   _  [] = Refl
packFieldsWithLength rm p cur ma ((_, t) :: rest) with (tySizeAlignWithReprs rm t)
  _ | MkSizeAlign bsz al = cong S (packFieldsWithLength rm p (alignUp cur al + bsz) (maxAlign ma al) rest)

public export
0 layoutsIgnoreNotes : (cfg : OptNotesConfig) -> (m : UIRModule) -> (tgt : HwTarget) ->
                       fst (computeLayoutsWithNotes cfg m tgt) = computeLayouts m tgt
layoutsIgnoreNotes cfg m tgt with (optNotesEnabled cfg)
  _ | False = Refl
  _ | True  = Refl

public export
0 layoutsForImageIgnoreNotes : (img : ImageKind) -> (cfg : OptNotesConfig) -> (m : UIRModule) -> (tgt : HwTarget) ->
                               map Builtin.fst (computeLayoutsWithNotesForImage img cfg m tgt) = computeLayoutsForImage img m tgt
layoutsForImageIgnoreNotes img cfg m tgt with (computeLayoutsForImage img m tgt)
  _ | Left _  = Refl
  _ | Right _ with (optNotesEnabled cfg)
    _ | False = Refl
    _ | True  = Refl
