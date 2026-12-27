-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked Apple Silicon DMP pointer-first ordering of every
||| constructor's physical fields, stated over `UOp.Pass.Layout` itself.
module UOp.Proof.Layout

import Data.Fin
import Data.Nat
import UOp.Pass.Layout
import UOp.Proofs.Pass.Layout
import UOp.Types

%default total

||| Every payload constructor layout places every DMP pointer slot index `i`
||| strictly before every scalar slot index `j` (`Fin`-indexed: out-of-bounds
||| indices are unrepresentable).
public export
0 ctorSlotsPtrFirstOrdered :
  (cl : CtorLayout) -> (i, j : Fin (length (ctorFields cl))) ->
  (atFin (ctorFields cl) i).isDmpPtr = True ->
  (atFin (ctorFields cl) j).isDmpPtr = False ->
  LTE (S (finToNat i)) (finToNat j)
ctorSlotsPtrFirstOrdered cl = slotsPtrFirstOrdered (ctorFields cl) (ctorFieldsPtrFirst cl)

||| Full DMP layout partition soundness directly over `UOp.Pass.Layout`'s real
||| 5-bucket sorter and physical field packer: exact field count is preserved
||| (`length slots = length xs`), AND for every valid `Fin (length slots)` pair
||| `(i, j)`, every DMP pointer slot lies strictly before every scalar slot.
public export
0 dmpLayoutPartitionSound :
  (rm : Nat -> Maybe SumRepr) -> (p : Ty -> Bool) -> (cur : Nat) -> (ma : Align) ->
  (xs : List (Nat, Ty)) ->
  ( length (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots = length xs
  , (i, j : Fin (length (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots)) ->
    (atFin (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots i).isDmpPtr = True ->
    (atFin (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots j).isDmpPtr = False ->
    LTE (S (finToNat i)) (finToNat j) )
dmpLayoutPartitionSound rm p cur ma xs =
  ( trans (packFieldsWithLength rm p cur ma (sortFieldsWithReprs rm p xs))
          (sortFieldsWithReprsLength rm p xs)
  , slotsPtrFirstOrdered (packFieldsWith rm p cur ma (sortFieldsWithReprs rm p xs)).slots
      (packFieldsWithPtrFirst rm p cur ma (sortFieldsWithReprs rm p xs)
        (sortFieldsWithReprsPtrFirst rm p xs))
  )
