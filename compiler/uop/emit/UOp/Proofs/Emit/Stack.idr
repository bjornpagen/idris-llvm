-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone erased stack-bound laws separated from `UOp.Emit.Stack`.
module UOp.Proofs.Emit.Stack

import Data.Nat
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.Stack
import UOp.Pass.Layout

%default total

||| The update retains the witness for every already-seen caller and
||| establishes the new obligation for any successor's eventual demand.
public export
0 coversBoth : (a, b : Nat) -> (LTE a (maxOf a b), LTE b (maxOf a b))
coversBoth Z Z = (LTEZero, LTEZero)
coversBoth Z (S b) = (LTEZero, reflexive)
coversBoth (S a) Z = (reflexive, LTEZero)
coversBoth (S a) (S b) with (coversBoth a b)
  _ | (x, y) with (a <= b)
    _ | True = (LTESucc x, LTESucc y)
    _ | False = (LTESucc x, LTESucc y)

||| A point reached after any finite sequence of transfers. The anchor
||| precedes incoming arguments. Only an ordinary call advances it.
public export
data StackPoint : Nat -> Nat -> Nat -> Type where
  InFrame : LTE a area -> LTE l localCap -> LTE (area + localCap) k ->
            StackPoint p k (p + (a + l))
  Retarget : LTE (edgeDemand ReplaceFrame 0 0 kNext) k ->
             StackPoint p kNext h -> StackPoint p k h
  Descend : LTE a area -> LTE l localCap -> LTE s slotCap ->
            LTE (edgeDemand RetainFrame (area + localCap) slotCap kNext) k ->
            StackPoint (p + (a + l + s)) kNext h -> StackPoint p k h

export
0 coversPoint : StackPoint p k h -> LTE h (p + k)
coversPoint (InFrame args local row) =
  plusLteMonotone reflexive (transitive (plusLteMonotone args local) row)
coversPoint (Retarget edge rest) =
  transitive (coversPoint rest) (plusLteMonotone reflexive edge)
coversPoint {p} (Descend {a, l, s, kNext} args local ret edge rest) =
  let charged = plusLteMonotone (plusLteMonotone args local) ret
      below = transitive (plusLteMonotone charged reflexive) edge
  in transitive (coversPoint rest)
       (rewrite sym (plusAssociative p (a + l + s) kNext) in plusLteMonotone reflexive below)

||| Inlining a tail target can expose an ordinary call below this frame.
||| Both that execution and the original tail transfer fit the new peak.
export
0 inlinedTailBound : (caller, slot, child, target : Nat) ->
   let suffix = edgeBelow ReplaceFrame slot target (edgeBelow RetainFrame slot child 0)
       peak = maxOf (caller + suffix) target in
   (LTE (edgeDemand RetainFrame caller slot child) peak, LTE target peak)
inlinedTailBound caller slot child target =
  rewrite sym (plusAssociative caller slot child) in coversBoth (caller + (slot + child)) target

||| Fusing an unpack can call a child directly. In a stepped component
||| the child already has its parent's depth. Across components the full
||| entry pays at least that much, including the retained return slot.
export
0 fusedDropBound : (t : Transfer) -> (caller, parent, slot, child, best : Nat) ->
    LTE (edgeDemand RetainFrame caller slot child)
        (edgeDemand RetainFrame caller slot (maxOf (edgeDemand t parent slot child) best))
fusedDropBound t caller parent slot child best =
  plusLteMonotone reflexive
    (transitive (dominates t parent slot child) (fst (coversBoth (edgeDemand t parent slot child) best)))
  where
    0 dominates : (how : Transfer) -> (parent, slot, child : Nat) -> LTE child (edgeDemand how parent slot child)
    dominates ReplaceFrame _ _ _ = reflexive
    dominates RetainFrame parent slot child =
      rewrite plusCommutative (parent + slot) child in lteAddRight child
