-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased boundary laws for `Front.Lower.CheckedRewrite`, separated per R6.
||| Derived directly from A4's authoritative `UOp.Props.instrProps`.
module Front.Proofs.Lower.CheckedRewrite

import Data.Maybe
import Front.Lower.CheckedRewrite
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Props

%default total

0 boundaryOfPropsInvalidates : (p : InstrProps) ->
                               p.invalidatesHeapReads = True ->
                               isJust (boundaryOfProps p) = True
boundaryOfPropsInvalidates p inv with (p.ownership)
  _ | IOwnReuse      = Refl
  _ | IOwnSuspension = Refl
  _ | IOwnBorrowRC   = Refl
  _ | IOwnFrame      = Refl
  _ | IOwnHole       = Refl
  _ | IOwnNone with (canEliminate p.effects)
    _ | False = Refl
    _ | True  = rewrite inv in Refl
  _ | IOwnRetainSlot with (canEliminate p.effects)
    _ | False = Refl
    _ | True  = rewrite inv in Refl

||| Every instruction whose intrinsic `UOp.Props.instrProps` row reports
||| `invalidatesHeapReads = True` crosses a rewrite boundary.
export
0 invalidatesCrossesBoundary : (ins : Instruction) ->
                               (instrProps ins).invalidatesHeapReads = True ->
                               isJust (boundaryOfInstr ins) = True
invalidatesCrossesBoundary (InstGuard {}) _ = Refl
invalidatesCrossesBoundary (InstConst _) inv impossible
invalidatesCrossesBoundary (InstAlu op) inv with (aluRequiresNonZero op)
  _ | False impossible
  _ | True impossible
invalidatesCrossesBoundary (InstCast op) inv with (castNeedsFinite op)
  _ | False impossible
  _ | True impossible
invalidatesCrossesBoundary InstWhere inv impossible
invalidatesCrossesBoundary (InstSwitch _ _) inv impossible
invalidatesCrossesBoundary (InstCon _ _ _) inv impossible
invalidatesCrossesBoundary (InstField _ _ _) inv impossible
invalidatesCrossesBoundary InstTag inv impossible
invalidatesCrossesBoundary (InstLambda _ _) inv impossible
invalidatesCrossesBoundary InstApply _ = Refl
invalidatesCrossesBoundary (InstMemoDelay _ _) inv impossible
invalidatesCrossesBoundary (InstMemoForce _) _ = Refl
invalidatesCrossesBoundary (InstArrayBuild _ _) _ = Refl
invalidatesCrossesBoundary InstArrayIndex inv impossible
invalidatesCrossesBoundary (InstArrayView _) inv impossible
invalidatesCrossesBoundary (InstRange _ _) _ = Refl
invalidatesCrossesBoundary (InstReduce _ _ _) _ = Refl
invalidatesCrossesBoundary (InstSync _) _ = Refl
invalidatesCrossesBoundary (InstAlloc kind) inv = boundaryOfPropsInvalidates (allocProps kind) inv
invalidatesCrossesBoundary InstLoad inv impossible
invalidatesCrossesBoundary InstStore _ = Refl
invalidatesCrossesBoundary (InstExchange _ _) _ = Refl
invalidatesCrossesBoundary (InstArrayUpdate _) _ = Refl
invalidatesCrossesBoundary (InstShuffle _) inv impossible
invalidatesCrossesBoundary InstDup inv impossible
invalidatesCrossesBoundary (InstDrop _) _ = Refl
invalidatesCrossesBoundary InstIsUnique inv impossible
invalidatesCrossesBoundary (InstReset _) _ = Refl
invalidatesCrossesBoundary (InstReuse _ _ _) _ = Refl
invalidatesCrossesBoundary (InstHole hk) inv = boundaryOfPropsInvalidates (holeProps hk) inv
invalidatesCrossesBoundary (InstFrameOp _ _) _ = Refl
invalidatesCrossesBoundary (InstCall _) _ = Refl
invalidatesCrossesBoundary (InstTailCall _) _ = Refl
invalidatesCrossesBoundary (InstExtCall (BuiltinCall bs)) inv = boundaryOfPropsInvalidates (extBuiltinProps (builtinExtSym bs)) inv
invalidatesCrossesBoundary (InstExtCall (RustCall _)) _ = Refl
invalidatesCrossesBoundary InstReturn inv impossible
invalidatesCrossesBoundary (InstJump _) inv impossible
invalidatesCrossesBoundary (InstCrash _ _) inv impossible
