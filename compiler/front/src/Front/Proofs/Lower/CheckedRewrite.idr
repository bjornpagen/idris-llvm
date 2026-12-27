-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased boundary laws for `Front.Lower.CheckedRewrite`, separated per R6.
||| Derived directly from A4's authoritative `UOp.Props.instrProps`.
module Front.Proofs.Lower.CheckedRewrite

import Data.Maybe
import Front.Lower.CheckedRewrite
import UOp.Arena
import UOp.Effects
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
invalidatesCrossesBoundary (InstConst _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstAlu _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstCast _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary InstWhere inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstSwitch _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstCon _ _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstField _ _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary InstTag inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstLambda _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary InstApply inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstMemoDelay _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstMemoForce _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstArrayBuild _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary InstArrayIndex inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstArrayView _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstRange _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstReduce _ _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstSync _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstAlloc _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary InstLoad inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary InstStore inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstExchange _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstArrayUpdate _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstShuffle _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary InstDup inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstDrop _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary InstIsUnique inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstReset _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstReuse _ _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstHole _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstFrameOp _ _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstCall _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstTailCall _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstExtCall _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary InstReturn inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstJump _) inv = boundaryOfPropsInvalidates _ inv
invalidatesCrossesBoundary (InstCrash _ _) inv = boundaryOfPropsInvalidates _ inv
