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

||| Every instruction whose intrinsic `UOp.Props.instrProps` row reports
||| `invalidatesHeapReads = True` crosses a rewrite boundary.
export
0 invalidatesCrossesBoundary : (ins : Instruction) ->
                               (instrProps ins).invalidatesHeapReads = True ->
                               isJust (boundaryOfInstr ins) = True
invalidatesCrossesBoundary (InstGuard {}) _ = Refl
invalidatesCrossesBoundary ins inv with ((instrProps ins).ownership)
  _ | IOwnReuse      = Refl
  _ | IOwnSuspension = Refl
  _ | IOwnBorrowRC   = Refl
  _ | IOwnFrame      = Refl
  _ | IOwnHole       = Refl
  _ | IOwnNone with (canEliminate (instrProps ins).effects)
    _ | False = Refl
    _ | True  = rewrite inv in Refl
  _ | IOwnRetainSlot with (canEliminate (instrProps ins).effects)
    _ | False = Refl
    _ | True  = rewrite inv in Refl
