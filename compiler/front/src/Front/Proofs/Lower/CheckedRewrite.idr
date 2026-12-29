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

||| Every node whose authoritative `UOp.Props.nodeProps` row reports
||| `invalidatesHeapReads = True` crosses a rewrite boundary (including
||| `CastBitcast : TFin _` domain guards via `nodeProps`).
export
0 invalidatesCrossesBoundary : (nd : UOpNode) ->
                               (nodeProps nd).invalidatesHeapReads = True ->
                               isJust (boundaryOfNode nd) = True
invalidatesCrossesBoundary nd inv with (case nd.instr of InstGuard {} => True; _ => False)
  _ | True  = Refl
  _ | False = boundaryOfPropsInvalidates (nodeProps nd) inv
