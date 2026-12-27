-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased exit-projection law for `UOp.Emit.LLVM.PieceLayout`.
module UOp.Proofs.Emit.LLVM.PieceLayout

import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Types

%default total

||| Erasing the continuation label and phi cannot change a frame decision.
public export
0 projectExit : {lays : LayoutTable} -> (hw : HwTarget) -> (order : SumOrder lays) ->
    (r : ReturnMode a) -> (src, dst : CallConv) -> (x, y : Ty) ->
    tailTransfer hw order r src dst x y =
    tailTransfer hw order (returnSite (returnsToCaller r)) src dst x y
projectExit _ _ RMFnReturn CCC dst x y = Refl
projectExit _ _ RMFnReturn CCTail CCC x y = Refl
projectExit hw order RMFnReturn CCTail CCTail x y with (x == y && canMustTailRet hw order x)
  _ | True  = Refl
  _ | False = Refl
projectExit _ _ (RMInlineExit _) src dst x y = Refl
