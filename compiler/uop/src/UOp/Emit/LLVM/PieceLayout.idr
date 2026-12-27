-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.LLVM.PieceLayout

import Linear.ST
import Data.Maybe
import UOp.Arena
import UOp.Emit.LLVM.Release
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.TargetProofs
import UOp.Types

%hide Prelude.(>>)
%default total

public export
bodyName : String
bodyName = "__idris_body"

-- The LLVM exit carries its branch target and optional phi. The stack
-- projection forgets those addresses but retains the continuation.
public export data ReturnMode a = RMFnReturn | RMInlineExit a
public export data CallConv = CCC | CCTail

public export
returnsToCaller : ReturnMode a -> Bool
returnsToCaller RMFnReturn = True
returnsToCaller (RMInlineExit _) = False

public export
Eq CallConv where
  CCC    == CCC    = True
  CCTail == CCTail = True
  _      == _      = False

-- The same transfer selects the LLVM call spelling and stack cost.
public export
data Transfer = RetainFrame | ReplaceFrame

public export
Eq Transfer where
  RetainFrame  == RetainFrame  = True
  ReplaceFrame == ReplaceFrame = True
  _            == _            = False

-- Reject `musttail` when the return value cannot fit in direct return registers
-- (e.g. `sret` aggregates on Wasm64 or >4-word products on x86-64).
public export
canMustTailRet : {lays : LayoutTable} -> HwTarget -> SumOrder lays -> Ty -> Bool
canMustTailRet hw order ty = resultLeafCountOf order ty <= hwResultLeaves hw

-- A function that allocates a TRMC destination hole on its own stack cannot
-- replace its frame with a tail call.
public export
fnHasEscapingHole : FnGraph -> Bool
fnHasEscapingHole fg = any isHoleRoot fg.nodes
  where
    isHoleRoot : UOpNode -> Bool
    isHoleRoot nd = case nd.instr of
      InstHole HoleRoot => True
      _                 => False

public export
tailTransfer : {lays : LayoutTable} -> HwTarget -> SumOrder lays -> ReturnMode a -> CallConv -> CallConv -> Ty -> Ty -> Transfer
tailTransfer hw order RMFnReturn CCTail CCTail caller callee =
  if caller == callee && canMustTailRet hw order caller then ReplaceFrame else RetainFrame
tailTransfer _ _ _ _ _ _ _ = RetainFrame

export
returnSite : Bool -> ReturnMode ()
returnSite outer = if outer then RMFnReturn else RMInlineExit ()

-- Erasing the continuation label and phi cannot change a frame decision.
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

-- Only the call site can discharge a frame, even for a tail-call symbol.
-- Functions carrying `HoleRoot` stack allocas or `sret` returns stay on `CCC`.
export
tailConventionsST : {lays : LayoutTable} -> HwTarget -> SumOrder lays -> UIRModule -> ST s (STSet FnId s)
tailConventionsST hw order m = do
  bits <- newSTBitSet m.nextFn
  fns <- indexFnsST m
  forEachST m.fns (\f =>
    whenST (canMustTailRet hw order f.retTy && not (fnHasEscapingHole f)) $
      forEachST f.nodes (\n => case n.instr of
        InstTailCall fn => whenJustST !(lookupST fns fn) (\callee =>
          whenST (callee.retTy == f.retTy && not (fnHasEscapingHole callee)) $ do
            setBitST bits f.fnId
            setBitST bits fn)
        _ => pure ()))
  pure bits

export
fnCallConvsST : Bound Functions -> STSet FnId s -> ST s (FnFacts CallConv)
fnCallConvsST end bits = do
  pairs <- newSTVec {s} end.size
  forIdsST end (\fn => do
    t <- testBitST bits fn
    ignore (pushSTVec pairs (fn, if t then CCTail else CCC)))
  factsFrom CCC end <$> toListSTVec pairs
