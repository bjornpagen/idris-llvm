-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.LLVM.PieceLayout

import Linear.ST
import UOp.Arena
import UOp.Emit.LLVM.Release
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.STTables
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

-- Fail closed on missing sum layouts or returns exceeding direct register capacity.
public export
canMustTailRet : {lays : LayoutTable} -> HwTarget -> SumOrder lays -> Ty -> Bool
canMustTailRet hw order ty = either (const False) (<= hwResultLeaves hw) (resultLeafCountChecked order ty)

-- A function that allocates a TRMC destination hole on its own stack cannot
-- replace its frame with a tail call.
public export
fnHasEscapingHole : FnGraph -> Bool
fnHasEscapingHole fg = any (\nd => case nd.instr of
  InstHole HoleRoot => True
  _ => False) fg.nodes

public export
tailTransfer : {lays : LayoutTable} -> HwTarget -> SumOrder lays -> ReturnMode a -> CallConv -> CallConv -> Ty -> Ty -> Transfer
tailTransfer hw order RMFnReturn CCTail CCTail caller callee =
  if caller == callee && canMustTailRet hw order caller then ReplaceFrame else RetainFrame
tailTransfer _ _ _ _ _ _ _ = RetainFrame

public export
returnSite : Bool -> ReturnMode ()
returnSite outer = if outer then RMFnReturn else RMInlineExit ()

-- Only the call site can discharge a frame, even for a tail-call symbol.
-- Functions carrying `HoleRoot` stack allocas or `sret` returns stay on `CCC`.
export
tailConventionsST : {lays : LayoutTable} -> HwTarget -> SumOrder lays -> UIRModule -> ST s (STSet FnId s)
tailConventionsST hw order m = do
  bits <- newSTBitSet m.nextFn
  hasHole <- newSTBitSet m.nextFn
  fns <- indexFnsST m
  forEachST m.fns (\f => whenST (fnHasEscapingHole f) (setBitST hasHole f.fnId))
  forEachST m.fns (\f => do
    callerHole <- testBitST hasHole f.fnId
    whenST (not callerHole && canMustTailRet hw order f.retTy) $
      forEachST f.nodes (\n => case n.instr of
        InstTailCall fn => whenJustST !(lookupST fns fn) (\callee => do
          calleeHole <- testBitST hasHole callee.fnId
          whenST (not calleeHole && callee.retTy == f.retTy) $ do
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
