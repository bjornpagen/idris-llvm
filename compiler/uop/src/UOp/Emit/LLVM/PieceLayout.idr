-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.LLVM.PieceLayout

import Linear.ST
import Data.Maybe
import UOp.Arena
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop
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
tailTransfer : ReturnMode a -> CallConv -> CallConv -> Ty -> Ty -> Transfer
tailTransfer RMFnReturn CCTail CCTail caller callee =
  if caller == callee then ReplaceFrame else RetainFrame
tailTransfer _ _ _ _ _ = RetainFrame

export
returnSite : Bool -> ReturnMode ()
returnSite outer = if outer then RMFnReturn else RMInlineExit ()

-- Erasing the continuation label and phi cannot change a frame decision.
0 projectExit : (r : ReturnMode a) -> (src, dst : CallConv) -> (x, y : Ty) ->
    tailTransfer r src dst x y =
    tailTransfer (returnSite (returnsToCaller r)) src dst x y
projectExit RMFnReturn CCC dst x y = Refl
projectExit RMFnReturn CCTail CCC x y = Refl
projectExit RMFnReturn CCTail CCTail x y with (x == y)
  _ | True = Refl
  _ | False = Refl
projectExit (RMInlineExit _) src dst x y = Refl

-- Only the call site can discharge a frame, even for a tail-call symbol.
export
tailConventionsST : Bool -> UIRModule -> ST s (STSet FnId s)
tailConventionsST isPtx m = do
  bits <- newSTBitSet m.nextFn
  fns <- indexFnsST m
  unlessST isPtx $ forEachST m.fns (\f => forEachST f.nodes (\n => case n.instr of
    InstTailCall fn => whenJustST !(lookupST fns fn) (\callee => whenST (callee.retTy == f.retTy) $ do
      setBitST bits f.fnId
      setBitST bits fn)
    _ => pure ()))
  pure bits
