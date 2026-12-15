-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.LLVM.PieceLayout

import Linear.ST
import Data.Maybe
import UOp.Arena
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Ordered
import UOp.Pass.TailLoop
import UOp.Types

%hide Prelude.(>>)
%default total

-- Both scalar and interval dispatch read the same capture and family.
-- The scalar payload occupies the input and output pointer slots.
public export
data PieceField = CapturePtr | FirstCell | StopCell | HeadLink | FamilyId
                | OrdinalCell | OrdinalSuccess

public export
pieceOffset : PieceField -> Nat
pieceOffset CapturePtr = 0
pieceOffset FirstCell = 8
pieceOffset StopCell = 16
pieceOffset HeadLink = 24
pieceOffset FamilyId = 32
pieceOffset OrdinalCell = 40
pieceOffset OrdinalSuccess = 48

-- The owner supplies four common operands. Physical argument words
-- include the two u32 operands at their native integer argument slots.
public export
data Launch = BeginMap | BeginOrdinal | BeginAddressed

public export
launchFor : Invocation -> Maybe Launch
launchFor (OnList _ _ _ _ _) = Just BeginMap
launchFor (OnOrdinal WalkHere _ _ _ _ _) = Nothing
launchFor (OnOrdinal SplitRows _ _ _ _ _) = Just BeginOrdinal
launchFor (OnHome _) = Just BeginAddressed

-- A cursor has a real wrapper and predicate, but no scheduler entry.
-- The stack graph and the pull switch must omit exactly the same jobs.
export
launches : WorkerABI -> Bool
launches abi = isJust (launchFor abi.invocation)

public export
launchName : Launch -> String
launchName BeginMap = "ordered_prepare"
launchName BeginOrdinal = "ordinal_begin"
launchName BeginAddressed = "addressed_begin"

public export
launchArity : Launch -> Nat
launchArity BeginMap = 8
launchArity BeginOrdinal = 3
launchArity BeginAddressed = 2

public export
launchWords : Launch -> Nat
launchWords kind = 4 + launchArity kind

public export
scanName : Nat -> String
scanName i = "__idris_scan_" ++ show i

public export workerName, pullName, bodyName : String
workerName = "__idris_worker"
pullName = "__idris_pull"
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

export
linkedSlots : List FnGraph -> StrMap (Nat, Ty)
linkedSlots = go 0 smEmpty
  where
    go : Nat -> StrMap (Nat, Ty) -> List FnGraph -> StrMap (Nat, Ty)
    go _ acc [] = acc
    go i acc (f :: fs) = go (S i) (smInsert f.fnName (i, f.retTy) acc) fs

-- Conventions belong to symbols. A continuation or a replaced worker
-- body may mark a symbol too, but only the actual call site can discharge
-- the frame.
export
markTailST : StrMap (Nat, Ty) -> UIRModule -> ST s (STBitSet s)
markTailST index m = do
  bits <- newSTBitSet (length m.fns)
  position <- newSTRef (the Nat 0)
  forEachST m.fns (\f => do
    i <- readSTRef position
    writeSTRef position (S i)
    forEachST f.nodes (\n => case n.instr of
      InstTailCall name =>
        whenJustST (smLookup name index) (\(j, ty) => whenST (ty == f.retTy) $ do
          setBitST bits i
          setBitST bits j)
      _ => pure ()))
  pure bits

export
tailConventionsST : Bool -> UIRModule -> ST s (STBitSet s)
tailConventionsST True m = newSTBitSet (length m.fns)
tailConventionsST False m = markTailST (linkedSlots m.fns) m
