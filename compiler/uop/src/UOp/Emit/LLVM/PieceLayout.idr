-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.LLVM.PieceLayout

import Linear.ST
import UOp.Arena
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Both scalar and interval dispatch read the same capture and family.
-- The scalar payload occupies the input and output pointer slots.
public export
data PieceField = CapturePtr | FirstCell | StopCell | HeadLink | FamilyId

public export
pieceOffset : PieceField -> Nat
pieceOffset CapturePtr = 0
pieceOffset FirstCell = 8
pieceOffset StopCell = 16
pieceOffset HeadLink = 24
pieceOffset FamilyId = 32

public export
scanName : Nat -> String
scanName i = "__idris_scan_" ++ show i

public export workerName, pullName, bodyName : String
workerName = "__idris_worker"
pullName = "__idris_pull"
bodyName = "__idris_body"

public export data ReturnMode = RMFnReturn | RMInlineExit
public export data CallConv   = CCC | CCTail

public export
Eq ReturnMode where
  RMFnReturn   == RMFnReturn   = True
  RMInlineExit == RMInlineExit = True
  _            == _            = False

public export
Eq CallConv where
  CCC    == CCC    = True
  CCTail == CCTail = True
  _      == _      = False

-- A tail hint still retains the caller for stack accounting. Only an
-- actual musttail transfer shares its activation with the destination.
public export
data Transfer = RetainFrame | ReplaceFrame

public export
tailTransfer : Bits16 -> ReturnMode -> CallConv -> CallConv -> Bool -> Transfer
tailTransfer flags RMFnReturn CCTail CCTail True =
  if hasFlag flags nfMustTail then ReplaceFrame else RetainFrame
tailTransfer _ _ _ _ _ = RetainFrame

export
linkedSlots : List FnGraph -> StrMap (Nat, Ty)
linkedSlots = go 0 smEmpty
  where
    go : Nat -> StrMap (Nat, Ty) -> List FnGraph -> StrMap (Nat, Ty)
    go _ acc [] = acc
    go i acc (f :: fs) = go (S i) (smInsert f.fnName (i, f.retTy) acc) fs

-- Use the same linked symbols and convention selection during emission
-- and stack analysis. Specialization IDs can precede compaction.
export
markTailST : StrMap (Nat, Ty) -> UIRModule -> ST s (STBitSet s)
markTailST index m = do
  bits <- newSTBitSet (length m.fns)
  position <- newSTRef (the Nat 0)
  forEachST m.fns (\f => do
    i <- readSTRef position
    writeSTRef position (S i)
    forEachST f.nodes (\n => case n.instr of
      InstTailCall _ name => whenST (hasFlag n.flags nfMustTail) $
        whenJustST (smLookup name index) (\(j, ty) => whenST (ty == f.retTy) $ do
          setBitST bits i
          setBitST bits j)
      _ => pure ()))
  pure bits

export
tailConventionsST : Bool -> UIRModule -> ST s (STBitSet s)
tailConventionsST True m = newSTBitSet (length m.fns)
tailConventionsST False m = markTailST (linkedSlots m.fns) m

public export memoEvalName, memoDropName : String -> UOpId -> String
memoEvalName name i = "__idris_memo_" ++ show i ++ "_" ++ name
memoDropName name i = "__idris_memo_drop_" ++ show i ++ "_" ++ name
