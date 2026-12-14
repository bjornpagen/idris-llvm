-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.LLVM.Release

import UOp.Pass.Layout
import UOp.Types

%default total

public export sumReleaseName, sumReleaseChildName, sumSccStepName : Nat -> String
sumReleaseName      sid = "__idris_release_sum_" ++ show sid
sumReleaseChildName sid = "__idris_release_children_sum_" ++ show sid
sumSccStepName      sid = "__idris_release_step_" ++ show sid

public export
data ReleaseEdge = DirectChild Nat | MemoChild Nat

public export
targetSum : ReleaseEdge -> Nat
targetSum (DirectChild tid) = tid
targetSum (MemoChild tid) = tid

public export
releaseEdge : Ty -> Maybe ReleaseEdge
releaseEdge (TSum sid)         = Just (DirectChild sid)
releaseEdge (TMemo (TSum sid)) = Just (MemoChild sid)
releaseEdge _                  = Nothing

public export
sccPopName : String
sccPopName = "__idris_release_scc_pop"

-- Unboxed sums own no heap cell. A zero-width slot can sit at the end
-- of the allocation and has no byte to load.
public export
managedSlot : FieldSlot -> Bool
managedSlot slot = slot.byteSize /= 0 && case slot.ty of
  TSum _ => slot.isDmpPtr
  _ => isManagedTy slot.ty

public export sumNeedsReleaseHelper : SumLayoutInfo -> Bool
sumNeedsReleaseHelper si = any (any managedSlot . ctorFields) si.ctors
