-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.LLVM.Release

import Data.DPair
import Data.Nat
import Linear.ST
import UOp.Pass.Layout
import UOp.Types

%default total

-- Metadata exists only for sums in this layout. External IDs never
-- determine an array extent or position, even for a single sparse sum.
export
data SumTable : (0 s : Type) -> Type -> Type where
  Slots : (layouts : LayoutTable) -> STArray s (sumCount layouts) (Maybe a) -> SumTable s a

export
newSumTable : LayoutTable -> ST s (SumTable s a)
newSumTable layouts = Slots layouts <$> newSTArray (sumCount layouts) Nothing

export
lookupSumEntry : SumTable s a -> Nat -> ST s (Maybe a)
lookupSumEntry (Slots layouts rows) sid = case sumPosition sid layouts of
  Nothing => pure Nothing
  Just (Element slot room) => readSTArray rows slot {ok = room}

export
putSumEntry : SumTable s a -> Nat -> a -> ST s ()
putSumEntry (Slots layouts rows) sid val = case sumPosition sid layouts of
  Nothing => pure ()
  Just (Element slot room) => writeSTArray rows slot {ok = room} (Just val)

public export sumReleaseName, sumReleaseChildName : Nat -> String
sumReleaseName      sid = "__idris_release_sum_" ++ show sid
sumReleaseChildName sid = "__idris_release_children_sum_" ++ show sid

-- These are precisely the sum boundaries crossed by a full drop.
-- Containers are traversed inline. A sum starts its own release step.
mutual
  public export
  releaseTargets : Ty -> List Nat
  releaseTargets (TSum sid) = [sid]
  releaseTargets (TIORef t) = releaseTargets t
  releaseTargets (TIOArray t) = releaseTargets t
  releaseTargets (TArray _ t) = releaseTargets t
  releaseTargets (TLArray _ t) = releaseTargets t
  releaseTargets (TProd ts) = fields ts
  releaseTargets _ = []

  fields : List Ty -> List Nat
  fields [] = []
  fields (t :: ts) = releaseTargets t ++ fields ts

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
