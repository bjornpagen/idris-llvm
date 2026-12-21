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
sumTableLayouts : SumTable s a -> LayoutTable
sumTableLayouts (Slots layouts _) = layouts

export
putSumEntry : SumTable s a -> Nat -> a -> ST s ()
putSumEntry (Slots layouts rows) sid val = case sumPosition sid layouts of
  Nothing => pure ()
  Just (Element slot room) => writeSTArray rows slot {ok = room} (Just val)

public export sumReleaseName, sumReleaseChildName : Nat -> String
sumReleaseName      sid = "__idris_release_sum_" ++ show sid
sumReleaseChildName sid = "__idris_release_children_sum_" ++ show sid

-- These are precisely the heap sum boundaries crossed by a full drop.
-- Containers, products, and inline unboxed sums are traversed inline;
-- only heap-backed sums start their own release step.
mutual
  releaseTargetsFuel : Nat -> LayoutTable -> Ty -> List Nat
  releaseTargetsFuel k lays (TSum sid) = case findSum sid lays of
    Just si => case si.repr of
      SLZeroWord                   => []
      SLPureEnum _                 => []
      SLScalarNiche _ _ _ _ _ _    => []
      SLScalarEither _ _ _ _ _ _ _ => []
      SLBitPacked _ _ _            => []
      SLNullPtrOption _ _ _ pty    => case k of Z => []; S k' => releaseTargetsFuel k' lays pty
      SLInlineProd slots _         => case k of Z => []; S k' => fields k' lays (map snd slots)
      SLInlineOption _ _ slots _   => case k of Z => []; S k' => fields k' lays (map snd slots)
      SLInlineEither t0 _ t1 _ _   => case k of Z => []; S k' => releaseTargetsFuel k' lays t0 ++ releaseTargetsFuel k' lays t1
      _                            => [sid]
    Nothing => [sid]
  releaseTargetsFuel k lays (TIORef t)    = releaseTargetsFuel k lays t
  releaseTargetsFuel k lays (TIOArray t)  = releaseTargetsFuel k lays t
  releaseTargetsFuel k lays (TArray _ t)  = releaseTargetsFuel k lays t
  releaseTargetsFuel k lays (TLArray _ t) = releaseTargetsFuel k lays t
  releaseTargetsFuel k lays (TProd ts)    = fields k lays ts
  releaseTargetsFuel _ _    _             = []

  fields : Nat -> LayoutTable -> List Ty -> List Nat
  fields _ _ [] = []
  fields k lays (t :: ts) = releaseTargetsFuel k lays t ++ fields k lays ts

public export
releaseTargets : LayoutTable -> Ty -> List Nat
releaseTargets lays = releaseTargetsFuel (S (sumCount lays)) lays

public export
sccPopName : String
sccPopName = "__idris_release_scc_pop"

-- Unboxed sums with no managed components own no heap cell and need no drop.
-- A zero-width slot can sit at the end of the allocation and has no byte to load.
public export
managedSlot : LayoutTable -> FieldSlot -> Bool
managedSlot lays slot = slot.byteSize /= 0 && case slot.ty of
  TSum sid => case findSum sid lays of
    Just si => si.needsRC
    Nothing => slot.isDmpPtr
  _ => isManagedTy slot.ty

public export sumNeedsReleaseHelper : LayoutTable -> SumLayoutInfo -> Bool
sumNeedsReleaseHelper lays si =
  sumHasHeapCell si.repr && any (any (managedSlot lays) . ctorFields) si.ctors
