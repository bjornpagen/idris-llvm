-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.LLVM.Release

import Data.DPair
import Data.Nat
import Linear.ST
import UOp.Arena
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

-- A definition has one owner. Unlike a memo table, inserting it twice
-- would silently change which helper supplies the ABI to other shards.
export
insertOwner : SumTable s a -> Nat -> a -> ST s (Maybe VerifyError)
insertOwner (Slots layouts rows) sid val = case sumPosition sid layouts of
  Nothing => pure (Just (ErrOpenType (TSum sid)))
  Just (Element slot room) => do
    Nothing <- readSTArray rows slot {ok = room} | Just _ => pure (Just (ErrDuplicateSum sid))
    writeSTArray rows slot {ok = room} (Just val)
    pure Nothing

public export sumReleaseName, sumReleaseChildName : Nat -> String
sumReleaseName      sid = "__idris_release_sum_" ++ show sid
sumReleaseChildName sid = "__idris_release_children_sum_" ++ show sid

-- These are precisely the heap sum boundaries crossed by a full drop.
-- Containers, products, and inline unboxed sums are traversed inline;
-- only heap-backed sums start their own release step. Equal alternatives
-- share a payload, whereas product fields are separate owners.
mutual
  releaseTargetsFuel : Nat -> LayoutTable -> Ty -> List Nat -> List Nat
  releaseTargetsFuel k lays (TSum sid) rest = case findSum sid lays of
    Nothing => sid :: rest
    Just si => if not si.needsRC then rest else case k of
      Z => if sumHasHeapCell si.repr then sid :: rest else rest
      S j => case si.repr of
        SLNullPtrOption _ _ _ ty   => releaseTargetsFuel j lays ty rest
        SLInlineProd slots _       => fields j lays (map snd slots) rest
        SLInlineOption _ _ slots _ => fields j lays (map snd slots) rest
        SLInlineEither a _ b _ _ =>
          releaseTargetsFuel j lays a (if a == b then rest else releaseTargetsFuel j lays b rest)
        _ => sid :: rest
  releaseTargetsFuel k lays (TIORef t) rest    = releaseTargetsFuel k lays t rest
  releaseTargetsFuel k lays (TIOArray t) rest  = releaseTargetsFuel k lays t rest
  releaseTargetsFuel k lays (TArray _ t) rest  = releaseTargetsFuel k lays t rest
  releaseTargetsFuel k lays (TLArray _ t) rest = releaseTargetsFuel k lays t rest
  releaseTargetsFuel k lays (TProd ts) rest    = fields k lays ts rest
  releaseTargetsFuel _ _ _ rest = rest

  fields : Nat -> LayoutTable -> List Ty -> List Nat -> List Nat
  fields _ _ [] rest = rest
  fields k lays (t :: ts) rest = releaseTargetsFuel k lays t (fields k lays ts rest)

public export
releaseTargets : LayoutTable -> Ty -> List Nat
releaseTargets lays ty = releaseTargetsFuel (S (sumCount lays)) lays ty []

public export
sccPopName : String
sccPopName = "__idris_release_scc_pop"

public export
managedSlot : LayoutTable -> FieldSlot -> Bool
managedSlot lays = managedSlotWith (\sid => (.needsRC) <$> findSum sid lays)
