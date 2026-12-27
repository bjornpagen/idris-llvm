-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.LLVM.Release

import Array
import Concurrent.Parallel
import Control.WellFounded
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Pass.Layout
import UOp.Pass.STTables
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

writeSumEntry : Bool -> SumTable s a -> Nat -> a -> ST s (Maybe VerifyError)
writeSumEntry unique (Slots layouts rows) sid val = case sumPosition sid layouts of
  Nothing => pure (Just (ErrOpenType (TSum sid)))
  Just (Element slot room) =>
    ifST unique
      (do Nothing <- readSTArray rows slot {ok = room} | Just _ => pure (Just (ErrDuplicateSum sid))
          writeSTArray rows slot {ok = room} (Just val); pure Nothing)
      (writeSTArray rows slot {ok = room} (Just val) >> pure Nothing)

-- Reject missing sum layouts explicitly instead of dropping writes.
export putSumEntryChecked : SumTable s a -> Nat -> a -> ST s (Maybe VerifyError)
putSumEntryChecked = writeSumEntry False

-- A definition has one owner; inserting twice is rejected.
export insertOwner : SumTable s a -> Nat -> a -> ST s (Maybe VerifyError)
insertOwner = writeSumEntry True

public export
managedSlot : LayoutTable -> FieldSlot -> Bool
managedSlot lays = managedSlotWith (\sid => (.needsRC) <$> findSum sid lays)

-- Delegate closed-sum verification directly to `UOp.Pass.Layout.checkFnClosedTys`
-- (single admission authority covering return, params, PHIs, nodes, CAtom, Reuse, Field, TakeFields).
export
coversSumLayouts : LayoutTable -> UIRModule -> Either VerifyError ()
coversSumLayouts lays uir = traverse_ (checkFnClosedTys lays) uir.fns

public export sumReleaseName, sumReleaseChildName : Nat -> String
sumReleaseName      sid = "__idris_release_sum_" ++ show sid
sumReleaseChildName sid = "__idris_release_children_sum_" ++ show sid

public export sccPopName : String
sccPopName = "__idris_release_scc_pop"

-- Sealed single managed helper graph projection over A6's `LayoutPlan`.
-- Private constructor forbids forged orders or record updates; helper edges
-- and SCCs come straight from `LayoutPlan` with zero Tarjan rebuild.
export
data SumOrder : (tbl : LayoutTable) -> Type where
  MkSumOrder : (plan : LayoutPlan tbl) ->
               (Vector tbl.sumCount Nat, Vector tbl.sumCount (List (Fin tbl.sumCount))) ->
               SumOrder tbl

export
(.plan) : SumOrder tbl -> LayoutPlan tbl
(.plan) (MkSumOrder p _) = p

export
(.helperAdj) : {tbl : LayoutTable} -> SumOrder tbl -> Vector tbl.sumCount (List (Fin tbl.sumCount))
(.helperAdj) (MkSumOrder _ (_, adj)) = adj

export
(.helperSccs) : {tbl : LayoutTable} -> SumOrder tbl -> List (List (Fin tbl.sumCount))
(.helperSccs) (MkSumOrder p _) = layoutPlanReleaseSccs p

export
slotOfSum : (tbl : LayoutTable) -> Nat -> Maybe (Fin tbl.sumCount)
slotOfSum tbl sid = sumSlot sid tbl >>= checkIndex tbl.sumCount

||| Build sealed O(1) `SumOrder` directly from A6's proved `LayoutPlan tbl`
||| in a single `layoutPlanEvalOrder` pass (zero reachability or SCC rebuild).
export
buildSumOrder : (tbl : LayoutTable) -> LayoutPlan tbl -> SumOrder tbl
buildSumOrder tbl plan =
  MkSumOrder plan $ runST (\s => do
    leafCntArr   <- newSTArray {s} (sumCount tbl) (the Nat 1)
    helperAdjArr <- newSTArray {s} (sumCount tbl) (the (List (Fin tbl.sumCount)) [])
    let readLeaf : Ty -> ST s Nat
        readLeafList : List Ty -> ST s Nat
        readLeaf (TSum sid) = maybe (pure 1) (\(Element sl ok) => readSTArray leafCntArr sl {ok}) (sumPosition sid tbl)
        readLeaf (TProd ts) = readLeafList ts
        readLeaf TBuilder   = pure 4
        readLeaf _          = pure 1
        readLeafList []        = pure 0
        readLeafList (t :: ts) = [| (+) (readLeaf t) (readLeafList ts) |]
    forEachST (layoutPlanEvalOrder plan) (\fi => do
      let si = index1 tbl.bySlot fi
      lc <- case si.repr of
              SLInlineProd slots _       => readLeafList (map snd slots)
              SLInlineOption _ _ slots _ => S <$> readLeafList (map snd slots)
              SLInlineEither a _ b _ _   => [| S ([| max (readLeaf a) (readLeaf b) |]) |]
              _                          => pure 1
      let edges = if si.releasesFields then (layoutPlanEntry plan fi).helperEdges else []
      writeSTArrayNat leafCntArr (finToNat fi) lc
      writeSTArrayNat helperAdjArr (finToNat fi) edges)
    pure (!(freezeSTArray leafCntArr), !(freezeSTArray helperAdjArr)))

export
0 buildSumOrderPlan : (tbl : LayoutTable) -> (p : LayoutPlan tbl) -> (buildSumOrder tbl p).plan = p
buildSumOrderPlan _ _ = Refl

||| Sealed bottom-up eliminator running `step` once per distinct sum slot in
||| `layoutPlanEvalOrder` (zero duplicated topological walks).
export
foldSumOrderST : {tbl : LayoutTable} -> (order : SumOrder tbl) -> a ->
                 ((Fin tbl.sumCount -> ST s a) -> Fin tbl.sumCount -> ST s (Either e a)) ->
                 ST s (Either e (Vector tbl.sumCount a))
foldSumOrderST {tbl} (MkSumOrder plan _) defVal step = do
  arr <- newSTArray {s} (sumCount tbl) defVal
  errRef <- newSTRef (the (Maybe e) Nothing)
  let readSlot : Fin tbl.sumCount -> ST s a
      readSlot sl = readSTArray arr (finToNat sl) {ok = finLT sl}
  forEachST (layoutPlanEvalOrder plan) (\fi =>
    whenST (isNothing !(readSTRef errRef)) $ do
      case !(step readSlot fi) of
        Left err => writeSTRef errRef (Just err)
        Right v  => writeSTArrayNat arr (finToNat fi) v)
  Nothing <- readSTRef errRef | Just err => pure (Left err)
  Right <$> freezeSTArray arr

-- Direct structural traversal failing closed on missing `TSum` IDs.
mutual
  collectTargetSlots : {tbl : LayoutTable} -> Bool -> SumOrder tbl -> Ty -> Either VerifyError (List (Fin tbl.sumCount))
  collectTargetSlots isMut order (TSum sid) =
    case slotOfSum tbl sid of
      Nothing => Left (ErrOpenType (TSum sid))
      Just fi => let e = layoutPlanEntry order.plan fi
                 in Right (if isMut then e.mutReach else e.helperReach)
  collectTargetSlots _     order (TIORef t)    = collectTargetSlots False order t
  collectTargetSlots _     order (TIOArray t)  = collectTargetSlots False order t
  collectTargetSlots isMut order (TArray _ t)  = collectTargetSlots isMut order t
  collectTargetSlots isMut order (TLArray _ t) = collectTargetSlots isMut order t
  collectTargetSlots isMut order (TProd ts)    = collectTargetSlotsList isMut order ts
  collectTargetSlots _     _     _             = Right []

  collectTargetSlotsList : {tbl : LayoutTable} -> Bool -> SumOrder tbl -> List Ty -> Either VerifyError (List (Fin tbl.sumCount))
  collectTargetSlotsList _     _     []        = Right []
  collectTargetSlotsList isMut order (t :: ts) = [| (++) (collectTargetSlots isMut order t) (collectTargetSlotsList isMut order ts) |]

export releaseTargetSlotsOf, mutTargetSlotsOf : {tbl : LayoutTable} -> SumOrder tbl -> Ty -> Either VerifyError (List (Fin tbl.sumCount))
releaseTargetSlotsOf = collectTargetSlots False
mutTargetSlotsOf     = collectTargetSlots True

mutual
  leafCountCheckedWith : {tbl : LayoutTable} -> Vector tbl.sumCount Nat -> Ty -> Either VerifyError Nat
  leafCountCheckedWith vec (TSum sid) =
    maybe (Left (ErrOpenType (TSum sid))) (Right . index1 vec) (slotOfSum tbl sid)
  leafCountCheckedWith vec (TProd ts) = leafSumCheckedWith vec ts
  leafCountCheckedWith _ TBuilder     = Right 4
  leafCountCheckedWith _ _            = Right 1

  leafSumCheckedWith : {tbl : LayoutTable} -> Vector tbl.sumCount Nat -> List Ty -> Either VerifyError Nat
  leafSumCheckedWith _ [] = Right 0
  leafSumCheckedWith vec (t :: ts) = [| (+) (leafCountCheckedWith vec t) (leafSumCheckedWith vec ts) |]

||| Fail-closed flattened scalar/pointer leaf count (rejects missing `TSum` IDs).
export
resultLeafCountChecked : {tbl : LayoutTable} -> SumOrder tbl -> Ty -> Either VerifyError Nat
resultLeafCountChecked (MkSumOrder _ (cnts, _)) = leafCountCheckedWith cnts

||| Dense descent rank: `HeapBoxed => 0`, `HeapNullable => 1`, `ByValueInline => S (S inlineRank)`.
slotRank : {tbl : LayoutTable} -> SumOrder tbl -> Fin tbl.sumCount -> Nat
slotRank order fi = let e = layoutPlanEntry order.plan fi in case e.edgeKind of
  HeapBoxed     => 0
  HeapNullable  => 1
  ByValueInline => S (S e.inlineRank)

||| O(1) layout info + strict descent rank for `RcFast`/`Drop` `SizeAccessible` walks.
export
rankOfSum : {tbl : LayoutTable} -> SumOrder tbl -> Nat -> Maybe (SumLayoutInfo, Nat)
rankOfSum order sid = do
  entry <- layoutPlanLookup tbl order.plan sid
  pure (index1 tbl.bySlot entry.slot, slotRank order entry.slot)

releaseSlotsAt : {tbl : LayoutTable} -> (bound : Nat) -> (0 acc : SizeAccessible bound) ->
                 SumOrder tbl -> Ty -> Either VerifyError (List (Fin tbl.sumCount))
releaseSlotsAt bound acc order (TProd ts) = go bound acc ts
  where
    go : (b : Nat) -> (0 a : SizeAccessible b) -> List Ty -> Either VerifyError (List (Fin tbl.sumCount))
    go _ _ []        = Right []
    go b a (t :: rs) = [| (++) (releaseSlotsAt b a order t) (go b a rs) |]
releaseSlotsAt bound (Access rec) order (TSum sid) = case rankOfSum order sid of
  Nothing => Left (ErrOpenType (TSum sid))
  Just (si, rk) => if not si.needsRC then Right [] else
    let step : Ty -> Either VerifyError (List (Fin tbl.sumCount))
        step t = case decLTE (S rk) bound of
          EYes lt => releaseSlotsAt rk (rec rk lt) order t
          ENo _   => Left (ErrOpenType (TSum sid))
        stepAll : List Ty -> Either VerifyError (List (Fin tbl.sumCount))
        stepAll []        = Right []
        stepAll (t :: rs) = [| (++) (step t) (stepAll rs) |]
    in case si.repr of
      SLNullPtrOption _ _ _ ty   => step ty
      SLInlineProd slots _       => stepAll (map snd slots)
      SLInlineOption _ _ slots _ => stepAll (map snd slots)
      SLInlineEither a _ b _ _   => if a == b then step a else [| (++) (step a) (step b) |]
      _ => maybe (Left (ErrOpenType (TSum sid))) (Right . pure) (slotOfSum tbl sid)
releaseSlotsAt bound acc order (TIORef t)    = releaseSlotsAt bound acc order t
releaseSlotsAt bound acc order (TIOArray t)  = releaseSlotsAt bound acc order t
releaseSlotsAt bound acc order (TArray _ t)  = releaseSlotsAt bound acc order t
releaseSlotsAt bound acc order (TLArray _ t) = releaseSlotsAt bound acc order t
releaseSlotsAt _ _ _ _ = Right []

||| Fail-closed release-boundary heap-sum slots preserving field multiplicity
||| across products and inline sums while sharing identical inline-either arms.
export
releaseTargetSlotsExact : {tbl : LayoutTable} -> SumOrder tbl -> Ty -> Either VerifyError (List (Fin tbl.sumCount))
releaseTargetSlotsExact {tbl} order ty =
  let b = 3 + sumCount tbl
  in releaseSlotsAt b (sizeAccessible b) order ty
