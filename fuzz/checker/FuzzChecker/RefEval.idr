-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` independent topological wave & LPT verifier for `Core.ParallelCheck`.
module FuzzChecker.RefEval

import Core.ParallelCheck
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.Vect

%default total

public export
record PlanSnapshot where
  constructor MkPlanSnapshot
  unitNames     : List String
  waveUnitIdxs  : List (List Nat)
  waveBuckets   : List (List (Nat, Nat, List Nat))
  totalWork, criticalPath, scheduledSpan : Nat

public export
Eq PlanSnapshot where
  a == b = a.unitNames == b.unitNames && a.waveUnitIdxs == b.waveUnitIdxs
        && a.waveBuckets == b.waveBuckets && a.totalWork == b.totalWork
        && a.criticalPath == b.criticalPath && a.scheduledSpan == b.scheduledSpan

public export
Show PlanSnapshot where
  show s = "PlanSnapshot(units=" ++ show (length s.unitNames) ++ ", waves=" ++ show s.waveUnitIdxs
        ++ ", work=" ++ show s.totalWork ++ ", crit=" ++ show s.criticalPath ++ ", span=" ++ show s.scheduledSpan ++ ")"

public export
snapshotPlan : {n, p : Nat} -> UnitGraph n -> ParallelPlan n p -> PlanSnapshot
snapshotPlan g plan = MkPlanSnapshot
  (map (.name) (toList g.units))
  (map (map finToNat . (.units)) plan.phase2Waves)
  (map (map (\b => (b.workerIdx, b.load, map finToNat b.tasks)) . toList . (.buckets)) plan.phase2Waves)
  plan.totalWork plan.criticalPath plan.scheduledSpan

isStrictlySortedNat : List Nat -> Bool
isStrictlySortedNat (a :: b :: rest) = a < b && isStrictlySortedNat (b :: rest)
isStrictlySortedNat _ = True

public export
verifyPlanIndependent : {n, p : Nat} -> UnitGraph n -> ParallelPlan n p -> Either String ()
verifyPlanIndependent {n} g plan = do
  waveOf <- collectWaves 0 plan.phase2Waves SM.empty
  let allIdxs = map finToNat (toList (range {len = n}))
      missing = filter (isNothing . (`SM.lookup` waveOf)) allIdxs
  unless (null missing) $ Left ("missing unit slots in waves: " ++ show missing)
  unless (length (SM.keys waveOf) == n) $ Left "wave map size /= n"
  traverse_ (checkUnit waveOf) (toList g.units)
  traverse_ checkWave plan.phase2Waves
  unless (plan.totalWork == sum (map (.waveWork) plan.phase2Waves)) $ Left "totalWork mismatch"
  unless (plan.criticalPath == sum (map (.criticalCost) plan.phase2Waves)) $ Left "criticalPath mismatch"
  unless (plan.scheduledSpan == sum (map (.makespan) plan.phase2Waves)) $ Left "scheduledSpan mismatch"
  unless (map finToNat plan.phase1Order == allIdxs) $ Left "phase1Order mismatch"
  where
    collectWaves : Nat -> List (Wave n p) -> SM.SortedMap Nat Nat -> Either String (SM.SortedMap Nat Nat)
    collectWaves _ [] m = Right m
    collectWaves expIdx (w :: ws) m = do
      unless (w.waveIdx == expIdx) $ Left "wave index mismatch"
      unless (not (null w.units)) $ Left "empty wave"
      unless (isStrictlySortedNat (map finToNat w.units)) $ Left "wave units not sorted"
      m1 <- foldlM (\acc, u => let k = finToNat u in maybe (Right (SM.insert k w.waveIdx acc))
              (\prev => Left ("duplicate unit " ++ show k ++ " in waves " ++ show prev)) (SM.lookup k acc)) m w.units
      collectWaves (S expIdx) ws m1

    checkUnit : SM.SortedMap Nat Nat -> CheckUnit n -> Either String ()
    checkUnit wMap cu = do
      Just wu <- pure (SM.lookup (finToNat cu.slot) wMap) | Nothing => Left ("unit missing wave: " ++ cu.name)
      depWaves <- traverse (\d => maybe (Left "dep missing wave") (Right . (d,)) (SM.lookup (finToNat d) wMap)) cu.deps
      for_ depWaves $ \(d, wd) =>
        if wd == wu then Left ("intra-wave conflict: " ++ cu.name)
        else if wd > wu then Left ("backward edge: " ++ cu.name)
        else Right ()
      let expW = case depWaves of [] => 0; ds => S (foldl (\mx, (_, wd) => max mx wd) 0 ds)
      unless (wu == expW) $ Left ("non-minimal wave for " ++ cu.name)

    checkWave : Wave n p -> Either String ()
    checkWave w = do
      let costs = map (\u => (index u g.units).cost) w.units
      unless (w.waveWork == sum costs) $ Left "waveWork mismatch"
      unless (w.criticalCost == foldl max 0 costs) $ Left "criticalCost mismatch"
      for_ (toList w.buckets) $ \bk =>
        unless (bk.load == sum (map (\u => (index u g.units).cost) bk.tasks)) $ Left "bucket load mismatch"
      unless (w.makespan == foldl (\m, bk => max m bk.load) 0 (toList w.buckets)) $ Left "makespan mismatch"
      unless (sort (concatMap (map finToNat . (.tasks)) (toList w.buckets)) == map finToNat w.units) $
        Left "bucket task partition mismatch"
