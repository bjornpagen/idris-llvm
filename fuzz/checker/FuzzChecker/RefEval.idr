-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` independent topological wave & LPT verifier for
||| `Core.ParallelCheck`.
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

||| Canonical comparable summary of a `ParallelPlan` (independent of representation).
public export
record PlanSnapshot where
  constructor MkPlanSnapshot
  unitNames     : List String
  waveUnitIdxs  : List (List Nat)
  waveBuckets   : List (List (Nat, Nat, List Nat))
  totalWork     : Nat
  criticalPath  : Nat
  scheduledSpan : Nat

public export
Eq PlanSnapshot where
  a == b = a.unitNames == b.unitNames
        && a.waveUnitIdxs == b.waveUnitIdxs
        && a.waveBuckets == b.waveBuckets
        && a.totalWork == b.totalWork
        && a.criticalPath == b.criticalPath
        && a.scheduledSpan == b.scheduledSpan

public export
Show PlanSnapshot where
  show s = "PlanSnapshot(units=" ++ show (length s.unitNames)
        ++ ", waves=" ++ show s.waveUnitIdxs
        ++ ", work=" ++ show s.totalWork
        ++ ", crit=" ++ show s.criticalPath
        ++ ", span=" ++ show s.scheduledSpan ++ ")"

public export
snapshotPlan : {n, p : Nat} -> UnitGraph n -> ParallelPlan n p -> PlanSnapshot
snapshotPlan g plan =
  MkPlanSnapshot
    (map (.name) (toList g.units))
    (map (\w => map finToNat w.units) plan.phase2Waves)
    (map (\w => map (\b => (b.workerIdx, b.load, map finToNat b.tasks)) (toList w.buckets)) plan.phase2Waves)
    plan.totalWork
    plan.criticalPath
    plan.scheduledSpan

isStrictlySortedNat : List Nat -> Bool
isStrictlySortedNat [] = True
isStrictlySortedNat [_] = True
isStrictlySortedNat (a :: b :: rest) = a < b && isStrictlySortedNat (b :: rest)

||| Completely independent pure oracle verifying every mathematical invariant of
||| `planParallelWaves`: exact `0..n-1` partition, 0 cycles, 0 intra-wave
||| conflicts, 0 backward edges, exact minimum topological wave depth, exact
||| worker bucket partition & loads, and exact work/criticalPath/makespan sums.
public export
verifyPlanIndependent : {n, p : Nat} -> UnitGraph n -> ParallelPlan n p -> Either String ()
verifyPlanIndependent {n} g plan = do
  waveOf <- collectWaves 0 plan.phase2Waves SM.empty
  let allIdxs = map finToNat (toList (range {len = n}))
  let missing = filter (\i => isNothing (SM.lookup i waveOf)) allIdxs
  unless (null missing) $ Left ("missing unit slots in waves: " ++ show missing)
  unless (length (SM.keys waveOf) == n) $ Left "wave map size /= n"
  traverse_ (checkUnit waveOf) (toList g.units)
  traverse_ checkWave plan.phase2Waves
  let sumWork = foldl (\a, w => a + w.waveWork) 0 plan.phase2Waves
      sumCrit = foldl (\a, w => a + w.criticalCost) 0 plan.phase2Waves
      sumSpan = foldl (\a, w => a + w.makespan) 0 plan.phase2Waves
  unless (plan.totalWork == sumWork) $ Left "totalWork mismatch"
  unless (plan.criticalPath == sumCrit) $ Left "criticalPath mismatch"
  unless (plan.scheduledSpan == sumSpan) $ Left "scheduledSpan mismatch"
  unless (map finToNat plan.phase1Order == allIdxs) $ Left "phase1Order mismatch"
  Right ()
  where
    collectWaves : Nat -> List (Wave n p) -> SM.SortedMap Nat Nat -> Either String (SM.SortedMap Nat Nat)
    collectWaves _ [] m = Right m
    collectWaves expectedIdx (w :: ws) m = do
      unless (w.waveIdx == expectedIdx) $
        Left ("wave index mismatch: expected " ++ show expectedIdx ++ ", got " ++ show w.waveIdx)
      unless (not (null w.units)) $ Left ("empty wave at index " ++ show expectedIdx)
      unless (isStrictlySortedNat (map finToNat w.units)) $
        Left ("wave " ++ show expectedIdx ++ " units not strictly sorted")
      m1 <- addUnits w.waveIdx w.units m
      collectWaves (S expectedIdx) ws m1
      where
        addUnits : Nat -> List (Fin n) -> SM.SortedMap Nat Nat -> Either String (SM.SortedMap Nat Nat)
        addUnits _ [] acc = Right acc
        addUnits wi (u :: us) acc =
          let k = finToNat u
          in case SM.lookup k acc of
               Just prev => Left ("duplicate unit " ++ show k ++ " in waves " ++ show prev ++ " and " ++ show wi)
               Nothing   => addUnits wi us (SM.insert k wi acc)

    checkUnit : SM.SortedMap Nat Nat -> CheckUnit n -> Either String ()
    checkUnit wMap cu = do
      let Just wu = SM.lookup (finToNat cu.slot) wMap
            | Nothing => Left ("unit missing wave: " ++ cu.name)
      depWaves <- traverse (\d => case SM.lookup (finToNat d) wMap of
                                    Nothing => Left ("dep missing wave: " ++ show (finToNat d))
                                    Just wd => Right (d, wd)) cu.deps
      traverse_ (\(d, wd) =>
        if wd == wu then Left ("intra-wave dependency conflict: " ++ cu.name ++ " and " ++ (index d g.units).name ++ " both in wave " ++ show wu)
        else if wd > wu then Left ("backward edge: " ++ cu.name ++ "(w" ++ show wu ++ ") -> " ++ (index d g.units).name ++ "(w" ++ show wd ++ ")")
        else Right ()) depWaves
      let expectedW = case depWaves of
            [] => 0
            ds => S (foldl (\mx, (_, wd) => max mx wd) 0 ds)
      unless (wu == expectedW) $
        Left ("non-minimal wave for " ++ cu.name ++ ": got " ++ show wu ++ ", expected " ++ show expectedW)

    checkWave : Wave n p -> Either String ()
    checkWave w = do
      let costs = map (\u => (index u g.units).cost) w.units
          expWork = foldl (+) 0 costs
          expCrit = foldl max 0 costs
      unless (w.waveWork == expWork) $ Left ("waveWork mismatch in wave " ++ show w.waveIdx)
      unless (w.criticalCost == expCrit) $ Left ("criticalCost mismatch in wave " ++ show w.waveIdx)
      traverse_ (\bk =>
        let bLoad = foldl (\a, u => a + (index u g.units).cost) 0 bk.tasks
        in unless (bk.load == bLoad) $ Left ("bucket load mismatch in wave " ++ show w.waveIdx)) (toList w.buckets)
      let expSpan = foldl (\m, bk => max m bk.load) 0 (toList w.buckets)
      unless (w.makespan == expSpan) $ Left ("makespan mismatch in wave " ++ show w.waveIdx)
      let flatTasks = sort (concatMap (\bk => map finToNat bk.tasks) (toList w.buckets))
      let waveIdxs  = map finToNat w.units
      unless (flatTasks == waveIdxs) $
        Left ("bucket task partition mismatch in wave " ++ show w.waveIdx)
