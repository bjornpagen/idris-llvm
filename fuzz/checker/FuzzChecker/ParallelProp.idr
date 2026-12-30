-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Property 3: `Core.ParallelCheck` topological wave partition, independent verification,
||| input-permutation & arrival-order invariance, error contracts, and planted conflict kill.
module FuzzChecker.ParallelProp

import Core.ParallelCheck
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import FuzzChecker.AST
import FuzzChecker.Gen
import FuzzChecker.RefEval
import Test.Search

%default total

mergeFirstTwoWaves : {n : Nat} -> (b : CoreBudget) -> UnitGraph n -> ParallelPlan n (pCoreCount b) -> ParallelPlan n (pCoreCount b)
mergeFirstTwoWaves b g plan = case plan.phase2Waves of
  (w0 :: w1 :: rest) =>
    let merged = sortBy (\x, y => compare (finToNat x) (finToNat y)) (w0.units ++ w1.units)
        bks = assignLptBuckets b g merged
        costs = map (\u => (index u g.units).cost) merged
        w0' = MkWave 0 (sum costs) (foldl max 0 costs) (foldl (\m, bk => max m bk.load) 0 bks) Phase2BodyCheck merged bks
        waves' = w0' :: zipWith (\i, w => { waveIdx := i } w) [1 .. length rest] rest
    in MkParallelPlan b plan.phase1Order waves'
         (sum (map (.waveWork) waves')) (sum (map (.criticalCost) waves')) (sum (map (.makespan) waves'))
  _ => plan

hasDup : Eq a => List a -> Bool
hasDup [] = False
hasDup (x :: xs) = elem x xs || hasDup xs

collectParFeats : ParallelCase -> Maybe (Nat, Nat) -> List (Situation ParFeat)
collectParFeats c mWaveStats =
  Single (if pCoreCount c.budget == 1 then pfSingleCore else pfManyCores) :: case c.kind of
    DagCycle     => [Single pfCycle]
    DagSelfDep   => [Single pfSelfDep]
    DagDuplicate => []
    DagAcyclic   => map Single $
      (if null c.units then [pfEmpty] else [])
      ++ (if any (\u => u.cost == 0) c.units then [pfZeroCost] else [])
      ++ (if hasDup (map (\u => max 1 u.cost) c.units) then [pfTiedCosts] else [])
      ++ (if any (hasDup . (.deps)) c.units then [pfDupDeps] else [])
      ++ (if any (any (\d => d == "Prelude" || d == "Data.List") . (.deps)) c.units then [pfExtDeps] else [])
      ++ case mWaveStats of
           Nothing => []
           Just (nWaves, maxW) =>
             (if nWaves >= 3 && maxW == 1 then [pfChain] else [])
             ++ (if nWaves >= 3 && maxW >= 2 then [pfDiamond] else [])
             ++ (if maxW >= 2 then [pfWideLayer] else [])

checkParallelCase : ParallelCase -> Either String (List (Situation ParFeat))
checkParallelCase c = case c.kind of
  DagSelfDep => case buildUnitGraph c.units of
    Left (SelfDependency _) => Right (collectParFeats c Nothing)
    Left e  => Left ("expected SelfDependency, got: " ++ show e)
    Right _ => Left "self-dependency graph unexpectedly succeeded"
  DagDuplicate => case buildUnitGraph c.units of
    Left (DuplicateUnit _) => Right (collectParFeats c Nothing)
    Left e  => Left ("expected DuplicateUnit, got: " ++ show e)
    Right _ => Left "duplicate-unit graph unexpectedly succeeded"
  DagCycle => case buildUnitGraph c.units of
    Left e => Left ("cycle graph failed buildUnitGraph: " ++ show e)
    Right (_ ** g) => case planParallelWaves c.budget g of
      Left (CyclicDependency _) => Right (collectParFeats c Nothing)
      Left e  => Left ("expected CyclicDependency, got: " ++ show e)
      Right _ => Left "cyclic graph unexpectedly planned waves!"
  DagAcyclic => do
    (n1 ** g1) <- mapFst show (buildUnitGraph c.units)
    (n2 ** g2) <- mapFst show (buildUnitGraph c.shuffledUnits)
    p1 <- mapFst show (planParallelWaves c.budget g1)
    p2 <- mapFst show (planParallelWaves c.budget g2)
    verifyPlanIndependent g1 p1
    verifyPlanIndependent g2 p2
    cert1 <- mapFst show (verifyWaveIndependence g1 p1)
    unless (cert1.unitCount == n1 && cert1.waveCount == length p1.phase2Waves) $
      Left "WaveCertificate counts disagree with plan"
    mapFst show (agree (exactShow {a = PlanSnapshot}) (MkSides ("OrigOrder", snapshotPlan g1 p1) ("PermutedOrder", snapshotPlan g2 p2) []))
    let mkArts = \ord => map (\a => (finToNat a.slot, a.ttcDigest)) $ deterministicMergeOrder $
          mapMaybe (\idx => map (\fi => MkCheckedArtifact fi (fromMaybe 0 (getAt idx c.digests)) (S idx)) (natToFin idx n1)) ord
    mapFst show (agree (exactShow {a = List (Nat, Bits64)})
      (MkSides ("CanonArrival", mkArts (map finToNat (toList (range {len = n1})))) ("ShuffledArrival", mkArts c.arrivalPerm) []))
    Right (collectParFeats c (Just (cert1.waveCount, cert1.maxWidth)))

killIntraWaveConflict : Kill ParallelCase
killIntraWaveConflict = MkKill "intra-wave-conflict"
  "merging dependent waves into the same wave must be caught by independent wave verifier" $ \c =>
  case c.kind of
    DagAcyclic => either (const (Right ())) (\(_ ** g) =>
      either (const (Right ())) (verifyPlanIndependent g . mergeFirstTwoWaves c.budget g) (planParallelWaves c.budget g))
      (buildUnitGraph c.units)
    _ => Right ()

public export
parallelWavesProperty : NamedProperty
parallelWavesProperty = named "checker-parallel-waves" $ explore $ MkExploreSpec
  (Plain genParallelCase) (map Single (allFiniteList ParFeat)) checkParallelCase show [] [killIntraWaveConflict]
  (MkBudget 80 120 Nothing (Bounded 400))
