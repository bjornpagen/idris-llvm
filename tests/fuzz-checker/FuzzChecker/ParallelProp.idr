-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Property 3: `Core.ParallelCheck` topological wave partition, independent
||| wave & LPT verification, input-permutation determinism, empirical
||| `setSlotComm` / `mergeIntoSlots` arrival-order invariance, error contracts,
||| and planted intra-wave dependency conflict kill.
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

------------------------------------------------------------------------------
-- Arrival-Order Invariance (`setSlotComm` / `mergeIntoSlots`)
------------------------------------------------------------------------------

mkArtifacts : (n : Nat) -> List Nat -> List Bits64 -> List (CheckedArtifact n)
mkArtifacts n order digs = mapMaybe mkOne order
  where
    atBits : Nat -> List Bits64 -> Bits64
    atBits _ [] = 0
    atBits Z (x :: _) = x
    atBits (S k) (_ :: xs) = atBits k xs

    mkOne : Nat -> Maybe (CheckedArtifact n)
    mkOne idx = map (\fi => MkCheckedArtifact fi (atBits idx digs) (S idx)) (natToFin idx n)

artifactSummary : List (CheckedArtifact n) -> List (Nat, Bits64)
artifactSummary = map (\a => (finToNat a.slot, a.ttcDigest))

------------------------------------------------------------------------------
-- Mutated Wave Plan (Planted Intra-Wave Dependency Conflict)
------------------------------------------------------------------------------

mergeFirstTwoWaves : {n : Nat} -> (b : CoreBudget) -> UnitGraph n -> ParallelPlan n (pCoreCount b) -> ParallelPlan n (pCoreCount b)
mergeFirstTwoWaves b g plan = case plan.phase2Waves of
  (w0 :: w1 :: rest) =>
    let mergedUnits = sortBy (\x, y => compare (finToNat x) (finToNat y)) (w0.units ++ w1.units)
        bks   = assignLptBuckets b g mergedUnits
        costs = map (\u => (index u g.units).cost) mergedUnits
        work  = foldl (+) 0 costs
        crit  = foldl max 0 costs
        mspan = foldl (\m, bk => max m bk.load) 0 bks
        w0'   = MkWave 0 work crit mspan Phase2BodyCheck mergedUnits bks
        rest' = reindex 1 rest
        waves' = w0' :: rest'
    in MkParallelPlan b plan.phase1Order waves'
         (foldl (\a, w => a + w.waveWork) 0 waves')
         (foldl (\a, w => a + w.criticalCost) 0 waves')
         (foldl (\a, w => a + w.makespan) 0 waves')
  _ => plan
  where
    reindex : Nat -> List (Wave n (pCoreCount b)) -> List (Wave n (pCoreCount b))
    reindex _ [] = []
    reindex i (w :: ws) = { waveIdx := i } w :: reindex (S i) ws

------------------------------------------------------------------------------
-- Feature Extraction & Main Property Check
------------------------------------------------------------------------------

hasDupStr : List String -> Bool
hasDupStr [] = False
hasDupStr (x :: xs) = elem x xs || hasDupStr xs

hasTiedCost : List RawUnit -> Bool
hasTiedCost us = hasDupNat (map (\u => max 1 u.cost) us)
  where
    hasDupNat : List Nat -> Bool
    hasDupNat [] = False
    hasDupNat (x :: xs) = elem x xs || hasDupNat xs

collectParFeats : ParallelCase -> Maybe (Nat, Nat) -> List (Situation ParFeat)
collectParFeats c mWaveStats =
  let coreF = if pCoreCount c.budget == 1 then [Single PFSingleCore] else [Single PFManyCores]
      kindF = case c.kind of
        DagCycle     => [Single PFCycle]
        DagSelfDep   => [Single PFSelfDep]
        DagDuplicate => []
        DagAcyclic   =>
          let emptyF = if null c.units then [Single PFEmpty] else []
              zeroF  = if any (\u => u.cost == 0) c.units then [Single PFZeroCost] else []
              tiedF  = if hasTiedCost c.units then [Single PFTiedCosts] else []
              dupF   = if any (\u => hasDupStr u.deps) c.units then [Single PFDupDeps] else []
              extF   = if any (\u => any (\d => d == "Prelude" || d == "Data.List") u.deps) c.units then [Single PFExtDeps] else []
              shapeF = case mWaveStats of
                Nothing => []
                Just (nWaves, maxW) =>
                  (if nWaves >= 3 && maxW == 1 then [Single PFChain] else [])
                  ++ (if nWaves >= 3 && maxW >= 2 then [Single PFDiamond] else [])
                  ++ (if maxW >= 2 then [Single PFWideLayer] else [])
          in emptyF ++ zeroF ++ tiedF ++ dupF ++ extF ++ shapeF
  in coreF ++ kindF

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
    -- 1. Build canonical graph from both original and randomly permuted input
    (n1 ** g1) <- either (\e => Left ("buildUnitGraph(orig) failed: " ++ show e)) Right (buildUnitGraph c.units)
    (n2 ** g2) <- either (\e => Left ("buildUnitGraph(shuf) failed: " ++ show e)) Right (buildUnitGraph c.shuffledUnits)
    -- 2. Plan waves on both
    p1 <- either (\e => Left ("planParallelWaves(orig) failed: " ++ show e)) Right (planParallelWaves c.budget g1)
    p2 <- either (\e => Left ("planParallelWaves(shuf) failed: " ++ show e)) Right (planParallelWaves c.budget g2)
    -- 3. Independent pure oracle verifies all invariants on BOTH plans
    verifyPlanIndependent g1 p1
    verifyPlanIndependent g2 p2
    -- 4. SUT's own `verifyWaveIndependence` must agree and match counts
    cert1 <- either (\vs => Left ("verifyWaveIndependence failed: " ++ show vs)) Right (verifyWaveIndependence g1 p1)
    unless (cert1.unitCount == n1 && cert1.waveCount == length p1.phase2Waves) $
      Left "WaveCertificate counts disagree with plan"
    -- 5. Permutation determinism via Oracle.agree: exact identical waves & LPT buckets!
    let snap1 = snapshotPlan g1 p1
        snap2 = snapshotPlan g2 p2
    case agree (exactShow {a = PlanSnapshot}) (MkSides ("OrigOrder", snap1) ("PermutedOrder", snap2) []) of
      Left d  => Left ("plan/LPT not invariant under input permutation: " ++ show d)
      Right () => Right ()
    -- 6. Empirical `setSlotComm` / `deterministicMergeOrder` arrival permutation invariance
    let canonicalOrder = map finToNat (toList (range {len = n1}))
        artsCanon = mkArtifacts n1 canonicalOrder c.digests
        artsPerm  = mkArtifacts n1 c.arrivalPerm c.digests
        merged1 = artifactSummary (deterministicMergeOrder artsCanon)
        merged2 = artifactSummary (deterministicMergeOrder artsPerm)
    case agree (exactShow {a = List (Nat, Bits64)}) (MkSides ("CanonArrival", merged1) ("ShuffledArrival", merged2) []) of
      Left d  => Left ("deterministicMergeOrder not invariant under arrival permutation: " ++ show d)
      Right () => Right ()
    Right (collectParFeats c (Just (cert1.waveCount, cert1.maxWidth)))

killIntraWaveConflict : Kill ParallelCase
killIntraWaveConflict = MkKill
  "intra-wave-conflict"
  "merging dependent waves into the same wave must be caught by independent wave verifier"
  (\c => case c.kind of
    DagAcyclic => case buildUnitGraph c.units of
      Left _ => Right ()
      Right (_ ** g) => case planParallelWaves c.budget g of
        Left _ => Right ()
        Right plan => verifyPlanIndependent g (mergeFirstTwoWaves c.budget g plan)
    _ => Right ())

requiredParSituations : List (Situation ParFeat)
requiredParSituations =
  [ Single PFEmpty, Single PFChain, Single PFDiamond, Single PFWideLayer
  , Single PFDupDeps, Single PFExtDeps, Single PFZeroCost, Single PFTiedCosts
  , Single PFSingleCore, Single PFManyCores, Single PFCycle, Single PFSelfDep
  ]

public export
parallelWavesProperty : NamedProperty
parallelWavesProperty = named "checker-parallel-waves" $ explore $ MkExploreSpec
  (Plain genParallelCase)
  requiredParSituations
  checkParallelCase
  show
  []
  [killIntraWaveConflict]
  (MkBudget 80 120 Nothing (Bounded 400))
