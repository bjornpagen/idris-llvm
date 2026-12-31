-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Property 3: `Core.ParallelCheck` topological wave partition, independent verification,
||| input-permutation invariance, error contracts, and planted conflict kill.
module FuzzChecker.ParallelProp

import Core.ParallelCheck
import Data.Fin
import Data.List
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

refusedAs : GraphError -> ParFeat
refusedAs (CyclicDependency _) = pfCycle
refusedAs (SelfDependency _) = pfSelfDep
refusedAs (DuplicateUnit _) = pfDuplicate

checkWith : (List RawUnit -> Either GraphError (n ** UnitGraph n)) -> ParallelCase -> Either String (List (Situation ParFeat))
checkWith build c = map (Single (if pCoreCount c.budget == 1 then pfSingleCore else pfManyCores) ::) $ case c.refusal of
  Just want => case build c.units >>= \(_ ** g) => map (const ()) (planParallelWaves c.budget g) of
    Left e => if refusedAs e == want then Right [Single want] else Left ("expected " ++ show want ++ ", got: " ++ show e)
    Right _ => Left (show want ++ " graph unexpectedly planned")
  Nothing => do
    (n1 ** g1) <- mapFst show (build c.units)
    (n2 ** g2) <- mapFst show (build c.shuffledUnits)
    p1 <- mapFst show (planParallelWaves c.budget g1)
    p2 <- mapFst show (planParallelWaves c.budget g2)
    verifyPlanIndependent g1 p1
    verifyPlanIndependent g2 p2
    cert1 <- mapFst show (verifyWaveIndependence g1 p1)
    unless (cert1.unitCount == n1 && cert1.waveCount == length p1.phase2Waves) $
      Left "WaveCertificate counts disagree with plan"
    mapFst show (agree (exactShow {a = PlanSnapshot}) (MkSides ("OrigOrder", snapshotPlan g1 p1) ("PermutedOrder", snapshotPlan g2 p2) []))
    let (deep, width) = (cert1.waveCount >= 3, cert1.maxWidth)
    Right $ map (Single . fst) $ filter snd
      [ (pfEmpty, null c.units), (pfZeroCost, any (\u => u.cost == 0) c.units)
      , (pfTiedCosts, hasDup (map (\u => max (the Nat 1) u.cost) c.units)), (pfDupDeps, any (hasDup . (.deps)) c.units)
      , (pfExtDeps, any (any (\d => d == "Prelude" || d == "Data.List") . (.deps)) c.units)
      , (pfChain, deep && width == 1), (pfDiamond, deep && width >= 2), (pfWideLayer, width >= 2) ]

killIntraWaveConflict : Kill ParallelCase
killIntraWaveConflict = MkKill "intra-wave-conflict"
  "merging dependent waves into the same wave must be caught by independent wave verifier" $ \c =>
  either (const (Right ())) (\(_ ** g) =>
    either (const (Right ())) (verifyPlanIndependent g . mergeFirstTwoWaves c.budget g) (planParallelWaves c.budget g))
    (buildUnitGraph c.units)

killMissedDuplicate : Kill ParallelCase
killMissedDuplicate = MkKill "missed-duplicate" "a graph built from one of two units of a name must be caught" $
  map (const ()) . checkWith (buildUnitGraph . nubBy (\a, b => a.name == b.name))

public export
parallelWavesProperty : NamedProperty
parallelWavesProperty = named "checker-parallel-waves" $ explore $ MkExploreSpec
  (Plain genParallelCase) (map Single (allFiniteList ParFeat)) (checkWith buildUnitGraph) show [] [killIntraWaveConflict, killMissedDuplicate]
  (MkBudget 80 120 Nothing (Bounded 400))
