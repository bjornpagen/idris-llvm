-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module FuzzUOp.Props

import Data.List
import Data.Maybe
import Test.Search
import UOp.Arena
import UOp.TargetProofs
import UOp.Schedule.Apply
import FuzzUOp.Model
import FuzzUOp.Gen
import FuzzUOp.WireGen
import FuzzUOp.Oracle

%default total

pairs : List (PipeFeat, PipeFeat)
pairs = [(HitDivConstNeg, HitZeroLeaks), (HitDivConstIntMin, HitZeroLeaks),
         (HitReusePair, HitDropSpec), (HitReusePair, HitZeroLeaks),
         (HitTrmcLoop, HitZeroLeaks), (HitArrayFuse, HitZeroLeaks),
         (HitSoAUnbox, HitArrayFuse), (HitDefuncLambda, HitZeroLeaks),
         (HitAegraphElim, HitZeroLeaks)]

pipelineSituations : List (Situation PipeFeat)
pipelineSituations = map Single (allFiniteList PipeFeat) ++ [Pair a b | (a,b) <- pairs]

wireSituations : List (Situation WireFeat)
wireSituations = map Single (allFiniteList WireFeat) ++
  [Pair a WFWireEvalParity | a <- [WFReduceNode, WFShuffleNode, WFSyncNode, WFVecPacked4F8, WFLop3Prmt]]

export
checkFuzzProgram : FuzzProgram -> Either String (List (Situation PipeFeat))
checkFuzzProgram fp = do
  traverse_ checkDevicePlan fp.devicePlan
  checked <- checkPipeline fp
  let fs = if isJust fp.devicePlan then HitDevicePlan :: checked else checked
  Right (map Single fs ++ [Pair a b | (a,b) <- pairs, elem a fs, elem b fs])

pipeline : String -> Steered PipeFeat FuzzProgram -> List ReplayToken -> Budget -> NamedProperty
pipeline label space kept budget = named ("uop-pipeline-" ++ label) $ explore $
  MkExploreSpec space pipelineSituations checkFuzzProgram show kept mutations budget

regression : String -> Steered PipeFeat FuzzProgram -> ReplayToken -> NamedProperty
regression label space tok = pipeline label space [tok] (MkBudget 30 40 (Just 100) (Bounded 450))

export
pureProperties : List NamedProperty
pureProperties =
  [ pipeline "core" fuzzProgramCoreSpace [] (MkBudget 50 70 (Just 450) (Bounded 250))
  -- An escaping view used to cause a store through an immutable array.
  , regression "arrayview" fuzzProgramArrayViewSpace
      (MkReplayToken "0.0.0.0.0.0.1.0.0.0.3.1.3.1.0.0.1.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.1.0.0.0.0.0.0.0.0.0.0.0.0.1")
  -- Counting a promoted cell as a dynamic allocation reports a false leak.
  , regression "static" fuzzProgramStaticSpace
      (MkReplayToken "b.0.0.0.0.0.3.0.1.1.1.0.1.2.0.0.0.0.0.0.0.4.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.1.0.0.0.0.7.0.0.0.0.0.0.0.0.0.1.0.0.0.0.0.0.0.0.0")
  -- The ownership pass can schedule a heap-valued select on the spine.
  , regression "where-heap" fuzzProgramWhereHeapSpace
      (MkReplayToken "0.0.0.0.0.0.1.0.0.0.0.1.1.0.1.0.0.0.0.0.0.0.0.1.0.0.0.0.0.0.0.0.0.0.0.5.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.1.0.0.0.0.1.0.0.0.3.0.0.1.0.0.0.0.0.0.1.0")
  , named "uop-wire-codec" $ explore $ MkExploreSpec wireCaseSpace wireSituations
      checkWireCase show [] [killCorruptedWireByte] (MkBudget 40 40 (Just 400) (Bounded 120))
  ]
