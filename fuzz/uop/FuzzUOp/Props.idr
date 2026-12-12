-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| First-class `Test.Search` property definitions (`uop-pipeline-45op`,
||| `uop-wire-codec-45op`) with closed `Finite` required `Situations`,
||| Witness-only steering, independent Good-Turing + 95% residual bounds,
||| deterministic shortlex shrinking, and 100%-killed planted `Kill` suites.
module FuzzUOp.Props

import Data.List
import Test.Search
import FuzzUOp.Model
import FuzzUOp.Gen
import FuzzUOp.WireGen
import FuzzUOp.Oracle

%default total

------------------------------------------------------------------------------
-- Required Situations (Every One MUST Be Reached Deterministically in Witness)
------------------------------------------------------------------------------

public export
pipelineSituations : List (Situation PipeFeat)
pipelineSituations =
  [ Single HitAegraphElim
  , Single HitDivConstNeg
  , Single HitDivConstPow2
  , Single HitDivConstOdd
  , Single HitDivConstIntMin
  , Single HitHwBitOps
  , Single HitFpStrictFma
  , Single HitDefuncLambda
  , Single HitZoneGuardElim
  , Single HitReusePair
  , Single HitDropSpec
  , Single HitTrmcLoop
  , Single HitSelfOrAccumLoop
  , Single HitFrameCycle
  , Single HitArrayFuse
  , Single HitSoAUnbox
  , Single HitMmaShflAsync
  , Single HitZeroLeaks
  , Pair HitDivConstNeg HitZeroLeaks
  , Pair HitDivConstIntMin HitZeroLeaks
  , Pair HitReusePair HitDropSpec
  , Pair HitReusePair HitZeroLeaks
  , Pair HitTrmcLoop HitZeroLeaks
  , Pair HitArrayFuse HitZeroLeaks
  , Pair HitSoAUnbox HitArrayFuse
  , Pair HitDefuncLambda HitZeroLeaks
  , Pair HitAegraphElim HitZeroLeaks
  ]

public export
wireSituations : List (Situation WireFeat)
wireSituations =
  [ Single WFGroup1Scalar
  , Single WFGroup2Control
  , Single WFGroup3AdtClos
  , Single WFGroup4ArraysMem
  , Single WFGroup5PerceusFrame
  , Single WFGroup6ExtCall
  , Single WFMmaNode
  , Single WFShuffleNode
  , Single WFAsyncCopyNode
  , Single WFLop3Prmt
  , Single WFVecPacked4F8
  , Single WFWireEvalParity
  , Pair WFMmaNode WFWireEvalParity
  , Pair WFShuffleNode WFWireEvalParity
  , Pair WFAsyncCopyNode WFWireEvalParity
  , Pair WFVecPacked4F8 WFWireEvalParity
  , Pair WFLop3Prmt WFWireEvalParity
  ]

------------------------------------------------------------------------------
-- Property 1: Full Pipeline & Per-Pass Preservation (8-Way Eval + Verify)
------------------------------------------------------------------------------

public export
propPipelineCore : NamedProperty
propPipelineCore = named "uop-pipeline-core-45op" $ explore $ MkExploreSpec
  fuzzProgramCoreSpace
  pipelineSituations
  checkFuzzProgram
  show
  [] -- kept regressions
  [ killBrokenFpStrict
  , killBrokenNegDivConst
  , killDroppedOpDropLeak
  , killSwappedWhereBranch
  , killBrokenLop3Imm
  ]
  (MkBudget 50 70 (Just 450) (Bounded 250))

||| Dedicated property exercising `OpArrayView` over `OpArrayBuild` (pins minimal
||| shrunk reproducer for real compiler bug in `UOp.Pass.ArraysFuse.lowerOneArrayBuild`
||| when `arrayEscapes=True` emits `OpStore` targeting `TArray`).
public export
propPipelineArrayView : NamedProperty
propPipelineArrayView = named "uop-pipeline-arrayview-45op" $ explore $ MkExploreSpec
  fuzzProgramArrayViewSpace
  pipelineSituations
  checkFuzzProgram
  show
  [ MkReplayToken "0.0.0.0.0.0.1.0.0.0.3.1.3.1.0.0.1.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.1.0.0.0.0.0.0.0.0.0.0.0.0.1" ]
  [ killBrokenFpStrict
  , killBrokenNegDivConst
  , killDroppedOpDropLeak
  , killSwappedWhereBranch
  , killBrokenLop3Imm
  ]
  (MkBudget 30 40 (Just 100) (Bounded 450))

||| Dedicated property exercising closed-constant `StaticPromote` (`nfStaticCell`)
||| cells in `UOp.Eval` (pins minimal shrunk reproducer for real bug in
||| `UOp.Eval.evalStmts` on `OpCon` ignoring `isStaticCellFlag nd.flags`).
public export
propPipelineStaticPromote : NamedProperty
propPipelineStaticPromote = named "uop-pipeline-static-45op" $ explore $ MkExploreSpec
  fuzzProgramStaticSpace
  pipelineSituations
  checkFuzzProgram
  show
  [ MkReplayToken "b.0.0.0.0.0.3.0.1.1.1.0.1.2.0.0.0.0.0.0.0.4.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.1.0.0.0.0.7.0.0.0.0.0.0.0.0.0.1.0.0.0.0.0.0.0.0.0" ]
  [ killBrokenFpStrict
  , killBrokenNegDivConst
  , killDroppedOpDropLeak
  , killSwappedWhereBranch
  , killBrokenLop3Imm
  ]
  (MkBudget 30 40 (Just 100) (Bounded 450))

||| Dedicated property exercising tracked-type `OpWhere` anchored into `stmts[]`
||| by `PerceusLive.anchorFloatingHeapReadsST` (pins minimal shrunk reproducer
||| for real bug in `UOp.Eval.evalStmts` missing anchored `OpWhere`).
public export
propPipelineWhereHeap : NamedProperty
propPipelineWhereHeap = named "uop-pipeline-where-heap-45op" $ explore $ MkExploreSpec
  fuzzProgramWhereHeapSpace
  pipelineSituations
  checkFuzzProgram
  show
  [ MkReplayToken "0.0.0.0.0.0.1.0.0.0.0.1.1.0.1.0.0.0.0.0.0.0.0.1.0.0.0.0.0.0.0.0.0.0.0.5.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.1.0.0.0.0.1.0.0.0.3.0.0.1.0.0.0.0.0.0.1.0" ]
  [ killBrokenFpStrict
  , killBrokenNegDivConst
  , killDroppedOpDropLeak
  , killSwappedWhereBranch
  , killBrokenLop3Imm
  ]
  (MkBudget 30 40 (Just 100) (Bounded 450))

------------------------------------------------------------------------------
-- Property 2: 45-Op `UOp.Wire` (`UIR\x01`/`UIRM\x01`) + `UOp.Codec` Bijection
------------------------------------------------------------------------------

public export
propWireCodec : NamedProperty
propWireCodec = named "uop-wire-codec-45op" $ explore $ MkExploreSpec
  wireCaseSpace
  wireSituations
  checkWireCase
  show
  []
  [ killCorruptedWireByte ]
  (MkBudget 40 40 (Just 400) (Bounded 120))

public export
pureProperties : List NamedProperty
pureProperties =
  [ propPipelineCore
  , propPipelineArrayView
  , propPipelineStaticPromote
  , propPipelineWhereHeap
  , propWireCodec
  ]
