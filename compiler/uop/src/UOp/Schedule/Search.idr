-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Total, bounded Beam-Search Schedule Autotuner over `UOp.Schedule.{Spec,Legality,CostModel,Apply}`.
|||
||| Explores legal neighbor schedules via structural recursion on search depth `depth : Nat`,
||| deduplicates permutation-equivalent `SchedState`s so beam slots stay maximally diverse,
||| filters every candidate through proof-carrying `checkSchedule`, ranks by `CostModel`,
||| and lowers + verifies the winning `FnGraph` via `UOp.Arena.verifyFn PhPostArrays`.
module UOp.Schedule.Search

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Schedule.CostModel
import UOp.Schedule.Apply

%default total

public export
record BeamEntry (0 hw : HwProfile) (0 shape : KernelShape) where
  constructor MkBeamEntry
  valid : ValidSchedule hw shape
  cost  : CostEstimate

public export
record SearchConfig where
  constructor MkSearchConfig
  beamWidth : Nat
  maxDepth  : Nat

public export
defaultSearchConfig : SearchConfig
defaultSearchConfig = MkSearchConfig 5 9

public export
record SearchResult (0 hw : HwProfile) (0 shape : KernelShape) where
  constructor MkSearchResult
  winner             : ValidSchedule hw shape
  winnerCost         : CostEstimate
  baselineCost       : CostEstimate
  candidatesExplored : Nat
  legalCandidates    : Nat
  rejectedCandidates : Nat
  loweredGraph       : FnGraph
  verified           : Either VerifyError VerifiedFn

-- State equivalence (collapses k! step-order permutations in the beam!)

sameSchedState : SchedState -> SchedState -> Bool
sameSchedState a b =
  a.axes == b.axes
  && a.axisOrder == b.axisOrder
  && a.staged == b.staged
  && a.pipelineStages == b.pipelineStages
  && a.mmaTile == b.mmaTile
  && a.fusedEpilogues == b.fusedEpilogues
  && a.onlineFused == b.onlineFused
  && a.threadsPerGroup == b.threadsPerGroup
  && a.sharedBytes == b.sharedBytes
  && a.regsPerThread == b.regsPerThread

entryBetter : BeamEntry hw shape -> BeamEntry hw shape -> Bool
entryBetter a b =
  if a.cost /= b.cost then costBetter a.cost b.cost
  else length a.valid.steps < length b.valid.steps

insertSortedUnique : BeamEntry hw shape -> List (BeamEntry hw shape) -> List (BeamEntry hw shape)
insertSortedUnique e [] = [e]
insertSortedUnique e (x :: xs) =
  if sameSchedState e.valid.state x.valid.state then
    if entryBetter e x then e :: xs else x :: xs
  else if entryBetter e x then
    e :: removeSame e.valid.state (x :: xs)
  else
    x :: insertSortedUnique e xs
  where
    removeSame : SchedState -> List (BeamEntry hw shape) -> List (BeamEntry hw shape)
    removeSame _ [] = []
    removeSame st (y :: ys) =
      if sameSchedState st y.valid.state then ys else y :: removeSame st ys

takeN : Nat -> List a -> List a
takeN Z     _         = []
takeN _     []        = []
takeN (S k) (x :: xs) = x :: takeN k xs

-- Non-redundant neighbor move generator tailored to hardware + kernel shape

iotaN : Nat -> Nat -> List Nat
iotaN _ Z     = []
iotaN i (S k) = i :: iotaN (S i) k

proposeAxisMoves : HwProfile -> Nat -> AxisState -> List SchedStep
proposeAxisMoves hw idx ax =
  let tiles : List SchedStep =
        if ax.tileFactor > 1 || ax.origExtent < 16 then []
        else case ax.role of
          AxisSpatial =>
            map (TileAxis idx) (filter (<= ax.origExtent) [32, 64, 128])
          AxisReduction =>
            map (SplitReduce idx) (filter (<= ax.origExtent) [16, 32, 64])
      upcasts : List SchedStep =
        if ax.upcastFactor > 1 || not ax.vectorizable || activeExtent ax < 4 then []
        else map (UpcastAxis idx) (filter (<= activeExtent ax) [4, 8])
      unrolls : List SchedStep =
        if ax.unrollFactor > 1 || activeExtent ax < 4 then []
        else if ax.role == AxisSpatial && ax.origExtent > 1
               then [UnrollAxis idx 2, UnrollAxis idx 4]
               else []
      binds : List SchedStep =
        if ax.binding /= AxisLoop then []
        else if hw.isGpu then
          case ax.role of
            AxisSpatial =>
              if idx == 0 && ax.origExtent > 1 then [BindAxis idx AxisGlobal]
              else if ax.tileFactor >= 32 then [BindAxis idx AxisLocal]
              else []
            AxisReduction =>
              [BindAxis idx AxisWarp]
        else
          case ax.role of
            AxisSpatial =>
              if idx == 0 && ax.origExtent > 1 then [BindAxis idx AxisThread]
              else if ax.vectorizable then [BindAxis idx AxisUpcast]
              else []
            AxisReduction => []
  in tiles ++ upcasts ++ unrolls ++ binds

proposeAllAxisMoves : HwProfile -> Nat -> List AxisState -> List SchedStep
proposeAllAxisMoves _  _   []        = []
proposeAllAxisMoves hw idx (a :: as) =
  proposeAxisMoves hw idx a ++ proposeAllAxisMoves hw (S idx) as

proposeStageMoves : HwProfile -> KernelShape -> SchedState -> List SchedStep
proposeStageMoves hw shape st =
  if hw.maxSharedBytes == 0 then []
  else concatMap forOp (iotaN 0 (length shape.operands))
  where
    forOp : Nat -> List SchedStep
    forOp opIdx =
      if any (\s => s.operandIdx == opIdx) st.staged then []
      else [StageShared opIdx 1, StageShared opIdx 0]

proposeEpilogueMoves : KernelShape -> SchedState -> List SchedStep
proposeEpilogueMoves shape st =
  mapMaybe (\i => if elem i st.fusedEpilogues then Nothing else Just (FuseEpilogue i))
           (iotaN 0 (length shape.epilogues))

proposeCompoundSharedTiles : HwProfile -> KernelShape -> SchedState -> List (List SchedStep)
proposeCompoundSharedTiles hw shape st =
  if hw.maxSharedBytes == 0 || not (isNil st.staged) then []
  else case st.axes of
    [axM, axN, axK] =>
      if axM.role == AxisSpatial && axN.role == AxisSpatial && axK.role == AxisReduction
         && axM.tileFactor == 1 && axN.tileFactor == 1 && axK.tileFactor == 1
         && axM.origExtent >= 32 && axN.origExtent >= 32 && axK.origExtent >= 16
        then concatMap mkTileCombo [(32, 32, 16), (64, 64, 32), (128, 64, 32), (128, 128, 32), (128, 128, 64)]
        else []
    _ => []
  where
    mkTileCombo : (Nat, Nat, Nat) -> List (List SchedStep)
    mkTileCombo (tm, tn, tk) =
      let tileM = case nthList 0 st.axes of Just a => if tm < a.origExtent then [TileAxis 0 tm] else []; Nothing => []
          tileN = case nthList 1 st.axes of Just a => if tn < a.origExtent then [TileAxis 1 tn] else []; Nothing => []
          tileK = case nthList 2 st.axes of Just a => if tk < a.origExtent then [SplitReduce 2 tk] else []; Nothing => []
          opIdxs = iotaN 0 (length shape.operands)
          stagePad1 = map (\o => StageShared o 1) opIdxs
          stagePad0 = map (\o => StageShared o 0) opIdxs
          base = tileM ++ tileN ++ tileK
      in [base ++ stagePad1, base ++ stagePad0]

proposeMoves : HwProfile -> KernelShape -> SchedState -> List (List SchedStep)
proposeMoves hw shape st =
  let online : List SchedStep =
        if shape.reducePair /= PairNone && not st.onlineFused then [OnlineReduceFusion] else []
      epis   = proposeEpilogueMoves shape st
      mma    : List SchedStep =
        if hw.supportsTensorCore && isNothing st.mmaTile
          then [UseTensorCore hw.mmaM hw.mmaN hw.mmaK]
          else []
      stages = proposeStageMoves hw shape st
      dbuf   : List SchedStep =
        if hw.supportsCpAsync && not (isNil st.staged) && st.pipelineStages == 1
          then [DoubleBuffer 2]
          else []
      axMvs  = proposeAllAxisMoves hw 0 st.axes
      swaps  : List SchedStep =
        if length st.axes >= 2 && st.axisOrder == iotaN 0 (length st.axes)
          then [SwapAxes 0 1]
          else []
      singles = map (\s => [s]) (online ++ epis ++ mma ++ stages ++ dbuf ++ axMvs ++ swaps)
      compounds = proposeCompoundSharedTiles hw shape st
  in compounds ++ singles

-- Beam expansion (strictly structural on `depth : Nat`, zero fuel hacks)

record ExpandAcc (0 hw : HwProfile) (0 shape : KernelShape) where
  constructor MkExpandAcc
  pool     : List (BeamEntry hw shape)
  explored : Nat
  legal    : Nat
  rejected : Nat

evalMoves : (hw : HwProfile) -> (shape : KernelShape) ->
            List SchedStep -> List (List SchedStep) -> ExpandAcc hw shape -> ExpandAcc hw shape
evalMoves _  _     _         []        acc = acc
evalMoves hw shape baseSteps (ms :: rest) acc =
  let cand = baseSteps ++ ms
      acc1 = case checkSchedule hw shape cand of
               Left _ =>
                 { explored := S acc.explored, rejected := S acc.rejected } acc
               Right vs =>
                 let c = estimateCost hw shape vs
                     e = MkBeamEntry vs c
                 in { pool := insertSortedUnique e acc.pool
                    , explored := S acc.explored
                    , legal := S acc.legal } acc
  in evalMoves hw shape baseSteps rest acc1

expandBeam : (hw : HwProfile) -> (shape : KernelShape) ->
             List (BeamEntry hw shape) -> ExpandAcc hw shape -> ExpandAcc hw shape
expandBeam _  _     []        acc = acc
expandBeam hw shape (b :: bs) acc =
  let moves = proposeMoves hw shape b.valid.state
      acc1  = evalMoves hw shape b.valid.steps moves acc
  in expandBeam hw shape bs acc1

runDepth : (hw : HwProfile) -> (shape : KernelShape) ->
           (beamWidth : Nat) -> (depth : Nat) ->
           List (BeamEntry hw shape) -> BeamEntry hw shape ->
           Nat -> Nat -> Nat ->
           (BeamEntry hw shape, Nat, Nat, Nat)
runDepth _  _     _  Z     _    best expCnt legCnt rejCnt = (best, expCnt, legCnt, rejCnt)
runDepth hw shape bw (S d) beam best expCnt legCnt rejCnt =
  let acc = expandBeam hw shape beam (MkExpandAcc [] expCnt legCnt rejCnt)
      nextBeam = takeN bw acc.pool
      best' = case nextBeam of
                (top :: _) => if entryBetter top best then top else best
                []         => best
  in if isNil nextBeam
       then (best', acc.explored, acc.legal, acc.rejected)
       else runDepth hw shape bw d nextBeam best' acc.explored acc.legal acc.rejected

||| Run the bounded Beam-Search Autotuner for `(hw, shape)` over `baseGraph`,
||| returning the proof-carrying winning schedule, roofline cost, baseline cost,
||| search statistics, and post-apply `UOp.Arena.verifyFn PhPostArrays` proof.
public export
beamSearch : (cfg : SearchConfig) -> (hw : HwProfile) -> (shape : KernelShape) ->
             FnGraph -> Either LegalErr (SearchResult hw shape)
beamSearch cfg hw shape baseGraph = do
  baseValid <- checkSchedule hw shape []
  let baseCost  = estimateCost hw shape baseValid
      baseEntry = MkBeamEntry baseValid baseCost
      (winEntry, expCnt, legCnt, rejCnt) =
        runDepth hw shape (max 1 cfg.beamWidth) cfg.maxDepth [baseEntry] baseEntry 1 1 0
      lowered   = applySchedule hw shape winEntry.valid baseGraph
      verRes    = verifyFn PhPostArrays emptyTypeEnv [] lowered
  Right (MkSearchResult winEntry.valid winEntry.cost baseCost expCnt legCnt rejCnt lowered verRes)

||| Autotune a `(hwId, kind)` pair using `defaultSearchConfig` and its canonical baseline graph.
public export
autotune : (hid : HwId) -> (kind : KernelKind) ->
           Either LegalErr (SearchResult (hwProfileFor hid) (shapeForKind kind))
autotune hid kind =
  beamSearch defaultSearchConfig (hwProfileFor hid) (shapeForKind kind) (buildKernelGraph (shapeForKind kind))
