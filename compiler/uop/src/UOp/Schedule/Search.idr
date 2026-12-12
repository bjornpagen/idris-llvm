-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Total, bounded Beam-Search Schedule Autotuner over `UOp.Schedule.{Spec,Legality,CostModel,Apply}`.
|||
||| Explores legal neighbor schedules via structural recursion on search depth `depth : Nat`,
||| deduplicates permutation-equivalent `SchedState`s so beam slots stay maximally diverse,
||| filters every candidate through proof-carrying `checkSchedule`, ranks by `CostModel`,
||| and lowers + verifies the winning `FnGraph` via `UOp.Arena.verifyFn PhPostArrays`.
module UOp.Schedule.Search

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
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

-- 3. Unified Canonical Contraction Extractor & Schedule Selector
--    ONE structural parser over closed 45-op UOp IR (`parseContractionGraph`),
--    with a strict projection (`checkDenseContraction`) for canonical single
--    row-major dots and a packed4/indexed fallback in `extractContractionChecked`.

||| Re-export of `UOp.Schedule.Spec.nfFpContractFlag` for callers importing `nfFpContract`.
public export
nfFpContract : Bits16
nfFpContract = nfFpContractFlag

||| Closed physical storage layout of a verified contraction's RHS matrix.
||| - `RhsStrided False ldB`: row-major `B[k * ldB + j]`.
||| - `RhsStrided True  ldB`: transposed `B[j * ldB + k]`.
||| - `RhsBlockedN bn`: tile-blocked `B_blk[(j / bn) * (K * bn) + k * bn + (j % bn)]`
|||   with `bn` in `{32, 64, 128}`.
public export
data RhsStorage
  = RhsStrided Bool UOpId
  | RhsBlockedN Nat

public export
Eq RhsStorage where
  RhsStrided t1 l1 == RhsStrided t2 l2 = t1 == t2 && l1 == l2
  RhsBlockedN b1   == RhsBlockedN b2   = b1 == b2
  _                == _                = False

public export
Show RhsStorage where
  show (RhsStrided False ldB) = "strided(ld=v" ++ show ldB ++ ")"
  show (RhsStrided True  ldB) = "strided-t(ld=v" ++ show ldB ++ ")"
  show (RhsBlockedN bn)       = "blocked-n(bn=" ++ show bn ++ ")"

rhsStorageTrans : RhsStorage -> Bool
rhsStorageTrans (RhsStrided tr _) = tr
rhsStorageTrans (RhsBlockedN _)   = False

rhsStorageStride : UOpId -> RhsStorage -> UOpId
rhsStorageStride _    (RhsStrided _ ldB) = ldB
rhsStorageStride kExt (RhsBlockedN _)    = kExt

||| Closed structural form of a graph-verified contraction.
||| Every variant carries only the facts meaningful to that form.
public export
data ContractionForm : Type where
  FormDenseSingle : ContractionForm
  FormGateUpGeGlu : (rhsUpOffNode : UOpId) -> (rhsUpOffHint : Maybe Nat) -> ContractionForm
  FormOnlineVocabStage1 : (numChunksNode : UOpId) -> (invTempSlot : Nat) -> (softcapSlot : Nat) ->
                          (maskSlot : Maybe Nat) -> (partSumSlot : Nat) -> (partWSlot : Nat) ->
                          (partArgmaxSlot : Nat) -> (chunkAllowFma : Bool) -> ContractionForm

public export
Eq ContractionForm where
  FormDenseSingle       == FormDenseSingle       = True
  FormGateUpGeGlu n1 h1 == FormGateUpGeGlu n2 h2 = n1 == n2 && h1 == h2
  FormOnlineVocabStage1 c1 t1 s1 m1 ps1 pw1 pa1 f1 == FormOnlineVocabStage1 c2 t2 s2 m2 ps2 pw2 pa2 f2 =
    c1 == c2 && t1 == t2 && s1 == s2 && m1 == m2 && ps1 == ps2 && pw1 == pw2 && pa1 == pa2 && f1 == f2
  _                     == _                     = False

public export
Show ContractionForm where
  show FormDenseSingle        = "dense-single"
  show (FormGateUpGeGlu n mh) =
    "gateup-geglu(upOff=v" ++ show n ++ maybe "" (\h => "=" ++ show h) mh ++ ")"
  show (FormOnlineVocabStage1 nc invT sc msk pSum pW pArg chunkFma) =
    "online-vocab-stage1(chunks=v" ++ show nc
    ++ ",invT=p" ++ show invT
    ++ ",softcap=p" ++ show sc
    ++ maybe "" (\m => ",mask=p" ++ show m) msk
    ++ ",sum=p" ++ show pSum
    ++ ",w=p" ++ show pW
    ++ ",argmax=p" ++ show pArg
    ++ ",chunkFma=" ++ show chunkFma ++ ")"

||| Complete graph-verified contraction produced ONCE at the boundary by
||| `parseContractionGraph`. Carries the exact extent/stride node IDs proved
||| against the actual AST index expressions so downstream emitters never re-parse.
public export
record VerifiedContraction where
  constructor MkVerifiedContraction
  desc          : ContractionDesc
  mExtent       : UOpId
  nExtent       : UOpId
  kExtent       : UOpId
  lhsStride     : UOpId
  rhsStride     : UOpId
  outStride     : UOpId
  form          : ContractionForm
  rhsStorage    : RhsStorage
  inputRounding : MmaInputRounding

constI64InMap : SM.SortedMap UOpId UOpNode -> UOpId -> Maybe Integer
constI64InMap nm u =
  case SM.lookup u nm of
    Just nd => case (nd.op, nd.arg) of
      (OpConst, ArgConst (CBits w Signed raw))   => Just (interpBits w Signed raw)
      (OpConst, ArgConst (CBits w Unsigned raw)) => Just (interpBits w Unsigned raw)
      _ => Nothing
    Nothing => Nothing

constNatOpt : SM.SortedMap UOpId UOpNode -> UOpId -> Maybe Nat
constNatOpt nm u =
  case constI64InMap nm u of
    Just v  => if v > 0 then Just (cast v) else Nothing
    Nothing => Nothing

-- Unit cost hints for dynamic axes carry no information about loop bounds.
constNatHint : SM.SortedMap UOpId UOpNode -> Maybe UOpId -> Nat -> Nat
constNatHint nm uid elemsPerStep =
  case uid >>= constI64InMap nm of
    Just v  => if v > 0 then cast v * elemsPerStep else 1
    Nothing => 1

eqExtent : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> Bool
eqExtent nm a b =
  a == b || case (constI64InMap nm a, constI64InMap nm b) of
              (Just va, Just vb) => va == vb
              _                  => False

rootSlot : RegionId -> UOpNode -> Maybe Nat
rootSlot rootR nd = case nd.instr of
  InstParam sl _ => if nd.home == rootR then Just sl else Nothing
  _ => Nothing

-- One visit per root, then one visit per edge and one completion per
-- expanded node. The map distinguishes a back edge from a shared operand.
postorder : SM.SortedMap UOpId UOpNode -> Nat -> (UOpNode -> Bool) -> List UOpId -> Maybe (List UOpNode)
postorder nm work stop roots = go (length roots + work) (map Left roots) SM.empty []
  where
    go : Nat -> List (Either UOpId UOpNode) -> SM.SortedMap UOpId Bool -> List UOpNode -> Maybe (List UOpNode)
    go _ [] _ acc = Just (reverse acc)
    go Z (_ :: _) _ _ = Nothing
    go (S k) (Right nd :: rest) seen acc =
      go k rest (SM.insert nd.nodeId True seen) (nd :: acc)
    go (S k) (Left u :: rest) seen acc = case SM.lookup u seen of
      Just False => Nothing
      Just True => go k rest seen acc
      Nothing => case SM.lookup u nm of
        Nothing => Nothing
        Just nd => if stop nd then go k rest seen acc
                   else go k (map Left nd.src ++ (Right nd :: rest)) (SM.insert u False seen) acc

rgnIsDescOf : SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> RegionId -> Bool
rgnIsDescOf _  Z     _     _   = False
rgnIsDescOf rm (S k) child anc =
  if child == anc then True
  else case SM.lookup child rm of
    Nothing => False
    Just rn => case rn.parent of
      Nothing => False
      Just p  => rgnIsDescOf rm k p anc

rgnRangeDepth : SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> Nat
rgnRangeDepth rm lim r = go lim r 0
  where
    go : Nat -> RegionId -> Nat -> Nat
    go Z _ acc = acc
    go (S k) cur acc =
      case SM.lookup cur rm of
        Nothing => acc
        Just rn =>
          let acc1 = if rn.kind == RgnRangeBody then S acc else acc
          in maybe acc1 (\p => go k p acc1) rn.parent

-- 3a. Exact 2D Signed-64 Affine/Blocked-N Index Parsers & Overflow-Safe Tanh / GELU-tanh Verifiers

||| Parsed 64-bit signed 2D row-major address `(rowVar + rowShift?) * strideId + colVar + colShift?`.
record Affine2D where
  constructor MkAffine2D
  rowShift : Maybe UOpId
  strideId : UOpId
  colShift : Maybe UOpId

eqOptExtent : SM.SortedMap UOpId UOpNode -> Maybe UOpId -> Maybe UOpId -> Bool
eqOptExtent _  Nothing  Nothing  = True
eqOptExtent nm (Just a) (Just b) = eqExtent nm a b
eqOptExtent _  _        _        = False

eqRhsStorage : SM.SortedMap UOpId UOpNode -> RhsStorage -> RhsStorage -> Bool
eqRhsStorage nm (RhsStrided t1 l1) (RhsStrided t2 l2) = t1 == t2 && eqExtent nm l1 l2
eqRhsStorage _  (RhsBlockedN b1)   (RhsBlockedN b2)   = b1 == b2
eqRhsStorage _  _                  _                  = False

isDominatingExtent : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                     Nat -> RegionId -> RegionId -> UOpId -> Bool
isDominatingExtent nm rmMap rLim rootId useRgn uid =
  case SM.lookup uid nm of
    Nothing => False
    Just nd =>
      nd.ty == TInt W64 Signed
      && rgnIsDescOf rmMap rLim useRgn nd.home
      && case nd.instr of
           InstConst (CBits W64 Signed raw) => interpBits W64 Signed raw >= 0
           InstParam _ _                    => nd.home == rootId
           _                                => False

isDominatingPosInt : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                     Nat -> RegionId -> RegionId -> UOpId -> Bool
isDominatingPosInt nm rmMap rLim rootId useRgn uid =
  case SM.lookup uid nm of
    Nothing => False
    Just nd =>
      nd.ty == TInt W64 Signed
      && rgnIsDescOf rmMap rLim useRgn nd.home
      && case nd.instr of
           InstConst (CBits W64 Signed raw) => interpBits W64 Signed raw > 0
           InstParam _ _                    => nd.home == rootId
           _                                => False

domConstI64 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
              Nat -> RegionId -> UOpId -> Maybe Integer
domConstI64 nm rmMap rLim useRgn uid = do
  nd <- SM.lookup uid nm
  guard (rgnIsDescOf rmMap rLim useRgn nd.home)
  case nd.instr of
    InstConst (CBits W64 Signed raw)   => Just (interpBits W64 Signed raw)
    InstConst (CBits W64 Unsigned raw) => Just (interpBits W64 Unsigned raw)
    _ => Nothing

flattenAdd4 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
              Nat -> RegionId -> (UOpId -> Bool) -> Nat -> UOpId -> Maybe (List UOpId)
flattenAdd4 nm rmMap rLim useRgn stopPred Z u = do
  nd <- SM.lookup u nm
  guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
  if stopPred u
    then Just [u]
    else case nd.instr of
      InstAlu AluAdd => Nothing
      _ => Just [u]
flattenAdd4 nm rmMap rLim useRgn stopPred (S lim1) u = do
  nd <- SM.lookup u nm
  guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
  if stopPred u
    then Just [u]
    else case (nd.instr, nd.src) of
      (InstAlu AluAdd, [a, b]) => do
        la <- flattenAdd4 nm rmMap rLim useRgn stopPred lim1 a
        lb <- flattenAdd4 nm rmMap rLim useRgn stopPred lim1 b
        let tot = la ++ lb
        guard (length tot <= 4)
        Just tot
      _ => Just [u]

parseRowExprWith : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                   Nat -> RegionId -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe (Maybe UOpId)
parseRowExprWith nm rmMap rLim rootId useRgn isVar expr =
  if isVar expr then Just Nothing
  else do
    nd <- SM.lookup expr nm
    guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
    (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
    if isVar a && isDominatingPosInt nm rmMap rLim rootId useRgn b
      then Just (Just b)
      else if isVar b && isDominatingPosInt nm rmMap rLim rootId useRgn a
        then Just (Just a)
        else Nothing

matchMulRowWith : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                  Nat -> RegionId -> RegionId -> (UOpId -> Bool) -> UOpId -> Maybe (Maybe UOpId, UOpId)
matchMulRowWith nm rmMap rLim rootId useRgn isRowVar termId = do
  nd <- SM.lookup termId nm
  guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
  (InstAlu AluMul, [x, y]) <- pure (nd.instr, nd.src) | _ => Nothing
  tryPair x y <|> tryPair y x
  where
    tryPair : UOpId -> UOpId -> Maybe (Maybe UOpId, UOpId)
    tryPair rCandidate sCandidate = do
      rSh <- parseRowExprWith nm rmMap rLim rootId useRgn isRowVar rCandidate
      guard (isDominatingPosInt nm rmMap rLim rootId useRgn sCandidate)
      Just (rSh, sCandidate)

parseAffine2DWith : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                    Nat -> RegionId -> RegionId -> (UOpId -> Bool) -> (UOpId -> Bool) ->
                    UOpId -> Maybe Affine2D
parseAffine2DWith nm rmMap rLim rootId useRgn isRowVar isColVar ix = do
  terms <- flattenAdd4 nm rmMap rLim useRgn (\u => isRowVar u || isColVar u) 3 ix
  (rSh, strideId, remTerms) <- extractMul [] terms
  cSh <- matchCol remTerms
  Just (MkAffine2D rSh strideId cSh)
  where
    extractMul : List UOpId -> List UOpId -> Maybe (Maybe UOpId, UOpId, List UOpId)
    extractMul _ [] = Nothing
    extractMul revPref (t :: rest) =
      case matchMulRowWith nm rmMap rLim rootId useRgn isRowVar t of
        Just (rSh, sId) => Just (rSh, sId, reverse revPref ++ rest)
        Nothing         => extractMul (t :: revPref) rest

    matchCol : List UOpId -> Maybe (Maybe UOpId)
    matchCol [c] = do
      guard (isColVar c)
      Just Nothing
    matchCol [c1, c2] =
      if isColVar c1 && isDominatingPosInt nm rmMap rLim rootId useRgn c2 then Just (Just c2)
      else if isColVar c2 && isDominatingPosInt nm rmMap rLim rootId useRgn c1 then Just (Just c1)
      else Nothing
    matchCol _ = Nothing

parseAffine2D : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                Nat -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> Maybe Affine2D
parseAffine2D nm rmMap rLim rootId useRgn rVar cVar =
  parseAffine2DWith nm rmMap rLim rootId useRgn (== rVar) (== cVar)

blockedShiftFor : Integer -> Maybe (Nat, Integer)
blockedShiftFor 32  = Just (32, 5)
blockedShiftFor 64  = Just (64, 6)
blockedShiftFor 128 = Just (128, 7)
blockedShiftFor _   = Nothing

blockedBnForMask : Integer -> Maybe Nat
blockedBnForMask 31  = Just 32
blockedBnForMask 63  = Just 64
blockedBnForMask 127 = Just 128
blockedBnForMask _   = Nothing

unwrapI64SignCast : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                    Nat -> RegionId -> UOpId -> Maybe UOpNode
unwrapI64SignCast nm rmMap rLim useRgn u = do
  nd <- SM.lookup u nm
  guard (rgnIsDescOf rmMap rLim useRgn nd.home)
  case (nd.ty, nd.instr, nd.src) of
    (TInt W64 Signed, InstCast CastBitcast, [inner]) => do
      inNd <- SM.lookup inner nm
      guard (inNd.ty == TInt W64 Unsigned && rgnIsDescOf rmMap rLim useRgn inNd.home)
      pure inNd
    (TInt W64 Signed, _, _) => pure nd
    _ => Nothing

unwrapU64Operand : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                   Nat -> RegionId -> UOpId -> UOpId
unwrapU64Operand nm rmMap rLim useRgn u =
  case SM.lookup u nm of
    Just nd =>
      if nd.ty == TInt W64 Unsigned && rgnIsDescOf rmMap rLim useRgn nd.home then
        case (nd.instr, nd.src) of
          (InstCast CastBitcast, [orig]) => orig
          _ => u
      else u
    Nothing => u

||| Parse 64-bit signed tile-blocked RHS index:
||| `((tile * (K * bn)) + (k * bn)) + rem` (or factored `((tile * K) + k) * bn + rem`),
||| where `bn` is a power of 2 in `{32, 64, 128}` (`s` in `{5, 6, 7}`),
||| `tile` is `AluShrU`/`AluShrS` by `s` or `AluUDiv`/`AluEuclidDiv` by `bn`,
||| `rem` is `AluAnd` by `bn - 1` or `AluURem`/`AluEuclidMod` by `bn`,
||| and `strideKbn` is `AluMul kExtent bn` (or static `kConst * bn`).
parseBlockedRhsIndex : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                       Nat -> RegionId -> RegionId ->
                       UOpId -> (UOpId -> Bool) -> Maybe (UOpId, UOpId, Nat) ->
                       UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
parseBlockedRhsIndex nm rmMap rLim rootId useRgn kVar isNVar chunkHint kExt ix = do
  terms <- flattenAdd4 nm rmMap rLim useRgn (\u => u == kVar || isNVar u) 3 ix
  case terms of
    [t0, t1, t2] =>
      tryTriple t0 t1 t2
        <|> tryTriple t1 t0 t2
        <|> tryTriple t2 t0 t1
    [t0, t1] =>
      tryFactored t0 t1 <|> tryFactored t1 t0
    _ => Nothing
  where
    matchRem : UOpId -> Maybe (Nat, Maybe UOpId)
    matchRem termId = do
      nd <- unwrapI64SignCast nm rmMap rLim useRgn termId
      case (nd.instr, nd.src) of
        (InstAlu AluAnd, [a, b]) =>
          (do mVal <- domConstI64 nm rmMap rLim useRgn b
              bnVal <- blockedBnForMask mVal
              nSh <- parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn a)
              pure (bnVal, nSh))
            <|> (do mVal <- domConstI64 nm rmMap rLim useRgn a
                    bnVal <- blockedBnForMask mVal
                    nSh <- parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn b)
                    pure (bnVal, nSh))
        (InstAlu AluEuclidMod, [a, b]) => do
          dVal <- domConstI64 nm rmMap rLim useRgn b
          (bnVal, _) <- blockedShiftFor dVal
          nSh <- parseRowExprWith nm rmMap rLim rootId useRgn isNVar a
          pure (bnVal, nSh)
        (InstAlu AluURem, [a, b]) => do
          dVal <- domConstI64 nm rmMap rLim useRgn b
          (bnVal, _) <- blockedShiftFor dVal
          nSh <- parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn a)
          pure (bnVal, nSh)
        _ => Nothing

    matchKTimesBn : Nat -> UOpId -> Maybe ()
    matchKTimesBn bnVal termId = do
      nd <- SM.lookup termId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      let bnI : Integer = cast bnVal
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          guard ((a == kVar && domConstI64 nm rmMap rLim useRgn b == Just bnI)
                 || (b == kVar && domConstI64 nm rmMap rLim useRgn a == Just bnI))
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (a == kVar && domConstI64 nm rmMap rLim useRgn b == Just shVal)
        _ => Nothing

    matchStrideKbn : Nat -> UOpId -> Bool
    matchStrideKbn bnVal sId =
      let bnI : Integer = cast bnVal
          staticOk = case (domConstI64 nm rmMap rLim useRgn sId, constI64InMap nm kExt) of
                       (Just sV, Just kV) => kV > 0 && sV == kV * bnI
                       _                  => False
          dynOk = fromMaybe False $ do
            nd <- SM.lookup sId nm
            guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
            case (nd.instr, nd.src) of
              (InstAlu AluMul, [a, b]) =>
                pure ((eqExtent nm a kExt && domConstI64 nm rmMap rLim useRgn b == Just bnI)
                      || (eqExtent nm b kExt && domConstI64 nm rmMap rLim useRgn a == Just bnI))
              (InstAlu AluShlS, [a, b]) => do
                (_, shVal) <- blockedShiftFor bnI
                pure (eqExtent nm a kExt && domConstI64 nm rmMap rLim useRgn b == Just shVal)
              _ => pure False
      in staticOk || dynOk

    matchTile : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTile bnVal tileId = do
      let bnI : Integer = cast bnVal
      (_, shVal) <- blockedShiftFor bnI
      nd <- unwrapI64SignCast nm rmMap rLim useRgn tileId
      case (nd.instr, nd.src) of
        (InstAlu AluShrS, [a, b]) => do
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal)
          parseRowExprWith nm rmMap rLim rootId useRgn isNVar a
        (InstAlu AluShrU, [a, b]) => do
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal)
          parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn a)
        (InstAlu AluEuclidDiv, [a, b]) => do
          guard (domConstI64 nm rmMap rLim useRgn b == Just bnI)
          parseRowExprWith nm rmMap rLim rootId useRgn isNVar a
        (InstAlu AluUDiv, [a, b]) => do
          guard (domConstI64 nm rmMap rLim useRgn b == Just bnI)
          parseRowExprWith nm rmMap rLim rootId useRgn isNVar (unwrapU64Operand nm rmMap rLim useRgn a)
        _ => Nothing

    matchTileTimesK : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTileTimesK bnVal termId = do
      nd <- SM.lookup termId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      (InstAlu AluMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      (do tSh <- matchTile bnVal a; guard (eqExtent nm b kExt); pure tSh)
        <|> (do tSh <- matchTile bnVal b; guard (eqExtent nm a kExt); pure tSh)

    matchTileMul : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchTileMul bnVal termId = do
      nd <- SM.lookup termId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      let bnI : Integer = cast bnVal
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          (do tSh <- matchTile bnVal a; guard (matchStrideKbn bnVal b); pure tSh)
            <|> (do tSh <- matchTile bnVal b; guard (matchStrideKbn bnVal a); pure tSh)
            <|> (do guard (domConstI64 nm rmMap rLim useRgn b == Just bnI); matchTileTimesK bnVal a)
            <|> (do guard (domConstI64 nm rmMap rLim useRgn a == Just bnI); matchTileTimesK bnVal b)
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal)
          matchTileTimesK bnVal a
        _ => Nothing

    matchChunkTileMul : UOpId -> Nat -> UOpId -> Maybe ()
    matchChunkTileMul chVar bnVal termId = do
      nd <- SM.lookup termId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      let bnI : Integer = cast bnVal
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          guard ((a == chVar && matchStrideKbn bnVal b)
                 || (b == chVar && matchStrideKbn bnVal a)
                 || (domConstI64 nm rmMap rLim useRgn b == Just bnI && isChTimesK a)
                 || (domConstI64 nm rmMap rLim useRgn a == Just bnI && isChTimesK b))
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal && isChTimesK a)
        _ => Nothing
      where
        isChTimesK : UOpId -> Bool
        isChTimesK u = fromMaybe False $ do
          un <- SM.lookup u nm
          guard (un.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn un.home)
          (InstAlu AluMul, [x, y]) <- pure (un.instr, un.src) | _ => Nothing
          pure ((x == chVar && eqExtent nm y kExt) || (y == chVar && eqExtent nm x kExt))

    matchFactoredInner : Nat -> UOpId -> Maybe (Maybe UOpId)
    matchFactoredInner bnVal innerId = do
      nd <- SM.lookup innerId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      (do guard (a == kVar); matchTileTimesK bnVal b)
        <|> (do guard (b == kVar); matchTileTimesK bnVal a)

    matchFactoredChunkInner : UOpId -> UOpId -> Maybe ()
    matchFactoredChunkInner chVar innerId = do
      nd <- SM.lookup innerId nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      guard ((a == kVar && isChK b) || (b == kVar && isChK a))
      where
        isChK : UOpId -> Bool
        isChK u = fromMaybe False $ do
          un <- SM.lookup u nm
          guard (un.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn un.home)
          (InstAlu AluMul, [x, y]) <- pure (un.instr, un.src) | _ => Nothing
          pure ((x == chVar && eqExtent nm y kExt) || (y == chVar && eqExtent nm x kExt))

    tryTriple : UOpId -> UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
    tryTriple remTerm uTerm vTerm =
      (do (bnVal, remSh) <- matchRem remTerm
          tSh <- (do matchKTimesBn bnVal uTerm; matchTileMul bnVal vTerm)
                   <|> (do matchKTimesBn bnVal vTerm; matchTileMul bnVal uTerm)
          guard (eqOptExtent nm remSh tSh)
          pure (bnVal, remSh))
        <|> (case chunkHint of
               Just (chVar, cVar, bnVal) => do
                 guard (remTerm == cVar)
                 (do matchKTimesBn bnVal uTerm; matchChunkTileMul chVar bnVal vTerm)
                   <|> (do matchKTimesBn bnVal vTerm; matchChunkTileMul chVar bnVal uTerm)
                 pure (bnVal, Nothing)
               Nothing => Nothing)

    unwrapMulByBn : Nat -> UOpId -> Maybe UOpId
    unwrapMulByBn bnVal blkTerm = do
      let bnI : Integer = cast bnVal
      nd <- SM.lookup blkTerm nm
      guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
      case (nd.instr, nd.src) of
        (InstAlu AluMul, [a, b]) =>
          if domConstI64 nm rmMap rLim useRgn b == Just bnI then Just a
          else if domConstI64 nm rmMap rLim useRgn a == Just bnI then Just b
          else Nothing
        (InstAlu AluShlS, [a, b]) => do
          (_, shVal) <- blockedShiftFor bnI
          guard (domConstI64 nm rmMap rLim useRgn b == Just shVal)
          Just a
        _ => Nothing

    tryFactored : UOpId -> UOpId -> Maybe (Nat, Maybe UOpId)
    tryFactored remTerm blkTerm =
      (do (bnVal, remSh) <- matchRem remTerm
          innerId <- unwrapMulByBn bnVal blkTerm
          tSh <- matchFactoredInner bnVal innerId
          guard (eqOptExtent nm remSh tSh)
          pure (bnVal, remSh))
        <|> (case chunkHint of
               Just (chVar, cVar, bnVal) => do
                 guard (remTerm == cVar)
                 innerId <- unwrapMulByBn bnVal blkTerm
                 matchFactoredChunkInner chVar innerId
                 pure (bnVal, Nothing)
               Nothing => Nothing)

-- Exact IEEE-754 binary32 bit patterns for overflow-safe tanh / GELU-tanh / online vocab verification.
f32ZeroBits : Bits32
f32ZeroBits = 0x00000000

f32HalfBits : Bits32
f32HalfBits = 0x3F000000

f32OneBits : Bits32
f32OneBits = 0x3F800000

f32TwoBits : Bits32
f32TwoBits = 0x40000000

f32NegTwoBits : Bits32
f32NegTwoBits = 0xC0000000

f32NegInfBits : Bits32
f32NegInfBits = 0xFF800000

f32GeluCoeffBits : Bits32
f32GeluCoeffBits = 0x3D372713

f32Sqrt2OverPiBits : Bits32
f32Sqrt2OverPiBits = 0x3F4C422A

int32MaxVal : Integer
int32MaxVal = 2147483647

constF32Bits : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
               Nat -> RegionId -> UOpId -> Maybe Bits32
constF32Bits nm rmMap rLim useRgn u = do
  nd <- SM.lookup u nm
  guard (nd.ty == TF32 && rgnIsDescOf rmMap rLim useRgn nd.home)
  case (nd.instr, nd.src) of
    (InstCast CastNumNarrow, [c64Id]) => do
      c64 <- SM.lookup c64Id nm
      guard (c64.ty == TF64 && rgnIsDescOf rmMap rLim useRgn c64.home)
      InstConst (CF64 b) <- pure c64.instr | _ => Nothing
      Just (f64BitsToF32Bits b)
    (InstCast CastBitcast, [c32Id]) => do
      c32 <- SM.lookup c32Id nm
      guard (rgnIsDescOf rmMap rLim useRgn c32.home)
      InstConst (CBits W32 _ raw) <- pure c32.instr | _ => Nothing
      Just (cast {to = Bits32} (maskBits W32 raw))
    _ => Nothing

data SignPolarity = PolNonNeg | PolNeg

Eq SignPolarity where
  PolNonNeg == PolNonNeg = True
  PolNeg    == PolNeg    = True
  _         == _         = False

||| Structurally verify an overflow-safe FP32 `tanh(u)` DAG rooted at `thId`
||| using negative-exponent `exp(-2|u|)` guarded by `OpWhere`, returning `Just u`.
||| Shared by `matchGeGluTanhDag` and `FormOnlineVocabStage1` softcap verification.
matchOverflowSafeTanh : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                        Nat -> RegionId -> UOpId -> Maybe UOpId
matchOverflowSafeTanh nm rmMap rLim useRgn thId = do
  thNd <- f32Dom thId
  (InstWhere, [condTh, thT, thF]) <- pure (thNd.instr, thNd.src) | _ => Nothing
  (tId, thPol) <-
    if isFNegOf thF thT
      then Just (thT, PolNonNeg)
      else if isFNegOf thT thF
        then Just (thF, PolNeg)
        else Nothing
  tNd <- f32Dom tId
  (InstAlu AluFDiv, [numId, denId]) <- pure (tNd.instr, tNd.src) | _ => Nothing
  numNd <- f32Dom numId
  (InstAlu AluFSub, [oneN, eId]) <- pure (numNd.instr, numNd.src) | _ => Nothing
  guard (hasConst f32OneBits oneN)
  denNd <- f32Dom denId
  (InstAlu AluFAdd, [d1, d2]) <- pure (denNd.instr, denNd.src) | _ => Nothing
  guard ((hasConst f32OneBits d1 && d2 == eId) || (hasConst f32OneBits d2 && d1 == eId))
  eNd <- f32Dom eId
  (InstAlu AluExp, [aId]) <- pure (eNd.instr, eNd.src) | _ => Nothing
  (uId, condA, aPol) <- matchNegTwoAbs aId
  guard (matchSignCond condTh uId == Just thPol)
  guard (matchSignCond condA uId == Just aPol)
  pure uId
  where
    f32Dom : UOpId -> Maybe UOpNode
    f32Dom u = do
      nd <- SM.lookup u nm
      guard (nd.ty == TF32 && rgnIsDescOf rmMap rLim useRgn nd.home)
      pure nd

    hasConst : Bits32 -> UOpId -> Bool
    hasConst target u = constF32Bits nm rmMap rLim useRgn u == Just target

    isFNegOf : UOpId -> UOpId -> Bool
    isFNegOf negId posId = fromMaybe False $ do
      nd <- f32Dom negId
      pure (nd.instr == InstAlu AluFNeg && nd.src == [posId])

    matchSignCond : UOpId -> UOpId -> Maybe SignPolarity
    matchSignCond condId xId = do
      nd <- SM.lookup condId nm
      guard (nd.ty == TBool && rgnIsDescOf rmMap rLim useRgn nd.home)
      case (nd.instr, nd.src) of
        (InstAlu AluFLe, [a, b]) =>
          if hasConst f32ZeroBits a && b == xId then Just PolNonNeg
          else if a == xId && hasConst f32ZeroBits b then Just PolNeg
          else Nothing
        (InstAlu AluFLt, [a, b]) =>
          if hasConst f32ZeroBits a && b == xId then Just PolNonNeg
          else if a == xId && hasConst f32ZeroBits b then Just PolNeg
          else Nothing
        _ => Nothing

    matchTwoX : UOpId -> Maybe UOpId
    matchTwoX u = do
      nd <- f32Dom u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      if hasConst f32TwoBits a
        then Just b
        else if hasConst f32TwoBits b
          then Just a
          else Nothing

    matchNegTwoX : UOpId -> Maybe UOpId
    matchNegTwoX u = do
      nd <- f32Dom u
      case (nd.instr, nd.src) of
        (InstAlu AluFNeg, [posId]) => matchTwoX posId
        (InstAlu AluFMul, [a, b]) =>
          if hasConst f32NegTwoBits a then Just b
          else if hasConst f32NegTwoBits b then Just a
          else if hasConst f32TwoBits a then do
            bn <- f32Dom b
            (InstAlu AluFNeg, [orig]) <- pure (bn.instr, bn.src) | _ => Nothing
            Just orig
          else if hasConst f32TwoBits b then do
            an <- f32Dom a
            (InstAlu AluFNeg, [orig]) <- pure (an.instr, an.src) | _ => Nothing
            Just orig
          else Nothing
        _ => Nothing

    matchNegTwoAbs : UOpId -> Maybe (UOpId, UOpId, SignPolarity)
    matchNegTwoAbs aId =
      (do aNd <- f32Dom aId
          (InstWhere, [cA, aT, aF]) <- pure (aNd.instr, aNd.src) | _ => Nothing
          (do u1 <- matchNegTwoX aT
              u2 <- matchTwoX aF
              guard (u1 == u2)
              pure (u1, cA, PolNonNeg))
            <|> (do u1 <- matchTwoX aT
                    u2 <- matchNegTwoX aF
                    guard (u1 == u2)
                    pure (u1, cA, PolNeg)))
        <|> (do absId <- matchNegTwoX aId
                absNd <- f32Dom absId
                (InstWhere, [cA, aT, aF]) <- pure (absNd.instr, absNd.src) | _ => Nothing
                if isFNegOf aF aT
                  then Just (aT, cA, PolNonNeg)
                  else if isFNegOf aT aF
                    then Just (aF, cA, PolNeg)
                    else Nothing)

||| Structurally verify the complete overflow-safe FP32 GeGLU-tanh DAG rooted at
||| `coreValId` against `(gateId, upId)`:
||| `0.5f * g * (1.0f + tanh(sqrt(2/pi)f * (g + 0.044715f * g^3))) * u`
||| with `tanh(z)` evaluated via negative-exponent `exp(-2|z|)` guarded by `OpWhere`.
matchGeGluTanhDag : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                    Nat -> RegionId -> UOpId -> UOpId -> UOpId -> Either ContractionReject ()
matchGeGluTanhDag nm rmMap rLim rnId gateId upId coreValId =
  case matchAll of
    Just () => Right ()
    Nothing => Left (RejectUnsupportedEpilogue "paired reductions must feed exact overflow-safe FP32 GeGLU-tanh DAG")
  where
    f32Node : UOpId -> Maybe UOpNode
    f32Node u = do
      nd <- SM.lookup u nm
      guard (nd.home == rnId && nd.ty == TF32)
      pure nd

    hasConst : Bits32 -> UOpId -> Bool
    hasConst target u = constF32Bits nm rmMap rLim rnId u == Just target

    tryBoth : (UOpId -> UOpId -> Maybe a) -> UOpId -> UOpId -> Maybe a
    tryBoth f a b = f a b <|> f b a

    isGateSq : UOpId -> Bool
    isGateSq u = fromMaybe False $ do
      nd <- f32Node u
      pure (nd.instr == InstAlu AluFMul && nd.src == [gateId, gateId])

    isGateCube : UOpId -> Bool
    isGateCube u = fromMaybe False $ do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      pure ((b == gateId && isGateSq a) || (a == gateId && isGateSq b))

    isCoeffCube : UOpId -> Bool
    isCoeffCube u = fromMaybe False $ do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      pure ((hasConst f32GeluCoeffBits a && isGateCube b)
            || (hasConst f32GeluCoeffBits b && isGateCube a))

    isInnerCubic : UOpId -> Bool
    isInnerCubic u = fromMaybe False $ do
      nd <- f32Node u
      case (nd.instr, nd.src) of
        (InstAlu AluFAdd, [a, b]) =>
          pure ((a == gateId && isCoeffCube b) || (b == gateId && isCoeffCube a))
        (InstAlu AluFma, [a, b, c]) =>
          pure (c == gateId
                && ((hasConst f32GeluCoeffBits a && isGateCube b)
                    || (hasConst f32GeluCoeffBits b && isGateCube a)))
        _ => Nothing

    isScaledZ : UOpId -> Bool
    isScaledZ u = fromMaybe False $ do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      pure ((hasConst f32Sqrt2OverPiBits a && isInnerCubic b)
            || (hasConst f32Sqrt2OverPiBits b && isInnerCubic a))

    isHalfGate : UOpId -> Bool
    isHalfGate u = fromMaybe False $ do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      pure ((hasConst f32HalfBits a && b == gateId) || (hasConst f32HalfBits b && a == gateId))

    matchOnePlusTanh : UOpId -> Maybe ()
    matchOnePlusTanh u = do
      nd <- f32Node u
      (InstAlu AluFAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      thId <- if hasConst f32OneBits a
                then Just b
                else if hasConst f32OneBits b
                  then Just a
                  else Nothing
      zId <- matchOverflowSafeTanh nm rmMap rLim rnId thId
      guard (isScaledZ zId)

    matchGateTimesOnePlusTanh : UOpId -> Maybe ()
    matchGateTimesOnePlusTanh u = do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      tryBoth (\g, o => do guard (g == gateId); matchOnePlusTanh o) a b

    matchGeluG : UOpId -> Maybe ()
    matchGeluG u = do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      tryBoth (\h, o => do guard (isHalfGate h); matchOnePlusTanh o) a b
        <|> tryBoth (\c, go => do guard (hasConst f32HalfBits c); matchGateTimesOnePlusTanh go) a b

    matchAll : Maybe ()
    matchAll = do
      topNd <- f32Node coreValId
      (InstAlu AluFMul, [a, b]) <- pure (topNd.instr, topNd.src) | _ => Nothing
      tryBoth (\geluId, uId => do guard (uId == upId); matchGeluG geluId) a b

-- 3b. Unified Structural Contraction Boundary Parser

meetFpContract : FpContract -> FpContract -> FpContract
meetFpContract a b = MkFpContract
  (a.allowFma && b.allowFma)
  (a.allowReassoc && b.allowReassoc)
  (a.allowScaleFactor && b.allowScaleFactor)
  (a.allowApproxMath && b.allowApproxMath)
  (a.allowAccWiden && b.allowAccWiden)

record VerifiedProdBody where
  constructor MkVerifiedProdBody
  redId      : UOpId
  seedBits   : Bits32
  rk         : RegionNode
  kp         : UOpId
  kExt       : UOpId
  accTy      : Ty
  inTy       : Ty
  inRounding : MmaInputRounding
  fpContract : FpContract
  lhsSlot    : Nat
  lhsAff     : Affine2D
  rhsSlot    : Nat
  rhsStorage : RhsStorage
  rhsNShift  : Maybe UOpId

record ChunkReduceHdr where
  constructor MkChunkReduceHdr
  redNd      : UOpNode
  bodyRgn    : RegionNode
  colP       : UOpId
  chunkExt   : UOpId
  retValId   : UOpId
  fpContract : FpContract

record ParsedValid where
  constructor MkParsedValid
  colId    : UOpId
  vExt     : UOpId
  maskSlot : Maybe Nat
  maskLdId : Maybe UOpId

record ParsedLogit where
  constructor MkParsedLogit
  prod        : VerifiedProdBody
  vExt        : UOpId
  invTempSlot : Nat
  softcapSlot : Nat
  maskSlot    : Maybe Nat

zeroInit : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
           Nat -> RegionId -> UOpNode -> Bool
zeroInit nm rm rLim useRgn z =
  rgnIsDescOf rm rLim useRgn z.home
  && case (z.instr, z.src) of
       (InstConst (CBits w s 0), []) => z.ty == TInt w s
       (InstConst (CF64 0), []) => z.ty == TF64
       (InstCast CastNumNarrow, [u]) =>
         case SM.lookup u nm of
           Just c => isFloatTy z.ty && c.ty == TF64 && c.instr == InstConst (CF64 0)
                     && rgnIsDescOf rm rLim useRgn c.home
           Nothing => False
       (InstCast CastBitcast, [u]) =>
         case SM.lookup u nm of
           Just c =>
             rgnIsDescOf rm rLim useRgn c.home
             && case (z.ty, c.instr) of
                  (TF64,  InstConst (CBits W64 _ raw)) => maskBits W64 raw == 0
                  (TF32,  InstConst (CBits W32 _ raw)) => maskBits W32 raw == 0
                  (TF16,  InstConst (CBits W16 _ raw)) => maskBits W16 raw == 0
                  (TBF16, InstConst (CBits W16 _ raw)) => maskBits W16 raw == 0
                  _ => False
           Nothing => False
       _ => False

||| Parse and structurally verify a dense contraction (standard row-major,
||| transposed RHS `B[N, K]`, tile-blocked `RhsBlockedN`, explicit opt-in
||| `BF16 -> F32 -> F16 -> F32` input rounding, post-reduction narrowing cast,
||| arbitrary positive strides, optional CPU `rowOffSlot`, fused paired
||| GateUp + overflow-safe FP32 GeGLU-tanh, or fused OnlineVocab Stage-1)
||| once at the boundary, retaining the exact rounded F32 seed bits.
||| Enforces full region-tree bijection and complete side-effect spine closure.
public export
parseSeededContraction : FnGraph -> Either ContractionReject (VerifiedContraction, Bits32)
parseSeededContraction fg =
  let nm   = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
      rm   = foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions
      rLim = S (length fg.regions)
  in if fg.retTy /= TUnit then Left RejectNoContractionNest
     else parseBody nm rm rLim
  where
    unitReturn : SM.SortedMap UOpId UOpNode -> RegionNode -> Bool
    unitReturn nm rn = fromMaybe False $ do
      ret <- SM.lookup rn.term nm
      [u] <- pure ret.src | _ => Nothing
      val <- SM.lookup u nm
      pure (ret.home == rn.rgnId && ret.instr == InstReturn && val.instr == InstConst CUnit)

    singleInduction : SM.SortedMap UOpId UOpNode -> RegionNode -> Maybe UOpId
    singleInduction nm rn = do
      [iv] <- pure rn.params | _ => Nothing
      p <- SM.lookup iv nm
      InstParam 0 _ <- pure p.instr | _ => Nothing
      guard (p.home == rn.rgnId && p.ty == TInt W64 Signed)
      pure iv

    verifyRootParams : SM.SortedMap UOpId UOpNode -> RegionId -> Nat ->
                       List UOpId -> List (Ty, OwnershipMode) -> Either ContractionReject ()
    verifyRootParams _  _      _    []        []               = Right ()
    verifyRootParams nm rootId slot (u :: us) ((t, m) :: rest) =
      case SM.lookup u nm of
        Just nd =>
          if nd.home == rootId && nd.ty == t && nd.instr == InstParam slot m
            then verifyRootParams nm rootId (S slot) us rest
            else Left RejectNoContractionNest
        Nothing => Left RejectNoContractionNest
    verifyRootParams _  _      _    _         _                = Left RejectNoContractionNest

    bufferSlot : SM.SortedMap UOpId UOpNode -> RegionNode -> Ty -> UOpId -> Maybe Nat
    bufferSlot nm root el uid = do
      p <- SM.lookup uid nm
      InstParam slot mode <- pure p.instr | _ => Nothing
      (ty, pMode) <- nthList slot fg.params
      guard (p.home == fg.root && mode == pMode && p.ty == ty
             && nthList slot root.params == Just uid
             && (ty == TLArray 1 el || ty == TArray 1 el))
      pure slot

    bufferSlotMode : SM.SortedMap UOpId UOpNode -> RegionNode -> OwnershipMode -> Ty -> UOpId -> Maybe Nat
    bufferSlotMode nm root reqMode el uid = do
      p <- SM.lookup uid nm
      InstParam slot mode <- pure p.instr | _ => Nothing
      (ty, pMode) <- nthList slot fg.params
      guard (p.home == fg.root && mode == pMode && mode == reqMode && p.ty == ty
             && nthList slot root.params == Just uid
             && (ty == TLArray 1 el || ty == TArray 1 el))
      pure slot

    scalarParamSlot : SM.SortedMap UOpId UOpNode -> RegionNode -> OwnershipMode -> Ty -> UOpId -> Maybe Nat
    scalarParamSlot nm root reqMode reqTy uid = do
      p <- SM.lookup uid nm
      InstParam slot mode <- pure p.instr | _ => Nothing
      (ty, pMode) <- nthList slot fg.params
      guard (p.home == fg.root && mode == pMode && mode == reqMode
             && p.ty == reqTy && ty == reqTy
             && nthList slot root.params == Just uid)
      pure slot

    productLoad : SM.SortedMap UOpId UOpNode -> RegionId -> Ty -> UOpId -> Maybe (UOpNode, MmaInputRounding)
    productLoad nm kr accTy uid = do
      v <- SM.lookup uid nm
      guard (v.home == kr && v.ty == accTy)
      (ld, rnd) <- case (v.instr, v.src) of
                     (InstCast CastNumWiden, [u]) => do
                       guard (v.ty == TF32)
                       mid <- SM.lookup u nm
                       guard (mid.home == kr)
                       case (mid.ty, mid.instr, mid.src) of
                         (TF16, InstCast CastNumNarrow, [wId]) => do
                           wNd <- SM.lookup wId nm
                           guard (wNd.home == kr && wNd.ty == TF32)
                           (InstCast CastNumWiden, [rawId]) <- pure (wNd.instr, wNd.src) | _ => Nothing
                           raw <- SM.lookup rawId nm
                           guard (raw.ty == TBF16)
                           pure (raw, InputViaF16)
                         (TF16, _, _) => pure (mid, InputExact)
                         (TBF16, _, _) => pure (mid, InputExact)
                         _ => Nothing
                     _ => Just (v, InputExact)
      guard (ld.instr == InstLoad LoadBorrow && ld.home == kr)
      pure (ld, rnd)

    checkStaticGe : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> Bool
    checkStaticGe nm strideId minId =
      case (constI64InMap nm strideId, constI64InMap nm minId) of
        (Just sV, Just mV) => sV >= mV
        _                  => True

    checkStaticSumGe : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> UOpId -> Bool
    checkStaticSumGe nm strideId aId bId =
      case (constI64InMap nm strideId, constI64InMap nm aId, constI64InMap nm bId) of
        (Just sV, Just aV, Just bV) => sV >= aV + bV
        _                           => True

    unaccountedLoadErr : SM.SortedMap UOpId UOpNode -> UOpNode -> ContractionReject
    unaccountedLoadErr nm ld =
      case head' ld.src >>= (\b => SM.lookup b nm) >>= rootSlot fg.root of
        Just sl => RejectUnaccountedLoad sl
        Nothing => RejectUnsupportedEpilogue ("unaccounted load v" ++ show ld.nodeId)

    verifyProdBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                     RegionNode -> RegionNode -> UOpId -> (RegionId -> UOpId -> Bool) ->
                     Maybe (UOpId, UOpId, Nat) -> UOpId ->
                     Either ContractionReject VerifiedProdBody
    verifyProdBody nm rm rLim root rn mp isColVarAt chunkHint redId = do
      let Just red = SM.lookup redId nm | Nothing => Left RejectNoContractionNest
      let InstReduce AcAdd kr = red.instr | _ => Left RejectNoContractionNest
      let [kExt, initId] = red.src | _ => Left RejectNoContractionNest
      if red.home /= rn.rgnId || not (isDominatingExtent nm rm rLim root.rgnId rn.rgnId kExt)
        then Left RejectNoContractionNest
        else Right ()
      let Just seed = SM.lookup initId nm | Nothing => Left RejectNoContractionNest
      -- Single F32 reductions can initialize every lane with the same
      -- rounded constant. Other arithmetic and compound forms require +0.
      let bits = if red.ty == TF32 then constF32Bits nm rm rLim rn.rgnId initId
                 else if seed.ty == red.ty && zeroInit nm rm rLim rn.rgnId seed then Just 0
                 else Nothing
      let Just seedBits = bits
            | Nothing => Left (RejectUnsupportedEpilogue "reduction requires +0 or a constant F32 seed")
      let Just rk = SM.lookup kr rm | Nothing => Left RejectNoContractionNest
      let Just kp = singleInduction nm rk | Nothing => Left RejectNoContractionNest
      if rk.parent /= Just rn.rgnId || rk.kind /= RgnReduceBody
        then Left RejectNoContractionNest
        else Right ()
      let Just ret = SM.lookup rk.term nm | Nothing => Left RejectNoContractionNest
      let [pid] = ret.src | _ => Left RejectNoReductionMul
      if ret.home /= kr || ret.instr /= InstReturn then Left RejectNoContractionNest else Right ()
      let Just prod = SM.lookup pid nm | Nothing => Left RejectNoReductionMul
      let mulOp = if isFloatTy red.ty then AluFMul else AluMul
      let [aValId, bValId] = prod.src | _ => Left RejectNoReductionMul
      if prod.home /= kr || prod.ty /= red.ty || prod.instr /= InstAlu mulOp
        then Left RejectNoReductionMul
        else Right ()
      let Just (ld1, rnd1) = productLoad nm kr red.ty aValId
            | Nothing => Left (RejectMissingOperand "lhs")
      let Just (ld2, rnd2) = productLoad nm kr red.ty bValId
            | Nothing => Left (RejectMissingOperand "rhs")
      if ld1.nodeId == ld2.nodeId || ld1.ty /= ld2.ty || rnd1 /= rnd2
        then Left (RejectMissingOperand "distinct homogeneous operand loads")
        else Right ()
      if rk.stmts /= [ld1.nodeId, ld2.nodeId] && rk.stmts /= [ld2.nodeId, ld1.nodeId]
        then case find (\sid => sid /= ld1.nodeId && sid /= ld2.nodeId) rk.stmts >>= (\sid => SM.lookup sid nm) of
               Just extra =>
                 if extra.op == OpLoad || extra.op == OpArrayIndex
                   then Left (unaccountedLoadErr nm extra)
                   else Left (RejectUnsupportedEpilogue ("extra statement " ++ opName extra.op ++ " in reduction body"))
               Nothing => Left (RejectUnsupportedEpilogue "reduction body statement spine mismatch")
        else Right ()
      let matchLhs : UOpNode -> Maybe (Nat, Affine2D)
          matchLhs ld = do
            [bufId, ixId] <- pure ld.src | _ => Nothing
            sl <- bufferSlot nm root ld.ty bufId
            aff <- parseAffine2D nm rm rLim root.rgnId kr mp kp ixId
            guard (isNothing aff.colShift)
            pure (sl, aff)
          matchRhs : UOpNode -> Maybe (Nat, RhsStorage, Maybe UOpId)
          matchRhs ld = do
            [bufId, ixId] <- pure ld.src | _ => Nothing
            sl <- bufferSlot nm root ld.ty bufId
            let isColVar : UOpId -> Bool
                isColVar = isColVarAt kr
            (do aff <- parseAffine2DWith nm rm rLim root.rgnId kr (== kp) isColVar ixId
                guard (isNothing aff.rowShift)
                pure (sl, RhsStrided False aff.strideId, aff.colShift))
              <|> (do aff <- parseAffine2DWith nm rm rLim root.rgnId kr isColVar (== kp) ixId
                      guard (isNothing aff.colShift)
                      pure (sl, RhsStrided True aff.strideId, aff.rowShift))
              <|> (do (bnVal, blkShift) <- parseBlockedRhsIndex nm rm rLim root.rgnId kr kp isColVar chunkHint kExt ixId
                      pure (sl, RhsBlockedN bnVal, blkShift))
          matched : Maybe ((Nat, Affine2D), (Nat, RhsStorage, Maybe UOpId))
          matched =
            (do l <- matchLhs ld1; r <- matchRhs ld2; pure (l, r))
              <|> (do l <- matchLhs ld2; r <- matchRhs ld1; pure (l, r))
      let Just ((lhsSlot, lhsAff), (rhsSlot, rhsStor, rhsNShift)) = matched
            | Nothing => Left (RejectMissingOperand "lhs/rhs affine or blocked index")
      if lhsSlot == rhsSlot
        then Left (RejectMissingOperand "distinct lhs/rhs buffers")
        else Right ()
      let fpc = parseFpContract red.flags
      Right (MkVerifiedProdBody redId seedBits rk kp kExt red.ty ld1.ty rnd1 fpc lhsSlot lhsAff rhsSlot rhsStor rhsNShift)

    hasDupRgn : List RegionId -> Bool
    hasDupRgn = go SS.empty
      where
        go : SS.SortedSet RegionId -> List RegionId -> Bool
        go _ [] = False
        go seen (r :: rs) = if SS.contains r seen then True else go (SS.insert r seen) rs

    checkRegionAndNodeClosure : SM.SortedMap UOpId UOpNode -> RegionNode -> RegionNode -> RegionNode ->
                                List RegionNode -> Either ContractionReject ()
    checkRegionAndNodeClosure nm root rm rn rks =
      let expRgnIds : List RegionId = root.rgnId :: rm.rgnId :: rn.rgnId :: map (.rgnId) rks
          expRgnSet = foldl (\s, r => SS.insert r s) SS.empty expRgnIds
          actRgnSet = foldl (\s, r => SS.insert r.rgnId s) SS.empty fg.regions
          accIds : List UOpId =
            root.params ++ rm.params ++ rn.params ++ concatMap (.params) rks
            ++ root.stmts ++ rm.stmts ++ rn.stmts ++ concatMap (.stmts) rks
            ++ (root.term :: rm.term :: rn.term :: map (.term) rks)
          accSet = foldl (\s, u => SS.insert u s) SS.empty accIds
      in if hasDupRgn expRgnIds
            || length fg.regions /= length expRgnIds
            || not (all (\r => SS.contains r.rgnId expRgnSet) fg.regions)
            || not (all (\eid => SS.contains eid actRgnSet) expRgnIds)
           then Left (RejectUnsupportedEpilogue "unexpected region structure in contraction graph")
           else checkNodes expRgnSet accSet fg.nodes
      where
        isTrackedOp : Op -> Bool
        isTrackedOp op =
          opRole op /= RolePure
          || op == OpArrayIndex
          || op == OpArrayView
          || op == OpField
          || op == OpTag

        checkNodes : SS.SortedSet RegionId -> SS.SortedSet UOpId -> List UOpNode -> Either ContractionReject ()
        checkNodes _ _ [] = Right ()
        checkNodes expRgnSet accSet (nd :: rest) =
          if not (SS.contains nd.home expRgnSet) then
            Left (RejectUnsupportedEpilogue ("node v" ++ show nd.nodeId ++ " outside contraction regions"))
          else if isTrackedOp nd.op && not (SS.contains nd.nodeId accSet) then
            case nd.op of
              OpLoad       => Left (unaccountedLoadErr nm nd)
              OpArrayIndex => Left (unaccountedLoadErr nm nd)
              _            => Left (RejectUnsupportedEpilogue ("unaccounted non-pure op " ++ opName nd.op ++ " at v" ++ show nd.nodeId))
          else checkNodes expRgnSet accSet rest

    parseRangeChild : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                      RegionId -> RegionNode -> Either ContractionReject (UOpId, RegionNode, UOpId)
    parseRangeChild nm rm rLim rootId parent = do
      let [rid] = parent.stmts | _ => Left RejectNoContractionNest
      let Just rNd = SM.lookup rid nm | Nothing => Left RejectNoContractionNest
      let InstRange ax bodyId = rNd.instr | _ => Left RejectNoContractionNest
      let [ext] = rNd.src | _ => Left RejectNoContractionNest
      if rNd.home /= parent.rgnId
         || (ax /= AxisLoop && ax /= AxisGlobal)
         || not (isDominatingExtent nm rm rLim rootId parent.rgnId ext)
        then Left RejectNoContractionNest
        else Right ()
      let Just child = SM.lookup bodyId rm | Nothing => Left RejectNoContractionNest
      let Just iv = singleInduction nm child | Nothing => Left RejectNoContractionNest
      if child.parent /= Just parent.rgnId || child.kind /= RgnRangeBody || not (unitReturn nm child)
        then Left RejectNoContractionNest
        else Right (ext, child, iv)

    unwrapSingleStore : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId -> Ty -> UOpId ->
                        Either ContractionReject Ty
    unwrapSingleStore nm rnId coreValId coreTy stValId =
      if stValId == coreValId then Right coreTy
      else case SM.lookup stValId nm of
        Just nd =>
          if nd.home == rnId && nd.instr == InstCast CastNumNarrow && nd.src == [coreValId]
             && coreTy == TF32 && (nd.ty == TF16 || nd.ty == TBF16)
            then Right nd.ty
            else Left (RejectUnsupportedEpilogue "expected direct store or TF32->TF16/TBF16 narrowing cast")
        Nothing => Left RejectNoOutputStore

    unwrapGeGluStore : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId ->
                       Either ContractionReject (UOpId, Ty)
    unwrapGeGluStore nm rnId stValId =
      case SM.lookup stValId nm of
        Nothing => Left RejectNoOutputStore
        Just nd =>
          if nd.ty == TF32 then Right (stValId, TF32)
          else if nd.home == rnId && nd.instr == InstCast CastNumNarrow
                  && (nd.ty == TF16 || nd.ty == TBF16) then
            case nd.src of
              [innerCore] => Right (innerCore, nd.ty)
              _           => Left (RejectUnsupportedEpilogue "malformed output narrowing cast")
          else Left (RejectUnsupportedEpilogue "expected FP32 GeGLU store or TF32->TF16/TBF16 narrowing cast")

    resolveRowOff : SM.SortedMap UOpId UOpNode -> RegionId -> Maybe UOpId -> Maybe UOpId ->
                    Either ContractionReject (Maybe Nat)
    resolveRowOff _  _      Nothing  Nothing  = Right Nothing
    resolveRowOff nm rootId (Just u) (Just v) =
      if u /= v then Left (RejectMissingOperand "mismatched row offset between lhs and output")
      else case SM.lookup u nm >>= rootSlot rootId of
             Just sl => Right (Just sl)
             Nothing => Left (RejectMissingOperand "non-param row offset")
    resolveRowOff _  _      _        _        =
      Left (RejectMissingOperand "mismatched row offset between lhs and output")

    -- Stage-1 Fused Tiled Online Vocabulary Projection + Per-Chunk Stats Verifier

    isConstBoolDom : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                     Nat -> RegionId -> Bool -> UOpId -> Bool
    isConstBoolDom nm rm rLim useRgn target u = fromMaybe False $ do
      nd <- SM.lookup u nm
      guard (nd.ty == TBool && rgnIsDescOf rm rLim useRgn nd.home)
      pure (nd.instr == InstConst (CBool target))

    constI32Dom : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                  Nat -> RegionId -> UOpId -> Maybe Integer
    constI32Dom nm rm rLim useRgn u = do
      nd <- SM.lookup u nm
      guard (nd.ty == TInt W32 Signed && rgnIsDescOf rm rLim useRgn nd.home)
      InstConst (CBits W32 Signed raw) <- pure nd.instr | _ => Nothing
      Just (interpBits W32 Signed raw)

    isZeroIntDom : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                   Nat -> RegionId -> Ty -> UOpId -> Bool
    isZeroIntDom nm rm rLim useRgn expectedTy u = fromMaybe False $ do
      nd <- SM.lookup u nm
      guard (nd.ty == expectedTy && rgnIsDescOf rm rLim useRgn nd.home)
      case (expectedTy, nd.instr) of
        (TInt w s, InstConst (CBits cw cs raw)) => pure (w == cw && s == cs && maskBits cw raw == 0)
        _ => pure False

    dedupUOpIds : List UOpId -> List UOpId
    dedupUOpIds = go SS.empty []
      where
        go : SS.SortedSet UOpId -> List UOpId -> List UOpId -> List UOpId
        go _    acc []        = reverse acc
        go seen acc (x :: xs) =
          if SS.contains x seen then go seen acc xs
          else go (SS.insert x seen) (x :: acc) xs

    flattenBoolAnd : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                     Nat -> RegionId -> Nat -> UOpId -> List UOpId
    flattenBoolAnd _  _  _    _      Z       u = [u]
    flattenBoolAnd nm rm rLim useRgn (S lim) u =
      case SM.lookup u nm of
        Just nd =>
          if nd.ty == TBool && rgnIsDescOf rm rLim useRgn nd.home then
            case (nd.instr, nd.src) of
              (InstWhere, [a, b, f]) =>
                if isConstBoolDom nm rm rLim useRgn False f
                  then flattenBoolAnd nm rm rLim useRgn lim a
                       ++ flattenBoolAnd nm rm rLim useRgn lim b
                  else [u]
              _ => [u]
          else [u]
        Nothing => [u]

    unwrapWhereChain : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                       Nat -> RegionId -> (UOpId -> Bool) -> Nat -> UOpId -> (List UOpId, UOpId)
    unwrapWhereChain _  _  _    _      _      Z       u = ([], u)
    unwrapWhereChain nm rm rLim useRgn isFb (S lim) u =
      case SM.lookup u nm of
        Just nd =>
          if rgnIsDescOf rm rLim useRgn nd.home then
            case (nd.instr, nd.src) of
              (InstWhere, [c, tVal, fVal]) =>
                if isFb fVal then
                  let (cs, core) = unwrapWhereChain nm rm rLim useRgn isFb lim tVal
                  in (c :: cs, core)
                else ([], u)
              _ => ([], u)
          else ([], u)
        Nothing => ([], u)

    isExactChunkCol : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                      RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Bool
    isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC u =
      case parseAffine2D nm rm rLim rootId useRgn pChunk pC u of
        Just aff => isNothing aff.rowShift && isNothing aff.colShift && eqExtent nm aff.strideId cChunkCols
        Nothing  => False

    matchInBounds : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                    RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> Maybe (UOpId, UOpId)
    matchInBounds nm rm rLim rootId useRgn pChunk cChunkCols pC condId = do
      nd <- SM.lookup condId nm
      guard (nd.ty == TBool && rgnIsDescOf rm rLim useRgn nd.home)
      (InstAlu AluSLt, [lhs, rhs]) <- pure (nd.instr, nd.src) | _ => Nothing
      guard (isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC lhs)
      guard (isDominatingPosInt nm rm rLim rootId useRgn rhs)
      pure (lhs, rhs)

    isStage1Col : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                  RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Bool
    isStage1Col nm rm rLim rootId useRgn pChunk cChunkCols pC colId vExt candId =
      candId == colId
      || isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC candId
      || fromMaybe False (do
           nd <- SM.lookup candId nm
           guard (nd.ty == TInt W64 Signed && rgnIsDescOf rm rLim useRgn nd.home)
           (InstWhere, [cId, tVal, fVal]) <- pure (nd.instr, nd.src) | _ => Nothing
           (_, cV) <- matchInBounds nm rm rLim rootId useRgn pChunk cChunkCols pC cId
           guard (eqExtent nm cV vExt)
           guard (tVal == colId || isExactChunkCol nm rm rLim rootId useRgn pChunk cChunkCols pC tVal)
           guard (domConstI64 nm rm rLim useRgn fVal == Just 0)
           pure True)

    matchMaskOk : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                  RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                  UOpId -> Maybe (Nat, UOpId)
    matchMaskOk nm rm rLim root bodyRgn pChunk cChunkCols pC colId vExt condId = do
      nd <- SM.lookup condId nm
      guard (nd.ty == TBool && rgnIsDescOf rm rLim bodyRgn nd.home)
      case (nd.instr, nd.src) of
        (InstAlu AluNe, [a, b]) => checkPair a b <|> checkPair b a
        (InstAlu AluNot, [eqId]) => do
          eqNd <- SM.lookup eqId nm
          guard (eqNd.ty == TBool && rgnIsDescOf rm rLim bodyRgn eqNd.home)
          (InstAlu AluEq, [a, b]) <- pure (eqNd.instr, eqNd.src) | _ => Nothing
          checkPair a b <|> checkPair b a
        _ => Nothing
      where
        unwrapMaskLoad : UOpId -> Maybe (UOpNode, Ty)
        unwrapMaskLoad u = do
          un <- SM.lookup u nm
          guard (rgnIsDescOf rm rLim bodyRgn un.home)
          case (un.ty, un.instr, un.src) of
            (TInt W32 Signed, InstCast CastZExt, [srcId]) => do
              ld <- SM.lookup srcId nm
              guard (ld.home == bodyRgn && ld.instr == InstLoad LoadBorrow && ld.ty == TInt W8 Unsigned)
              pure (ld, TInt W32 Signed)
            (TInt W8 Unsigned, InstLoad LoadBorrow, _) => do
              guard (un.home == bodyRgn)
              pure (un, TInt W8 Unsigned)
            (TInt W32 Signed, InstLoad LoadBorrow, _) => do
              guard (un.home == bodyRgn)
              pure (un, TInt W32 Signed)
            _ => Nothing

        checkPair : UOpId -> UOpId -> Maybe (Nat, UOpId)
        checkPair ldCand zeroCand = do
          (ld, cmpTy) <- unwrapMaskLoad ldCand
          guard (isZeroIntDom nm rm rLim bodyRgn cmpTy zeroCand)
          [bufId, ixId] <- pure ld.src | _ => Nothing
          sl <- bufferSlotMode nm root Borrow ld.ty bufId
          guard (isStage1Col nm rm rLim root.rgnId bodyRgn pChunk cChunkCols pC colId vExt ixId)
          pure (sl, ld.nodeId)

    parseValidConjuncts : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                          RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> List UOpId ->
                          Maybe ParsedValid
    parseValidConjuncts nm rm rLim root bodyRgn pChunk cChunkCols pC [c] = do
      (colId, vExt) <- matchInBounds nm rm rLim root.rgnId bodyRgn pChunk cChunkCols pC c
      pure (MkParsedValid colId vExt Nothing Nothing)
    parseValidConjuncts nm rm rLim root bodyRgn pChunk cChunkCols pC [c1, c2] =
      tryOrder c1 c2 <|> tryOrder c2 c1
      where
        tryOrder : UOpId -> UOpId -> Maybe ParsedValid
        tryOrder ibC mkC = do
          (colId, vExt) <- matchInBounds nm rm rLim root.rgnId bodyRgn pChunk cChunkCols pC ibC
          (mSlot, mLd) <- matchMaskOk nm rm rLim root bodyRgn pChunk cChunkCols pC colId vExt mkC
          pure (MkParsedValid colId vExt (Just mSlot) (Just mLd))
    parseValidConjuncts _ _ _ _ _ _ _ _ _ = Nothing

    unwrapOptMaskedLogit : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                           RegionNode -> RegionId -> UOpId -> UOpId -> UOpId -> ParsedValid ->
                           UOpId -> Maybe UOpId
    unwrapOptMaskedLogit nm rm rLim root bodyRgn pChunk cChunkCols pC pv u =
      let isNegInf : UOpId -> Bool
          isNegInf x = constF32Bits nm rm rLim bodyRgn x == Just f32NegInfBits
      in let (conds, core) = unwrapWhereChain nm rm rLim bodyRgn isNegInf 4 u
      in if isNil conds then Just u
         else do
           let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim bodyRgn 4) conds)
           pv2 <- parseValidConjuncts nm rm rLim root bodyRgn pChunk cChunkCols pC flat
           guard (eqExtent nm pv2.vExt pv.vExt && pv2.maskSlot == pv.maskSlot && pv2.maskLdId == pv.maskLdId)
           pure core

    matchExpZMinusMax : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                        RegionId -> UOpId -> UOpId -> Maybe UOpId
    matchExpZMinusMax nm rm rLim bodyRgn rMaxId u = do
      eNd <- SM.lookup u nm
      guard (eNd.home == bodyRgn && eNd.ty == TF32 && eNd.instr == InstAlu AluExp)
      [argId] <- pure eNd.src | _ => Nothing
      argNd <- SM.lookup argId nm
      guard (argNd.home == bodyRgn && argNd.ty == TF32)
      case (argNd.instr, argNd.src) of
        (InstAlu AluFSub, [zCand, mId]) => do
          guard (mId == rMaxId)
          pure zCand
        (InstAlu AluFNeg, [subId]) => do
          subNd <- SM.lookup subId nm
          guard (subNd.home == bodyRgn && subNd.ty == TF32)
          (InstAlu AluFSub, [mId, zCand]) <- pure (subNd.instr, subNd.src) | _ => Nothing
          guard (mId == rMaxId)
          pure zCand
        _ => Nothing

    matchMaxMinusZ : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                     RegionId -> UOpId -> UOpId -> Maybe UOpId
    matchMaxMinusZ nm rm rLim bodyRgn rMaxId u = do
      nd <- SM.lookup u nm
      guard (nd.home == bodyRgn && nd.ty == TF32)
      case (nd.instr, nd.src) of
        (InstAlu AluFSub, [mId, zCand]) => do
          guard (mId == rMaxId)
          pure zCand
        (InstAlu AluFNeg, [subId]) => do
          subNd <- SM.lookup subId nm
          guard (subNd.home == bodyRgn && subNd.ty == TF32)
          (InstAlu AluFSub, [zCand, mId]) <- pure (subNd.instr, subNd.src) | _ => Nothing
          guard (mId == rMaxId)
          pure zCand
        _ => Nothing

    parseSoftcapCond : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                       RegionNode -> RegionId -> UOpId -> Maybe (Nat, UOpId, Bool)
    parseSoftcapCond nm rm rLim root bodyRgn condId = do
      cNd <- SM.lookup condId nm
      guard (cNd.ty == TBool && rgnIsDescOf rm rLim bodyRgn cNd.home)
      case (cNd.instr, cNd.src) of
        (InstAlu AluFLt, [z0, capId]) => do
          guard (constF32Bits nm rm rLim bodyRgn z0 == Just f32ZeroBits)
          scSlot <- scalarParamSlot nm root Borrow TF32 capId
          pure (scSlot, capId, True)
        (InstAlu AluFLe, [capId, z0]) => do
          guard (constF32Bits nm rm rLim bodyRgn z0 == Just f32ZeroBits)
          scSlot <- scalarParamSlot nm root Borrow TF32 capId
          pure (scSlot, capId, False)
        _ => Nothing

    isSoftcapOrSafe : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                      RegionNode -> RegionId -> UOpId -> UOpId -> Bool
    isSoftcapOrSafe nm rm rLim root bodyRgn capId candId =
      candId == capId
      || fromMaybe False (do
           nd <- SM.lookup candId nm
           guard (nd.ty == TF32 && rgnIsDescOf rm rLim bodyRgn nd.home)
           (InstWhere, [cId, tVal, fVal]) <- pure (nd.instr, nd.src) | _ => Nothing
           (_, cCap, isGt) <- parseSoftcapCond nm rm rLim root bodyRgn cId
           guard (cCap == capId)
           if isGt
             then pure (tVal == capId && constF32Bits nm rm rLim bodyRgn fVal == Just f32OneBits)
             else pure (fVal == capId && constF32Bits nm rm rLim bodyRgn tVal == Just f32OneBits))

    parseLogitExpr : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                     RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> UOpId ->
                     ParsedValid -> UOpId -> Either ContractionReject ParsedLogit
    parseLogitExpr nm rm rLim root bodyRgn mp pChunk cChunkCols pC pv zLogitId = do
      let Just zNd = SM.lookup zLogitId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing stage-1 logit node")
      let (InstWhere, [condCap, armT, armF]) = (zNd.instr, zNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 logit must be softcap-guarded via where (pSoftcap > 0)")
      if zNd.home /= bodyRgn.rgnId || zNd.ty /= TF32
        then Left (RejectUnsupportedEpilogue "stage-1 softcap where must produce TF32 in chunk body")
        else Right ()
      let Just (scSlot, capId, isGt) = parseSoftcapCond nm rm rLim root bodyRgn.rgnId condCap
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 softcap requires Borrow TF32 pSoftcap > 0.0f guard")
      let (cappedId, zScaledId) = if isGt then (armT, armF) else (armF, armT)
      let Just capNd = SM.lookup cappedId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing softcap product")
      let (InstAlu AluFMul, [cmA, cmB]) = (capNd.instr, capNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 softcap must compute pSoftcap * tanh(z / pSoftcap)")
      if capNd.home /= bodyRgn.rgnId || capNd.ty /= TF32
        then Left (RejectUnsupportedEpilogue "stage-1 softcap product must be TF32 in chunk body")
        else Right ()
      let thCand : Maybe UOpId =
            if isSoftcapOrSafe nm rm rLim root bodyRgn.rgnId capId cmA then Just cmB
            else if isSoftcapOrSafe nm rm rLim root bodyRgn.rgnId capId cmB then Just cmA
            else Nothing
      let Just thId = thCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 softcap must multiply tanh by pSoftcap")
      let Just tanhArgId = matchOverflowSafeTanh nm rm rLim bodyRgn.rgnId thId
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 softcap requires overflow-safe FP32 tanh DAG")
      let Just argNd = SM.lookup tanhArgId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing softcap tanh argument")
      let (InstAlu AluFDiv, [divNum, divDen]) = (argNd.instr, argNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 softcap tanh argument must be z / pSoftcap")
      if argNd.home /= bodyRgn.rgnId || argNd.ty /= TF32 || divNum /= zScaledId
         || not (isSoftcapOrSafe nm rm rLim root bodyRgn.rgnId capId divDen)
        then Left (RejectUnsupportedEpilogue "stage-1 softcap tanh argument must divide scaled logit by pSoftcap")
        else Right ()
      let Just scNd = SM.lookup zScaledId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing invTemp-scaled logit")
      let (InstAlu AluFMul, [smA, smB]) = (scNd.instr, scNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 logit must scale dot product by pInvTemp")
      if scNd.home /= bodyRgn.rgnId || scNd.ty /= TF32
        then Left (RejectUnsupportedEpilogue "stage-1 invTemp scaling must be TF32 in chunk body")
        else Right ()
      let invTCand : Maybe (Nat, UOpId) =
            (do sl <- scalarParamSlot nm root Borrow TF32 smA; pure (sl, smB))
              <|> (do sl <- scalarParamSlot nm root Borrow TF32 smB; pure (sl, smA))
      let Just (invTSlot, dotId) = invTCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 logit requires Borrow TF32 pInvTemp scaling")
      let colPred : RegionId -> UOpId -> Bool
          colPred r u = isStage1Col nm rm rLim root.rgnId r pChunk cChunkCols pC pv.colId pv.vExt u
          chunkHint : Maybe (UOpId, UOpId, Nat)
          chunkHint = do
            ccVal <- constI64InMap nm cChunkCols
            (bnVal, _) <- blockedShiftFor ccVal
            pure (pChunk, pC, bnVal)
      prod <- verifyProdBody nm rm rLim root bodyRgn mp colPred chunkHint dotId
      if prod.seedBits /= 0 then Left (RejectUnsupportedEpilogue "online reduction requires a +0 seed")
        else Right ()
      if prod.accTy /= TF32 || isJust prod.lhsAff.rowShift || isJust prod.rhsNShift
        then Left (RejectUnsupportedEpilogue "stage-1 dot product must accumulate in TF32 with unshifted indices")
        else Right ()
      if map Builtin.snd (nthList prod.lhsSlot fg.params) /= Just Borrow
        then Left (RejectMissingOperand "stage-1 LHS buffer must be Borrow")
        else Right ()
      if map Builtin.snd (nthList prod.rhsSlot fg.params) /= Just Borrow
        then Left (RejectMissingOperand "stage-1 RHS buffer must be Borrow")
        else Right ()
      Right (MkParsedLogit prod pv.vExt invTSlot scSlot pv.maskSlot)

    checkStage1BodyStmts : SM.SortedMap UOpId UOpNode -> RegionNode -> UOpId -> Maybe UOpId ->
                           Either ContractionReject ()
    checkStage1BodyStmts nm bodyRgn dotId mMaskLd =
      let ok = case mMaskLd of
                 Nothing  => bodyRgn.stmts == [dotId]
                 Just mLd => bodyRgn.stmts == [dotId, mLd] || bodyRgn.stmts == [mLd, dotId]
      in if ok then Right ()
         else case find (\sid => sid /= dotId && Just sid /= mMaskLd) bodyRgn.stmts >>= (\sid => SM.lookup sid nm) of
                Just extra =>
                  if extra.op == OpLoad || extra.op == OpArrayIndex
                    then Left (unaccountedLoadErr nm extra)
                    else Left (RejectUnsupportedEpilogue ("extra statement " ++ opName extra.op ++ " in stage-1 chunk body"))
                Nothing => Left (RejectUnsupportedEpilogue "stage-1 chunk body statement spine mismatch")

    verifyChunkReduceHdr : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                           RegionNode -> RegionNode -> AcOp -> Ty -> (UOpId -> Bool) -> UOpNode ->
                           Either ContractionReject ChunkReduceHdr
    verifyChunkReduceHdr nm rm rLim root rChunk reqAc reqTy seedOk redNd = do
      let InstReduce ac bodyId = redNd.instr | _ => Left RejectNoContractionNest
      let [chunkExt, initId] = redNd.src | _ => Left RejectNoContractionNest
      if redNd.home /= rChunk.rgnId || ac /= reqAc || redNd.ty /= reqTy
        then Left RejectNoContractionNest
        else Right ()
      let chunkFpc = parseFpContract redNd.flags
      if not (chunkFpc.allowReassoc && chunkFpc.allowApproxMath)
        then Left (RejectUnsupportedEpilogue "stage-1 chunk reductions require nfReduceReassoc and nfApproxMath")
        else Right ()
      if not (isDominatingPosInt nm rm rLim root.rgnId rChunk.rgnId chunkExt)
        then Left RejectNoContractionNest
        else Right ()
      if not (seedOk initId)
        then Left (RejectUnsupportedEpilogue "stage-1 chunk reduction has invalid identity seed")
        else Right ()
      let Just bodyRgn = SM.lookup bodyId rm | Nothing => Left RejectNoContractionNest
      let Just colP = singleInduction nm bodyRgn | Nothing => Left RejectNoContractionNest
      if bodyRgn.parent /= Just rChunk.rgnId || bodyRgn.kind /= RgnReduceBody
        then Left RejectNoContractionNest
        else Right ()
      let Just retNd = SM.lookup bodyRgn.term nm | Nothing => Left RejectNoContractionNest
      let [retValId] = retNd.src | _ => Left RejectNoContractionNest
      if retNd.home /= bodyId || retNd.instr /= InstReturn
        then Left RejectNoContractionNest
        else Right ()
      Right (MkChunkReduceHdr redNd bodyRgn colP chunkExt retValId chunkFpc)

    verifyMaxChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                         RegionNode -> UOpId -> UOpId -> ChunkReduceHdr ->
                         Either ContractionReject ParsedLogit
    verifyMaxChunkBody nm rm rLim root mp pChunk hdr = do
      let isNegInf : UOpId -> Bool
          isNegInf x = constF32Bits nm rm rLim hdr.bodyRgn.rgnId x == Just f32NegInfBits
      let (conds, zId) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isNegInf 4 hdr.retValId
      if isNil conds
        then Left (RejectUnsupportedEpilogue "stage-1 rMax body must mask invalid entries to -INFINITY")
        else Right ()
      let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) conds)
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rMax requires col < cV (and optional mask /= 0)")
      pl <- parseLogitExpr nm rm rLim root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStage1BodyStmts nm hdr.bodyRgn pl.prod.redId pv.maskLdId
      Right pl

    verifySumChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                         RegionNode -> UOpId -> UOpId -> UOpId -> ChunkReduceHdr ->
                         Either ContractionReject ParsedLogit
    verifySumChunkBody nm rm rLim root mp pChunk rMaxId hdr = do
      let isZeroF : UOpId -> Bool
          isZeroF x = constF32Bits nm rm rLim hdr.bodyRgn.rgnId x == Just f32ZeroBits
      let (conds, expId) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isZeroF 4 hdr.retValId
      if isNil conds
        then Left (RejectUnsupportedEpilogue "stage-1 rSum body must mask invalid entries to 0.0f")
        else Right ()
      let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) conds)
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rSum requires col < cV (and optional mask /= 0)")
      let Just zCand = matchExpZMinusMax nm rm rLim hdr.bodyRgn.rgnId rMaxId expId
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rSum body must compute exp(z - rMax)")
      let Just zId = unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv zCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rSum masked logit guard mismatch")
      pl <- parseLogitExpr nm rm rLim root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStage1BodyStmts nm hdr.bodyRgn pl.prod.redId pv.maskLdId
      Right pl

    verifyWChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                       RegionNode -> UOpId -> UOpId -> UOpId -> ChunkReduceHdr ->
                       Either ContractionReject ParsedLogit
    verifyWChunkBody nm rm rLim root mp pChunk rMaxId hdr = do
      let isZeroF : UOpId -> Bool
          isZeroF x = constF32Bits nm rm rLim hdr.bodyRgn.rgnId x == Just f32ZeroBits
      let (conds, mulId) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isZeroF 4 hdr.retValId
      if isNil conds
        then Left (RejectUnsupportedEpilogue "stage-1 rW body must mask invalid entries to 0.0f")
        else Right ()
      let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) conds)
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rW requires col < cV (and optional mask /= 0)")
      let Just mulNd = SM.lookup mulId nm | Nothing => Left (RejectUnsupportedEpilogue "missing stage-1 rW product")
      let (InstAlu AluFMul, [mA, mB]) = (mulNd.instr, mulNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 rW body must compute exp(z - rMax) * (rMax - z)")
      if mulNd.home /= hdr.bodyRgn.rgnId || mulNd.ty /= TF32
        then Left (RejectUnsupportedEpilogue "stage-1 rW product must be TF32 in chunk body")
        else Right ()
      let matchExpArm : UOpId -> Maybe UOpId
          matchExpArm armId =
            let (eConds, eCore) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isZeroF 4 armId
            in if isNil eConds
                 then matchExpZMinusMax nm rm rLim hdr.bodyRgn.rgnId rMaxId eCore
                 else do
                   let eFlat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) eConds)
                   pv2 <- parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP eFlat
                   guard (eqExtent nm pv2.vExt pv.vExt && pv2.maskSlot == pv.maskSlot && pv2.maskLdId == pv.maskLdId)
                   matchExpZMinusMax nm rm rLim hdr.bodyRgn.rgnId rMaxId eCore
          tryOrder : UOpId -> UOpId -> Maybe UOpId
          tryOrder expSide diffSide = do
            z1Cand <- matchExpArm expSide
            z2Cand <- matchMaxMinusZ nm rm rLim hdr.bodyRgn.rgnId rMaxId diffSide
            z1 <- unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv z1Cand
            z2 <- unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv z2Cand
            guard (z1 == z2)
            pure z1
      let Just zId = tryOrder mA mB <|> tryOrder mB mA
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rW body must compute exp(z - rMax) * (rMax - z)")
      pl <- parseLogitExpr nm rm rLim root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStage1BodyStmts nm hdr.bodyRgn pl.prod.redId pv.maskLdId
      Right pl

    verifyArgmaxChunkBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                            RegionNode -> UOpId -> UOpId -> UOpId -> ChunkReduceHdr ->
                            Either ContractionReject ParsedLogit
    verifyArgmaxChunkBody nm rm rLim root mp pChunk rMaxId hdr = do
      let isI32Max : UOpId -> Bool
          isI32Max x = constI32Dom nm rm rLim hdr.bodyRgn.rgnId x == Just int32MaxVal
      let (conds, truncId) = unwrapWhereChain nm rm rLim hdr.bodyRgn.rgnId isI32Max 4 hdr.retValId
      if isNil conds
        then Left (RejectUnsupportedEpilogue "stage-1 rArgmax body must mask non-max/invalid entries to INT32_MAX")
        else Right ()
      let flat = dedupUOpIds (concatMap (flattenBoolAnd nm rm rLim hdr.bodyRgn.rgnId 4) conds)
      let Just (zCand, remConds) = extractEqMax [] flat
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rArgmax requires z == rMax predicate")
      let Just pv = parseValidConjuncts nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP remConds
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rArgmax requires col < cV (and optional mask /= 0)")
      let Just tNd = SM.lookup truncId nm
            | Nothing => Left (RejectUnsupportedEpilogue "missing stage-1 rArgmax trunc32 col")
      let (InstCast CastTrunc, [colArg]) = (tNd.instr, tNd.src)
            | _ => Left (RejectUnsupportedEpilogue "stage-1 rArgmax must select trunc32(col)")
      if tNd.ty /= TInt W32 Signed || not (rgnIsDescOf rm rLim hdr.bodyRgn.rgnId tNd.home)
         || not (isStage1Col nm rm rLim root.rgnId hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv.colId pv.vExt colArg)
        then Left (RejectUnsupportedEpilogue "stage-1 rArgmax trunc32 must truncate global col index")
        else Right ()
      let Just zId = unwrapOptMaskedLogit nm rm rLim root hdr.bodyRgn.rgnId pChunk hdr.chunkExt hdr.colP pv zCand
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 rArgmax masked logit guard mismatch")
      pl <- parseLogitExpr nm rm rLim root hdr.bodyRgn mp pChunk hdr.chunkExt hdr.colP pv zId
      checkStage1BodyStmts nm hdr.bodyRgn pl.prod.redId pv.maskLdId
      Right pl
      where
        matchEqMax : UOpId -> Maybe UOpId
        matchEqMax cId = do
          nd <- SM.lookup cId nm
          guard (nd.ty == TBool && rgnIsDescOf rm rLim hdr.bodyRgn.rgnId nd.home)
          (InstAlu AluFEq, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
          if a == rMaxId
            then Just b
            else if b == rMaxId
              then Just a
              else Nothing

        extractEqMax : List UOpId -> List UOpId -> Maybe (UOpId, List UOpId)
        extractEqMax _ [] = Nothing
        extractEqMax revPref (c :: rest) =
          case matchEqMax c of
            Just zC => Just (zC, reverse revPref ++ rest)
            Nothing => extractEqMax (c :: revPref) rest

    verifyStage1Store : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                        RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> Ty ->
                        UOpNode -> Either ContractionReject (Nat, UOpId)
    verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks reqTy stNd = do
      let (InstStore StoreRaw, [bufId, ixId, _]) = (stNd.instr, stNd.src)
            | _ => Left RejectNoOutputStore
      if stNd.home /= rChunk.rgnId then Left RejectNoOutputStore else Right ()
      let Just outSlot = bufferSlotMode nm root Unique reqTy bufId
            | Nothing => Left (RejectUnsupportedEpilogue "stage-1 partial stat output must be a Unique buffer")
      let Just outAff = parseAffine2D nm rm rLim root.rgnId rChunk.rgnId mp pChunk ixId
            | Nothing => Left RejectNoOutputStore
      if isJust outAff.rowShift || isJust outAff.colShift || not (eqExtent nm outAff.strideId cNumChunks)
        then Left (RejectUnsupportedEpilogue "stage-1 output index must be pI * cNumChunks + pChunk")
        else Right (outSlot, outAff.strideId)

    sameParsedLogit : SM.SortedMap UOpId UOpNode -> ParsedLogit -> ParsedLogit -> Bool
    sameParsedLogit nm a b =
      eqExtent nm a.vExt b.vExt
      && a.invTempSlot == b.invTempSlot
      && a.softcapSlot == b.softcapSlot
      && a.maskSlot == b.maskSlot
      && a.prod.inTy == b.prod.inTy
      && a.prod.inRounding == b.prod.inRounding
      && eqExtent nm a.prod.kExt b.prod.kExt
      && a.prod.lhsSlot == b.prod.lhsSlot
      && eqExtent nm a.prod.lhsAff.strideId b.prod.lhsAff.strideId
      && a.prod.rhsSlot == b.prod.rhsSlot
      && eqRhsStorage nm a.prod.rhsStorage b.prod.rhsStorage

    chunkCoverageOk : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> UOpId -> Bool
    chunkCoverageOk nm chunkColsId numChunksId vId =
      case (constI64InMap nm chunkColsId, constI64InMap nm numChunksId, constI64InMap nm vId) of
        (Just cc, Just nc, Just vv) => cc > 0 && nc > 0 && vv > 0 && cc * nc >= vv
        _                           => True

    parseOnlineVocabStage1 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                             RegionNode -> RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId -> UOpId ->
                             List UOpId -> Either ContractionReject VerifiedContraction
    parseOnlineVocabStage1 nm rm rLim root rM rChunk mExt cNumChunks mp pChunk stmts = do
      (reds, stores) <- splitChunkStmts 0 stmts [] []
      (rMaxPos, rMaxNd, addAPos, addANd, addBPos, addBNd, rArgPos, rArgNd) <- classifyChunkReds reds
      let isNegInfSeed : UOpId -> Bool
          isNegInfSeed u = constF32Bits nm rm rLim rChunk.rgnId u == Just f32NegInfBits
          isZeroSeed : UOpId -> Bool
          isZeroSeed u = maybe False (zeroInit nm rm rLim rChunk.rgnId) (SM.lookup u nm)
          isI32MaxSeed : UOpId -> Bool
          isI32MaxSeed u = constI32Dom nm rm rLim rChunk.rgnId u == Just int32MaxVal
      hdrMax <- verifyChunkReduceHdr nm rm rLim root rChunk AcMax TF32 isNegInfSeed rMaxNd
      hdrAddA <- verifyChunkReduceHdr nm rm rLim root rChunk AcAdd TF32 isZeroSeed addANd
      hdrAddB <- verifyChunkReduceHdr nm rm rLim root rChunk AcAdd TF32 isZeroSeed addBNd
      hdrArg <- verifyChunkReduceHdr nm rm rLim root rChunk AcMin (TInt W32 Signed) isI32MaxSeed rArgNd
      let cChunkCols = hdrMax.chunkExt
      if not (eqExtent nm cChunkCols hdrAddA.chunkExt
              && eqExtent nm cChunkCols hdrAddB.chunkExt
              && eqExtent nm cChunkCols hdrArg.chunkExt)
        then Left (RejectUnsupportedEpilogue "stage-1 chunk reductions must share identical chunk extent")
        else Right ()
      pMax <- verifyMaxChunkBody nm rm rLim root mp pChunk hdrMax
      let sumWRes : Either ContractionReject ((Nat, ChunkReduceHdr, ParsedLogit), (Nat, ChunkReduceHdr, ParsedLogit))
          sumWRes =
            case (verifySumChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddA,
                  verifyWChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddB) of
              (Right ps, Right pw) => Right ((addAPos, hdrAddA, ps), (addBPos, hdrAddB, pw))
              _ => case (verifySumChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddB,
                         verifyWChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrAddA) of
                     (Right ps, Right pw) => Right ((addBPos, hdrAddB, ps), (addAPos, hdrAddA, pw))
                     (Left err, _)        => Left err
                     (_, Left err)        => Left err
      ((rSumPos, hdrSum, pSum), (rWPos, hdrW, pW)) <- sumWRes
      pArg <- verifyArgmaxChunkBody nm rm rLim root mp pChunk rMaxNd.nodeId hdrArg
      if not (rMaxPos < rSumPos && rMaxPos < rWPos && rMaxPos < rArgPos)
        then Left (RejectUnsupportedEpilogue "stage-1 rMax must precede rSum, rW, and rArgmax")
        else Right ()
      if not (sameParsedLogit nm pMax pSum && sameParsedLogit nm pMax pW && sameParsedLogit nm pMax pArg)
        then Left (RejectUnsupportedEpilogue "stage-1 chunk reductions must share identical logit and dot-product specification")
        else Right ()
      if not (chunkCoverageOk nm cChunkCols cNumChunks pMax.vExt)
        then Left (RejectUnsupportedEpilogue "stage-1 cChunkCols * cNumChunks must cover cV")
        else Right ()
      let rhsStrideOk = case pMax.prod.rhsStorage of
                          RhsStrided False ldB => checkStaticGe nm ldB pMax.vExt
                          RhsStrided True  ldB => checkStaticGe nm ldB pMax.prod.kExt
                          RhsBlockedN _        => True
      if not (checkStaticGe nm pMax.prod.lhsAff.strideId pMax.prod.kExt && rhsStrideOk)
        then Left (RejectMissingOperand "stride smaller than contraction extent")
        else Right ()
      (stMaxPos, stMaxNd) <- findStoreFor rMaxNd.nodeId stores
      (stSumPos, stSumNd) <- findStoreFor hdrSum.redNd.nodeId stores
      (stWPos,   stWNd)   <- findStoreFor hdrW.redNd.nodeId stores
      (stArgPos, stArgNd) <- findStoreFor rArgNd.nodeId stores
      if not (rMaxPos < stMaxPos && rSumPos < stSumPos && rWPos < stWPos && rArgPos < stArgPos)
        then Left (RejectUnsupportedEpilogue "stage-1 stores must follow their reductions")
        else Right ()
      (partMaxSlot, outStrideId) <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks TF32 stMaxNd
      (partSumSlot, _)           <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks TF32 stSumNd
      (partWSlot, _)             <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks TF32 stWNd
      (partArgmaxSlot, _)        <- verifyStage1Store nm rm rLim root rChunk mp pChunk cNumChunks (TInt W32 Signed) stArgNd
      let outSlots : List Nat = [partMaxSlot, partSumSlot, partWSlot, partArgmaxSlot]
          inSlots  : List Nat = pMax.prod.lhsSlot :: pMax.prod.rhsSlot :: maybe [] (\m => [m]) pMax.maskSlot
      if hasDupNat outSlots || any (\s => elem s inSlots) outSlots
        then Left (RejectMissingOperand "stage-1 output buffers must be 4 distinct Unique buffers disjoint from inputs")
        else Right ()
      checkRegionAndNodeClosure nm root rM rChunk
        [ hdrMax.bodyRgn, hdrSum.bodyRgn, hdrW.bodyRgn, hdrArg.bodyRgn
        , pMax.prod.rk, pSum.prod.rk, pW.prod.rk, pArg.prod.rk ]
      let dotFpc = meetFpContract
                     (meetFpContract pMax.prod.fpContract pSum.prod.fpContract)
                     (meetFpContract pW.prod.fpContract   pArg.prod.fpContract)
          chkFpc = meetFpContract
                     (meetFpContract hdrMax.fpContract hdrSum.fpContract)
                     (meetFpContract hdrW.fpContract   hdrArg.fpContract)
          fpc    = { allowApproxMath := chkFpc.allowApproxMath } dotFpc
          fpm    = fpContractToLegalityMode fpc
          lhsOp = MkContractionOperand pMax.prod.lhsSlot AddrDirect (ReprDense pMax.prod.inTy False)
                    (MkAxisDep True False True False 0)
          rhsOp = MkContractionOperand pMax.prod.rhsSlot AddrDirect
                    (ReprDense pMax.prod.inTy (rhsStorageTrans pMax.prod.rhsStorage))
                    (MkAxisDep False True True False 0)
          outStrideSl = SM.lookup outStrideId nm >>= rootSlot root.rgnId
          epi = CEpiSoftcapOnlineVocab pMax.softcapSlot pMax.invTempSlot partWSlot partArgmaxSlot Nothing
          desc = MkContractionDesc
                   (Just mExt) (Just pMax.vExt) (Just pMax.prod.kExt) Nothing
                   (Just mp) (Just pChunk) (Just pMax.prod.kp) (Just pMax.prod.redId)
                   (constNatHint nm (Just mExt) 1)
                   (constNatHint nm (Just pMax.vExt) 1)
                   (constNatHint nm (Just pMax.prod.kExt) 1)
                   1 lhsOp rhsOp partMaxSlot outStrideSl TF32 TF32 fpm epi fpc
          form = FormOnlineVocabStage1 cNumChunks pMax.invTempSlot pMax.softcapSlot pMax.maskSlot
                   partSumSlot partWSlot partArgmaxSlot chkFpc.allowFma
      Right (MkVerifiedContraction desc mExt pMax.vExt pMax.prod.kExt
               pMax.prod.lhsAff.strideId (rhsStorageStride pMax.prod.kExt pMax.prod.rhsStorage)
               outStrideId form pMax.prod.rhsStorage pMax.prod.inRounding)
      where
        hasDupNat : List Nat -> Bool
        hasDupNat []        = False
        hasDupNat (x :: xs) = elem x xs || hasDupNat xs

        splitChunkStmts : Nat -> List UOpId -> List (Nat, UOpNode) -> List (Nat, UOpNode) ->
                          Either ContractionReject (List (Nat, UOpNode), List (Nat, UOpNode))
        splitChunkStmts _ [] rs ss = Right (reverse rs, reverse ss)
        splitChunkStmts idx (sid :: rest) rs ss =
          case SM.lookup sid nm of
            Nothing => Left RejectNoContractionNest
            Just nd => case nd.instr of
              InstReduce _ _     => splitChunkStmts (S idx) rest ((idx, nd) :: rs) ss
              InstStore StoreRaw => splitChunkStmts (S idx) rest rs ((idx, nd) :: ss)
              InstLoad _         => Left (unaccountedLoadErr nm nd)
              InstArrayIndex     => Left (unaccountedLoadErr nm nd)
              _                  => Left RejectNoContractionNest

        classifyChunkReds : List (Nat, UOpNode) ->
                            Either ContractionReject
                              (Nat, UOpNode, Nat, UOpNode, Nat, UOpNode, Nat, UOpNode)
        classifyChunkReds reds =
          let maxs = filter (\(_, nd) => case nd.instr of InstReduce AcMax _ => nd.ty == TF32; _ => False) reds
              adds = filter (\(_, nd) => case nd.instr of InstReduce AcAdd _ => nd.ty == TF32; _ => False) reds
              mins = filter (\(_, nd) => case nd.instr of InstReduce AcMin _ => nd.ty == TInt W32 Signed; _ => False) reds
          in case (maxs, adds, mins) of
               ([(pm, rmN)], [(pa, raN), (pb, rbN)], [(pg, rgN)]) =>
                 Right (pm, rmN, pa, raN, pb, rbN, pg, rgN)
               _ => Left RejectNoContractionNest

        findStoreFor : UOpId -> List (Nat, UOpNode) -> Either ContractionReject (Nat, UOpNode)
        findStoreFor targetVal ss =
          case filter (\(_, nd) => case nd.src of [_, _, v] => v == targetVal; _ => False) ss of
            [matchSt] => Right matchSt
            _         => Left RejectNoOutputStore

    parseBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                Either ContractionReject (VerifiedContraction, Bits32)
    parseBody nm rm rLim = do
      let Just root = SM.lookup fg.root rm | Nothing => Left RejectNoContractionNest
      if root.kind /= RgnFnBody || isJust root.parent || not (unitReturn nm root)
        then Left RejectNoContractionNest
        else Right ()
      verifyRootParams nm root.rgnId 0 root.params fg.params
      (mExt, rM, mp) <- parseRangeChild nm rm rLim root.rgnId root
      (nExt, rN, np) <- parseRangeChild nm rm rLim root.rgnId rM
      case rN.stmts of
        [redId, storeId] => do
          b <- verifyProdBody nm rm rLim root rN mp (\_, u => u == np) Nothing redId
          if isJust b.rhsNShift
            then Left (RejectMissingOperand "unexpected rhs shift in single dense contraction")
            else Right ()
          let Just st = SM.lookup storeId nm | Nothing => Left RejectNoOutputStore
          let [outBufId, outIxId, stValId] = st.src | _ => Left RejectNoOutputStore
          if st.instr /= InstStore StoreRaw || st.home /= rN.rgnId
            then Left RejectNoOutputStore
            else Right ()
          outTy <- unwrapSingleStore nm rN.rgnId b.redId b.accTy stValId
          let Just outSlot = bufferSlot nm root outTy outBufId | Nothing => Left RejectNoOutputStore
          if outSlot == b.lhsSlot || outSlot == b.rhsSlot
            then Left (RejectMissingOperand "output aliases input buffer")
            else Right ()
          let Just outAff = parseAffine2D nm rm rLim root.rgnId rN.rgnId mp np outIxId
                | Nothing => Left RejectNoOutputStore
          if isJust outAff.colShift then Left RejectNoOutputStore else Right ()
          rowOff <- resolveRowOff nm root.rgnId b.lhsAff.rowShift outAff.rowShift
          let rhsStrideOk = case b.rhsStorage of
                              RhsStrided False ldB => checkStaticGe nm ldB nExt
                              RhsStrided True  ldB => checkStaticGe nm ldB b.kExt
                              RhsBlockedN _        => True
          if not (checkStaticGe nm b.lhsAff.strideId b.kExt
                  && rhsStrideOk
                  && checkStaticGe nm outAff.strideId nExt)
            then Left (RejectMissingOperand "stride smaller than contraction extent")
            else Right ()
          checkRegionAndNodeClosure nm root rM rN [b.rk]
          let fpc = b.fpContract
              fpm = fpContractToLegalityMode fpc
              lhsOp = MkContractionOperand b.lhsSlot AddrDirect (ReprDense b.inTy False)
                        (MkAxisDep True False True False 0)
              rhsOp = MkContractionOperand b.rhsSlot AddrDirect (ReprDense b.inTy (rhsStorageTrans b.rhsStorage))
                        (MkAxisDep False True True False 0)
              outStrideSl = SM.lookup outAff.strideId nm >>= rootSlot root.rgnId
              desc = MkContractionDesc
                       (Just mExt) (Just nExt) (Just b.kExt) rowOff
                       (Just mp) (Just np) (Just b.kp) (Just b.redId)
                       (constNatHint nm (Just mExt) 1)
                       (constNatHint nm (Just nExt) 1)
                       (constNatHint nm (Just b.kExt) 1)
                       1 lhsOp rhsOp outSlot outStrideSl outTy b.accTy fpm CEpiNone fpc
          Right (MkVerifiedContraction desc mExt nExt b.kExt
                   b.lhsAff.strideId (rhsStorageStride b.kExt b.rhsStorage) outAff.strideId
                   FormDenseSingle b.rhsStorage b.inRounding, b.seedBits)

        [red1Id, red2Id, storeId] => do
          b1 <- verifyProdBody nm rm rLim root rN mp (\_, u => u == np) Nothing red1Id
          b2 <- verifyProdBody nm rm rLim root rN mp (\_, u => u == np) Nothing red2Id
          if b1.seedBits /= 0 || b2.seedBits /= 0
            then Left (RejectUnsupportedEpilogue "paired reductions require +0 seeds")
            else Right ()
          if b1.rk.rgnId == b2.rk.rgnId
            then Left (RejectUnsupportedEpilogue "paired reductions must use distinct regions")
            else Right ()
          if b1.accTy /= TF32 || b2.accTy /= TF32 || b1.inTy /= b2.inTy || b1.inRounding /= b2.inRounding
            then Left (RejectUnsupportedEpilogue "paired GateUp requires homogeneous inputs with FP32 accumulation")
            else Right ()
          if not (eqExtent nm b1.kExt b2.kExt)
            then Left (RejectUnsupportedEpilogue "paired GateUp reductions must share identical K extent")
            else Right ()
          if b1.lhsSlot /= b2.lhsSlot
             || not (eqExtent nm b1.lhsAff.strideId b2.lhsAff.strideId)
             || isJust b1.lhsAff.rowShift || isJust b2.lhsAff.rowShift
            then Left (RejectMissingOperand "shared lhs across paired gate/up reductions")
            else Right ()
          if b1.rhsSlot /= b2.rhsSlot || not (eqRhsStorage nm b1.rhsStorage b2.rhsStorage)
            then Left (RejectMissingOperand "shared rhs layout across paired gate/up reductions")
            else Right ()
          (gateB, upB, upOffNode) <-
            case (b1.rhsNShift, b2.rhsNShift) of
              (Nothing, Just uOff) => Right (b1, b2, uOff)
              (Just uOff, Nothing) => Right (b2, b1, uOff)
              _                    => Left (RejectMissingOperand "paired gate/up rhs N-shift")
          let upOffOk =
                eqExtent nm upOffNode nExt
                || case (constI64InMap nm upOffNode, constI64InMap nm nExt) of
                     (Just uV, Just nV) => uV >= nV && uV > 0
                     _                  => False
          if not upOffOk
            then Left (RejectMissingOperand "up slice offset must be >= N")
            else Right ()
          let rhsStrideOk =
                case gateB.rhsStorage of
                  RhsStrided True  ldB => checkStaticGe nm ldB gateB.kExt
                  RhsStrided False ldB => checkStaticSumGe nm ldB upOffNode nExt
                  RhsBlockedN _        => True
          if not (checkStaticGe nm gateB.lhsAff.strideId gateB.kExt && rhsStrideOk)
            then Left (RejectMissingOperand "stride too small for paired gate/up slices")
            else Right ()
          let Just st = SM.lookup storeId nm | Nothing => Left RejectNoOutputStore
          let [outBufId, outIxId, stValId] = st.src | _ => Left RejectNoOutputStore
          if st.instr /= InstStore StoreRaw || st.home /= rN.rgnId
            then Left RejectNoOutputStore
            else Right ()
          (coreValId, outTy) <- unwrapGeGluStore nm rN.rgnId stValId
          matchGeGluTanhDag nm rm rLim rN.rgnId gateB.redId upB.redId coreValId
          let Just outSlot = bufferSlot nm root outTy outBufId | Nothing => Left RejectNoOutputStore
          if outSlot == gateB.lhsSlot || outSlot == gateB.rhsSlot
            then Left (RejectMissingOperand "output aliases input buffer")
            else Right ()
          let Just outAff = parseAffine2D nm rm rLim root.rgnId rN.rgnId mp np outIxId
                | Nothing => Left RejectNoOutputStore
          if isJust outAff.rowShift || isJust outAff.colShift
             || not (checkStaticGe nm outAff.strideId nExt)
            then Left RejectNoOutputStore
            else Right ()
          checkRegionAndNodeClosure nm root rM rN [gateB.rk, upB.rk]
          let fpc = meetFpContract gateB.fpContract upB.fpContract
              fpm = fpContractToLegalityMode fpc
              lhsOp = MkContractionOperand gateB.lhsSlot AddrDirect (ReprDense gateB.inTy False)
                        (MkAxisDep True False True False 0)
              rhsOp = MkContractionOperand gateB.rhsSlot AddrDirect (ReprDense gateB.inTy (rhsStorageTrans gateB.rhsStorage))
                        (MkAxisDep False True True False 0)
              outStrideSl = SM.lookup outAff.strideId nm >>= rootSlot root.rgnId
              desc = MkContractionDesc
                       (Just mExt) (Just nExt) (Just gateB.kExt) Nothing
                       (Just mp) (Just np) (Just gateB.kp) (Just gateB.redId)
                       (constNatHint nm (Just mExt) 1)
                       (constNatHint nm (Just nExt) 1)
                       (constNatHint nm (Just gateB.kExt) 1)
                       1 lhsOp rhsOp outSlot outStrideSl outTy TF32 fpm CEpiGeGluHalf fpc
              form = FormGateUpGeGlu upOffNode (constNatOpt nm upOffNode)
          Right (MkVerifiedContraction desc mExt nExt gateB.kExt
                   gateB.lhsAff.strideId (rhsStorageStride gateB.kExt gateB.rhsStorage) outAff.strideId
                   form gateB.rhsStorage gateB.inRounding, 0)

        [s0, s1, s2, s3, s4, s5, s6, s7] =>
          map (\vc => (vc, 0)) $
            parseOnlineVocabStage1 nm rm rLim root rM rN mExt nExt mp np [s0, s1, s2, s3, s4, s5, s6, s7]

        _ =>
          case find (\sid => maybe False (\nd => nd.op == OpLoad || nd.op == OpArrayIndex) (SM.lookup sid nm)) rN.stmts
               >>= (\sid => SM.lookup sid nm) of
            Just ld => Left (unaccountedLoadErr nm ld)
            Nothing => Left RejectNoContractionNest

||| Only a +0-seeded reduction may be projected to a product without a seed.
public export
parseContractionGraph : FnGraph -> Either ContractionReject VerifiedContraction
parseContractionGraph fg = do
  (vc, bits) <- parseSeededContraction fg
  if bits == 0 then Right vc else Left (RejectUnsupportedEpilogue "reduction requires a +0 identity seed")

-- 3c. Packed4 / Row-Indexed Contraction Fallback (for `workloads/ptx_tpu_codegen` & CPU)

||| Trace an SSA expression backwards to determine its exact axis dependencies
||| (`depM`, `depN`, `depK`, `kDivShift`), any indirect row-gather buffer (`idxBuf`),
||| and any outer row-offset parameter (`rowOffSlot`).
record ExprTrace where
  constructor MkExprTrace
  depM       : Bool
  depN       : Bool
  depK       : Bool
  kDivShift  : Nat
  idxLoad    : Maybe (Nat, UOpId)
  rowOffSlot : Maybe Nat
  strideSlot : Maybe Nat
  paramSlot  : Maybe Nat

emptyTrace : ExprTrace
emptyTrace = MkExprTrace False False False 0 Nothing Nothing Nothing Nothing

mergeIdxLoad : Maybe (Nat, UOpId) -> Maybe (Nat, UOpId) -> Maybe (Maybe (Nat, UOpId))
mergeIdxLoad Nothing  y        = Just y
mergeIdxLoad x        Nothing  = Just x
mergeIdxLoad (Just x) (Just y) = if x == y then Just (Just x) else Nothing

mergeTrace : ExprTrace -> ExprTrace -> Maybe ExprTrace
mergeTrace a b = do
  idx <- mergeIdxLoad a.idxLoad b.idxLoad
  Just (MkExprTrace
    (a.depM || b.depM)
    (a.depN || b.depN)
    (a.depK || b.depK)
    (max a.kDivShift b.kDivShift)
    idx
    (a.rowOffSlot <|> b.rowOffSlot)
    (a.strideSlot <|> b.strideSlot)
    Nothing)

traceExprs : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId -> UOpId -> UOpId ->
             List UOpNode -> Maybe (SM.SortedMap UOpId ExprTrace)
traceExprs nm rootR mp np kp = go SM.empty
  where
    mergeInputs : List ExprTrace -> Maybe ExprTrace
    mergeInputs = foldInputs emptyTrace
      where
        foldInputs : ExprTrace -> List ExprTrace -> Maybe ExprTrace
        foldInputs acc []        = Just acc
        foldInputs acc (t :: ts) = do
          acc1 <- mergeTrace acc t
          foldInputs acc1 ts

    trace : UOpNode -> List ExprTrace -> Maybe ExprTrace
    trace nd inputs = do
      deps <- mergeInputs inputs
      case (nd.instr, nd.src, inputs) of
        (InstParam _ _, _, _) =>
          Just ({ depM := nd.nodeId == mp, depN := nd.nodeId == np, depK := nd.nodeId == kp,
                  paramSlot := rootSlot rootR nd } emptyTrace)
        (InstAlu AluAdd, [a,b], [ta,tb]) =>
          let off = if a == mp then tb.paramSlot else if b == mp then ta.paramSlot else Nothing
          in Just ({ rowOffSlot := off <|> deps.rowOffSlot } deps)
        (InstAlu AluMul, _, [ta,tb]) =>
          let stride = if ta.depM || ta.depN then tb.paramSlot
                       else if tb.depM || tb.depN then ta.paramSlot else Nothing
          in Just ({ strideSlot := stride <|> deps.strideSlot } deps)
        (InstAlu op, [_,sh], [ta,_]) =>
          if ta.depK && (op == AluShrS || op == AluShrU) then do
            v <- constI64InMap nm sh
            guard (v >= 0)
            Just ({ kDivShift := max ta.kDivShift (cast v) } deps)
          else Just deps
        (_, _, base :: rest) =>
          if nd.op == OpLoad || nd.op == OpArrayIndex then do
            sl <- base.paramSlot
            [ix] <- pure rest | _ => Nothing
            guard (ix.depM && not ix.depN && not ix.depK && isNothing ix.idxLoad)
            Just ({ idxLoad := Just (sl, nd.nodeId) } deps)
          else if nd.op == OpArrayView || nd.op == OpGuard || nd.op == OpCast then
            Just ({ paramSlot := base.paramSlot } deps)
          else Just deps
        _ => Just deps

    go : SM.SortedMap UOpId ExprTrace -> List UOpNode -> Maybe (SM.SortedMap UOpId ExprTrace)
    go memo [] = Just memo
    go memo (nd :: rest) = do
      inputs <- traverse (\u => SM.lookup u memo) nd.src
      tr <- trace nd inputs
      go (SM.insert nd.nodeId tr memo) rest

record LoadFact where
  constructor MkLoadFact
  loadId  : UOpId
  bufSlot : Nat
  elemTy  : Ty
  trace   : ExprTrace

packedFormat : LoadFact -> Maybe Packed4Kind
packedFormat lf = case lf.elemTy of
  TPacked4 fmt => Just fmt
  _            => Nothing

record ValueSlice where
  constructor MkValueSlice
  nodes      : SS.SortedSet UOpId
  order      : List UOpNode
  loads      : List UOpNode
  rootParams : List Nat

-- Collects live value-path nodes (in topological order), loads, and root scalar
-- parameters while stopping at load boundaries so address expressions (`buf`,
-- `ix`) are never confused with value-level global scales or biases.
collectValueSlice : SM.SortedMap UOpId UOpNode -> Nat -> RegionId -> (UOpId -> Bool) ->
                    List UOpId -> Maybe ValueSlice
collectValueSlice nm work rootR stopAt roots =
  go (length roots + work) (map Left roots) SM.empty (MkValueSlice SS.empty [] [] [])
  where
    go : Nat -> List (Either UOpId UOpNode) -> SM.SortedMap UOpId Bool -> ValueSlice -> Maybe ValueSlice
    go _ [] _ acc = Just ({ order := reverse acc.order } acc)
    go Z (_ :: _) _ _ = Nothing
    go (S k) (Right nd :: rest) seen acc =
      go k rest (SM.insert nd.nodeId True seen) ({ order := nd :: acc.order } acc)
    go (S k) (Left u :: rest) seen acc =
      if stopAt u then go k rest seen acc
      else case SM.lookup u seen of
        Just False => Nothing
        Just True  => go k rest seen acc
        Nothing    => case SM.lookup u nm of
          Nothing => Nothing
          Just nd =>
            let acc1 = { nodes := SS.insert nd.nodeId acc.nodes } acc
            in if nd.op == OpLoad || nd.op == OpArrayIndex then
                 go k rest (SM.insert u True seen)
                   ({ loads := nd :: acc1.loads, order := nd :: acc1.order } acc1)
               else case rootSlot rootR nd of
                 Just sl =>
                   go k rest (SM.insert u True seen)
                     ({ rootParams := sl :: acc1.rootParams, order := nd :: acc1.order } acc1)
                 Nothing =>
                   go k (map Left nd.src ++ (Right nd :: rest)) (SM.insert u False seen) acc1

-- Forward value-dependency closure of `seedId` within a topologically ordered
-- value slice (`valSlice.order`), stopping at load/index boundaries so address
-- inputs never masquerade as value dependencies.
forwardValueDeps : List UOpNode -> UOpId -> SS.SortedSet UOpId
forwardValueDeps topo seedId =
  let initSet = if any (\nd => nd.nodeId == seedId) topo
                  then SS.insert seedId SS.empty
                  else SS.empty
  in foldl step initSet topo
  where
    step : SS.SortedSet UOpId -> UOpNode -> SS.SortedSet UOpId
    step deps nd =
      if nd.nodeId == seedId then SS.insert nd.nodeId deps
      else if nd.op == OpLoad || nd.op == OpArrayIndex then deps
      else if any (\u => SS.contains u deps) nd.src then SS.insert nd.nodeId deps
      else deps

-- A group scale load is valid only when every consumer feeds (optionally
-- through live float widen/narrow casts) a live `AluFMul` (never `AluFma`,
-- additive zero-point, divisor, constant scale, or self-product) combining a
-- scale-cast node in `scReach` with a weight-dependent operand in `weightDeps`
-- that does not itself depend on `scLoadId`.
scaleConsumedByMul : List UOpNode -> SS.SortedSet UOpId -> List UOpNode ->
                     UOpId -> UOpId -> Bool
scaleConsumedByMul allNodes liveIds sliceOrder weightLoadId scLoadId =
  let weightDeps = forwardValueDeps sliceOrder weightLoadId
      scDeps     = forwardValueDeps sliceOrder scLoadId
  in SS.contains scLoadId liveIds
     && SS.contains weightLoadId liveIds
     && go (S (length allNodes)) (SS.insert scLoadId SS.empty) weightDeps scDeps scLoadId
  where
    go : Nat -> SS.SortedSet UOpId -> SS.SortedSet UOpId -> SS.SortedSet UOpId -> UOpId -> Bool
    allUses : Nat -> SS.SortedSet UOpId -> SS.SortedSet UOpId -> SS.SortedSet UOpId -> UOpId -> List UOpNode -> Bool

    go Z     _       _          _      _ = False
    go (S k) scReach weightDeps scDeps u =
      let uses = filter (\nd => elem u nd.src) allNodes
      in not (isNil uses) && allUses k scReach weightDeps scDeps u uses

    isWeightOther : SS.SortedSet UOpId -> SS.SortedSet UOpId -> UOpId -> Bool
    isWeightOther weightDeps scDeps v =
      SS.contains v weightDeps && not (SS.contains v scDeps)

    allUses _ _       _          _      _ [] = True
    allUses k scReach weightDeps scDeps u (nd :: rest) =
      let ok = case (nd.instr, nd.src) of
                 (InstAlu AluFMul, [a, b]) =>
                   SS.contains nd.nodeId liveIds
                   && ((SS.contains a scReach && isWeightOther weightDeps scDeps b)
                       || (SS.contains b scReach && isWeightOther weightDeps scDeps a))
                 (InstCast CastNumWiden, [x]) =>
                   x == u && isFloatTy nd.ty && SS.contains nd.nodeId liveIds
                   && go k (SS.insert nd.nodeId scReach) weightDeps scDeps nd.nodeId
                 (InstCast CastNumNarrow, [x]) =>
                   x == u && isFloatTy nd.ty && SS.contains nd.nodeId liveIds
                   && go k (SS.insert nd.nodeId scReach) weightDeps scDeps nd.nodeId
                 _ => False
      in ok && allUses k scReach weightDeps scDeps u rest

record ClassifiedOperand where
  constructor MkClassifiedOperand
  operand     : ContractionOperand
  dataLoadId  : UOpId
  scaleLoadId : Maybe UOpId
  idxLoadId   : Maybe UOpId

classifyOperandLoads : (UOpId -> UOpId -> Bool) -> List LoadFact -> Bool ->
                       Either ContractionReject ClassifiedOperand
classifyOperandLoads _ [] isRhs = Left (RejectMissingOperand (if isRhs then "rhs" else "lhs"))
classifyOperandLoads isMulScale lfs isRhs =
  let packedL    = find (isJust . packedFormat) lfs
      scaleCands = filter (\lf => lf.trace.kDivShift >= 1 && maybe True (\p => lf.bufSlot /= p.bufSlot) packedL) lfs
      scaleL     = case packedL of
                     Just pl => find (\lf => isMulScale pl.loadId lf.loadId) scaleCands
                     Nothing => Nothing
  in case (packedL, scaleL) of
       (Just pl, Just sl) => do
         let Just fmt = packedFormat pl
               | Nothing => Left (RejectMissingOperand (if isRhs then "rhs" else "lhs"))
         let Just scEnc = case sl.elemTy of
                            TF8E4M3 => Just (ScaleF8E4M3 sl.bufSlot)
                            TBF16   => Just (ScaleBF16 sl.bufSlot)
                            TF32    => Just (ScaleF32 sl.bufSlot)
                            _       => Nothing
               | Nothing => Left (RejectUnaccountedLoad sl.bufSlot)
         let Just gSize = case sl.trace.kDivShift of
                            1 => Just (the Nat 16)
                            2 => Just 32
                            _ => Nothing
               | Nothing => Left (RejectUnaccountedLoad sl.bufSlot)
         if sl.trace.idxLoad /= pl.trace.idxLoad
           then Left (RejectUnaccountedLoad sl.bufSlot)
           else Right ()
         let addr  = maybe AddrDirect (AddrRowIndexed . Builtin.fst) pl.trace.idxLoad
             idxId = map Builtin.snd pl.trace.idxLoad
             dep   = MkAxisDep pl.trace.depM pl.trace.depN pl.trace.depK False sl.trace.kDivShift
             op    = MkContractionOperand pl.bufSlot addr (ReprPacked4 fmt scEnc gSize Nothing isRhs) dep
         Right (MkClassifiedOperand op pl.loadId (Just sl.loadId) idxId)
       (Just _, Nothing) =>
         case scaleCands of
           (badSc :: _) => Left (RejectUnaccountedLoad badSc.bufSlot)
           []           => Left (RejectMissingOperand (if isRhs then "rhs scale" else "lhs scale"))
       (Nothing, _) =>
         case lfs of
           (lf :: _) =>
             let addr    = maybe AddrDirect (AddrRowIndexed . Builtin.fst) lf.trace.idxLoad
                 idxId   = map Builtin.snd lf.trace.idxLoad
                 isTrans = isRhs && isJust lf.trace.strideSlot
                 dep     = MkAxisDep lf.trace.depM lf.trace.depN lf.trace.depK False lf.trace.kDivShift
                 op      = MkContractionOperand lf.bufSlot addr (ReprDense lf.elemTy isTrans) dep
             in Right (MkClassifiedOperand op lf.loadId Nothing idxId)
           [] => Left (RejectMissingOperand (if isRhs then "rhs" else "lhs"))

combinesLhsRhs : SS.SortedSet UOpId -> SS.SortedSet UOpId -> UOpId -> UOpId -> Bool
combinesLhsRhs lDeps rDeps a b =
  let aL = SS.contains a lDeps && not (SS.contains a rDeps)
      aR = SS.contains a rDeps && not (SS.contains a lDeps)
      bL = SS.contains b lDeps && not (SS.contains b rDeps)
      bR = SS.contains b rDeps && not (SS.contains b lDeps)
  in (aL && bR) || (aR && bL)

isCrossContractionMul : SS.SortedSet UOpId -> SS.SortedSet UOpId -> SS.SortedSet UOpId -> UOpNode -> Bool
isCrossContractionMul liveIds lDeps rDeps nd =
  SS.contains nd.nodeId liveIds
  && case (nd.instr, nd.src) of
       (InstAlu AluFMul, [a, b])    => combinesLhsRhs lDeps rDeps a b
       (InstAlu AluMul,  [a, b])    => combinesLhsRhs lDeps rDeps a b
       (InstAlu AluFma,  [a, b, _]) => combinesLhsRhs lDeps rDeps a b
       _                            => False

extractPackedContraction : FnGraph -> Either ContractionReject ContractionDesc
extractPackedContraction fg =
  let nm   = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
      rm   = foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions
      rLim = S (length fg.regions)
      work = foldl (\z, nd => S (z + length nd.src)) 0 fg.nodes
      (mExt, nExt, mP, nP, nBodyR, mRed) = findNest rm rLim fg.nodes Nothing Nothing Nothing Nothing Nothing Nothing
  in do
    let (Just mp, Just np, Just nbr, Just redNd) = (mP, nP, nBodyR, mRed)
          | _ => Left RejectNoContractionNest
    if not (rgnIsDescOf rm rLim redNd.home nbr)
      then Left RejectNoContractionNest
      else Right ()
    let (ArgReduce AcAdd redR, [kExt, initId]) = (redNd.arg, redNd.src)
          | _ => Left RejectNoContractionNest
    let Just seed = SM.lookup initId nm | Nothing => Left RejectNoContractionNest
    if seed.ty /= redNd.ty || not (zeroInit nm rm rLim redNd.home seed)
      then Left (RejectUnsupportedEpilogue "reduction requires a +0 identity seed")
      else Right ()
    let Just rr = SM.lookup redR rm | Nothing => Left RejectNoContractionNest
    let Just kp = head' rr.params | Nothing => Left RejectNoContractionNest
    let Just retNd = SM.lookup rr.term nm | Nothing => Left RejectNoContractionNest
    let (InstReturn, [retVal]) = (retNd.instr, retNd.src)
          | _ => Left RejectNoContractionNest
    let inRed = filter (\n => rgnIsDescOf rm rLim n.home redR) fg.nodes
    let Just valSlice = collectValueSlice nm work fg.root (const False) [retVal]
          | Nothing => Left (RejectMissingOperand "cyclic or incomplete reduction value")
    store <- case filter (\n => n.op == OpStore) fg.nodes of
               [s] =>
                 if s.instr == InstStore StoreRaw
                    && rgnIsDescOf rm rLim s.home nbr
                    && not (rgnIsDescOf rm rLim s.home redR)
                   then Right s
                   else Left RejectNoOutputStore
               []  => Left RejectNoOutputStore
               _   => Left (RejectUnsupportedEpilogue "contraction must contain exactly one output OpStore")
    let [out, ix, stVal] = store.src | _ => Left RejectNoOutputStore
    let Just val = SM.lookup stVal nm | Nothing => Left RejectNoOutputStore
    let Just epiSlice = collectValueSlice nm work fg.root (\u => u == redNd.nodeId) [stVal]
          | Nothing => Left (RejectUnsupportedEpilogue "cyclic or incomplete value")
    let loads = filter (\n => n.op == OpLoad || n.op == OpArrayIndex) inRed
        roots = out :: ix :: concatMap (.src) loads
    let Just order = postorder nm work (const False) roots
          | Nothing => Left (RejectMissingOperand "cyclic or incomplete address")
    let Just memo = traceExprs nm fg.root mp np kp order
          | Nothing => Left (RejectMissingOperand "address")
    let Just outSl = SM.lookup out memo >>= (.paramSlot) | Nothing => Left RejectNoOutputStore
    let Just outTr = SM.lookup ix memo | Nothing => Left RejectNoOutputStore
    if isJust outTr.idxLoad
      then Left RejectNoOutputStore
      else Right ()
    redLoads <- traverse (mkLoadFact memo) loads
    let lhsLoads = filter (\lf => lf.trace.depM && not lf.trace.depN && lf.trace.depK) redLoads
        rhsLoads = filter (\lf => not lf.trace.depM && lf.trace.depN && lf.trace.depK) redLoads
        isMulSc  = scaleConsumedByMul fg.nodes valSlice.nodes valSlice.order
    lhsRes <- classifyOperandLoads isMulSc lhsLoads False
    rhsRes <- classifyOperandLoads isMulSc rhsLoads True
    let lhsOp          = lhsRes.operand
        rhsOp          = rhsRes.operand
        accountedSlots = operandSlots lhsOp ++ operandSlots rhsOp
        valueLoadIds   = foldl (\s, u => SS.insert u s) SS.empty
                           (operandValueLoadIds lhsRes ++ operandValueLoadIds rhsRes)
        accountedLoads = foldl (\s, u => SS.insert u s) SS.empty
                           (operandLoadIds lhsRes ++ operandLoadIds rhsRes)
    if elem outSl accountedSlots
      then Left (RejectMissingOperand "output aliases input buffer")
      else Right ()
    checkAllLoads nm (S (length fg.nodes)) accountedLoads
      (filter (\n => n.op == OpLoad || n.op == OpArrayIndex) fg.nodes)
    checkAllLoads nm (S (length fg.nodes)) valueLoadIds valSlice.loads
    checkAllLoads nm (S (length fg.nodes)) SS.empty epiSlice.loads
    if not (SS.contains lhsRes.dataLoadId valSlice.nodes)
      then Left (RejectMissingOperand "lhs data load is not live in reduction value")
      else if not (SS.contains rhsRes.dataLoadId valSlice.nodes)
        then Left (RejectMissingOperand "rhs data load is not live in reduction value")
        else Right ()
    let lhsDeps     = forwardValueDeps valSlice.order lhsRes.dataLoadId
        rhsDeps     = forwardValueDeps valSlice.order rhsRes.dataLoadId
        hasCrossMul = any (isCrossContractionMul valSlice.nodes lhsDeps rhsDeps) inRed
    if not hasCrossMul
      then Left RejectNoReductionMul
      else Right ()
    case valSlice.rootParams ++ epiSlice.rootParams of
      (sl :: _) =>
        Left (RejectUnsupportedEpilogue ("unaccounted scalar parameter p" ++ show sl ++ " in contraction value slice"))
      [] => Right ()
    let kPerIter : Nat = if isPackedRepr lhsOp.repr || isPackedRepr rhsOp.repr then 8 else 1
        mH  = constNatHint nm mExt 1
        nH  = constNatHint nm nExt 1
        kH  = constNatHint nm (Just kExt) kPerIter
        ro  = outTr.rowOffSlot <|> foldl (\a, lf => a <|> lf.trace.rowOffSlot) Nothing lhsLoads
        fpc = parseFpContract redNd.flags
        fpm = fpContractToLegalityMode fpc
        stop : UOpNode -> Bool
        stop n = n.nodeId == redNd.nodeId || n.nodeId == mp || n.nodeId == np || isJust (rootSlot fg.root n)
    let Just epiNodes = postorder nm work stop [stVal]
          | Nothing => Left (RejectUnsupportedEpilogue "cyclic or incomplete value")
    let epi = if stVal == redNd.nodeId then CEpiNone else CEpiUOpNodes (map (.nodeId) epiNodes) (Just stVal)
    Right (MkContractionDesc mExt nExt (Just kExt) ro (Just mp) (Just np) (Just kp) (Just redNd.nodeId)
             mH nH kH kPerIter lhsOp rhsOp outSl outTr.strideSlot val.ty redNd.ty fpm epi fpc)
  where
    operandValueLoadIds : ClassifiedOperand -> List UOpId
    operandValueLoadIds c =
      c.dataLoadId :: maybe [] (\u => [u]) c.scaleLoadId

    operandLoadIds : ClassifiedOperand -> List UOpId
    operandLoadIds c =
      operandValueLoadIds c ++ maybe [] (\u => [u]) c.idxLoadId

    operandSlots : ContractionOperand -> List Nat
    operandSlots op =
      let s0 = [op.bufSlot]
          s1 = case op.addr of
                 AddrDirect               => []
                 AddrRowIndexed ix        => [ix]
                 AddrGroupIndexed a b c d => [a, b, c] ++ maybe [] (\w => [w]) d
          s2 = case op.repr of
                 ReprDense _ _ => []
                 ReprPacked4 _ sc _ gs _ => maybe [] (\s => [s]) (scaleBufSlotOf sc) ++ maybe [] (\g => [g]) gs
      in s0 ++ s1 ++ s2

    resolveBufSlot : SM.SortedMap UOpId UOpNode -> Nat -> UOpId -> Maybe Nat
    resolveBufSlot _  Z     _ = Nothing
    resolveBufSlot nm (S k) u = do
      nd <- SM.lookup u nm
      case rootSlot fg.root nd of
        Just sl => Just sl
        Nothing =>
          if nd.op == OpArrayView || nd.op == OpGuard || nd.op == OpCast
            then head' nd.src >>= resolveBufSlot nm k
            else Nothing

    checkAllLoads : SM.SortedMap UOpId UOpNode -> Nat -> SS.SortedSet UOpId -> List UOpNode -> Either ContractionReject ()
    checkAllLoads _  _    _         []        = Right ()
    checkAllLoads nm nLim accounted (ld :: rest) =
      if SS.contains ld.nodeId accounted
        then checkAllLoads nm nLim accounted rest
        else case head' ld.src >>= resolveBufSlot nm nLim of
               Just sl => Left (RejectUnaccountedLoad sl)
               Nothing => Left (RejectUnsupportedEpilogue ("unaccounted load v" ++ show ld.nodeId))

    findNest : SM.SortedMap RegionId RegionNode -> Nat -> List UOpNode ->
               Maybe UOpId -> Maybe UOpId -> Maybe UOpId -> Maybe UOpId ->
               Maybe RegionId -> Maybe UOpNode ->
               (Maybe UOpId, Maybe UOpId, Maybe UOpId, Maybe UOpId, Maybe RegionId, Maybe UOpNode)
    findNest _  _    [] mE nE mP nP nR rN = (mE, nE, mP, nP, nR, rN)
    findNest rm rLim (nd :: rest) mE nE mP nP nR rN =
      case (nd.op, nd.arg, nd.src) of
        (OpRange, ArgRange _ bId, e :: _) =>
          let d  = rgnRangeDepth rm rLim nd.home
              p0 = SM.lookup bId rm >>= (\rb => head' rb.params)
          in if d == 0 && isNothing mE then
               findNest rm rLim rest (Just e) nE p0 nP nR rN
             else if d == 1 && isNothing nE then
               findNest rm rLim rest mE (Just e) mP p0 (Just bId) rN
             else findNest rm rLim rest mE nE mP nP nR rN
        (OpReduce, ArgReduce AcAdd _, _) =>
          if isNothing rN then findNest rm rLim rest mE nE mP nP nR (Just nd)
          else findNest rm rLim rest mE nE mP nP nR rN
        _ => findNest rm rLim rest mE nE mP nP nR rN

    mkLoadFact : SM.SortedMap UOpId ExprTrace -> UOpNode -> Either ContractionReject LoadFact
    mkLoadFact memo nd = do
      let invalid = RejectMissingOperand ("load v" ++ show nd.nodeId)
      let [b, ix] = nd.src | _ => Left invalid
      let Just sl = SM.lookup b memo >>= (.paramSlot) | Nothing => Left invalid
      let Just tr = SM.lookup ix memo | Nothing => Left invalid
      Right (MkLoadFact nd.nodeId sl nd.ty tr)

||| A dense consumer needs the checked index expressions and conversion chain.
||| The dependency summary for a packed or indexed operand cannot supply them.
public export
data ContractionMatch
  = DirectContraction VerifiedContraction
  | IndexedOrPacked ContractionDesc

public export
classifyContraction : FnGraph -> Either ContractionReject ContractionMatch
classifyContraction fg =
  case parseContractionGraph fg of
    Right vc => Right (DirectContraction vc)
    Left err =>
      case extractPackedContraction fg of
        Right d =>
          if isPackedRepr d.lhs.repr || isPackedRepr d.rhs.repr
             || d.lhs.addr /= AddrDirect || d.rhs.addr /= AddrDirect
            then Right (IndexedOrPacked d)
            else Left err
        Left (RejectUnaccountedLoad sl) => Left (RejectUnaccountedLoad sl)
        Left (RejectUnsupportedEpilogue msg) =>
          case err of
            RejectUnsupportedEpilogue _ => Left err
            _                           => Left (RejectUnsupportedEpilogue msg)
        Left _ => Left err

public export
extractContractionChecked : FnGraph -> Either ContractionReject ContractionDesc
extractContractionChecked fg = do
  case !(classifyContraction fg) of
    DirectContraction vc => Right vc.desc
    IndexedOrPacked d => Right d

-- Dependency sets alone do not distinguish row-major indexing from a
-- permutation, a different stride, or a nonlinear function of the same axes.
public export
denseIndex : SM.SortedMap UOpId UOpNode -> UOpId -> UOpId -> UOpId -> UOpId -> Bool
denseIndex nm row width col ix = fromMaybe False $ do
  add <- SM.lookup ix nm
  [a, b] <- pure add.src | _ => Nothing
  guard (add.instr == InstAlu AluAdd && add.ty == TInt W64 Signed && (a == col || b == col))
  mul <- SM.lookup (if a == col then b else a) nm
  [x, y] <- pure mul.src | _ => Nothing
  guard (mul.instr == InstAlu AluMul && mul.ty == add.ty && (x == row || y == row))
  let stride = if x == row then y else x
  pure (stride == width || case constI64InMap nm width of
                             Just n => constI64InMap nm stride == Just n
                             Nothing => False)

||| Strict canonical single-dot restriction over `parseContractionGraph` for
||| single `dot_general` emitters (`UOp.Emit.TPU.StableHLO`): refuses GateUp,
||| OnlineVocab Stage-1, transposed or tile-blocked RHS, explicit f16 input
||| rounding, post-reduction narrowing casts, row offsets, and non-tight strides.
public export
checkDenseContraction : FnGraph -> ContractionDesc -> Either ContractionReject ()
checkDenseContraction fg d = do
  vc <- parseContractionGraph fg
  let nm = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
  if vc.desc /= d
    then Left (RejectUnsupportedEpilogue "contraction descriptor does not match verified graph")
    else if vc.form /= FormDenseSingle || d.epilogue /= CEpiNone
      then Left (RejectUnsupportedEpilogue "expected a direct row-major product with a zero seed and one output")
      else if vc.rhsStorage /= RhsStrided False vc.rhsStride
        then Left (RejectUnsupportedEpilogue "non-row-major or tile-blocked rhs storage is not accepted as a canonical dense dot")
        else if vc.inputRounding /= InputExact
          then Left (RejectUnsupportedEpilogue "explicit f16 input rounding is not accepted as a canonical dense dot")
          else if reprIsTransposed d.lhs.repr || reprIsTransposed d.rhs.repr
            then Left (RejectUnsupportedEpilogue "transposed operands are not accepted as a canonical row-major dense dot")
            else if d.outTy /= d.accTy
              then Left (RejectUnsupportedEpilogue "post-reduction output narrowing cast is not accepted as a canonical dense dot")
              else if isJust d.rowOffSlot
                then Left (RejectUnsupportedEpilogue "row-offset shard contraction is not accepted as a canonical dense dot")
                else if not (eqExtent nm vc.lhsStride vc.kExtent
                             && eqExtent nm vc.rhsStride vc.nExtent
                             && eqExtent nm vc.outStride vc.nExtent)
                  then Left (RejectUnsupportedEpilogue "non-tight row strides are not accepted as a canonical dense dot")
                  else Right ()

-- 4. Roofline-Driven Contraction Schedule Selector (Backed by Proof-Carrying Legality)

public export
extractContraction : FnGraph -> Maybe ContractionDesc
extractContraction fg =
  case extractContractionChecked fg of
    Right d => Just d
    Left _  => Nothing

candidateContractionSchedules : HwProfile -> ContractionDesc -> List ContractionSchedule
candidateContractionSchedules hw desc =
  let packed         = isPackedRepr desc.lhs.repr || isPackedRepr desc.rhs.repr
      canFactorScale = packed && desc.fpMode == FpAllowFmaReassoc && desc.fpContract.allowScaleFactor
      mmaPolicy      = if desc.fpMode == FpAllowFmaReassoc
                         then resolveMmaAccumPolicy desc.accTy desc.fpContract
                         else Nothing
      mk : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool -> Bool -> Nat -> Nat -> Bool ->
           ContractionTileKind -> Bool -> Nat -> ContractionSchedule
      mk tm tn tk sm sn tx ty sL sR pad stg swz kind fac regs =
        MkContractionSchedule tm tn tk sm sn tx ty sL sR pad stg swz kind fac 0 regs 0 0
      -- Only consecutive columns can share a vector load. Transposed inputs
      -- still reuse the same RHS scalar across the independent output rows.
      cpuCands : List ContractionSchedule
      cpuCands =
        let lanes = if reprIsTransposed desc.rhs.repr then 1
                    else max 1 (natDiv hw.simdWidthBytes (tyElemBytes desc.accTy))
            block : Nat -> ContractionSchedule
            block rows = mk rows lanes desc.kElemsPerIter 1 1 1 1 False False 0 1 False
                            TileCpuRegBlock False (2 * rows + 2)
        in [block 2, block 1]
      mkMetalMma : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> ContractionSchedule
      mkMetalMma tm tn tk sm sn tx ty =
        let c0 = mk tm tn tk sm sn tx ty False False 0 1 False TileSimdgroupMma canFactorScale 0
        in { regsPerThread := estimateContractionRegs hw desc c0 } c0
      metalAllowsMma : Bool
      metalAllowsMma =
        if packed then False
        else case mmaPolicy of
          Nothing                 => False
          Just AccExactF32        => True
          Just AccWidenedF16ToF32 => True
          Just AccExactF16        =>
            desc.lhs.repr == ReprDense TF16 False
            && reprElemTy desc.rhs.repr == TF16
            && desc.outTy == TF16
            && desc.epilogue == CEpiNone
      metalCands : Bool -> List ContractionSchedule
      metalCands isM6 =
        let exactCands = [mk 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact False 48]
            mmaCands = case desc.epilogue of
              -- Stage-1 online vocab reduction lowers onto a fixed 64x64 2x2-simdgroup
              -- tile across both large and odd-tail M so cross-simdgroup online merge
              -- scratch stays 4 * 64 * 16B = 4 KiB.
              CEpiSoftcapOnlineVocab _ _ _ _ _ =>
                [ mkMetalMma 64 64 32 2 2 128 1 ]
              _ =>
                let baseMma =
                      [ mkMetalMma 64 64 32 2 2 128 1
                      , mkMetalMma 32 64 32 2 2 128 1
                      , mkMetalMma 64 32 32 2 2 128 1
                      , mkMetalMma 32 32 32 2 2 128 1
                      , mkMetalMma 16 64 32 1 4 128 1
                      ]
                in if isM6 then baseMma ++ [mkMetalMma 64 128 32 2 4 256 1] else baseMma
        in if metalAllowsMma then mmaCands ++ exactCands else exactCands
  in case hw.hwId of
       HwMetalM2Max => metalCands False
       HwMetalM6    => metalCands True
       HwPtxSm86 =>
         let exactCands = [mk 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact False 96]
             mmaCands =
               [ mk 64 64 32 2 2 128 1 True True 0 3 True TileAmpereMma canFactorScale 128
               ]
             halves = desc.lhs.repr == desc.rhs.repr &&
                      (desc.lhs.repr == ReprDense TF16 False || desc.lhs.repr == ReprDense TBF16 False)
             ptxAllowsMma = case mmaPolicy of
               Just AccExactF32 => halves && desc.accTy == TF32 && desc.outTy == TF32
               _                => False
         in if ptxAllowsMma then mmaCands ++ exactCands else exactCands
       HwAppleM6 => cpuCands
       HwAmdZen3 => cpuCands

evalContractionCandidate : (hw : HwProfile) -> (desc : ContractionDesc) -> ContractionSchedule ->
                           (ContractionSchedule, Nat, Either LegalErr (ValidContractionSchedule hw desc))
evalContractionCandidate hw desc s0 =
  let s1 = { sharedBytes := contractionSharedBytes desc s0 } s0
      (ns, decs, bytes) = estimateContractionCost hw desc s1
      s2 = { estDecodeOps := decs, estBytesMoved := bytes } s1
  in (s2, ns, checkContractionSchedule hw desc s2)

||| Proof-carrying contraction schedule selector: every returned schedule carries
||| a `ValidContractionSchedule hw desc` bound to the exact `(hw, desc)` checked
||| with `estDecodeOps` and `estBytesMoved` populated before proof construction.
||| Returns `Left` if no legal schedule exists (never invents an unchecked fallback).
public export
selectVerifiedContractionSchedule : (hw : HwProfile) -> (cd : ContractionDesc) ->
                                    Either LegalErr (ValidContractionSchedule hw cd)
selectVerifiedContractionSchedule hw cd =
  let cands  = candidateContractionSchedules hw cd
      scored = mapMaybe evalOne cands
  in case scored of
       []              => Left ErrKernelNotMmaCompatible
       (first :: rest) => Right (Builtin.fst (foldl pickBest first rest))
  where
    evalOne : ContractionSchedule -> Maybe (ValidContractionSchedule hw cd, Nat)
    evalOne s0 =
      case evalContractionCandidate hw cd s0 of
        (_, ns, Right vs) => Just (vs, ns)
        (_, _,  Left _)   => Nothing

    pickBest : (ValidContractionSchedule hw cd, Nat) -> (ValidContractionSchedule hw cd, Nat) ->
               (ValidContractionSchedule hw cd, Nat)
    pickBest best@(_, nsB) cand@(_, nsC) =
      if nsC < nsB then cand else best

||| Choose the lowest-cost proof-carrying `ContractionSchedule` for `(hw, desc)`
||| populated with exact cost-model decode & byte estimates.
public export
selectContractionSchedule : (hw : HwProfile) -> (desc : ContractionDesc) -> Either LegalErr ContractionSchedule
selectContractionSchedule hw desc = map (.sched) (selectVerifiedContractionSchedule hw desc)

||| Diagnostic summary listing every candidate schedule for `(hw, desc)` with its
||| `(accepted, ns, bytes, regs, smem)` or `(rejected, LegalErr)`.
public export
explainContractionSelection : HwProfile -> ContractionDesc -> List String
explainContractionSelection hw desc =
  map describe (candidateContractionSchedules hw desc)
  where
    describe : ContractionSchedule -> String
    describe s0 =
      case evalContractionCandidate hw desc s0 of
        (_, ns, Right vs) =>
          let sc = vs.sched
          in "accepted " ++ show sc
             ++ " (ns=" ++ show ns
             ++ ", bytes=" ++ show sc.estBytesMoved
             ++ ", regs=" ++ show sc.regsPerThread
             ++ ", smem=" ++ show sc.sharedBytes ++ "B)"
        (s2, _, Left err) =>
          "rejected " ++ show s2 ++ " (" ++ show err ++ ")"
