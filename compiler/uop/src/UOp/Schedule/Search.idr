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

||| Optional node flag on `OpReduce` explicitly authorizing `FpAllowFmaReassoc`
||| (hardware MMA & group-scale factoring). Zero new opcodes.
public export
nfFpContract : Bits16
nfFpContract = 512

||| Closed structural form of a graph-verified contraction.
||| Every variant carries only the facts meaningful to that form.
public export
data ContractionForm : Type where
  FormDenseSingle : ContractionForm
  FormGateUpGeGlu : (rhsUpOffNode : UOpId) -> (rhsUpOffHint : Maybe Nat) -> ContractionForm

public export
Eq ContractionForm where
  FormDenseSingle       == FormDenseSingle       = True
  FormGateUpGeGlu n1 h1 == FormGateUpGeGlu n2 h2 = n1 == n2 && h1 == h2
  _                     == _                     = False

public export
Show ContractionForm where
  show FormDenseSingle        = "dense-single"
  show (FormGateUpGeGlu n mh) =
    "gateup-geglu(upOff=v" ++ show n ++ maybe "" (\h => "=" ++ show h) mh ++ ")"

||| Complete graph-verified contraction produced ONCE at the boundary by
||| `parseContractionGraph`. Carries the exact extent/stride node IDs proved
||| against the actual AST index expressions so downstream emitters never re-parse.
public export
record VerifiedContraction where
  constructor MkVerifiedContraction
  desc      : ContractionDesc
  mExtent   : UOpId
  nExtent   : UOpId
  kExtent   : UOpId
  lhsStride : UOpId
  rhsStride : UOpId
  outStride : UOpId
  form      : ContractionForm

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

-- 3a. Exact 2D Signed-64 Affine Index Parser & Overflow-Safe GELU-tanh Verifier

||| Parsed 64-bit signed 2D row-major address `(rowVar + rowShift?) * strideId + colVar + colShift?`.
record Affine2D where
  constructor MkAffine2D
  rowVar   : UOpId
  rowShift : Maybe UOpId
  strideId : UOpId
  colVar   : UOpId
  colShift : Maybe UOpId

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

flattenAdd4 : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
              Nat -> RegionId -> Nat -> UOpId -> Maybe (List UOpId)
flattenAdd4 nm rmMap rLim useRgn Z u = do
  nd <- SM.lookup u nm
  guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
  case nd.instr of
    InstAlu AluAdd => Nothing
    _              => Just [u]
flattenAdd4 nm rmMap rLim useRgn (S lim) u = do
  nd <- SM.lookup u nm
  guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
  case (nd.instr, nd.src) of
    (InstAlu AluAdd, [a, b]) => do
      la <- flattenAdd4 nm rmMap rLim useRgn lim a
      lb <- flattenAdd4 nm rmMap rLim useRgn lim b
      let tot = la ++ lb
      guard (length tot <= 4)
      Just tot
    _ => Just [u]

parseRowExpr : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
               Nat -> RegionId -> RegionId -> UOpId -> UOpId -> Maybe (Maybe UOpId)
parseRowExpr nm rmMap rLim rootId useRgn rVar expr =
  if expr == rVar then Just Nothing
  else do
    nd <- SM.lookup expr nm
    guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
    (InstAlu AluAdd, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
    if a == rVar && isDominatingPosInt nm rmMap rLim rootId useRgn b
      then Just (Just b)
      else if b == rVar && isDominatingPosInt nm rmMap rLim rootId useRgn a
        then Just (Just a)
        else Nothing

matchMulRow : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
              Nat -> RegionId -> RegionId -> UOpId -> UOpId -> Maybe (Maybe UOpId, UOpId)
matchMulRow nm rmMap rLim rootId useRgn rVar termId = do
  nd <- SM.lookup termId nm
  guard (nd.ty == TInt W64 Signed && rgnIsDescOf rmMap rLim useRgn nd.home)
  (InstAlu AluMul, [x, y]) <- pure (nd.instr, nd.src) | _ => Nothing
  tryPair x y <|> tryPair y x
  where
    tryPair : UOpId -> UOpId -> Maybe (Maybe UOpId, UOpId)
    tryPair rCandidate sCandidate = do
      rSh <- parseRowExpr nm rmMap rLim rootId useRgn rVar rCandidate
      guard (isDominatingPosInt nm rmMap rLim rootId useRgn sCandidate)
      Just (rSh, sCandidate)

parseAffine2D : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                Nat -> RegionId -> RegionId -> UOpId -> UOpId -> UOpId -> Maybe Affine2D
parseAffine2D nm rmMap rLim rootId useRgn rVar cVar ix = do
  terms <- flattenAdd4 nm rmMap rLim useRgn 3 ix
  (rSh, strideId, remTerms) <- extractMul [] terms
  cSh <- matchCol remTerms
  Just (MkAffine2D rVar rSh strideId cVar cSh)
  where
    extractMul : List UOpId -> List UOpId -> Maybe (Maybe UOpId, UOpId, List UOpId)
    extractMul _ [] = Nothing
    extractMul revPref (t :: rest) =
      case matchMulRow nm rmMap rLim rootId useRgn rVar t of
        Just (rSh, sId) => Just (rSh, sId, reverse revPref ++ rest)
        Nothing         => extractMul (t :: revPref) rest

    matchCol : List UOpId -> Maybe (Maybe UOpId)
    matchCol [c] = do
      guard (c == cVar)
      Just Nothing
    matchCol [c1, c2] =
      if c1 == cVar && isDominatingPosInt nm rmMap rLim rootId useRgn c2 then Just (Just c2)
      else if c2 == cVar && isDominatingPosInt nm rmMap rLim rootId useRgn c1 then Just (Just c1)
      else Nothing
    matchCol _ = Nothing

-- Exact IEEE-754 binary32 bit patterns for overflow-safe GELU-tanh verification.
f32ZeroBits : Bits32
f32ZeroBits = 0x00000000

f32HalfBits : Bits32
f32HalfBits = 0x3F000000

f32OneBits : Bits32
f32OneBits = 0x3F800000

f32TwoBits : Bits32
f32TwoBits = 0x40000000

f32GeluCoeffBits : Bits32
f32GeluCoeffBits = 0x3D372713

f32Sqrt2OverPiBits : Bits32
f32Sqrt2OverPiBits = 0x3F4C422A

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

    isFNegOf : UOpId -> UOpId -> Bool
    isFNegOf negId posId = fromMaybe False $ do
      nd <- f32Node negId
      pure (nd.instr == InstAlu AluFNeg && nd.src == [posId])

    matchSignCond : UOpId -> UOpId -> Maybe SignPolarity
    matchSignCond condId zId = do
      nd <- SM.lookup condId nm
      guard (nd.home == rnId && nd.ty == TBool)
      case (nd.instr, nd.src) of
        (InstAlu AluFLe, [a, b]) =>
          if hasConst f32ZeroBits a && b == zId then Just PolNonNeg
          else if a == zId && hasConst f32ZeroBits b then Just PolNeg
          else Nothing
        (InstAlu AluFLt, [a, b]) =>
          if hasConst f32ZeroBits a && b == zId then Just PolNonNeg
          else if a == zId && hasConst f32ZeroBits b then Just PolNeg
          else Nothing
        _ => Nothing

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

    matchTwoZ : UOpId -> Maybe UOpId
    matchTwoZ u = do
      nd <- f32Node u
      (InstAlu AluFMul, [a, b]) <- pure (nd.instr, nd.src) | _ => Nothing
      if hasConst f32TwoBits a
        then Just b
        else if hasConst f32TwoBits b
          then Just a
          else Nothing

    matchTanh : UOpId -> Maybe ()
    matchTanh thId = do
      thNd <- f32Node thId
      (InstWhere, [condTh, thT, thF]) <- pure (thNd.instr, thNd.src) | _ => Nothing
      (tId, thPol) <-
        if isFNegOf thF thT
          then Just (thT, PolNonNeg)
          else if isFNegOf thT thF
            then Just (thF, PolNeg)
            else Nothing
      tNd <- f32Node tId
      (InstAlu AluFDiv, [numId, denId]) <- pure (tNd.instr, tNd.src) | _ => Nothing
      numNd <- f32Node numId
      (InstAlu AluFSub, [oneN, eId]) <- pure (numNd.instr, numNd.src) | _ => Nothing
      guard (hasConst f32OneBits oneN)
      denNd <- f32Node denId
      (InstAlu AluFAdd, [d1, d2]) <- pure (denNd.instr, denNd.src) | _ => Nothing
      guard ((hasConst f32OneBits d1 && d2 == eId) || (hasConst f32OneBits d2 && d1 == eId))
      eNd <- f32Node eId
      (InstAlu AluExp, [aId]) <- pure (eNd.instr, eNd.src) | _ => Nothing
      aNd <- f32Node aId
      (InstWhere, [condA, aT, aF]) <- pure (aNd.instr, aNd.src) | _ => Nothing
      (twoZId, aPol) <-
        if isFNegOf aT aF
          then Just (aF, PolNonNeg)
          else if isFNegOf aF aT
            then Just (aT, PolNeg)
            else Nothing
      zId <- matchTwoZ twoZId
      guard (matchSignCond condTh zId == Just thPol)
      guard (matchSignCond condA zId == Just aPol)
      guard (isScaledZ zId)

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
      matchTanh thId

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

record VerifiedProdBody where
  constructor MkVerifiedProdBody
  redId     : UOpId
  rk        : RegionNode
  kp        : UOpId
  kExt      : UOpId
  accTy     : Ty
  inTy      : Ty
  fpMode    : FpContractMode
  lhsSlot   : Nat
  lhsAff    : Affine2D
  rhsSlot   : Nat
  rhsTrans  : Bool
  rhsAff    : Affine2D
  rhsNShift : Maybe UOpId

||| Parse and structurally verify a dense contraction (standard row-major,
||| transposed RHS `B[N, K]`, post-reduction `TF32 -> TF16/TBF16` narrowing cast,
||| arbitrary positive strides, optional CPU `rowOffSlot`, or fused paired
||| GateUp + overflow-safe FP32 GeGLU-tanh) ONCE at the boundary.
||| Enforces full region-tree bijection and complete side-effect spine closure.
public export
parseContractionGraph : FnGraph -> Either ContractionReject VerifiedContraction
parseContractionGraph fg =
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

    productLoad : SM.SortedMap UOpId UOpNode -> RegionId -> Ty -> UOpId -> Maybe UOpNode
    productLoad nm kr accTy uid = do
      v <- SM.lookup uid nm
      guard (v.home == kr && v.ty == accTy)
      ld <- case (v.instr, v.src) of
              (InstCast CastNumWiden, [u]) => do
                guard (v.ty == TF32)
                raw <- SM.lookup u nm
                guard (raw.ty == TF16 || raw.ty == TBF16)
                pure raw
              _ => Just v
      guard (ld.instr == InstLoad LoadBorrow && ld.home == kr)
      pure ld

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
                     RegionNode -> RegionNode -> UOpId -> UOpId -> UOpId ->
                     Either ContractionReject VerifiedProdBody
    verifyProdBody nm rm rLim root rn mp np redId = do
      let Just red = SM.lookup redId nm | Nothing => Left RejectNoContractionNest
      let InstReduce AcAdd kr = red.instr | _ => Left RejectNoContractionNest
      let [kExt, initId] = red.src | _ => Left RejectNoContractionNest
      if red.home /= rn.rgnId || not (isDominatingExtent nm rm rLim root.rgnId rn.rgnId kExt)
        then Left RejectNoContractionNest
        else Right ()
      let Just seed = SM.lookup initId nm | Nothing => Left RejectNoContractionNest
      if seed.ty /= red.ty || not (zeroInit nm rm rLim rn.rgnId seed)
        then Left (RejectUnsupportedEpilogue "reduction requires a +0 identity seed")
        else Right ()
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
      let Just ld1 = productLoad nm kr red.ty aValId
            | Nothing => Left (RejectMissingOperand "lhs")
      let Just ld2 = productLoad nm kr red.ty bValId
            | Nothing => Left (RejectMissingOperand "rhs")
      if ld1.nodeId == ld2.nodeId || ld1.ty /= ld2.ty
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
          matchRhs : UOpNode -> Maybe (Nat, Bool, Affine2D, Maybe UOpId)
          matchRhs ld = do
            [bufId, ixId] <- pure ld.src | _ => Nothing
            sl <- bufferSlot nm root ld.ty bufId
            (do aff <- parseAffine2D nm rm rLim root.rgnId kr kp np ixId
                guard (isNothing aff.rowShift)
                pure (sl, False, aff, aff.colShift))
              <|> (do aff <- parseAffine2D nm rm rLim root.rgnId kr np kp ixId
                      guard (isNothing aff.colShift)
                      pure (sl, True, aff, aff.rowShift))
          matched : Maybe ((Nat, Affine2D), (Nat, Bool, Affine2D, Maybe UOpId))
          matched =
            (do l <- matchLhs ld1; r <- matchRhs ld2; pure (l, r))
              <|> (do l <- matchLhs ld2; r <- matchRhs ld1; pure (l, r))
      let Just ((lhsSlot, lhsAff), (rhsSlot, rhsTrans, rhsAff, rhsNShift)) = matched
            | Nothing => Left (RejectMissingOperand "lhs/rhs affine index")
      if lhsSlot == rhsSlot
        then Left (RejectMissingOperand "distinct lhs/rhs buffers")
        else Right ()
      let fpm = if (red.flags .&. nfFpContract) /= 0 then FpAllowFmaReassoc else FpExactOrder
      Right (MkVerifiedProdBody redId rk kp kExt red.ty ld1.ty fpm lhsSlot lhsAff rhsSlot rhsTrans rhsAff rhsNShift)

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
      in if length fg.regions /= length expRgnIds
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

    parseBody : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat ->
                Either ContractionReject VerifiedContraction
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
          b <- verifyProdBody nm rm rLim root rN mp np redId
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
          let rhsMinExt = if b.rhsTrans then b.kExt else nExt
          if not (checkStaticGe nm b.lhsAff.strideId b.kExt
                  && checkStaticGe nm b.rhsAff.strideId rhsMinExt
                  && checkStaticGe nm outAff.strideId nExt)
            then Left (RejectMissingOperand "stride smaller than contraction extent")
            else Right ()
          checkRegionAndNodeClosure nm root rM rN [b.rk]
          let lhsOp = MkContractionOperand b.lhsSlot AddrDirect (ReprDense b.inTy False)
                        (MkAxisDep True False True False 0)
              rhsOp = MkContractionOperand b.rhsSlot AddrDirect (ReprDense b.inTy b.rhsTrans)
                        (MkAxisDep False True True False 0)
              outStrideSl = SM.lookup outAff.strideId nm >>= rootSlot root.rgnId
              desc = MkContractionDesc
                       (Just mExt) (Just nExt) (Just b.kExt) rowOff
                       (Just mp) (Just np) (Just b.kp) (Just b.redId)
                       (constNatHint nm (Just mExt) 1)
                       (constNatHint nm (Just nExt) 1)
                       (constNatHint nm (Just b.kExt) 1)
                       1 lhsOp rhsOp outSlot outStrideSl outTy b.accTy b.fpMode CEpiNone
          Right (MkVerifiedContraction desc mExt nExt b.kExt
                   b.lhsAff.strideId b.rhsAff.strideId outAff.strideId FormDenseSingle)

        [red1Id, red2Id, storeId] => do
          b1 <- verifyProdBody nm rm rLim root rN mp np red1Id
          b2 <- verifyProdBody nm rm rLim root rN mp np red2Id
          if b1.rk.rgnId == b2.rk.rgnId
            then Left (RejectUnsupportedEpilogue "paired reductions must use distinct regions")
            else Right ()
          if b1.accTy /= TF32 || b2.accTy /= TF32 || b1.inTy /= b2.inTy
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
          if b1.rhsSlot /= b2.rhsSlot || b1.rhsTrans /= b2.rhsTrans
             || not (eqExtent nm b1.rhsAff.strideId b2.rhsAff.strideId)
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
                if gateB.rhsTrans
                  then checkStaticGe nm gateB.rhsAff.strideId gateB.kExt
                  else checkStaticSumGe nm gateB.rhsAff.strideId upOffNode nExt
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
          let fpm = if gateB.fpMode == FpAllowFmaReassoc && upB.fpMode == FpAllowFmaReassoc
                      then FpAllowFmaReassoc else FpExactOrder
              lhsOp = MkContractionOperand gateB.lhsSlot AddrDirect (ReprDense gateB.inTy False)
                        (MkAxisDep True False True False 0)
              rhsOp = MkContractionOperand gateB.rhsSlot AddrDirect (ReprDense gateB.inTy gateB.rhsTrans)
                        (MkAxisDep False True True False 0)
              outStrideSl = SM.lookup outAff.strideId nm >>= rootSlot root.rgnId
              desc = MkContractionDesc
                       (Just mExt) (Just nExt) (Just gateB.kExt) Nothing
                       (Just mp) (Just np) (Just gateB.kp) (Just gateB.redId)
                       (constNatHint nm (Just mExt) 1)
                       (constNatHint nm (Just nExt) 1)
                       (constNatHint nm (Just gateB.kExt) 1)
                       1 lhsOp rhsOp outSlot outStrideSl outTy TF32 fpm CEpiGeGluHalf
              form = FormGateUpGeGlu upOffNode (constNatOpt nm upOffNode)
          Right (MkVerifiedContraction desc mExt nExt gateB.kExt
                   gateB.lhsAff.strideId gateB.rhsAff.strideId outAff.strideId form)

        _ =>
          case find (\sid => maybe False (\nd => nd.op == OpLoad || nd.op == OpArrayIndex) (SM.lookup sid nm)) rN.stmts
               >>= (\sid => SM.lookup sid nm) of
            Just ld => Left (unaccountedLoadErr nm ld)
            Nothing => Left RejectNoContractionNest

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
  idxBufSlot : Maybe Nat
  rowOffSlot : Maybe Nat
  strideSlot : Maybe Nat
  paramSlot  : Maybe Nat

emptyTrace : ExprTrace
emptyTrace = MkExprTrace False False False 0 Nothing Nothing Nothing Nothing

mergeTrace : ExprTrace -> ExprTrace -> ExprTrace
mergeTrace a b = MkExprTrace
  (a.depM || b.depM)
  (a.depN || b.depN)
  (a.depK || b.depK)
  (max a.kDivShift b.kDivShift)
  (a.idxBufSlot <|> b.idxBufSlot)
  (a.rowOffSlot <|> b.rowOffSlot)
  (a.strideSlot <|> b.strideSlot)
  Nothing

traceExprs : SM.SortedMap UOpId UOpNode -> RegionId -> UOpId -> UOpId -> UOpId ->
             List UOpNode -> Maybe (SM.SortedMap UOpId ExprTrace)
traceExprs nm rootR mp np kp = go SM.empty
  where
    trace : UOpNode -> List ExprTrace -> Maybe ExprTrace
    trace nd inputs =
      let deps = foldl mergeTrace emptyTrace inputs in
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
            guard (ix.depM && not ix.depN && not ix.depK)
            Just ({ idxBufSlot := Just sl } deps)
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
  bufSlot    : Nat
  elemTy     : Ty
  trace      : ExprTrace
  unpacked   : Bool

unpackSources : SM.SortedMap UOpId UOpNode -> SS.SortedSet UOpId -> UOpNode -> SS.SortedSet UOpId
unpackSources nm seen nd = case (nd.instr, nd.src) of
  (InstAlu AluAnd, [a,b]) =>
    if constI64InMap nm b == Just 15 then mark a
    else if constI64InMap nm a == Just 15 then mark b else seen
  _ => seen
  where
    mark : UOpId -> SS.SortedSet UOpId
    mark u = case SM.lookup u nm of
      Just (MkUOpNode _ _ _ _ [x,_] (InstAlu AluShrS)) => SS.insert x seen
      Just (MkUOpNode _ _ _ _ [x,_] (InstAlu AluShrU)) => SS.insert x seen
      _ => seen

packedFormat : LoadFact -> Maybe Packed4Kind
packedFormat lf = case lf.elemTy of
  TPacked4 fmt => Just fmt
  TInt W32 Unsigned => if lf.unpacked then Just P4E2M1 else Nothing
  _ => Nothing

classifyOperandLoads : List LoadFact -> Bool -> Maybe ContractionOperand
classifyOperandLoads [] _ = Nothing
classifyOperandLoads lfs isRhs =
  let packedL = find (isJust . packedFormat) lfs
      scaleL  = find (\lf => lf.trace.kDivShift >= 1 && maybe True (\p => lf.bufSlot /= p.bufSlot) packedL) lfs
  in case (packedL, scaleL) of
       (Just pl, Just sl) => do
         fmt <- packedFormat pl
         scEnc <- case sl.elemTy of
                    TF8E4M3 => Just (ScaleF8E4M3 sl.bufSlot)
                    TBF16   => Just (ScaleBF16 sl.bufSlot)
                    TF32    => Just (ScaleF32 sl.bufSlot)
                    _       => Nothing
         gSize <- case sl.trace.kDivShift of
                    1 => Just (the Nat 16)
                    2 => Just 32
                    _ => Nothing
         let addr  = maybe AddrDirect AddrRowIndexed pl.trace.idxBufSlot
             dep   = MkAxisDep pl.trace.depM pl.trace.depN pl.trace.depK False sl.trace.kDivShift
         Just (MkContractionOperand pl.bufSlot addr (ReprPacked4 fmt scEnc gSize Nothing isRhs) dep)
       _ =>
         case lfs of
           (lf :: _) =>
             let addr = maybe AddrDirect AddrRowIndexed lf.trace.idxBufSlot
                 isTrans = isRhs && isJust lf.trace.strideSlot
                 dep  = MkAxisDep lf.trace.depM lf.trace.depN lf.trace.depK False lf.trace.kDivShift
             in Just (MkContractionOperand lf.bufSlot addr (ReprDense lf.elemTy isTrans) dep)
           [] => Nothing

extractPackedContraction : FnGraph -> Either ContractionReject ContractionDesc
extractPackedContraction fg =
  let nm   = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
      rm   = foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions
      rLim = S (length fg.regions)
      work = foldl (\z, nd => S (z + length nd.src)) 0 fg.nodes
      (mExt, nExt, mP, nP, nBodyR, mRed) = findNest rm rLim fg.nodes Nothing Nothing Nothing Nothing Nothing Nothing
  in case (mP, nP, nBodyR, mRed) of
       (Just mp, Just np, Just nbr, Just redNd) =>
         case (redNd.arg, redNd.src) of
           (ArgReduce AcAdd redR, kExt :: _) =>
             case SM.lookup redR rm >>= (\rr => head' rr.params) of
               Nothing => Left RejectNoContractionNest
               Just kp =>
                 let inRed  = filter (\n => rgnIsDescOf rm rLim n.home redR) fg.nodes
                     hasMul = any (\n => n.op == OpAlu &&
                                         (n.arg == ArgAlu AluFMul || n.arg == ArgAlu AluFma || n.arg == ArgAlu AluMul)) inRed
                 in if not hasMul then Left RejectNoReductionMul
                    else do
                      let Just store = find (\n => n.op == OpStore && rgnIsDescOf rm rLim n.home nbr) fg.nodes
                            | Nothing => Left RejectNoOutputStore
                      let [out, ix, stVal] = store.src | _ => Left RejectNoOutputStore
                      let Just val = SM.lookup stVal nm | Nothing => Left RejectNoOutputStore
                      let loads = filter (\n => n.op == OpLoad || n.op == OpArrayIndex) inRed
                          roots = out :: ix :: concatMap (.src) loads
                          unpacked = foldl (unpackSources nm) SS.empty inRed
                      let Just order = postorder nm work (const False) roots
                            | Nothing => Left (RejectMissingOperand "cyclic or incomplete address")
                      let Just memo = traceExprs nm fg.root mp np kp order
                            | Nothing => Left (RejectMissingOperand "address")
                      let Just outSl = SM.lookup out memo >>= (.paramSlot) | Nothing => Left RejectNoOutputStore
                      let Just outTr = SM.lookup ix memo | Nothing => Left RejectNoOutputStore
                      redLoads <- traverse (mkLoadFact memo unpacked) loads
                      let lhsLoads = filter (\lf => lf.trace.depM && not lf.trace.depN && lf.trace.depK) redLoads
                          rhsLoads = filter (\lf => not lf.trace.depM && lf.trace.depN && lf.trace.depK) redLoads
                      let Just lhsOp = classifyOperandLoads lhsLoads False | Nothing => Left (RejectMissingOperand "lhs")
                      let Just rhsOp = classifyOperandLoads rhsLoads True | Nothing => Left (RejectMissingOperand "rhs")
                      let accounted = operandSlots lhsOp ++ operandSlots rhsOp
                      let Nothing = find (\lf => not (elem lf.bufSlot accounted)) redLoads
                            | Just ul => Left (RejectUnaccountedLoad ul.bufSlot)
                      let kPerIter : Nat = if isPackedRepr lhsOp.repr || isPackedRepr rhsOp.repr then 8 else 1
                          mH  = constNatHint nm mExt 1
                          nH  = constNatHint nm nExt 1
                          kH  = constNatHint nm (Just kExt) kPerIter
                          ro  = outTr.rowOffSlot <|> foldl (\a, lf => a <|> lf.trace.rowOffSlot) Nothing lhsLoads
                          fpm = if (redNd.flags .&. nfFpContract) /= 0 then FpAllowFmaReassoc else FpExactOrder
                          stop : UOpNode -> Bool
                          stop n = n.nodeId == redNd.nodeId || n.nodeId == mp || n.nodeId == np || isJust (rootSlot fg.root n)
                      let Just epiNodes = postorder nm work stop [stVal]
                            | Nothing => Left (RejectUnsupportedEpilogue "cyclic or incomplete value")
                      let epi = if stVal == redNd.nodeId then CEpiNone else CEpiUOpNodes (map (.nodeId) epiNodes) (Just stVal)
                      Right (MkContractionDesc mExt nExt (Just kExt) ro (Just mp) (Just np) (Just kp) (Just redNd.nodeId)
                               mH nH kH kPerIter lhsOp rhsOp outSl outTr.strideSlot val.ty redNd.ty fpm epi)
           _ => Left RejectNoContractionNest
       _ => Left RejectNoContractionNest
  where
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

    mkLoadFact : SM.SortedMap UOpId ExprTrace -> SS.SortedSet UOpId -> UOpNode -> Either ContractionReject LoadFact
    mkLoadFact memo unpacked nd = do
      let invalid = RejectMissingOperand ("load v" ++ show nd.nodeId)
      let [b, ix] = nd.src | _ => Left invalid
      let Just sl = SM.lookup b memo >>= (.paramSlot) | Nothing => Left invalid
      let Just tr = SM.lookup ix memo | Nothing => Left invalid
      Right (MkLoadFact sl nd.ty tr (SS.contains nd.nodeId unpacked))

||| Parse a verified `ContractionDesc` ONCE from any closed-45-op `FnGraph`.
||| Uses `parseContractionGraph` for all dense forms (including transposed RHS,
||| narrowing output casts, general strides, and paired GateUp+GeGLU) and falls
||| back to `extractPackedContraction` strictly for packed4/indexed contractions.
||| Rejects with `RejectUnaccountedLoad` if ANY reachable load is unaccounted.
public export
extractContractionChecked : FnGraph -> Either ContractionReject ContractionDesc
extractContractionChecked fg =
  case parseContractionGraph fg of
    Right vc => Right vc.desc
    Left err =>
      case extractPackedContraction fg of
        Right d =>
          if isPackedRepr d.lhs.repr || isPackedRepr d.rhs.repr
             || d.lhs.addr /= AddrDirect || d.rhs.addr /= AddrDirect
            then Right d
            else Left err
        Left (RejectUnaccountedLoad sl) => Left (RejectUnaccountedLoad sl)
        Left _ => Left err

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
||| transposed operands, post-reduction narrowing casts, row offsets, and
||| non-tight strides.
public export
checkDenseContraction : FnGraph -> ContractionDesc -> Either ContractionReject ()
checkDenseContraction fg d = do
  vc <- parseContractionGraph fg
  let nm = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
  if vc.desc /= d
    then Left (RejectUnsupportedEpilogue "contraction descriptor does not match verified graph")
    else if vc.form /= FormDenseSingle || d.epilogue /= CEpiNone
      then Left (RejectUnsupportedEpilogue "expected a direct row-major product with a zero seed and one output")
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
  let packed = isPackedRepr desc.lhs.repr || isPackedRepr desc.rhs.repr
      mk : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool -> Bool -> Nat -> Nat -> Bool ->
           ContractionTileKind -> Bool -> Nat -> ContractionSchedule
      mk tm tn tk sm sn tx ty sL sR pad stg swz kind fac regs =
        MkContractionSchedule tm tn tk sm sn tx ty sL sR pad stg swz kind fac 0 regs 0 0
      mkMetalMma : Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> ContractionSchedule
      mkMetalMma tm tn tk sm sn tx ty =
        let c0 = mk tm tn tk sm sn tx ty False False 0 1 False TileSimdgroupMma packed 0
        in { regsPerThread := estimateContractionRegs hw desc c0 } c0
      metalCands : Bool -> List ContractionSchedule
      metalCands isM6 =
        let exactCands = [mk 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact False 48]
            baseMma =
              [ mkMetalMma 64 64 32 2 2 128 1
              , mkMetalMma 32 64 32 2 2 128 1
              , mkMetalMma 64 32 32 2 2 128 1
              , mkMetalMma 32 32 32 2 2 128 1
              , mkMetalMma 16 64 32 1 4 128 1
              ]
            mmaCands = if isM6 then baseMma ++ [mkMetalMma 64 128 32 2 4 256 1] else baseMma
        in if not packed && (desc.accTy == TF32 || desc.accTy == TF16)
             then mmaCands ++ exactCands else exactCands
  in case hw.hwId of
       HwMetalM2Max => metalCands False
       HwMetalM6    => metalCands True
       HwPtxSm86 =>
         let exactCands = [mk 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact False 96]
             mmaCands =
               [ mk 64 64 32 2 2 128 1 True True 0 3 True TileAmpereMma packed 128
               ]
             halves = desc.lhs.repr == desc.rhs.repr &&
                      (desc.lhs.repr == ReprDense TF16 False || desc.lhs.repr == ReprDense TBF16 False)
         in if halves && desc.accTy == TF32
              then mmaCands ++ exactCands else exactCands
       HwAppleM6 =>
         [ mk 2 4 16 1 1 1 1 False False 0 1 False TileCpuRegBlock (desc.fpMode == FpAllowFmaReassoc && packed) 24
         , mk 1 4 16 1 1 1 1 False False 0 1 False TileCpuRegBlock (desc.fpMode == FpAllowFmaReassoc && packed) 16
         ]
       HwAmdZen3 =>
         [ mk 1 4 16 1 1 1 1 False False 0 1 False TileCpuRegBlock (desc.fpMode == FpAllowFmaReassoc && packed) 14
         ]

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
