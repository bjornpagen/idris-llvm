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
--    ONE parser over closed 45-op UOp IR (replaces duplicated `isGemmReducePattern`,
--    `GpuCommon.isGemmReduce`, blind `matchMmaKernel`, and broken `TPU.StableHLO` heuristics).

||| Optional node flag on `OpReduce` explicitly authorizing `FpAllowFmaReassoc`
||| (hardware MMA & group-scale factoring). Zero new opcodes.
public export
nfFpContract : Bits16
nfFpContract = 512

constI64InMap : SM.SortedMap UOpId UOpNode -> UOpId -> Maybe Integer
constI64InMap nm u =
  case SM.lookup u nm of
    Just nd => case (nd.op, nd.arg) of
      (OpConst, ArgConst (CBits w Signed raw))   => Just (interpBits w Signed raw)
      (OpConst, ArgConst (CBits w Unsigned raw)) => Just (interpBits w Unsigned raw)
      _ => Nothing
    Nothing => Nothing

-- Unit cost hints for dynamic axes carry no information about loop bounds.
constNatHint : SM.SortedMap UOpId UOpNode -> Maybe UOpId -> Nat -> Nat
constNatHint nm uid elemsPerStep =
  case uid >>= constI64InMap nm of
    Just v  => if v > 0 then cast v * elemsPerStep else 1
    Nothing => 1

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
                 -- RHS is transposed `[N, K]` if `n` is multiplied by a K-stride (e.g. `col * nK + k`),
                 -- non-transposed `[K, N]` if `k` is multiplied by N-stride (`k * N + col`).
                 isTrans = isRhs && isJust lf.trace.strideSlot
                 dep  = MkAxisDep lf.trace.depM lf.trace.depN lf.trace.depK False lf.trace.kDivShift
             in Just (MkContractionOperand lf.bufSlot addr (ReprDense lf.elemTy isTrans) dep)
           [] => Nothing

||| Parse a verified `ContractionDesc` ONCE from any closed-45-op `FnGraph` by walking
||| backward strictly from the destination `OpStore` through its `OpReduce AcAdd` body.
||| Rejects with `RejectUnaccountedLoad` if ANY reachable `OpLoad` buffer inside the
||| reduction body is not accounted for in `lhs`, `rhs`, or `epilogue` (zero silent drops!).
public export
extractContractionChecked : FnGraph -> Either ContractionReject ContractionDesc
extractContractionChecked fg =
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

||| The direct dot emitters replace a whole loop nest. Check the actual
||| statement spines and returned product before discarding any of that graph.
public export
checkDenseContraction : FnGraph -> ContractionDesc -> Either ContractionReject ()
checkDenseContraction fg d =
  let nm = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
  in case matchNest nm of
       Just () => Right ()
       Nothing => Left (RejectUnsupportedEpilogue "expected a direct row-major product with a zero seed and one output")
  where
    unitReturn : SM.SortedMap UOpId UOpNode -> RegionNode -> Bool
    unitReturn nm rn = fromMaybe False $ do
      ret <- SM.lookup rn.term nm
      [u] <- pure ret.src | _ => Nothing
      val <- SM.lookup u nm
      pure (ret.home == rn.rgnId && ret.instr == InstReturn && val.instr == InstConst CUnit)

    induction : SM.SortedMap UOpId UOpNode -> RegionNode -> Maybe UOpId -> Bool
    induction nm rn expected = fromMaybe False $ do
      [iv] <- pure rn.params | _ => Nothing
      p <- SM.lookup iv nm
      InstParam 0 _ <- pure p.instr | _ => Nothing
      pure (p.home == rn.rgnId && p.ty == TInt W64 Signed && expected == Just iv)

    rangeBody : SM.SortedMap UOpId UOpNode -> RegionNode -> Maybe UOpId -> Maybe UOpId -> Maybe RegionNode
    rangeBody nm parent extent axis = do
      [rid] <- pure parent.stmts | _ => Nothing
      r <- SM.lookup rid nm
      InstRange kind body <- pure r.instr | _ => Nothing
      [e] <- pure r.src | _ => Nothing
      guard (r.home == parent.rgnId && extent == Just e && (kind == AxisLoop || kind == AxisGlobal))
      rn <- lookupRegion body fg.regions
      guard (rn.parent == Just parent.rgnId && rn.kind == RgnRangeBody && induction nm rn axis)
      pure rn

    zeroInit : SM.SortedMap UOpId UOpNode -> UOpNode -> Bool
    zeroInit nm z = case (z.instr, z.src) of
      (InstConst (CBits w s 0), []) => z.ty == TInt w s
      (InstConst (CF64 0), []) => z.ty == TF64
      (InstCast CastNumNarrow, [u]) =>
        case SM.lookup u nm of
          Just c => isFloatTy z.ty && c.ty == TF64 && c.instr == InstConst (CF64 0)
          Nothing => False
      _ => False

    buffer : SM.SortedMap UOpId UOpNode -> RegionNode -> Ty -> Nat -> UOpId -> Bool
    buffer nm root el slot uid = fromMaybe False $ do
      p <- SM.lookup uid nm
      (ty, mode) <- nthList slot fg.params
      pure (p.home == fg.root && nthList slot root.params == Just uid &&
            p.instr == InstParam slot mode && p.ty == ty &&
            (ty == TLArray 1 el || ty == TArray 1 el))

    -- Widening is part of the product, while only the borrowed loads occur
    -- on the statement spine. No other conversion may be absorbed by a dot.
    productLoad : SM.SortedMap UOpId UOpNode -> RegionId -> Ty -> UOpId -> Maybe UOpNode
    productLoad nm kr el uid = do
      v <- SM.lookup uid nm
      guard (v.home == kr && v.ty == d.accTy)
      ld <- case (v.instr, v.src) of
              (InstCast CastNumWiden, [u]) => do
                guard (v.ty == TF32 && (el == TF16 || el == TBF16))
                SM.lookup u nm
              _ => Just v
      guard (ld.instr == InstLoad LoadBorrow && ld.ty == el && ld.home == kr)
      pure ld

    matchNest : SM.SortedMap UOpId UOpNode -> Maybe ()
    matchNest nm = do
      let t = d.accTy
      ReprDense el False <- pure d.lhs.repr | _ => Nothing
      guard (d.rhs.repr == d.lhs.repr &&
             d.lhs.addr == AddrDirect && d.rhs.addr == AddrDirect && d.kElemsPerIter == 1 &&
             d.epilogue == CEpiNone && isNothing d.rowOffSlot && d.outTy == t && fg.retTy == TUnit)
      guard (d.lhs.bufSlot /= d.rhs.bufSlot && d.outBufSlot /= d.lhs.bufSlot && d.outBufSlot /= d.rhs.bufSlot)
      guard (d.lhs.dep == MkAxisDep True False True False 0 && d.rhs.dep == MkAxisDep False True True False 0)
      root <- lookupRegion fg.root fg.regions
      rm <- rangeBody nm root d.mExtent d.mParam
      rn <- rangeBody nm rm d.nExtent d.nParam
      guard (root.kind == RgnFnBody && isNothing root.parent && all (unitReturn nm) [root, rm, rn])
      [redId, storeId] <- pure rn.stmts | _ => Nothing
      red <- SM.lookup redId nm
      InstReduce AcAdd kr <- pure red.instr | _ => Nothing
      [k, init] <- pure red.src | _ => Nothing
      seed <- SM.lookup init nm
      let mode = if (red.flags .&. nfFpContract) /= 0 then FpAllowFmaReassoc else FpExactOrder
      guard (red.home == rn.rgnId && red.ty == t && seed.ty == t && zeroInit nm seed &&
             d.redNode == Just redId && d.kExtent == Just k && d.fpMode == mode)
      rk <- lookupRegion kr fg.regions
      kp <- d.kParam
      guard (rk.parent == Just rn.rgnId && rk.kind == RgnReduceBody && induction nm rk d.kParam)
      ret <- SM.lookup rk.term nm
      [pid] <- pure ret.src | _ => Nothing
      prod <- SM.lookup pid nm
      [a, b] <- pure prod.src | _ => Nothing
      let mul = if isFloatTy t then AluFMul else AluMul
      guard (ret.home == kr && ret.instr == InstReturn && prod.home == kr && prod.ty == t && prod.instr == InstAlu mul)
      guard (length fg.regions == 4 && length (filter (\n => n.op == OpLoad || n.op == OpArrayIndex) fg.nodes) == 2 &&
             length (filter (\n => n.op == OpStore) fg.nodes) == 1)
      av <- productLoad nm kr el a
      bv <- productLoad nm kr el b
      guard (rk.stmts == [av.nodeId, bv.nodeId] || rk.stmts == [bv.nodeId, av.nodeId])
      let (lhs, rhs) = if head' av.src == nthList d.lhs.bufSlot root.params then (av, bv) else (bv, av)
      [ba, ia] <- pure lhs.src | _ => Nothing
      [bb, ib] <- pure rhs.src | _ => Nothing
      store <- SM.lookup storeId nm
      [bc, ic, val] <- pure store.src | _ => Nothing
      guard (store.instr == InstStore StoreRaw && store.home == rn.rgnId && val == redId)
      guard (buffer nm root el d.lhs.bufSlot ba && buffer nm root el d.rhs.bufSlot bb &&
             buffer nm root t d.outBufSlot bc)
      mp <- d.mParam
      np <- d.nParam
      n <- d.nExtent
      guard (d.outStrideSlot == (SM.lookup n nm >>= rootSlot fg.root))
      guard (denseIndex nm mp k kp ia && denseIndex nm kp n np ib && denseIndex nm mp n np ic)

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
      metalCands : List ContractionSchedule
      metalCands =
        let exactCands = [mk 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact False 48]
            mmaCands =
              [ mk 32 64 32 2 2 128 1 True True 4 1 False TileSimdgroupMma packed 64
              , mk 64 64 32 2 2 128 1 True True 4 1 False TileSimdgroupMma packed 80
              , mk 32 32 32 2 2 128 1 True True 4 1 False TileSimdgroupMma packed 48
              , mk 16 64 32 1 4 128 1 True True 4 1 False TileSimdgroupMma packed 56
              ]
        in if desc.fpMode == FpAllowFmaReassoc && not packed && (desc.accTy == TF32 || desc.accTy == TF16)
              then mmaCands ++ exactCands else exactCands
  in case hw.hwId of
       HwMetalM2Max => metalCands
       HwMetalM6    => metalCands
       HwPtxSm86 =>
         let exactCands = [mk 16 16 8 1 1 16 16 False False 0 1 False TileScalarExact False 96]
             mmaCands =
               [ mk 64 64 32 2 2 128 1 True True 0 3 True  TileAmpereMma packed 128
               ]
             halves = desc.lhs.repr == desc.rhs.repr &&
                      (desc.lhs.repr == ReprDense TF16 False || desc.lhs.repr == ReprDense TBF16 False)
         in if desc.fpMode == FpAllowFmaReassoc && halves && desc.accTy == TF32
               then mmaCands ++ exactCands else exactCands
       HwAppleM6 =>
         [ mk 2 4 16 1 1 1 1 False False 0 1 False TileCpuRegBlock (desc.fpMode == FpAllowFmaReassoc && packed) 24
         , mk 1 4 16 1 1 1 1 False False 0 1 False TileCpuRegBlock (desc.fpMode == FpAllowFmaReassoc && packed) 16
         ]
       HwAmdZen3 =>
         [ mk 1 4 16 1 1 1 1 False False 0 1 False TileCpuRegBlock (desc.fpMode == FpAllowFmaReassoc && packed) 14
         ]

||| Proof-carrying contraction schedule selector: every returned schedule carries
||| a `ValidContractionSchedule hw desc` bound to the exact `(hw, desc)` checked.
||| Returns `Left` if no legal schedule exists (never invents an unchecked fallback).
public export
selectVerifiedContractionSchedule : (hw : HwProfile) -> (desc : ContractionDesc) ->
                                    Either LegalErr (ValidContractionSchedule hw desc)
selectVerifiedContractionSchedule hw desc =
  let cands  = candidateContractionSchedules hw desc
      scored = mapMaybe evalOne cands
  in case scored of
       []              => Left ErrKernelNotMmaCompatible
       (first :: rest) => Right (Builtin.fst (foldl pickBest first rest))
  where
    evalOne : ContractionSchedule -> Maybe (ValidContractionSchedule hw desc, Nat)
    evalOne s0 =
      case checkContractionSchedule hw desc s0 of
        Left _   => Nothing
        Right vs =>
          let (ns, _, _) = estimateContractionCost hw desc vs.sched
          in Just (vs, ns)

    pickBest : (ValidContractionSchedule hw desc, Nat) -> (ValidContractionSchedule hw desc, Nat) ->
               (ValidContractionSchedule hw desc, Nat)
    pickBest best@(vsB, nsB) cand@(vsC, nsC) =
      if nsC < nsB then cand else best

||| Choose the lowest-cost proof-carrying `ContractionSchedule` for `(hw, desc)`
||| populated with exact cost-model decode & byte estimates.
public export
selectContractionSchedule : (hw : HwProfile) -> (desc : ContractionDesc) -> Either LegalErr ContractionSchedule
selectContractionSchedule hw desc = do
  vs <- selectVerifiedContractionSchedule hw desc
  let (_, decs, bytes) = estimateContractionCost hw desc vs.sched
  Right ({ estDecodeOps := decs, estBytesMoved := bytes } vs.sched)
