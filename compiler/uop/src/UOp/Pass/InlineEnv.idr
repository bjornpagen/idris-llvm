-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Mutable rank-2 `Linear.ST` interprocedural inlining environment
||| (`STInlineEnv`), call counts and post-inline cleanup. All workers
||| already exist when inlining begins, so the id supply is fixed.
module UOp.Pass.InlineEnv

import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Dce
import UOp.Pass.Demand
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Pass.InlineJoin
import UOp.Pass.InlineMemo
import UOp.Pass.InlineScore
import UOp.Pass.InlineSwitch
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.ProfileHints
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record InlineStats where
  constructor MkInlineStats
  callsInlined     : Nat
  tailCallsInlined : Nat
  armsPeeled       : Nat
  dispatchesFused  : Nat
  specsCreated     : Nat
  memosInlined     : Nat
  cafsMemoized     : Nat
  joinsSimplified  : Nat

public export
emptyInlineStats : InlineStats
emptyInlineStats = MkInlineStats 0 0 0 0 0 0 0 0

public export
combineInlineStats : InlineStats -> InlineStats -> InlineStats
combineInlineStats a b = MkInlineStats
  (a.callsInlined + b.callsInlined)
  (a.tailCallsInlined + b.tailCallsInlined)
  (a.armsPeeled + b.armsPeeled)
  (a.dispatchesFused + b.dispatchesFused)
  (a.specsCreated + b.specsCreated)
  (a.memosInlined + b.memosInlined)
  (a.cafsMemoized + b.cafsMemoized)
  (a.joinsSimplified + b.joinsSimplified)

public export
Eq InlineStats where
  a == b = a.callsInlined == b.callsInlined
        && a.tailCallsInlined == b.tailCallsInlined
        && a.armsPeeled == b.armsPeeled
        && a.dispatchesFused == b.dispatchesFused
        && a.specsCreated == b.specsCreated
        && a.memosInlined == b.memosInlined
        && a.cafsMemoized == b.cafsMemoized
        && a.joinsSimplified == b.joinsSimplified

public export
Show InlineStats where
  show s = "inline(calls=" ++ show s.callsInlined
        ++ ",tails=" ++ show s.tailCallsInlined
        ++ ",peels=" ++ show s.armsPeeled
        ++ ",fused=" ++ show s.dispatchesFused
        ++ ",specs=" ++ show s.specsCreated
        ++ ",memos=" ++ show s.memosInlined
        ++ ",cafs=" ++ show s.cafsMemoized
        ++ ",joins=" ++ show s.joinsSimplified ++ ")"

||| Mutable interprocedural environment scoped to region `s`.
public export
record STInlineEnv (0 s : Type) where
  constructor MkSTInlineEnv
  entry         : FnId
  end           : Bound Functions
  sums          : List (Nat, List (List Ty))
  sumTbl        : ConstructorRows
  declared      : Declarations
  fnsTbl        : STMap FnId s (Function PhPostDefunc declared)
  fixed         : STSet FnId s
  retained      : STSet FnId s
  callCountTbl  : STMap FnId s Nat
  infoTbl       : STMap FnId s FnInlineInfo
  statsRef      : STRef s InlineStats
  optNotes       : OptNoteLog s
  profile        : ProfileHints
  allowRetained  : Bool
  copiedRetained : STRef s Bool

public export
graphAt : STInlineEnv s -> FnId -> ST s (Maybe FnGraph)
graphAt env fn = map (map (.graph)) (lookupST env.fnsTbl fn)

public export
conservativeDce : FnGraph -> FnGraph
conservativeDce fg =
  Builtin.fst (dceAndCompactFn noCallPermissions fg)

incCallCountST : STInlineEnv s -> FnId -> ST s ()
incCallCountST env ci = modifyST env.callCountTbl ci (\cur => Just (S (fromMaybe 0 cur)))

public export
addCallCountsST : STInlineEnv s -> List UOpNode -> ST s ()
addCallCountsST env nds = targetsST nds (incCallCountST env)

public export
decCallCountST : STInlineEnv s -> FnId -> ST s ()
decCallCountST env ci = modifyST env.callCountTbl ci (\cur => Just (minus (fromMaybe 0 cur) 1))

public export
subCallCountsST : STInlineEnv s -> List UOpNode -> ST s ()
subCallCountsST env nds = targetsST nds (decCallCountST env)

-- Propagate obligations over every edge, including those through workers.
-- Only original functions can independently require a generated body.
-- Once reached, a worker keeps its proof obligations through compaction.
rootWorklist : STInlineEnv s -> Bound Functions -> ST s (STWorklist FnId s VisitOnce)
rootWorklist env roots = do
  live <- newVisitWorklist env.end
  forIdsST roots (\fn => whenST !(testBitST env.retained fn) (ignore (pushWorklist live fn)))
  pure live

public export
buildInitialEnvWithOptsST : OptNotesConfig -> ProfileHints -> Bool -> (p : Program PhPostDefunc imports) -> ConstructorRows ->
                            InlineStats -> Bound Functions -> List FnId -> List FnId ->
                            ST s (Subset (STInlineEnv s, List (List FnId)) (\made => (fst made).declared = p.declared))
buildInitialEnvWithOptsST noteCfg prof allowRet p sumTbl initial originals roots priorRetained = do
  let mod = programModule p
  fnsTbl   <- fromListNatMap mod.nextFn (map (\f => (f.graph.fnId, f)) p.bodies)
  infoTbl  <- newSTTable mod.nextFn
  ccTbl    <- newSTTable mod.nextFn
  fixed    <- newSTBitSet mod.nextFn
  -- A specialized worker can disconnect its entire original call chain.
  -- Count edges and build the SCC graph from the same traversal, so those
  -- retired callers never keep a live helper artificially multi-use.
  edges    <- callEdgesST mod
  retained <- carriersST hasUniqueSumParam mod edges
  statsRef <- newSTRef initial
  noteLog  <- newOptNoteLog noteCfg
  copiedRet <- newSTRef False
  Element env same <- pure (the (Subset (STInlineEnv s) (\e => e.declared = p.declared)) (Element
    (MkSTInlineEnv mod.entry mod.nextFn mod.sums sumTbl p.declared fnsTbl fixed
                   retained ccTbl infoTbl statsRef noteLog prof allowRet copiedRet) Refl))
  forEachST roots (setBitST fixed)
  components <- callComponentsST edges
  forEachST roots (setBitST retained)
  forEachST priorRetained (setBitST retained)
  live <- rootWorklist env originals
  drainVisitOnce live (\fn => do
    Just fg <- graphAt env fn | Nothing => pure ()
    insertST infoTbl fn !(classifyFnST fg)
    targetsST fg.nodes (\callee => ignore (pushWorklist live callee) >> incCallCountST env callee))
  forEachST mod.fns (\f =>
    unlessST !(isVisited live f.fnId) (do clearBitST retained f.fnId; deleteST fnsTbl f.fnId))
  pure (Element (env, components) same)

export
callInputs : SwitchInput -> List UOpId -> (Nat, Maybe UOpId)
callInputs OtherSwitch xs = (length xs, Nothing)
callInputs (ForwardTo k _) xs = selectInput k xs
callInputs (TagOf k _) xs = selectInput k xs

export
findCalleeTargetST : STInlineEnv s -> FnId -> UOpNode -> Ty ->
                     ST s (Maybe (FnId, FnGraph, FnInlineInfo, Maybe UOpId))
findCalleeTargetST env caller nd expRet = do
  Just ct <- pure (directCall nd) | Nothing => pure Nothing
  let ci = ct.callee
  False <- pure (ci == caller) | True => pure Nothing
  False <- testBitST env.fixed ci | True => pure Nothing
  Just f <- graphAt env ci | Nothing => pure Nothing
  Just info <- lookupST env.infoTbl ci | Nothing => pure Nothing
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  let (width, key) = callInputs info.switchInput nd.src
  pure (if f.retTy == expRet && length root.args == width
           then Just (ci, f, info, key) else Nothing)

public export
retireOrDecST : STInlineEnv s -> FnId -> Bool -> List UOpNode -> ST s ()
retireOrDecST env ci dropFn addedNodes = do
  -- Moving a sole-use body preserves its outgoing count. A retained
  -- obligation keeps the original body as well as the cloned occurrences.
  pinned <- testBitST env.retained ci
  ifST (dropFn && not pinned) (do
    deleteST env.fnsTbl ci
    deleteST env.callCountTbl ci
    deleteST env.infoTbl ci)
    (do decCallCountST env ci
        addCallCountsST env addedNodes)

public export
cleanupAfterInlineST : STInlineEnv s -> FnGraph -> ST s (FnGraph, Nat, Nat)
cleanupAfterInlineST env fg = do
  (g1, mCnt) <- inlineNonEscapingMemosST fg
  (g1b, _)   <- ifConvertPureSwitchesST g1
  (g2, j1)   <- simplifyJoinsST g1b
  (g3, _)    <- foldLocalConFieldsST env.sumTbl g2
  (g4, _)    <- foldConstSwitchesST g3
  (g4b, _)   <- ifConvertPureSwitchesST g4
  (g5, j2)   <- simplifyJoinsST g4b
  (g6, _)    <- collapseBoolSwitchesST g5
  pure (conservativeDce g6, mCnt, j1 + j2)

-- Later passes put a function's place in emitted names, so the live ones
-- keep the module's order whatever ids they have.
reachableST : (a -> FnGraph) -> List FnId -> STMap FnId s a -> STWorklist FnId s VisitOnce -> ST s (List a)
reachableST graph order table live = do
  drainVisitOnce live (\fn => whenJustST !(lookupST table fn) (\f =>
    targetsST (graph f).nodes (ignore . pushWorklist live)))
  catMaybes <$> mapListST (\fn => ifST !(isVisited live fn) (lookupST table fn) (pure Nothing)) order

public export
compactLiveFunctionsST : (env : STInlineEnv s) -> List FnId -> ST s (List (Function PhPostDefunc env.declared))
compactLiveFunctionsST env order = reachableST (.graph) order env.fnsTbl !(rootWorklist env env.end)

-- A result rewrite may retire only its private participants. Every
-- other original body stays a root, including detached proof obligations.
export
retireDetached : Demands -> (FnId -> Bool) -> UIRModule -> UIRModule
retireDetached owners candidate m = runST (\s => do
  live <- newVisitWorklist {s} m.nextFn
  forEachST m.fns (\f => unlessST (candidate f.fnId && privateBoundary owners f.fnId) (ignore (pushWorklist live f.fnId)))
  fs <- reachableST id (map (.fnId) m.fns) !(indexFnsST m) live
  pure ({fns := fs} m))
