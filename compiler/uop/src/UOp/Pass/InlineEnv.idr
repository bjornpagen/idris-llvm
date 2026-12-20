-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Mutable rank-2 `Linear.ST` interprocedural inlining environment
||| (`STInlineEnv`), call counts and post-inline cleanup. All workers
||| already exist when inlining begins, so the name index is immutable.
module UOp.Pass.InlineEnv

import Data.List
import Data.Maybe
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Effects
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
import UOp.Pass.TailLoop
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
  entryName     : String
  sums          : List (Nat, List (List Ty))
  sumTbl        : ConstructorRows
  fnsTbl        : STTable s FnGraph
  fnCount       : Nat
  fnByName      : StrMap Nat
  fixed         : STBitSet s
  retained      : STBitSet s
  callCountTbl  : STTable s Nat
  infoTbl       : STTable s FnInlineInfo
  statsRef      : STRef s InlineStats
  optNotes       : OptNoteLog s
  profile        : ProfileHints
  allowRetained  : Bool
  copiedRetained : STRef s Bool

public export
conservativeDce : FnGraph -> FnGraph
conservativeDce fg =
  Builtin.fst (dceAndCompactFn noCallPermissions fg)

-- Each occurrence contributes a call, including tail calls in nested regions.
targetsST : StrMap Nat -> List UOpNode -> (Nat -> ST s ()) -> ST s ()
targetsST names nds visit =
  forEachST nds (\nd => case directCall nd of
    Just ct => whenJustST (smLookup ct.callee names) visit
    _ => pure ())

incCallCountST : STInlineEnv s -> Nat -> ST s ()
incCallCountST env ci = modifyST env.callCountTbl ci (\cur => Just (S (fromMaybe 0 cur)))

public export
addCallCountsST : STInlineEnv s -> List UOpNode -> ST s ()
addCallCountsST env nds = targetsST env.fnByName nds (incCallCountST env)

public export
decCallCountST : STInlineEnv s -> Nat -> ST s ()
decCallCountST env ci = modifyST env.callCountTbl ci (\cur => Just (minus (fromMaybe 0 cur) 1))

public export
subCallCountsST : STInlineEnv s -> List UOpNode -> ST s ()
subCallCountsST env nds = targetsST env.fnByName nds (decCallCountST env)

-- A reset can require exclusive access at a Unique sum parameter. Any
-- transitive caller may carry that obligation, even from an uncalled body.
-- Tarjan returns callees first, so each component sees the complete answer
-- for every edge leaving it. Verification roots do not fix an external ABI.
retainPromisesST : STInlineEnv s -> STIdTable s (List Nat) -> List (List Nat) -> ST s ()
retainPromisesST env edges groups =
  forEachST groups (\group => do
    needed <- anyListST (\i => do
      Just f <- lookupST env.fnsTbl i | Nothing => pure False
      ifST (hasUniqueSumParam f) (pure True) (do
        callees <- readIdTableOr edges i []
        anyListST (testBitST env.retained) callees)) group
    whenST needed (forEachST group (setBitST env.retained)))

-- Propagate obligations over every edge, including those through workers.
-- Only original functions can independently require a generated body.
-- Once reached, a worker keeps its proof obligations through compaction.
rootWorklist : STInlineEnv s -> Nat -> ST s (STWorklist s VisitOnce)
rootWorklist env roots = do
  live <- newVisitWorklist env.fnCount
  forRangeST 0 roots (\i => do
    root <- testBitST env.retained i
    whenST root (do _ <- pushWorklist live i; pure ()))
  pure live

indexFnsST : Nat -> List FnGraph -> ST s (STTable s FnGraph, StrMap Nat)
indexFnsST nFns fs = do
  fnsTbl <- newSTTable nFns
  nmRef    <- newSTRef (the (StrMap Nat) smEmpty)
  idxRef   <- newSTRef (the Nat 0)
  forEachST fs (\fg => do
    i <- readSTRef idxRef; writeSTRef idxRef (S i)
    insertST fnsTbl i fg
    modifySTRef nmRef (smInsert fg.fnName i))
  fnByName <- readSTRef nmRef
  pure (fnsTbl, fnByName)

public export
buildInitialEnvWithOptsST : OptNotesConfig -> ProfileHints -> Bool -> UIRModule -> ConstructorRows ->
                            InlineStats -> Nat -> List Nat -> List Nat ->
                            ST s (STInlineEnv s, List (List Nat))
buildInitialEnvWithOptsST noteCfg prof allowRet mod sumTbl initial originals roots priorRetained = do
  let nFns = length mod.fns
  (fnsTbl, fnByName) <- indexFnsST nFns mod.fns
  infoTbl  <- newSTTable nFns
  ccTbl    <- newSTTable nFns
  fixed    <- newSTBitSet nFns
  retained <- newSTBitSet nFns
  statsRef <- newSTRef initial
  noteLog  <- newOptNoteLog noteCfg
  copiedRet <- newSTRef False
  let env = MkSTInlineEnv mod.entryName mod.sums sumTbl fnsTbl nFns fnByName fixed
                          retained ccTbl infoTbl statsRef noteLog prof allowRet copiedRet
  -- A specialized worker can disconnect its entire original call chain.
  -- Count edges and build the SCC graph from the same traversal, so those
  -- retired callers never keep a live helper artificially multi-use.
  edges <- newSTIdTable nFns (the (List Nat) [])
  forEachST roots (setBitST fixed)
  forRangeST 0 nFns (\i => do
    Just fg <- lookupST fnsTbl i | Nothing => pure ()
    targetsST fnByName fg.nodes (\j => modifyIdTable edges i (j ::)))
  components <- strongComponentsST edges
  retainPromisesST env edges components
  forEachST roots (setBitST retained)
  forEachST priorRetained (setBitST retained)
  live <- rootWorklist env originals
  drainVisitOnce live (\i => do
    Just fg <- lookupST fnsTbl i | Nothing => pure ()
    inf <- classifyFnST fg
    insertST infoTbl i inf
    callees <- readIdTableOr edges i []
    pushAllWorklist live callees
    forEachST callees (incCallCountST env))
  forRangeST 0 nFns (\i => do
    reached <- isVisited live i
    unlessST reached (do clearBitST retained i; deleteST fnsTbl i))
  pure (env, components)

public export
buildInitialEnvST : UIRModule -> ConstructorRows -> InlineStats -> Nat -> List Nat -> List Nat ->
                    ST s (STInlineEnv s, List (List Nat))
buildInitialEnvST = buildInitialEnvWithOptsST OptNotesOff emptyProfileHints True

export
callInputs : SwitchInput -> List UOpId -> (Nat, Maybe UOpId)
callInputs OtherSwitch xs = (length xs, Nothing)
callInputs (ForwardTo k _) xs = selectInput k xs
callInputs (TagOf k _) xs = selectInput k xs

export
findCalleeTargetST : STInlineEnv s -> Nat -> UOpNode -> Ty ->
                     ST s (Maybe (Nat, FnGraph, FnInlineInfo, Maybe UOpId))
findCalleeTargetST env callerIdx nd expRet = do
  Just ct <- pure (directCall nd) | Nothing => pure Nothing
  Just ci <- pure (smLookup ct.callee env.fnByName) | Nothing => pure Nothing
  False <- pure (ci == callerIdx) | True => pure Nothing
  False <- testBitST env.fixed ci | True => pure Nothing
  Just f <- lookupST env.fnsTbl ci | Nothing => pure Nothing
  Just info <- lookupST env.infoTbl ci | Nothing => pure Nothing
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  let (width, key) = callInputs info.switchInput nd.src
  pure (if f.retTy == expRet && length root.args == width
           then Just (ci, f, info, key) else Nothing)

public export
retireOrDecST : STInlineEnv s -> Nat -> Bool -> List UOpNode -> ST s ()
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

reachableST : Nat -> STTable s FnGraph -> StrMap Nat -> STWorklist s VisitOnce -> ST s (List FnGraph)
reachableST fnCnt table names live = do
  drainVisitOnce live (\i => do
    Just fg <- lookupST table i | Nothing => pure ()
    targetsST names fg.nodes (\j => do _ <- pushWorklist live j; pure ()))
  liveVec <- newSTVec fnCnt
  forRangeST 0 fnCnt (\i => do
    True <- isVisited live i | False => pure ()
    mfg <- lookupST table i
    whenJustST mfg (\fg => do _ <- pushSTVec liveVec fg; pure ()))
  toListSTVec liveVec

public export
compactLiveFunctionsST : STInlineEnv s -> ST s UIRModule
compactLiveFunctionsST env = do
  live <- rootWorklist env env.fnCount
  fns <- reachableST env.fnCount env.fnsTbl env.fnByName live
  pure (MkUIRModule env.entryName env.sums [] fns)

-- A result rewrite may retire only its private participants. Every
-- other original body stays a root, including detached proof obligations.
export
retireDetached : Demands -> (String -> Bool) -> UIRModule -> UIRModule
retireDetached owners candidate m = runST (\s => do
  let count = length m.fns
  (table, names) <- indexFnsST {s} count m.fns
  live <- newVisitWorklist count
  forRangeST 0 count (\i => do
    Just f <- lookupST table i | Nothing => pure ()
    unlessST (candidate f.fnName && privateBoundary owners f.fnName)
             (do _ <- pushWorklist live i; pure ()))
  fs <- reachableST count table names live
  pure ({fns := fs} m))
