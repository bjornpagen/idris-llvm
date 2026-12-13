-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural inlining and arm peeling over the selected constructor
||| workers. Function names and signatures are fixed throughout this stage.
module UOp.Pass.Inline

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Op
import public UOp.Pass.InlineUtil
import public UOp.Pass.InlineGraph
import public UOp.Pass.InlineScore
import public UOp.Pass.InlineFold
import public UOp.Pass.InlineSwitch
import public UOp.Pass.InlineJoin
import public UOp.Pass.InlineMemo
import public UOp.Pass.InlineCaf
import public UOp.Pass.InlineEnv
import public UOp.Pass.InlineSpec
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- A retained constructor keeps its fields shared. Substituting a field
-- into a remaining unique call would hide the parent from ownership analysis.
preserveFieldOwners : STInlineEnv s -> FnGraph -> UOpNode -> UOpId ->
                      Maybe PeelPlan -> ST s (Maybe PeelPlan)
preserveFieldOwners env caller site arg plan@(Just (MkPeelPlan fields@(_ :: _) nodes _)) = do
  let exposed : Ty -> UOpId -> Bool
      exposed (TSum _) u = any ((== u) . fst) fields
      exposed _ _ = False
  forwards <- anyListST (\nd => case nd.arg of
    ArgCall _ nm => do
      Just i <- pure (smLookup nm env.fnByName) | Nothing => pure True
      Just target <- lookupST env.fnsTbl i | Nothing => pure True
      pure (passesToUniqueParam exposed target.params nd.src)
    _ => pure False) nodes
  pure $ if forwards && (length (filter (== arg) site.src) /= 1 ||
                         any (\nd => nd.nodeId /= site.nodeId && elem arg nd.src) caller.nodes)
           then Nothing else plan
preserveFieldOwners _ _ _ _ plan = pure plan

data Expansion = Body Bool | Arm Nat RegionId PeelPlan

-- Only an unshared complete body may retire its original function.
wholeBody : FnInlineInfo -> FnGraph -> Nat -> Bool -> Maybe Expansion
wholeBody info cal count tail =
  if tail then
    let single = count == 1 && not info.hasSingleUseBlock in
    if single || info.isLeafTiny1Rgn || info.isLeafTinySwitch || info.isTinyLam1Rgn
      then Just (Body single) else Nothing
  else
    let stmts = maybe 0 (\r => length r.stmts) (fastRootRegion cal)
        single = count == 1 && (info.isSingleUse1Rgn || info.isSingleUseSwitch)
        leaf = info.isLeafTiny1Rgn && (stmts <= 16 || count <= 16)
        branches = info.isLeafTinySwitch && info.hasExitVal &&
                   (info.hasMemoForce || count <= 16 || length cal.nodes <= 32)
    in if single || leaf || branches || info.isTinyDelay then Just (Body single) else Nothing

record BodyIndex (0 s : Type) where
  constructor IndexedBody
  nodes : STTable s UOpNode
  regions : STTable s RegionNode

refresh : BodyIndex s -> FnGraph -> ST s ()
refresh scope g = do
  -- Splicing preserves every old id, including tombstones for removed sites.
  forEachST g.nodes (\n => insertST scope.nodes n.nodeId n)
  forEachST g.regions (\r => insertST scope.regions r.rgnId r)

peel : STInlineEnv s -> BodyIndex s -> FnGraph -> FnGraph -> FnInlineInfo ->
       UOpNode -> ST s (Maybe Expansion)
peel env scope caller cal info site = do
  Just k <- pure info.switchParamIdx | Nothing => pure Nothing
  Just arg <- pure (nthList k site.src) | Nothing => pure Nothing
  Just (sid, cid, fields) <- findKnownConST (S (length caller.regions)) scope.nodes scope.regions site.home arg
    | Nothing => pure Nothing
  Just root <- pure (fastRootRegion cal) | Nothing => pure Nothing
  Just sw <- pure (lookupNode root.term cal.nodes) | Nothing => pure Nothing
  let r = switchArmFor sw (cast cid)
  candidate <- canPeelArmST cal r k sid cid fields (site.op == OpCall) False
  plan <- preserveFieldOwners env caller site arg candidate
  pure (map (Arm cid r) plan)

splice : BodyIndex s -> FnGraph -> FnGraph -> UOpNode -> Expansion -> ST s (Maybe FnGraph)
splice scope caller cal n expansion = do
  Just r <- lookupST scope.regions n.home | Nothing => pure Nothing
  let (entry, subst, joined) = case expansion of
        Body _ => (cal.root, [], length cal.regions > 1 && not (any (\u => u.op == OpMemoDelay) cal.nodes))
        Arm _ arm p => (arm, p.substitutions, length p.armRegions > 1)
  case n.instr of
    InstTailCall _ _ => spliceSubgraphCheckedST caller cal n.home entry n.src subst False 0 True
    InstCall _ _ => do
      Just i <- pure (findStmtIdx n.nodeId r.stmts) | Nothing => pure Nothing
      ifST joined (spliceCallWithJoinST caller cal n.home i n.src entry subst)
                  (spliceSubgraphCheckedST caller cal n.home entry n.src subst True i True)
    _ => pure Nothing

-- A recursive edge can reappear after cleanup. Distinguish each known
-- constructor arm from a complete body, independently of renumbered SSA ids.
Action : Type
Action = (Nat, Maybe Nat)

record Sweep (0 s : Type) where
  constructor Scanning
  scope : BodyIndex s
  current : STRef s FnGraph
  prior : SM.SortedMap Action ()
  history : STRef s (SM.SortedMap Action ())
  changed : STRef s Bool

visit : STInlineEnv s -> Nat -> Sweep s -> UOpId -> ST s ()
visit env owner sweep u = do
  Just n <- lookupST sweep.scope.nodes u | Nothing => pure ()
  True <- pure (isCallNode n) | False => pure ()
  caller <- readSTRef sweep.current
  let tail = n.op == OpTailCall
  Just (ci, cal) <- findCalleeTargetST env owner n n.op (if tail then caller.retTy else n.ty)
    | Nothing => pure ()
  Just info <- lookupST env.infoTbl ci | Nothing => pure ()
  count <- lookupOrST env.callCountTbl ci 0
  Just choice <- case wholeBody info cal count tail of
    Just w => pure (Just w)
    Nothing => peel env sweep.scope caller cal info n
    | Nothing => pure ()
  let label : Action
      label = (ci, case choice of Body _ => Nothing; Arm c _ _ => Just c)
  -- All original sites may share a decision. On newly exposed edges only
  -- the first instance can expand, even if peeling duplicated the edge.
  known <- ifST (null sweep.prior) (pure sweep.prior) (readSTRef sweep.history)
  unlessST (isJust (SM.lookup label known)) (do
    Just out <- splice sweep.scope caller cal n choice | Nothing => pure ()
    let retire = case choice of Body unique => unique; Arm _ _ _ => False
    retireOrDecST env ci retire (drop (length caller.nodes) out.nodes)
    modifySTRef env.statsRef (\a => case choice of
      Arm _ _ _ => { armsPeeled $= S } a
      Body _ => if tail then { tailCallsInlined $= S } a else { callsInlined $= S } a)
    modifySTRef sweep.history (SM.insert label ())
    writeSTRef sweep.changed True
    writeSTRef sweep.current out
    refresh sweep.scope out)

-- Process every site in the snapshot, even when an earlier splice moves
-- it to a join. Only a new action can expose another set of sites.
sweepCaller : TypeEnv -> STInlineEnv s -> Nat -> STRef s (SM.SortedMap Action ()) -> ST s Bool
sweepCaller tenv env i history = do
  Just f <- lookupST env.fnsTbl i | Nothing => pure False
  True <- pure (any isCallNode f.nodes) | False => pure False
  ns <- loadNodeTblST f.nodes
  rs <- loadRgnTblST f.regions
  prior <- readSTRef history
  current <- newSTRef f
  changed <- newSTRef False
  let sweep = Scanning (IndexedBody ns rs) current prior history changed
  forEachST f.regions (\r => do
    forEachST r.stmts (visit env i sweep)
    visit env i sweep r.term)
  progress <- readSTRef changed
  ifST (not progress) (pure False) (do
    body <- readSTRef current
    subCallCountsST env body.nodes
    (clean, m, j) <- cleanupAfterInlineST tenv env.sumTbl body
    addCallCountsST env clean.nodes
    insertST env.fnsTbl i clean
    info <- classifyFnST clean
    insertST env.infoTbl i info
    modifySTRef env.statsRef (\a => { memosInlined $= (+ m), joinsSimplified $= (+ j) } a)
    pure True)

-- Include calls in nested regions and entry points. The tail planner's
-- restricted edge relation would omit some consumers here.
runInlinePeelST : TypeEnv -> STInlineEnv s -> ST s ()
runInlinePeelST tenv env = do
  edges <- newSTIdTable env.fnCount (the (List Nat) [])
  forRangeST 0 env.fnCount (\i => do
    Just f <- lookupST env.fnsTbl i | Nothing => pure ()
    forEachST f.nodes (\n => case n.arg of
      ArgCall _ name => whenJustST (smLookup name env.fnByName) (\j => modifyIdTable edges i (j ::))
      _ => pure ()))
  components <- strongComponentsST edges
  -- During one caller's expansion every other body is fixed or retired.
  -- Each has at most one root switch and one complete-body action. Each
  -- successful sweep consumes at least one distinct action. The last
  -- sweep observes stability, without allocating the Cartesian product.
  let width = foldl (\n, (_, ctors) => max n (length ctors)) 0 env.sums
      actions = env.fnCount * S width
  forEachST components (\component => forEachST component (\i => do
    history <- newSTRef (the (SM.SortedMap Action ()) SM.empty)
    whileFuelST (S actions) (sweepCaller tenv env i history)))

||| A constructor plan is required even for a module with no eligible sites.
export
inlineModuleWithStats : TypeEnv -> ConstructorPlan -> (UIRModule, InlineStats)
inlineModuleWithStats tenv plan = runST (\s => do
  let mod0 = plannedConstructors plan
  sumTbl     <- buildSumCtorsTblST {s} mod0.sums
  initFnsVec <- newSTVec (length mod0.fns)
  j0Ref      <- newSTRef (the Nat 0)
  forEachST mod0.fns (\fg => do
    let g1 = normalizeDenseIds fg
    (g2, c2)  <- foldLocalConFieldsST sumTbl g1
    (g3, j)   <- simplifyJoinsST g2
    (g3b, c3) <- ifConvertPureSwitchesST g3
    (g4, c4)  <- collapseBoolSwitchesST g3b
    let g5 = if c2 || j > 0 || c3 || c4 then conservativeDce tenv g4 else g4
    modifySTRef j0Ref (+ j)
    _ <- pushSTVec initFnsVec g5; pure ())
  initFns <- toListSTVec initFnsVec
  j0      <- readSTRef j0Ref
  env     <- buildInitialEnvST ({ fns := initFns } mod0) sumTbl
               ({ joinsSimplified := j0 } (constructorStats plan)) (fixedFunctions plan)
  runInlinePeelST tenv env
  mod2 <- compactLiveFunctionsST env
  finalVec  <- newSTVec (length mod2.fns)
  mFinalRef <- newSTRef (the Nat 0)
  forEachST mod2.fns (\fg => do
    (fg1, m1) <- inlineNonEscapingMemosST fg
    let fg2 = if m1 > 0 then conservativeDce tenv fg1 else fg1
    modifySTRef mFinalRef (+ m1)
    _ <- pushSTVec finalVec fg2; pure ())
  fnsFinal <- toListSTVec finalVec
  mFinal   <- readSTRef mFinalRef
  st0      <- readSTRef env.statsRef
  pure ({ fns := fnsFinal } mod2, { memosInlined $= (+ mFinal) } st0))
