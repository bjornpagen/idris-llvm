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
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Demand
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
import UOp.Typed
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
  forwards <- anyListST (\nd => case directCallee nd of
    Just nm => do
      Just i <- pure (smLookup nm env.fnByName) | Nothing => pure True
      Just target <- lookupST env.fnsTbl i | Nothing => pure True
      pure (passesToUniqueParam exposed target.params nd.src)
    _ => pure False) nodes
  pure $ if forwards && (length (filter (== arg) site.src) /= 1 ||
                         any (\nd => nd.nodeId /= site.nodeId && elem arg nd.src) caller.nodes)
           then Nothing else plan
preserveFieldOwners _ _ _ _ plan = pure plan

data Expansion = Body Bool | Arm Nat RegionId PeelPlan

-- Only the discriminant may be pending. In a verified graph every other
-- non-recipe at this tail site is an already executed binding. Replacing
-- the call by the switch demands the same closure at the same point.
closesCycle : STInlineEnv s -> STTable s UOpNode -> Nat -> FnGraph -> FnGraph -> UOpNode -> SwitchInput -> ST s Bool
closesCycle env nodes ci caller cal n (ForwardTo k name) = do
  True <- pure (n.op == OpTailCall && name == caller.fnName) | False => pure False
  SilentDrops <- pure env.disposal | _ => pure False
  False <- testBitST env.retained ci | True => pure False
  Just key <- pure (nthList k n.src) | Nothing => pure False
  True <- pure (count (== key) n.src == 1) | False => pure False
  Just root <- pure (fastRootRegion caller) | Nothing => pure False
  False <- pure (any (\v => v.nodeId /= n.nodeId && directCallee v == Just cal.fnName) caller.nodes)
    | True => pure False
  allListST (\u => if u == key then pure True else do
    Just v <- lookupST nodes u | Nothing => pure (isJust (parameterAt root u))
    pure (not (floatingRecipe v))) n.src
closesCycle _ _ _ _ _ _ _ = pure False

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

-- A payload belongs to its defining graph. Only constructor evidence crosses
-- a call. In particular a worker may select a nullary arm but cannot import
-- the caller's SSA ids or assert unique ownership of a captured field.
data Value = Unknown | Atom Nat Nat | Packed Nat Nat (List Value)

record KnownArm where
  constructor DispatchAt
  site : UOpId
  operand : UOpId
  sumId : Nat
  ctorId : Nat

-- A second visit can consume only the observations just proved on this
-- snapshot. An empty list of proved calls never means "scan all calls".
data Sites = LocalCalls | Inherited (List KnownArm) (SM.SortedMap UOpId Nat)

-- Splicing can reveal further observations of the same value. Record the
-- value's tag once and discharge all reads before cleanup renumbers ids.
applyTags : Sites -> FnGraph -> (FnGraph, Bool)
applyTags LocalCalls g = (g, False)
applyTags (Inherited _ facts) g =
  let tags = SM.fromList (mapMaybe readTag g.nodes)
      live = \u => isNothing (SM.lookup u tags)
      replace = \n => maybe n (knownTag n) (SM.lookup n.nodeId tags)
  in if null tags then (g, False) else
       ({ nodes $= map replace, regions $= map (\r => retainBindings r (filter live r.stmts)) } g, True)
  where
    readTag : UOpNode -> Maybe (UOpId, Nat)
    readTag n = case (n.instr, n.src) of
      (InstTag, [v]) => map (\c => (n.nodeId, c)) (SM.lookup v facts)
      _ => Nothing

record BodyIndex (0 s : Type) where
  constructor IndexedBody
  nodes : STTable s UOpNode
  regions : STTable s RegionNode

refresh : BodyIndex s -> UOpId -> FnGraph -> ST s ()
refresh scope removed g = do
  deleteST scope.nodes removed
  forEachST g.nodes (\n => insertST scope.nodes n.nodeId n)
  forEachST g.regions (\r => insertST scope.regions r.rgnId r)

peel : STInlineEnv s -> BodyIndex s -> FnGraph -> FnGraph -> FnInlineInfo ->
       UOpNode -> Maybe KnownArm -> ST s (Maybe Expansion)
peel env scope caller cal info site known = do
  TagOf k <- pure info.switchInput | _ => pure Nothing
  Just arg <- pure (nthList k site.src) | Nothing => pure Nothing
  Just (sid, cid, fields) <- case known of
    Just arm => pure (if arg == arm.operand then Just (arm.sumId, arm.ctorId, []) else Nothing)
    Nothing => findKnownConST (S (length caller.regions)) scope.nodes scope.regions site.home arg
    | Nothing => pure Nothing
  Just root <- pure (fastRootRegion cal) | Nothing => pure Nothing
  Just sw <- pure (lookupNode root.term cal.nodes) | Nothing => pure Nothing
  InstSwitch arms fall <- pure sw.instr | _ => pure Nothing
  let r = dispatch (cast cid) arms fall
  candidate <- canPeelArmST cal r k sid cid fields (site.op == OpCall) False
  plan <- preserveFieldOwners env caller site arg candidate
  pure (map (Arm cid r) plan)

splice : BodyIndex s -> FnGraph -> FnGraph -> UOpNode -> Expansion -> ST s (Maybe Splice)
splice scope caller cal n expansion = do
  Just r <- lookupST scope.regions n.home | Nothing => pure Nothing
  let (entry, subst, joined) = case expansion of
        Body _ => (cal.root, [], length cal.regions > 1)
        Arm _ arm p => (arm, p.substitutions, length p.armRegions > 1)
  case n.instr of
    InstTailCall _ _ => spliceSubgraphCheckedST caller cal n.home entry n.src subst ReplaceExit
    InstCall _ _ => do
      Just i <- pure (findStmtIdx n.nodeId r.stmts) | Nothing => pure Nothing
      ifST joined (spliceCallWithJoinST caller cal n.home i n.src entry subst)
                  (spliceSubgraphCheckedST caller cal n.home entry n.src subst (BindAt i n.nodeId n.ty))
    _ => pure Nothing

-- A recursive edge can reappear after cleanup. Distinguish each known
-- constructor arm from a complete body, independently of renumbered SSA ids.
Action : Type
Action = (Nat, Maybe Nat)

-- A leaf removes a direct call without adding one. It can reappear when
-- inlining another case block exposes an independent call to the same leaf.
data Progress = Stable | FewerCalls | Expanded

record Sweep (0 s : Type) where
  constructor Scanning
  scope : BodyIndex s
  current : STRef s FnGraph
  prior : SM.SortedMap Action ()
  history : STRef s (SM.SortedMap Action ())
  changed : STRef s Progress

visit : STInlineEnv s -> Nat -> Sweep s -> Maybe KnownArm -> UOpId -> ST s ()
visit env owner sweep arm u = do
  Just n <- lookupST sweep.scope.nodes u | Nothing => pure ()
  True <- pure (isCallNode n) | False => pure ()
  caller <- readSTRef sweep.current
  let tail = n.op == OpTailCall
  Just (ci, cal) <- findCalleeTargetST env owner n n.op (if tail then caller.retTy else n.ty)
    | Nothing => pure ()
  Just info <- lookupST env.infoTbl ci | Nothing => pure ()
  count <- lookupOrST env.callCountTbl ci 0
  Just choice <- case arm of
    Just _ => peel env sweep.scope caller cal info n arm
    Nothing => case wholeBody info cal count tail of
      Just w => pure (Just w)
      Nothing => ifST !(closesCycle env sweep.scope.nodes ci caller cal n info.switchInput)
                      (pure (Just (Body False))) (peel env sweep.scope caller cal info n Nothing)
    | Nothing => pure ()
  let label : Action
      label = (ci, case choice of Body _ => Nothing; Arm c _ _ => Just c)
      leaf = case choice of
        Body _ => info.isLeafTiny1Rgn || info.isLeafTinySwitch
        Arm _ _ _ => False
  -- Every sibling in the snapshot sees the same history. Only a descendant
  -- exposed by this expansion can re-enter the action on a later sweep.
  whenST (leaf || isNothing (SM.lookup label sweep.prior)) (do
    Just edit <- splice sweep.scope caller cal n choice | Nothing => pure ()
    let retire = case choice of Body unique => unique; Arm _ _ _ => False
        out = {nodes := edit.kept ++ edit.added, regions := edit.blocks} caller
    retireOrDecST env ci retire edit.added
    -- Once the cycle closes, do not copy the same switch into its
    -- non-recursive entry. Its call count and graph remain authoritative.
    case (info.switchInput, choice) of
      (ForwardTo _ _, Body False) => deleteST env.infoTbl ci
      _ => pure ()
    modifySTRef env.statsRef (\a => case choice of
      Arm _ _ _ => { armsPeeled $= S } a
      Body _ => if tail then { tailCallsInlined $= S } a else { callsInlined $= S } a)
    ifST leaf
      (modifySTRef sweep.changed (\p => case p of Stable => FewerCalls; _ => p))
      (modifySTRef sweep.history (SM.insert label ()) >> writeSTRef sweep.changed Expanded)
    writeSTRef sweep.current out
    refresh sweep.scope u out)

-- Process every site in the snapshot, even when an earlier splice moves
-- it to a join. Only a new action can expose another set of sites.
sweepCaller : STInlineEnv s -> Nat -> STRef s (SM.SortedMap Action ()) -> Sites -> ST s Progress
sweepCaller env i history sites = do
  Just f <- lookupST env.fnsTbl i | Nothing => pure Stable
  True <- pure (case sites of LocalCalls => any isCallNode f.nodes; _ => True) | False => pure Stable
  ns <- loadNodeTblST f.nodes
  rs <- loadRgnTblST f.regions
  prior <- readSTRef history
  current <- newSTRef f
  changed <- newSTRef Stable
  let sweep = Scanning (IndexedBody ns rs) current prior history changed
  case sites of
    LocalCalls => forEachST f.regions (\r => do
      forEachST r.stmts (visit env i sweep Nothing)
      visit env i sweep Nothing r.term)
    Inherited atoms _ => forEachST atoms (\a => visit env i sweep (Just a) a.site)
  progress <- readSTRef changed
  (body, tagged) <- map (applyTags sites) (readSTRef current)
  ifST (case progress of Stable => tagged; _ => True) (do
    subCallCountsST env body.nodes
    (clean, m, j) <- cleanupAfterInlineST env body
    addCallCountsST env clean.nodes
    insertST env.fnsTbl i clean
    info <- classifyFnST clean
    insertST env.infoTbl i info
    modifySTRef env.statsRef (\a => { memosInlined $= (+ m), joinsSimplified $= (+ j) } a)
    pure progress) (pure Stable)

-- Memoize only data constructors and their projections. Unknown operands
-- leave the corresponding fields opaque. A function's SSA graph bounds any
-- projection path, independent of the depth of a runtime value.
resolve : STTable s UOpNode -> STTable s Value -> Nat -> UOpId -> ST s Value
resolve _ _ Z _ = pure Unknown
resolve ns vs (S depth) u = do
  Nothing <- lookupST vs u | Just v => pure v
  Just n <- lookupST ns u | Nothing => pure Unknown
  let child = resolve ns vs depth
  v <- case (matchConOrAtom n, n.instr, n.src) of
    (Just (s, c), InstConst _, []) => pure (Atom s c)
    (Just (s, c), _, xs) => map (Packed s c) (mapListST child xs)
    (_, InstField s c k, [p]) => do
      Packed a b xs <- child p | _ => pure Unknown
      pure (if s == a && c == b then fromMaybe Unknown (nthList k xs) else Unknown)
    _ => pure Unknown
  insertST vs u v
  pure v

-- Inlining exposes the actual environment of a recursive consumer. A
-- single outside edge establishes its initial values. The induction step
-- keeps precisely the formals preserved by every self edge, including
-- ordinary non-tail recursion. A changed slot is unknown from the outset.
inherit : FnGraph -> List Value -> STTable s Value -> ST s ()
inherit g args vs = do
  Just root <- pure (fastRootRegion g) | Nothing => pure ()
  forEachST (zip root.params args) (\(u, v) => insertST vs u v)
  forEachST (mapMaybe selfArgs g.nodes) (\xs =>
    forEachST (zip root.params xs) (\(u, x) => unlessST (u == x) (deleteST vs u)))
  where
    selfArgs : UOpNode -> Maybe (List UOpId)
    selfArgs n = case directCallee n of
      Just name => if name == g.fnName then Just n.src else Nothing
      _ => Nothing

-- Walk callers first over a frozen graph. A missing input (including a
-- backedge in a mutual component) conveys no information. Compute all
-- evidence before the first splice can change a call or renumber a node.
supplies : STInlineEnv s -> List (List Nat) -> ST s (List (Nat, Sites))
supplies env components = do
  fs <- toListST env.fnsTbl
  let d = observeCalls (MkUIRModule env.entryName env.sums (map snd fs))
  inputs <- newSTTable env.fnCount
  work <- newSTRef (the (List (Nat, Sites)) [])
  forEachST (reverse components) (\group => forEachST group (\i => do
    Just g <- lookupST env.fnsTbl i | Nothing => pure ()
    incoming <- lookupST inputs i
    whenST (isJust incoming || any (isJust . matchConOrAtom) g.nodes) (do
      ns <- loadNodeTblST g.nodes
      vs <- newSTTable (definitionCapacity g)
      whenJustST incoming (\args => inherit g args vs)
      atoms <- newSTRef (the (List KnownArm) [])
      tags <- newSTRef (the (SM.SortedMap UOpId Nat) SM.empty)
      let value = resolve ns vs (S (length g.nodes))
          observe : UOpId -> ST s ()
          observe u = do
            v <- value u
            case v of
              Unknown => pure ()
              Atom _ c => modifySTRef tags (SM.insert u c)
              Packed _ c _ => modifySTRef tags (SM.insert u c)
      forEachST g.regions (\r => forEachST (r.stmts ++ [r.term]) (\id => do
        Just n <- lookupST ns id | Nothing => pure ()
        whenST (n.op == OpTag) (forEachST n.src observe)
        Just name <- pure (directCallee n) | _ => pure ()
        True <- pure (name /= g.fnName) | False => pure ()
        Just j <- pure (smLookup name env.fnByName) | Nothing => pure ()
        whenST (externalCalls d name == 1 && privateBoundary d name) (do
          pinned <- testBitST env.retained j
          unlessST pinned (do
            args <- mapListST value n.src
            whenST (any known args) (insertST inputs j args)))
        Just info <- lookupST env.infoTbl j | Nothing => pure ()
        TagOf k <- pure info.switchInput | _ => pure ()
        Just u <- pure (nthList k n.src) | Nothing => pure ()
        a <- lookupST ns u
        False <- pure (maybe False literal a) | True => pure ()
        Atom sid cid <- value u | _ => pure ()
        modifySTRef tags (SM.insert u cid)
        modifySTRef atoms (DispatchAt n.nodeId u sid cid ::)))
      found <- readSTRef atoms
      -- A selected arm may read another argument that was only forwarded
      -- at the original site. Carry all invariant formals into that splice.
      unlessST (null found) (do
        Just root <- pure (fastRootRegion g) | Nothing => pure ()
        forEachST root.params observe)
      folded <- readSTRef tags
      unlessST (null found && null folded)
        (modifySTRef work ((i, Inherited (reverse found) folded) ::)))))
  readSTRef work
  where
    literal : UOpNode -> Bool
    literal n = case n.instr of InstConst (CAtom _ _) => True; _ => False

    known : Value -> Bool
    known Unknown = False
    known _ = True

runInlinePeelST : STInlineEnv s -> List (List Nat) -> ST s ()
runInlinePeelST env components = do
  -- During one caller's expansion every other body is fixed or retired.
  -- Each has at most one root switch and one complete-body action. Each
  -- expanding sweep consumes at least one distinct action. Between them
  -- each leaf-only sweep strictly decreases the current number of calls.
  let width = foldl (\n, (_, ctors) => max n (length ctors)) 0 env.sums
      actions = env.fnCount * S width
  forEachST components (\component => forEachST component (\i => do
    history <- newSTRef (the (SM.SortedMap Action ()) SM.empty)
    whileFuelST (S actions) (do
      Just g <- lookupST env.fnsTbl i | Nothing => pure False
      expand history i g.nodes)))
  pending <- supplies env components
  forEachST pending (\(i, atoms) => do
    history <- newSTRef (the (SM.SortedMap Action ()) SM.empty)
    _ <- sweepCaller env i history atoms
    pure ())
  where
    expand : STRef s (SM.SortedMap Action ()) -> Nat -> List UOpNode -> ST s Bool
    expand _ _ [] = pure False
    expand history i (_ :: rest) = do
      case !(sweepCaller env i history LocalCalls) of
        Stable => pure False
        Expanded => pure True
        FewerCalls => expand history i rest

||| A constructor plan is required even for a module with no eligible sites.
export
inlineModuleWithStats : ConstructorPlan -> (UIRModule, InlineStats)
inlineModuleWithStats plan = runST (\s => do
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
    let g5 = if c2 || j > 0 || c3 || c4 then conservativeDce g4 else g4
    modifySTRef j0Ref (+ j)
    _ <- pushSTVec initFnsVec g5; pure ())
  initFns <- toListSTVec initFnsVec
  j0      <- readSTRef j0Ref
  (env, components) <- buildInitialEnvST (plannedDrops plan) ({ fns := initFns } mod0) sumTbl
               ({ joinsSimplified := j0 } (constructorStats plan)) (originalCount plan) (fixedFunctions plan)
  runInlinePeelST env components
  mod2 <- compactLiveFunctionsST env
  finalVec  <- newSTVec (length mod2.fns)
  mFinalRef <- newSTRef (the Nat 0)
  forEachST mod2.fns (\fg => do
    (fg1, m1) <- inlineNonEscapingMemosST env.disposal fg
    let fg2 = if m1 > 0 then conservativeDce fg1 else fg1
    modifySTRef mFinalRef (+ m1)
    _ <- pushSTVec finalVec fg2; pure ())
  fnsFinal <- toListSTVec finalVec
  mFinal   <- readSTRef mFinalRef
  st0      <- readSTRef env.statsRef
  pure ({ fns := fnsFinal } mod2, { memosInlined $= (+ mFinal) } st0))
