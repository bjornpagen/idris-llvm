-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared tail-pass primitives in flat O(1) `Linear.ST` (`STTables`):
||| `STFnArena` mutable graph builder, region predicates, canonical
||| tail-call demotion, iterative Tarjan call-graph SCCs over sparse
||| adjacency lists, and state-loop wrapping.
module UOp.Pass.Tail.Loop

import Data.List
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Literal
import UOp.Types
import public UOp.Pass.Graph
import UOp.Pass.Graph
import public UOp.Pass.STTables

%hide Prelude.(>>)
%default total

-- Mutable O(1) FnGraph editor (`STFnArena`)

public export
record STFnArena (0 s : Type) where
  constructor MkSTFnArena
  fnId      : FnId
  fnName    : String
  retTy     : Ty
  rootRef   : STRef s RegionId
  nodeMap   : STMap UOpId s UOpNode
  argMap    : STMap UOpId s BlockArg
  nodeOrder : STVec s UOpId
  rgnMap    : STMap RegionId s RegionNode
  rgnOrder  : STVec s RegionId
  nextNode  : STRef s (Bound Definitions)
  nextRgn   : STRef s (Bound Regions)

public export
newEmptyFnArenaST : FnId -> String -> Ty -> ST s (STFnArena s)
newEmptyFnArenaST fn name rTy = do
  let (root, nextRgn) = allot emptyBound
  MkSTFnArena fn name rTy <$> newSTRef root
    <*> newSTNatMap (the (Bound Definitions) emptyBound)
    <*> newSTNatMap (the (Bound Definitions) emptyBound)
    <*> newSTVec 4 <*> newSTNatMap nextRgn
    <*> newSTVec 4 <*> newSTRef emptyBound <*> newSTRef nextRgn

public export
loadFnArenaST : FnGraph -> ST s (STFnArena s)
loadFnArenaST fg = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  aMap <- argumentTableST nCap fg.regions
  rtRef <- newSTRef fg.root
  nMap <- newSTNatMap nCap
  nOrd <- newSTVec (max 4 (length fg.nodes))
  rMap <- newSTNatMap rCap
  rOrd <- newSTVec (max 4 (length fg.regions))
  nxtN <- newSTRef nCap
  nxtR <- newSTRef rCap
  forEachST fg.nodes (\nd => insertST nMap nd.nodeId nd >> ignore (pushSTVec nOrd nd.nodeId))
  forEachST fg.regions (\rn => insertST rMap rn.rgnId rn >> ignore (pushSTVec rOrd rn.rgnId))
  pure (MkSTFnArena fg.fnId fg.fnName fg.retTy rtRef nMap aMap nOrd rMap rOrd nxtN nxtR)

public export
appendCheckedNodeST : {0 r : OpRole} -> STFnArena s -> CheckedNode r -> ST s UOpId
appendCheckedNodeST arena cn = do
  let nd = cn.node
  insertST arena.nodeMap nd.nodeId nd
  ignore (pushSTVec arena.nodeOrder nd.nodeId)
  pure nd.nodeId

public export
freshArgST : STFnArena s -> Ty -> OwnershipMode -> ST s BlockArg
freshArgST arena ty mode = (\u => MkBlockArg u ty mode) <$> allotST arena.nextNode

public export
appendFreshPureST : STFnArena s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                    {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
                    {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
appendFreshPureST arena ty home srcs ins {ok} = do
  nid <- allotST arena.nextNode
  appendCheckedNodeST arena (mkPureNode nid ty home srcs ins {ok})

public export
appendFreshStmtST : STFnArena s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                    {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
                    {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
appendFreshStmtST arena ty home srcs ins {ok} = do
  nid <- allotST arena.nextNode
  appendCheckedNodeST arena (mkStmtNode nid ty home srcs ins {ok})

public export
appendFreshTermST : STFnArena s -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                    {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                    {auto 0 arity : Fits ins xs} -> ST s UOpId
appendFreshTermST arena home srcs ins {ok} = do
  nid <- allotST arena.nextNode
  appendCheckedNodeST arena (mkTermNode nid home srcs ins {ok})

public export
lookupNodeST : STFnArena s -> UOpId -> ST s (Maybe UOpNode)
lookupNodeST arena = lookupST arena.nodeMap

public export
lookupRegionST : STFnArena s -> RegionId -> ST s (Maybe RegionNode)
lookupRegionST arena = lookupST arena.rgnMap

public export
putNodeST : STFnArena s -> UOpNode -> ST s ()
putNodeST arena nd = do
  has <- containsST arena.nodeMap nd.nodeId
  insertST arena.nodeMap nd.nodeId nd
  unlessST has $ ignore (pushSTVec arena.nodeOrder nd.nodeId) >> modifySTRef arena.nextNode (`widen` nd.nodeId)

unbindArgsST : STFnArena s -> RegionNode -> ST s ()
unbindArgsST arena rn = forEachST rn.args (deleteST arena.argMap . argId)

public export
putRegionST : STFnArena s -> RegionNode -> ST s ()
putRegionST arena rn = do
  case !(lookupRegionST arena rn.rgnId) of
    Just old => unbindArgsST arena old
    Nothing => ignore (pushSTVec arena.rgnOrder rn.rgnId) >> modifySTRef arena.nextRgn (`widen` rn.rgnId)
  insertST arena.rgnMap rn.rgnId rn
  forEachST rn.args (\a => insertST arena.argMap a.argId a >> modifySTRef arena.nextNode (`widen` a.argId))

public export
deleteNodeST : STFnArena s -> UOpId -> ST s ()
deleteNodeST arena = deleteST arena.nodeMap

public export
deleteRegionST : STFnArena s -> RegionId -> ST s ()
deleteRegionST arena rid = whenJustST !(lookupRegionST arena rid) (unbindArgsST arena) >> deleteST arena.rgnMap rid

survivors : STVec s (Id space) -> STMap (Id space) s a -> ST s (List a)
survivors order entries = go !(lenSTVec order) []
  where
    go : Nat -> List a -> ST s (List a)
    go Z acc = pure acc
    go (S i) acc = case !(readSTVec order i) of
      Nothing => go i acc
      Just u => case !(lookupST entries u) of
        Nothing => go i acc
        Just x => go i (x :: acc)

public export
freezeFnArenaST : STFnArena s -> ST s FnGraph
freezeFnArenaST arena =
  MkFnGraph arena.fnId arena.fnName arena.retTy <$> readSTRef arena.rootRef
    <*> survivors arena.nodeOrder arena.nodeMap <*> survivors arena.rgnOrder arena.rgnMap

public export
compactFnArenaST : STFnArena s -> STSet UOpId s -> ST s FnGraph
compactFnArenaST arena removedBS = do
  fg <- freezeFnArenaST arena
  let kept = \u => map not (testBitST removedBS u)
  nodes <- filterListST (kept . (.nodeId)) fg.nodes
  regions <- mapListST (\rn => retainBindings rn <$> filterListST kept rn.stmts) fg.regions
  pure (normalizeDenseIds ({ nodes := nodes, regions := regions } fg))

-- Canonical tail-call demotion (`InstTailCall fn` -> `InstCall fn` + `InstReturn`).
-- Single source of truth replacing duplicate demoters across Borrow, Perceus, Tail, FrameCycles.
export
demoteTailCallST : STFnArena s -> RegionId -> UOpId -> FnId -> Maybe Loc -> Ty -> List UOpId -> ST s UOpId
demoteTailCallST arena rid termId callee place retTy args = do
  callId <- appendFreshStmtST arena retTy rid args (InstCall callee place) {result = Refl}
  whenJustST !(lookupRegionST arena rid) (\rn => putRegionST arena ({ stmts := rn.stmts ++ [callId] } rn))
  putNodeST arena (mkTermNode termId rid [callId] InstReturn).node
  pure callId

-- Region predicates

||| The regions whose return leaves the function.
||| Orphaned non-value regions without a parent return False (fail closed).
public export
computeFnRetRgnsST : STMap RegionId s RegionNode -> List RegionNode -> Bound Regions -> ST s (STSet RegionId s)
computeFnRetRgnsST rgnMap rgns rCap =
  regionsWhereST (\outer, r => not (isValueSubRgnKind r.kind) && case r.parent of
    Nothing => r.kind == RgnFnBody
    Just _ => fromMaybe False outer) rgnMap rgns rCap

export
leavesFnST : FnGraph -> ST s (RegionId -> ST s Bool)
leavesFnST fg =
  ifST (not (anyList (isValueSubRgnKind . (.kind)) fg.regions)) (pure (const (pure True))) $ do
    regions <- loadRgnTblST fg.regions
    testBitST <$> computeFnRetRgnsST regions fg.regions (regionCapacity fg)

public export
computeInLoopRgnsST : STMap RegionId s RegionNode -> List RegionNode -> Bound Regions -> ST s (STSet RegionId s)
computeInLoopRgnsST = regionsWhereST (\outer, r => r.kind == RgnLoop || fromMaybe False outer)

public export
computeDescRgnsST : STMap RegionId s RegionNode -> List RegionNode -> Bound Regions -> RegionId -> ST s (STSet RegionId s)
computeDescRgnsST rgnMap rgns rCap anc =
  regionsWhereST (\outer, r => r.rgnId == anc || fromMaybe False outer) rgnMap rgns rCap

public export
countNodeUsesTableST : Bound Definitions -> List UOpNode -> ST s (STIdTable UOpId s Nat)
countNodeUsesTableST nCap nodes = do
  tbl <- newSTIdTable nCap (the Nat 0)
  forEachST nodes (\nd => forEachST nd.src (\u => modifyIdTable tbl u S))
  pure tbl

public export
hasLoopBlockingOps : FnGraph -> Bool
hasLoopBlockingOps fg =
  anyList (\r => r.kind == RgnLoop) fg.regions || anyList (\nd => nd.op == OpHole) fg.nodes

-- State-loop wrapping shared by TRMC & AccumLoop

public export
record StateLoopInfo where
  constructor MkStateLoopInfo
  newRootR    : RegionId
  loopR       : RegionId
  initStateId : UOpId
  loopStateId : UOpId
  entryArity  : Nat

public export
data LoopSeed = Destination Ty | IdentityValue ConstVal OwnershipMode

public export
enterLoopST : STFnArena s -> RegionId -> RegionNode -> List UOpId -> List (BlockArg, UOpId) -> ST s ()
enterLoopST arena root body initial state = do
  args <- mapListST (\a => (\u => { argId := u } a) <$> allotST arena.nextNode) body.args
  jump <- appendFreshTermST arena root (map snd state ++ map argId args) (InstJump body.rgnId)
  putRegionST arena (MkRegionNode root Nothing RgnFnBody args [(length initial, body.rgnId)] initial jump)
  putRegionST arena ({ parent := Just root, kind := RgnLoop, args := map fst state ++ body.args } body)
  writeSTRef arena.rootRef root

public export
wrapFnBodyInStateLoopST : STFnArena s -> RegionNode -> LoopSeed -> ST s StateLoopInfo
wrapFnBodyInStateLoopST arena body seed = do
  newRootR <- allotST arena.nextRgn
  (initStateId, stateTy, stateMode, initial) <- case seed of
    Destination result => do
      let hole = THolePtr result
      u <- appendFreshStmtST arena hole newRootR [] (InstHole HoleRoot)
      pure (u, hole, Owned, [u])
    IdentityValue k mode => do
      u <- appendFreshPureST arena (constTy k) newRootR [] (InstConst k)
      pure (u, constTy k, mode, [])
  state <- freshArgST arena stateTy stateMode
  enterLoopST arena newRootR body initial [(state, initStateId)]
  pure (MkStateLoopInfo newRootR body.rgnId initStateId state.argId (length body.args))

public export
rewriteTermToJumpST : STFnArena s -> UOpId -> UOpId -> List UOpId -> RegionId -> ST s ()
rewriteTermToJumpST arena termId stateVal args loopR =
  whenJustST !(lookupNodeST arena termId) (\tn =>
    putNodeST arena (mkTermNode termId tn.home (stateVal :: args) (InstJump loopR)).node)

public export
rewriteStateLoopExitsST : STFnArena s -> STSet RegionId s -> StateLoopInfo ->
                          (RegionId -> ST s Bool) -> List UOpId ->
                          (RegionId -> UOpId -> Bool -> ST s UOpId) -> ST s ()
rewriteStateLoopExitsST arena fnRetBS lp skipRgn crashDrops finishVal = do
  rLen <- lenSTVec arena.rgnOrder
  forRangeST 0 rLen (\i => whenJustST !(readSTVec arena.rgnOrder i) (\rid => do
    skip <- ifST (rid == lp.newRootR) (pure True) $
              ifST !(skipRgn rid) (pure True) (map not (testBitST fnRetBS rid))
    unlessST skip $ whenJustST !(lookupRegionST arena rid) (\rn =>
      whenJustST !(lookupNodeST arena rn.term) (\tc => case (tc.instr, tc.src) of
        (InstReturn, [v]) => do
          resId <- finishVal rid v False
          putNodeST arena (mkTermNode tc.nodeId tc.home [resId] InstReturn).node
        (InstTailCall fn place, tcSrc) =>
          ifST (fn == arena.fnId && length tcSrc == lp.entryArity)
            (rewriteTermToJumpST arena rn.term lp.loopStateId tcSrc lp.loopR)
            (do callId <- appendFreshStmtST arena arena.retTy rid tcSrc (InstCall fn place) {result = Refl}
                whenJustST !(lookupRegionST arena rid) (\rn1 => putRegionST arena ({ stmts := rn1.stmts ++ [callId] } rn1))
                resId <- finishVal rid callId True
                putNodeST arena (mkTermNode rn.term rid [resId] InstReturn).node)
        -- Only ownership introduced by this loop is new at an aborting exit.
        -- An open destination has no value to drop and ends with the crash.
        (InstCrash _ _, _) => unlessST (null crashDrops) $ do
          drops <- mapListST (\v => appendFreshStmtST arena TUnit rid [v] (InstDrop DropFull)) crashDrops
          putRegionST arena ({stmts $= (++ drops)} rn)
        _ => pure ()))))

-- Interprocedural call-graph & iterative Tarjan SCC in Linear.ST

public export
record STCallGraph (0 s : Type) where
  constructor MkSTCallGraph
  end           : Bound Functions
  tailTransfers : Nat
  ntTbl         : STIdTable FnId s (List FnId)
  sccs          : List (List FnId)

data LastEdge = NoEdge | TailFrom FnId | NonTailFrom FnId

||| Until suspensions are closed, a force calls the body of every delay of its
||| type. One caller above the functions stands for the bodies of each type.
delayedBodies : UIRModule -> (List (Ty, FnId), Bound Functions)
delayedBodies m = foldl (\acc, fg => foldl add acc fg.nodes) ([], m.nextFn) m.fns
  where
    add : (List (Ty, FnId), Bound Functions) -> UOpNode -> (List (Ty, FnId), Bound Functions)
    add acc@(rows, end) n = case (n.instr, n.ty) of
      (InstMemoDelay _ _, TMemo answer) => case lookup answer rows of
        Nothing => let (body, next) = allot end in ((answer, body) :: rows, next)
        Just _  => acc
      _ => acc

forEachTransferST : List (Ty, FnId) -> FnGraph -> (FnId -> FnId -> Bool -> ST s ()) -> ST s ()
forEachTransferST delayed fg visit = do
  leaves <- leavesFnST fg
  let bodies = mapMaybe (\n => case (n.instr, n.ty) of
        (InstMemoDelay _ r, TMemo answer) => map (r,) (lookup answer delayed)
        _ => Nothing) fg.nodes
  callers <- ifST (null bodies) (pure Nothing) (do
    owners <- newSTTable (regionCapacity fg)
    forEachST bodies (\(r, body) => insertST owners r body)
    map Just (inheritST (\outer, r => map (<|> join outer) (lookupST owners r.rgnId))
                        !(loadRgnTblST fg.regions) fg.regions (regionCapacity fg)))
  let callerAt : RegionId -> ST s FnId
      callerAt home = case callers of
        Nothing => pure fg.fnId
        Just owned => map (fromMaybe fg.fnId) (lookupNatMapOr owned home Nothing)
  forEachST fg.nodes (\n => case n.instr of
    InstCall fn _ => callerAt n.home >>= \u => visit u fn False
    InstTailCall fn _ => do u <- callerAt n.home; leaves n.home >>= visit u fn
    InstMemoForce _ => whenJustST (lookup n.ty delayed) (\body => callerAt n.home >>= \u => visit u body False)
    _ => pure ())

export
forEachCallST : FnGraph -> (FnId -> Bool -> ST s ()) -> ST s ()
forEachCallST fg visit = forEachTransferST [] fg (const visit)

||| O(F + E + N log F) interprocedural call graph and iterative Tarjan SCC.
||| Includes ALL functions (including exported roots) so non-tail recursive
||| roots are never missed by `FrameCycles`.
public export
computeCallGraphST : UIRModule -> ST s (STCallGraph s)
computeCallGraphST mod = do
  let (delayed, end) = delayedBodies mod
  seen <- newSTIdTable end NoEdge
  adjTbl <- newSTIdTable end (the (List FnId) [])
  ntTbl <- newSTIdTable end (the (List FnId) [])
  marked <- newSTRef (the Nat 0)
  forEachST mod.fns (\fg => forEachTransferST delayed fg (\u, v, tail => do
      whenST tail (modifySTRef marked S)
      whenJustST !(readIdTable seen v) (\prev => do
        let hasEdge = case prev of TailFrom c => c == u; NonTailFrom c => c == u; NoEdge => False
            hasNT = case prev of NonTailFrom c => c == u; _ => False
        unlessST hasEdge (modifyIdTable adjTbl u (v ::))
        ifST (not tail)
          (unlessST hasNT $ modifyIdTable ntTbl u (v ::) >> writeIdTable seen v (NonTailFrom u))
          (unlessST hasEdge (writeIdTable seen v (TailFrom u))))))
  MkSTCallGraph end <$> readSTRef marked <*> pure ntTbl <*> idComponentsST adjTbl

sccHasIntraNonTailST : STCallGraph s -> STSet FnId s -> List FnId -> ST s Bool
sccHasIntraNonTailST _ _ [] = pure False
sccHasIntraNonTailST cg _ [u] = maybe False (elem u) <$> readIdTable cg.ntTbl u
sccHasIntraNonTailST cg scratchBS scc = do
  forEachST scc (setBitST scratchBS)
  hitRef <- newSTRef False
  forEachST scc (\u => unlessST !(readSTRef hitRef) $
    whenJustST !(readIdTable cg.ntTbl u) (\nts => forEachST nts (\v =>
      unlessST !(readSTRef hitRef) $ whenST !(testBitST scratchBS v) (writeSTRef hitRef True))))
  forEachST scc (clearBitST scratchBS)
  readSTRef hitRef

export
forSuspendingST : STCallGraph s -> (List FnId -> ST s ()) -> ST s ()
forSuspendingST cg visit = do
  scratch <- newSTBitSet cg.end
  forEachST cg.sccs (\scc => whenST !(sccHasIntraNonTailST cg scratch scc) (visit scc))

export
suspendingGroups : UIRModule -> List (List FnId)
suspendingGroups m = runST (\s => do
  cg <- computeCallGraphST {s} m
  groups <- newSTVec 4
  forSuspendingST cg (ignore . pushSTVec groups . filter (within m.nextFn))
  toListSTVec groups)

public export
nonTailGroups : UIRModule -> List (FnId, FnId)
nonTailGroups m = concatMap (\scc => case scc of k :: _ => map (, k) scc; [] => []) (suspendingGroups m)

-- The depth budget belongs to the function. An isolated update can
-- share its frame only if no call inside it needs that budget. Check
-- descendant arms as well as the update's own statement spine.
export
countdownScope : FnGraph -> Bool
countdownScope fg =
  if not (anyList (isValueSubRgnKind . (.kind)) fg.regions) then True
  else allList (\r => not (isValueSubRgnKind r.kind) || r.kind == RgnUpdateBody) fg.regions &&
       runST (\s => do
         outer <- leavesFnST {s} fg
         allListST (\n => if isCallNode n || n.op == OpApply || n.op == OpMemoForce
                            then outer n.home else pure True) fg.nodes)

-- Bounded native-stack countdown cycle verifier (sole issuer for FrameCycles & Emit.Stack)

||| Why a recursive SCC failed the bounded native-stack countdown law.
public export
data CycleRejectReason
  = CycleMissingFn FnId
  | CycleHasValueSubRegion FnId
  | CycleMissingCountdownParam FnId
  | CycleBadEntrySwitch FnId
  | CycleSlowBranchEscape FnId UOpId
  | CycleMissingDecrement FnId UOpId
  | CycleNonConstantBudget FnId FnId UOpId

||| Indexed receipt proving every intra-component recursive edge satisfies the
||| countdown decrement law without escaping the slow branch and every external
||| caller supplies a constant `u32` budget.
export
data BoundedCycleReceipt : (0 m : UIRModule) -> (0 part : List FnId) -> Type where
  MkBoundedCycleReceipt : (budget : Nat) -> (0 pos : LTE 1 budget) -> BoundedCycleReceipt m part

export
receiptBudget : BoundedCycleReceipt m part -> Nat
receiptBudget (MkBoundedCycleReceipt b _) = b

||| Verify the bounded-cycle countdown invariant once over the actual graph.
export
verifyBoundedCycleST : (0 m : UIRModule) ->
                       (isRetainEdge : FnGraph -> FnGraph -> UOpNode -> ST s Bool) ->
                       STMap FnId s FnGraph -> STIdTable FnId s (List FnId) ->
                       (part : List FnId) -> STSet FnId s ->
                       ST s (Either CycleRejectReason (BoundedCycleReceipt m part))
verifyBoundedCycleST _ isRetainEdge fns callersOf part inside = do
  errRef <- newSTRef (the (Maybe CycleRejectReason) Nothing)
  budgetRef <- newSTRef (the Nat 0)
  let guardOk = \act => whenST (isNothing !(readSTRef errRef)) act
      reject  = \r => writeSTRef errRef (Just r)
  forEachST part (\i => guardOk $ do
    Just fg <- lookupST fns i | Nothing => reject (CycleMissingFn i)
    ifST (not (countdownScope fg)) (reject (CycleHasValueSubRegion i)) $ do
      Just root <- pure (fastRootRegion fg) | Nothing => reject (CycleMissingCountdownParam i)
      Just (MkBlockArg bId (TInt W32 Unsigned) _) <- pure (last' root.args)
        | _ => reject (CycleMissingCountdownParam i)
      ns <- loadNodeTblST fg.nodes
      Just sw <- lookupST ns root.term | Nothing => reject (CycleBadEntrySwitch i)
      (InstSwitch [(0, rSlow)] rBody, [sc]) <- pure (sw.instr, sw.src)
        | _ => reject (CycleBadEntrySwitch i)
      ifST (sc /= bId || rSlow == rBody) (reject (CycleBadEntrySwitch i)) $ do
        rgnMap <- loadRgnTblST fg.regions
        slowRgns <- computeDescRgnsST rgnMap fg.regions (regionCapacity fg) rSlow
        setBitST slowRgns root.rgnId
        let isSubOne : UOpId -> ST s Bool
            isSubOne u = case !(lookupST ns u) of
              Just n => case (n.instr, n.src) of
                (InstAlu AluSub, [x, y]) => ifST (x /= bId) (pure False) $ case !(lookupST ns y) of
                  Just k => pure (case k.instr of
                    InstConst (CBits W32 Unsigned raw) => maskBits W32 raw == 1
                    _ => False)
                  Nothing => pure False
                _ => pure False
              Nothing => pure False
        forEachST fg.nodes (\nd => guardOk $ whenJustST (directCall nd) (\ct =>
          whenJustST !(lookupST fns ct.callee) (\callee => whenST !(testBitST inside ct.callee) $
            ifST !(testBitST slowRgns nd.home) (reject (CycleSlowBranchEscape i nd.nodeId)) $ do
              Just arg <- pure (last' nd.src) | Nothing => reject (CycleMissingDecrement i nd.nodeId)
              retain <- isRetainEdge fg callee nd
              ok <- if retain then isSubOne arg else ifST (arg == bId) (pure True) (isSubOne arg)
              unlessST ok (reject (CycleMissingDecrement i nd.nodeId))))))
  let cap = idTableCap callersOf
  checkedCallers <- newSTBitSet cap
  forEachST part (\v => guardOk $ do
    Just callers <- readIdTable callersOf v | Nothing => reject (CycleMissingFn v)
    forEachST callers (\u => guardOk $ unlessST !(testBitST inside u) $ do
      ifST (u.ordinal >= cap) (reject (CycleMissingFn u)) $
        unlessST !(testBitST checkedCallers u.ordinal) $ do
          setBitST checkedCallers u.ordinal
          Just callerFg <- lookupST fns u | Nothing => reject (CycleMissingFn u)
          cns <- loadNodeTblST callerFg.nodes
          forEachST callerFg.nodes (\nd => guardOk $ whenJustST (directCall nd) (\ct =>
            whenST !(testBitST inside ct.callee) $ do
              Just arg <- pure (last' nd.src) | Nothing => reject (CycleNonConstantBudget u ct.callee nd.nodeId)
              Just cNd <- lookupST cns arg | Nothing => reject (CycleNonConstantBudget u ct.callee nd.nodeId)
              case cNd.instr of
                InstConst (CBits W32 Unsigned raw) => modifySTRef budgetRef (max (cast (maskBits W32 raw)))
                _ => reject (CycleNonConstantBudget u ct.callee nd.nodeId)))))
  Nothing <- readSTRef errRef | Just err => pure (Left err)
  rawBudget <- readSTRef budgetRef
  pure $ case rawBudget of
    Z   => Right (MkBoundedCycleReceipt 1 (LTESucc LTEZero))
    S k => Right (MkBoundedCycleReceipt (S k) (LTESucc LTEZero))
