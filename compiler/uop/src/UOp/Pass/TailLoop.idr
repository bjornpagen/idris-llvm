-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared tail-pass primitives in flat O(1) `Linear.ST` (`STTables`):
||| `STFnArena` mutable graph builder, region predicates, canonical
||| tail-call demotion, iterative Tarjan call-graph SCCs over sparse
||| adjacency lists, and state-loop wrapping.
module UOp.Pass.TailLoop

import Data.List
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import public UOp.Pass.InlineUtil
import UOp.Pass.InlineGraph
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
demoteTailCallST : STFnArena s -> RegionId -> UOpId -> FnId -> List UOpId -> ST s UOpId
demoteTailCallST arena rid termId callee args = do
  callId <- appendFreshStmtST arena arena.retTy rid args (InstCall callee) {result = Refl}
  whenJustST !(lookupRegionST arena rid) (\rn => putRegionST arena ({ stmts := rn.stmts ++ [callId] } rn))
  putNodeST arena (mkTermNode termId rid [callId] InstReturn).node
  pure callId

-- Region predicates

public export
data ParentCheck = AncestorFound | NotAncestor | CyclicRegion RegionId

public export
Eq ParentCheck where
  AncestorFound == AncestorFound = True
  NotAncestor == NotAncestor = True
  CyclicRegion a == CyclicRegion b = a == b
  _ == _ = False

||| Cycle-safe region ancestor check over finite region IDs (zero arbitrary fuel).
||| Returns `CyclicRegion r` on any cycle instead of truncating silently.
export
checkRegionAncestorST : Bound Regions -> (RegionId -> ST s (Maybe RegionNode)) ->
                        RegionId -> RegionId -> ST s ParentCheck
checkRegionAncestorST cap regionAt start target = do
  seen <- newSTBitSet cap
  curRef <- newSTRef start
  resRef <- newSTRef (the (Maybe ParentCheck) Nothing)
  whileFuelST (S cap.size) $ do
    cur <- readSTRef curRef
    ifST (cur == target) (writeSTRef resRef (Just AncestorFound) >> pure False) $
      ifST (cur.ordinal >= cap.size) (writeSTRef resRef (Just (CyclicRegion cur)) >> pure False) $ do
        hit <- testBitST seen cur
        ifST hit (writeSTRef resRef (Just (CyclicRegion cur)) >> pure False) $ do
          setBitST seen cur
          mRn <- regionAt cur
          case mRn >>= (.parent) of
            Nothing => writeSTRef resRef (Just NotAncestor) >> pure False
            Just parent => writeSTRef curRef parent >> pure True
  case !(readSTRef resRef) of
    Just r => pure r
    Nothing => CyclicRegion <$> readSTRef curRef

export
isRegionAncestorStrictST : Bound Regions -> (RegionId -> ST s (Maybe RegionNode)) ->
                           RegionId -> RegionId -> ST s Bool
isRegionAncestorStrictST cap regionAt start target =
  (\r => r == AncestorFound) <$> checkRegionAncestorST cap regionAt start target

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

export
forEachCallST : FnGraph -> (FnId -> Bool -> ST s ()) -> ST s ()
forEachCallST fg visit = do
  leaves <- leavesFnST fg
  forEachST fg.nodes (\n => case n.instr of
    InstCall fn => visit fn False
    InstTailCall fn => leaves n.home >>= visit fn
    _ => pure ())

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
  anyList (not . null . decls) fg.regions || anyList (\nd => nd.op == OpHole) fg.nodes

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
                          (RegionId -> ST s Bool) ->
                          (RegionId -> UOpId -> Bool -> ST s UOpId) -> ST s ()
rewriteStateLoopExitsST arena fnRetBS lp skipRgn finishVal = do
  rLen <- lenSTVec arena.rgnOrder
  forRangeST 0 rLen (\i => whenJustST !(readSTVec arena.rgnOrder i) (\rid => do
    skip <- ifST (rid == lp.newRootR) (pure True) $
              ifST !(skipRgn rid) (pure True) (map not (testBitST fnRetBS rid))
    unlessST skip $ whenJustST !(lookupRegionST arena rid) (\rn =>
      whenJustST !(lookupNodeST arena rn.term) (\tc => case (tc.instr, tc.src) of
        (InstReturn, [v]) => do
          resId <- finishVal rid v False
          putNodeST arena (mkTermNode tc.nodeId tc.home [resId] InstReturn).node
        (InstTailCall fn, tcSrc) =>
          ifST (fn == arena.fnId && length tcSrc == lp.entryArity)
            (rewriteTermToJumpST arena rn.term lp.loopStateId tcSrc lp.loopR)
            (do callId <- appendFreshStmtST arena arena.retTy rid tcSrc (InstCall fn) {result = Refl}
                whenJustST !(lookupRegionST arena rid) (\rn1 => putRegionST arena ({ stmts := rn1.stmts ++ [callId] } rn1))
                resId <- finishVal rid callId True
                putNodeST arena (mkTermNode rn.term rid [resId] InstReturn).node)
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

||| O(F + E + N log F) interprocedural call graph and iterative Tarjan SCC.
||| Includes ALL functions (including exported roots) so non-tail recursive
||| roots are never missed by `FrameCycles`.
public export
computeCallGraphST : UIRModule -> ST s (STCallGraph s)
computeCallGraphST mod = do
  seen <- newSTIdTable mod.nextFn NoEdge
  adjTbl <- newSTIdTable mod.nextFn (the (List FnId) [])
  ntTbl <- newSTIdTable mod.nextFn (the (List FnId) [])
  marked <- newSTRef (the Nat 0)
  forEachST mod.fns (\fg => do
    let u = fg.fnId
    forEachCallST fg (\v, tail => do
      whenST tail (modifySTRef marked S)
      whenJustST !(readIdTable seen v) (\prev => do
        let hasEdge = case prev of TailFrom c => c == u; NonTailFrom c => c == u; NoEdge => False
            hasNT = case prev of NonTailFrom c => c == u; _ => False
        unlessST hasEdge (modifyIdTable adjTbl u (v ::))
        ifST (not tail)
          (unlessST hasNT $ modifyIdTable ntTbl u (v ::) >> writeIdTable seen v (NonTailFrom u))
          (unlessST hasEdge (writeIdTable seen v (TailFrom u))))))
  MkSTCallGraph mod.nextFn <$> readSTRef marked <*> pure ntTbl <*> idComponentsST adjTbl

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
  forSuspendingST cg (ignore . pushSTVec groups)
  toListSTVec groups)

public export
nonTailGroups : UIRModule -> List (FnId, FnId)
nonTailGroups m = concatMap (\scc => case scc of k :: _ => map (, k) scc; [] => []) (suspendingGroups m)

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
  MkBoundedCycleReceipt : (budget : Nat) -> (0 pos : LTE 1 budget) ->
                          (checkedEdges : List (FnId, UOpId)) ->
                          BoundedCycleReceipt m part

export
receiptBudget : BoundedCycleReceipt m part -> Nat
receiptBudget (MkBoundedCycleReceipt b _ _) = b

export
receiptCheckedEdges : BoundedCycleReceipt m part -> List (FnId, UOpId)
receiptCheckedEdges (MkBoundedCycleReceipt _ _ es) = es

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
  edgesRef <- newSTRef (the (List (FnId, UOpId)) [])
  let guardOk = \act => whenST (isNothing !(readSTRef errRef)) act
      reject  = \r => writeSTRef errRef (Just r)
  forEachST part (\i => guardOk $ do
    Just fg <- lookupST fns i | Nothing => reject (CycleMissingFn i)
    ifST (anyList (isValueSubRgnKind . (.kind)) fg.regions) (reject (CycleHasValueSubRegion i)) $ do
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
              ifST ok (modifySTRef edgesRef ((i, nd.nodeId) ::))
                (reject (CycleMissingDecrement i nd.nodeId))))))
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
  edges <- readSTRef edgesRef
  pure $ case rawBudget of
    Z   => Right (MkBoundedCycleReceipt 1 (LTESucc LTEZero) edges)
    S k => Right (MkBoundedCycleReceipt (S k) (LTESucc LTEZero) edges)

||| Pure entry point for standalone verification and negative controls.
export
verifyBoundedCycle : (m : UIRModule) ->
                     (isRetainEdge : FnGraph -> FnGraph -> UOpNode -> Bool) ->
                     (part : List FnId) ->
                     Either CycleRejectReason (BoundedCycleReceipt m part)
verifyBoundedCycle m isRetainEdge part = runST (\s => do
  fns <- newSTNatMap m.nextFn
  callersOf <- newSTIdTable m.nextFn (the (List FnId) [])
  inside <- newSTBitSet m.nextFn
  forEachST m.fns (\fg => insertST fns fg.fnId fg)
  forEachST part (setBitST inside)
  forEachST m.fns (\fg =>
    forEachST fg.nodes (\nd =>
      whenJustST (directCall nd) (\ct => modifyIdTable callersOf ct.callee (fg.fnId ::))))
  verifyBoundedCycleST m (\c, g, n => pure (isRetainEdge c g n)) fns callersOf part inside)
