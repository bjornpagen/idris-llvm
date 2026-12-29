-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural call-graph Tarjan SCC detection for non-tail recursive call
||| cycles, thin sentinel-frame entry wrappers, return dispatchers
||| (`__idr_ret_s<N>_r<M>`) with pure-continuation inlining, and cyclic SCC
||| orchestration in flat O(1) `Linear.ST` (`STTables`).
module UOp.Pass.FrameCycles

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Inline.Graph
import UOp.Pass.ExpandReuse
import UOp.Pass.Layout
import UOp.Pass.STTables
import public UOp.Pass.Tail.Loop
import public UOp.Pass.FrameCycles.Transform

%hide Prelude.(>>)
%default total

-- Frame-cycle planning statistics

public export
record FrameStats where
  constructor MkFrameStats
  frameCyclesFound : Nat
  frameOpsMarked   : Nat

public export
Eq FrameStats where
  a == b = a.frameCyclesFound == b.frameCyclesFound
        && a.frameOpsMarked   == b.frameOpsMarked

public export
Show FrameStats where
  show s = "FrameStats{cycles=" ++ show s.frameCyclesFound
        ++ ", frameOps=" ++ show s.frameOpsMarked ++ "}"

-- Keep restoration rights attached to the generated dispatcher, even
-- while removing inlined continuations and renumbering functions.
plain : {0 table : LayoutTable} -> FnGraph -> Fragment table
plain f = Built f [] []

||| What a function is for in a component that uses the frame stack.
public export
data FrameRole = Direct | Overflow | Shadowed | Shared

-- BoundedCycleReceipt & verifyBoundedCycleST live in `UOp.Pass.Tail.Loop` (publicly re-exported).

export
data FrameLoans : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 originalGraph : UIRModule) ->
                  (0 credits : Counted table sigs originalGraph) -> (0 m : UIRModule) -> Type where
  Delivered : List (Activation table) -> FnFacts FrameRole -> (rows : List (Fragment table)) ->
              (0 exact : map Fragment.graph rows = m.fns) ->
              (0 roots : m.roots = originalGraph.roots) -> FrameLoans table sigs originalGraph credits m

export
activations : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> FrameLoans table sigs originalGraph credits m -> List (Activation table)
activations (Delivered xs _ _ _ _) = xs

export
frameRoles : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> FrameLoans table sigs originalGraph credits m -> FnFacts FrameRole
frameRoles (Delivered _ roles _ _ _) = roles

export
fragments : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> FrameLoans table sigs originalGraph credits m -> List (Fragment table)
fragments (Delivered _ _ rows _ _) = rows

export
0 frameRoots : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 originalGraph : UIRModule} ->
  {0 credits : Counted table sigs originalGraph} -> FrameLoans table sigs originalGraph credits m -> m.roots = originalGraph.roots
frameRoots (Delivered _ _ _ _ roots) = roots

-- Helpers

visitST : (a -> ST s (Either e ())) -> List a -> ST s (Either e ())
visitST _ [] = pure (Right ())
visitST step (x :: xs) = do
  Right () <- step x | Left err => pure (Left err)
  visitST step xs

data FrameSlot : (0 table : LayoutTable) -> (0 sigs : Callees) -> Type where
  Original : (g : FnGraph ** CallCredits table sigs g) -> FrameSlot table sigs
  Generated : Fragment table -> FrameSlot table sigs

install : {0 table : LayoutTable} -> {0 sigs : Callees} -> STMap FnId s (FrameSlot table sigs) -> Fragment table -> ST s ()
install fns row = insertST fns row.graph.fnId (Generated row)

Entry : {0 table : LayoutTable} -> FnId -> ResultFrame table -> Type
Entry dispatcher reply = Subset (SccMember table) (\m => (m.dispatcher = dispatcher, m.result = reply))

record ReturnGroup (0 table : LayoutTable) (0 s : Type) where
  constructor Returns
  dispatcher : FnId
  name : String
  reply : ResultFrame table
  callers : STRef s (List (Entry dispatcher reply))
  resumes : STRef s (List (Subset (ContRec table) (\c => c.retTy = resultType reply), FnGraph))

Results : LayoutTable -> Type -> Type
Results table s = SM.SortedMap (Nat, Nat) (List (ReturnGroup table s))

resultKey : Ty -> (Nat, Nat)
resultKey ty = (tyTag ty, case ty of TSum sid => sid; _ => 0)

matching : {0 table : LayoutTable} -> (ty : Ty) -> List (ReturnGroup table s) ->
           Maybe (Subset (ReturnGroup table s) (\r => ty = resultType r.reply))
matching ty [] = Nothing
matching ty (r :: rs) = case decEqTy ty (resultType r.reply) of
  Yes same => Just (Element r same)
  No _ => matching ty rs

ensureResultST : Nat -> STRef s (Bound Functions) -> (layouts : LayoutTable) -> STVec s (ReturnGroup layouts s) -> STRef s (Results layouts s) ->
                 Ty -> ST s (Maybe (ReturnGroup layouts s))
ensureResultST sccId next layouts vec index ty = do
  known <- readSTRef index
  let key = resultKey ty
      rows = fromMaybe [] (SM.lookup key known)
  case matching ty rows of
    Just (Element r _) => pure (Just r)
    Nothing => do
      let Just result = sentinel layouts ty | Nothing => pure Nothing
      n <- lenSTVec vec
      let row = Returns !(allotST next) ("__idr_ret_s" ++ show sccId ++ "_r" ++ show n) result !(newSTRef []) !(newSTRef [])
      ignore (pushSTVec vec row)
      writeSTRef index (SM.insert key (row :: rows) known)
      pure (Just row)

-- 1. Entry wrapper: pushes sentinel frame (tag=0), calls `__fr`, loads return slot, pops sentinel

||| Bounded native-stack fast-path budget for non-tail cycles.
||| Covers balanced trees and typical compiler traversals on the hardware stack
||| while keeping per-SCC native stack demand statically verified in `Driver`.
public export
nativeFastBudget : Nat
nativeFastBudget = 192

canRunNativeFast : FnGraph -> Bool
canRunNativeFast fg =
  isJust (fastRootRegion fg)
  && not (anyList (\nd => nd.instr == InstHole HoleRoot || nd.op == OpFrameOp) fg.nodes)
  && not (anyList (isValueSubRgnKind . (.kind)) fg.regions)

buildEntryWrapperST : (table : LayoutTable) -> SccMember table -> ST s (Either FrameError (FnGraph, UOpId, List UOpId))
buildEntryWrapperST table m = do
  arena <- newEmptyFnArenaST m.overflow (maybe m.name (const (m.name ++ "__slow")) m.fast) (resultType m.result)
  initArg <- case m.loopInit of
    Nothing => pure (the (List UOpId) [])
    Just iCv => do
      ic <- appendFreshPureST arena (constTy iCv) rootId [] (InstConst iCv)
      pure [ic]
  Just (call, loads) <- callWorkerST table arena m initArg
    | Nothing => pure (Left (FrameTooWide m.name))
  pure (Right (!(freezeFnArenaST arena), call, loads))

-- The bounded native entry of a member. Its framed entry then takes the
-- calls that exceed the bound.
buildFastTrampolineST : {0 table : LayoutTable} -> SccMember table -> FnId -> ST s FnGraph
buildFastTrampolineST m fast = do
  arena <- newEmptyFnArenaST m.self m.name (resultType m.result)
  params <- frameArgsST arena m.origParams
  cId <- appendFreshPureST arena (TInt W32 Unsigned) rootId []
           (InstConst (CBits W32 Unsigned (maskBits W32 (cast nativeFastBudget))))
  tcId <- appendFreshTermST arena rootId (map argId params ++ [cId]) (InstTailCall fast)
  putRegionST arena (MkRegionNode rootId Nothing RgnFnBody params [] [] tcId)
  freezeFnArenaST arena

buildFastWorker : (layouts : LayoutTable) -> FnGraph -> SccMember layouts -> NativeEntry -> SM.SortedMap FnId (SccMember layouts) -> Maybe FnGraph
buildFastWorker layouts source m own members = do
  oldRoot <- fastRootRegion source
  let ([bId, swId, slowCallId, slowRetId, oneId, decId], capN) = allotAll 6 (definitionCapacity source)
      ([rEntry, rSlow], _) = allotAll 2 (regionCapacity source)
      isTrmcWorker = anyList (\nd => nd.op == OpHole) source.nodes
      avoidMustTail = not isTrmcWorker && canAccumulateOnTarget layouts.target layouts source.retTy
      rBody = source.root
      origArgs = oldRoot.args
      budgetArg = MkBlockArg bId (TInt W32 Unsigned) Owned
      entryRgn = MkRegionNode rEntry Nothing RgnFnBody (origArgs ++ [budgetArg]) [] [] swId
      swNode = (mkTermNode swId rEntry [bId] (InstSwitch [(0, rSlow)] rBody)).node
      (slowRgn, slowNodes) =
        if avoidMustTail
          then (MkRegionNode rSlow (Just rEntry) RgnSwitchArm [] [] [slowCallId] slowRetId,
                the (List UOpNode) [(mkStmtNode slowCallId source.retTy rSlow (map argId origArgs) (InstCall m.overflow) {result = Refl}).node,
                 (mkTermNode slowRetId rSlow [slowCallId] InstReturn).node])
          else (MkRegionNode rSlow (Just rEntry) RgnSwitchArm [] [] [] slowCallId,
                the (List UOpNode) [(mkTermNode slowCallId rSlow (map argId origArgs) (InstTailCall m.overflow)).node])
      oneNode = (mkPureNode oneId (TInt W32 Unsigned) rBody [] (InstConst (CBits W32 Unsigned 1))).node
      decNode = (mkPureNode decId (TInt W32 Unsigned) rBody [bId, oneId] (InstAlu AluSub)).node
      callee : UOpId -> FnId -> List UOpId -> (FnId, List UOpId)
      callee budget fn args = case SM.lookup fn members >>= (.fast) of
        Just peer => if peer.group == own.group then (peer.worker, args ++ [budget]) else (fn, args)
        Nothing => (fn, args)
      (_, revBody, termCalls) := foldl (\(nxt, acc, terms), nd => case nd.instr of
        InstCall fn => (nxt, uncurry (retargetCall nd) (callee decId fn nd.src) :: acc, terms)
        InstTailCall fn =>
          if avoidMustTail then
            let (call, next) = allot nxt; (target, args) = callee decId fn nd.src
            in (next, (mkTermNode nd.nodeId nd.home [call] InstReturn).node
                      :: (mkStmtNode call source.retTy nd.home args (InstCall target) {result = Refl}).node :: acc,
                SM.insert nd.nodeId call terms)
          else (nxt, uncurry (retargetCall nd) (callee bId fn nd.src) :: acc, terms)
        _ => (nxt, nd :: acc, terms)) (capN, the (List UOpNode) [], SM.empty) source.nodes
      bodyNodes = reverse revBody
      usesDec = anyList (elem decId . (.src)) bodyNodes
      rewriteRgn : RegionNode -> RegionNode
      rewriteRgn rn =
        let rn1 = case SM.lookup rn.term termCalls of
              Nothing => rn
              Just cid => { stmts $= (++ [cid]) } rn
        in if rn1.rgnId == rBody
             then { parent := Just rEntry, kind := RgnSwitchArm, args := [] } rn1
             else rn1
      extra = if usesDec
                then (swNode :: slowNodes) ++ [oneNode, decNode]
                else swNode :: slowNodes
  Just (MkFnGraph own.worker (m.name ++ "__fast") source.retTy rEntry (extra ++ bodyNodes)
                  (entryRgn :: slowRgn :: map rewriteRgn source.regions))

-- 2. Pure single-region continuation inlining directly into return dispatcher switch arm

findNode : UOpId -> List UOpNode -> Maybe UOpNode
findNode u = find (\n => n.nodeId == u)

tryInlinePureContST : RegionId -> List UOpId -> FnGraph -> STFnArena s ->
                       ST s (Either VerifyError (Maybe UOpId))
tryInlinePureContST rArm contArgs cfg dfgArena = do
  let kept = pureST {s} (the (Either VerifyError (Maybe UOpId)) (Right Nothing))
  let [root] = cfg.regions | _ => kept
  let True = null root.stmts && null root.decls && length root.args == length contArgs | False => kept
  let body = cfg.nodes
  let Just exit = findNode root.term body | Nothing => pure (Left (ErrMissingNode root.term))
  let True = exit.op == OpTailCall && allList (\n => n.nodeId == root.term || floatingRecipe n) body
    | False => kept

  -- Assign the whole body before resolving uses. Until every source is
  -- mapped, no node enters the dispatcher.
  names <- fromListNatMap (definitionCapacity cfg) (zip root.params contArgs)
  forEachST body (numberValueST dfgArena.nextNode names . (.nodeId))
  scopes <- fromListNatMap (regionCapacity cfg) [(root.rgnId, rArm)]
  Right code <- mapCheckedST (relocateNodeST names scopes) body | Left err => pure (Left err)
  forEachST code (putNodeST dfgArena)
  map (map Just) (orMissing ErrMissingNode (lookupST names) root.term)

-- 3. Return dispatcher `__idr_ret_s<sccId>_r<rtIdx>(vVal : Owned retTy) -> Unit`

buildRetDispatcherST : {0 sigs : Callees} -> (table : LayoutTable) -> ReturnGroup table s -> STMap FnId s (FrameSlot table sigs) ->
                       STNatMap s ReturnPoint -> STVec s (Activation table) -> ST s (Either FrameError (Fragment table))
buildRetDispatcherST tbl group fns arms evidence = do
  let result = group.reply
      retTy = resultType result
  conts <- map reverse (readSTRef group.resumes)
  dfgArena <- newEmptyFnArenaST group.dispatcher group.name TUnit
  arg <- freshArgST dfgArena retTy Owned
  let vVal = arg.argId
  top <- beginDispatchST dfgArena

  -- Arm 0: external caller sentinel frame
  rSent <- allotST dfgArena.nextRgn
  stores <- storeResultST dfgArena rSent top result vVal
  entries <- map reverse (readSTRef group.callers)
  Right _ <- visitST (\(Element m _) => do
    Right (wrapper, call, loads) <- buildEntryWrapperST tbl m | Left err => pure (Left err)
    whenJustST m.fast (\native => install fns (plain !(buildFastTrampolineST m native.worker)))
    install fns (plain wrapper)
    ignore (pushSTVec evidence (initialActivation m rSent vVal stores call loads))
    pure (Right ())) entries | Left err => pure (Left err)
  uConst  <- emitConstUnitST dfgArena rSent
  sentRet <- appendFreshTermST dfgArena rSent [uConst] InstReturn
  putRegionST dfgArena (MkRegionNode rSent (Just rootId) RgnSwitchArm [] [] stores sentRet)

  -- Continuation arms
  restored <- newSTRef []
  Right contArms <- mapCheckedST (\(Element cr _, body) => do
    rArm <- allotST dfgArena.nextRgn
    (loaded, pop, pins) <- restoreCapturesST dfgArena rArm top cr
    let contArgs = loaded ++ [vVal]
    Right target <- ifST (canInline cr) (tryInlinePureContST rArm contArgs body dfgArena) (pure (Right Nothing))
      | Left err => pure (Left (BrokenFrame cr.contName err))
    (exit, action) <- case target of
      Just t => do
        deleteST fns cr.resume
        pure (t, Inlined)
      Nothing => do
        t <- emitFrameTailCallST dfgArena rArm contArgs cr.resume
        pure (t, Continue cr.resume)
    putRegionST dfgArena (MkRegionNode rArm (Just rootId) RgnSwitchArm [] [] (loaded ++ [pop]) exit)
    modifySTRef restored (resumeAt exit pins)
    insertST arms cr.tag (Arm group.dispatcher rArm action loaded)
    pure (Right (cast cr.tag, rArm))) conts | Left err => pure (Left err)

  rDef <- allotST dfgArena.nextRgn
  -- This edge is born after Perceus. It owns the result but cannot forward it.
  drops <- ifST (requiresCredit tbl retTy)
    (map (\u => [u]) (appendFreshStmtST dfgArena TUnit rDef [vVal] (InstDrop (dropKindForTy retTy))))
    (pure [])
  failure <- appendFreshTermST dfgArena rDef []
               (InstCrash CrashNoClauseMatched (MkLoc dfgArena.fnName 0 0))
  putRegionST dfgArena (MkRegionNode rDef (Just rootId) RgnSwitchArm [] [] drops failure)
  finishDispatchST dfgArena top arg ((0, rSent) :: contArms) rDef
  pure (Right (Built !(freezeFnArenaST dfgArena) !(readSTRef restored) []))

-- 4. A closed accumulator loop can become the worker's entry.

peelAccumLoopInPlaceST : FnGraph -> ST s (FnGraph, Maybe ConstVal)
peelAccumLoopInPlaceST fg = do
  let keep = pureST {s} (fg, the (Maybe ConstVal) Nothing)
  let Just root = fastRootRegion fg | Nothing => keep
  let ([], [(0, body)]) = (root.stmts, root.decls) | _ => keep
  let Just loop = lookupRegion body fg.regions | Nothing => keep
  let Just EnterLoop = transferClass fg.root [] loop | _ => keep
  let acc :: args = loop.args | _ => keep
  let Just jump = findNode root.term fg.nodes | Nothing => keep
  let (InstJump target, ini :: rest) = (jump.instr, jump.src) | _ => keep
  let True = target == body && rest == root.params && sameArgumentSpecs args root.args | False => keep
  let Just value = findNode ini fg.nodes | Nothing => keep
  let InstConst literal = value.instr | _ => keep
  let True = value.ty == acc.argTy && isImmortalVal value && not (anyList (\n => n.op == OpHole) fg.nodes)
    | False => keep
  -- Only a matched header needs the descendant sets. Keep original IDs:
  -- call credits are indexed before peeling.
  regions <- loadRgnTblST fg.regions
  inside <- computeDescRgnsST regions fg.regions (regionCapacity fg) body
  defined <- newSTBitSet (definitionCapacity fg)
  forEachST fg.regions (\r => whenST !(testBitST inside r.rgnId) (forEachST r.params (setBitST defined)))
  forEachST fg.nodes (\n => whenST !(testBitST inside n.home) (setBitST defined n.nodeId))
  True <- allListST (\n => do
    True <- testBitST defined n.nodeId | False => pure True
    True <- allListST (testBitST defined) n.src | False => pure False
    allListST (testBitST inside) (nodeRefRegions n)) fg.nodes | False => keep
  nodes <- filterListST (testBitST defined . (.nodeId)) fg.nodes
  kept <- filterListST (testBitST inside . (.rgnId)) fg.regions
  let retarget : UOpNode -> UOpNode
      retarget n = case n.instr of
        InstJump dest => if dest == body then (mkTermNode n.nodeId n.home n.src (InstTailCall fg.fnId)).node else n
        _ => n
      promote : RegionNode -> RegionNode
      promote r = if r.rgnId == body then {parent := Nothing, kind := RgnFnBody} r else r
  pure ({ root := body, nodes := map retarget nodes, regions := map promote kept } fg, Just literal)

-- 5. Rewrite one cyclic SCC onto the contiguous LIFO frame stack

-- Return rewriting changes instructions and spines only. Splitting uses
-- this same arena and the unchanged enclosing return scopes.
rewriteFrReturnsST : {0 table : LayoutTable} -> SccMember table -> SM.SortedMap FnId (SccMember table) -> FnGraph -> ST s (Either FrameError (STFnArena s, STSet RegionId s))
rewriteFrReturnsST selfMem memMap frFg0 = do
  arena   <- loadFnArenaST frFg0
  rCap    <- readSTRef arena.nextRgn
  fnRetBS <- computeFnRetRgnsST arena.rgnMap frFg0.regions rCap
  Right _ <- visitST (\rn => do
    let rid = rn.rgnId
    True <- testBitST fnRetBS rid | False => pure (Right ())
    Just tn <- lookupNodeST arena rn.term | Nothing => pure (Right ())
    case tn.instr of
      InstReturn => case tn.src of
        v :: _ => do
          putNodeST arena (mkTermNode rn.term rid [v] (InstTailCall selfMem.dispatcher)).node
          pure (Right ())
        [] => ifST (resultType selfMem.result == TUnit)
          (do retArg <- emitConstUnitST arena rid
              putNodeST arena (mkTermNode rn.term rid [retArg] (InstTailCall selfMem.dispatcher)).node
              pure (Right ()))
          (pure (Left (BrokenFrame frFg0.fnName (ErrMissingNode rn.term))))
      InstTailCall fn => case SM.lookup fn memMap of
        Just callee => do
          newSrc <- case callee.loopInit of
            Nothing => pure tn.src
            Just iCv => do
              ic <- appendFreshPureST arena (constTy iCv) rid [] (InstConst iCv)
              pure (ic :: tn.src)
          putNodeST arena (mkTermNode tn.nodeId rid newSrc (InstTailCall callee.framed)).node
          pure (Right ())
        Nothing => ifST (fn == selfMem.framed) (pure (Right ())) $ do
          putNodeST arena (mkStmtNode tn.nodeId (resultType selfMem.result) rid tn.src (InstCall fn)).node
          tcId <- emitFrameTailCallST arena rid [rn.term] selfMem.dispatcher
          putRegionST arena ({ stmts := rn.stmts ++ [rn.term], term := tcId } rn)
          pure (Right ())
      _ => pure (Right ())) frFg0.regions | Left err => pure (Left err)
  pure (Right (arena, fnRetBS))

inCycle : {0 table : LayoutTable} -> SM.SortedMap FnId (SccMember table) -> UOpNode -> Bool
inCycle members n = case directCall n of
  Just ct => isJust (SM.lookup ct.callee members)
  Nothing => False

splitOrderST : {0 table : LayoutTable} -> SM.SortedMap FnId (SccMember table) -> STFnArena s -> STSet RegionId s -> List RegionNode ->
               ST s (Either VerifyError (List UOpId))
splitOrderST members arena fnRet regions = do
  cap <- readSTRef arena.nextRgn
  loops <- computeInLoopRgnsST arena.rgnMap regions cap
  let regionAt = orMissing ErrMissingRegion (lookupRegionST arena)
  pending <- newSTIdTable cap (the Nat 0)
  users <- newSTNatMap cap
  calls <- newSTNatMap cap
  readySeeds <- newSTRef (the (List RegionId) [])
  Right _ <- visitST (\r => do
    Right nodes <- mapCheckedST (orMissing ErrMissingNode (lookupNodeST arena)) (r.term :: r.stmts)
      | Left err => pure (Left err)
    Right entered <- mapCheckedST regionAt (concatMap (\n => case n.instr of InstJump to => [to]; _ => []) nodes)
      | Left err => pure (Left err)
    Right owned <- mapCheckedST regionAt (map snd r.decls ++ concatMap childRegionsOfNode nodes)
      | Left err => pure (Left err)
    -- The loop's declaration supplies the ownership edge. A backedge
    -- to an active loop does not introduce another region to split.
    let needs = filter ((/= RgnLoop) . (.kind)) entered ++ owned
    forEachST needs (\child => consNatMap users child.rgnId r.rgnId)
    writeIdTable pending r.rgnId (length needs)
    stage <- testBitST fnRet r.rgnId
    loop <- testBitST loops r.rgnId
    let cyclicCalls = if stage then filter (inCycle members) (drop 1 nodes) else []
    case (loop, cyclicCalls) of
      (True, n :: _) => pure (Left (ErrPhaseViolation PhPostFrames n.op n.nodeId))
      _ => do
        -- A cut detaches the suffix, so split its later calls first.
        insertST calls r.rgnId (foldl (\us, n => n.nodeId :: us) [] cyclicCalls)
        whenST (null needs) (modifySTRef readySeeds (r.rgnId ::))
        pure (Right ())) regions | Left err => pure (Left err)
  order <- newSTRef []
  seeds <- readSTRef readySeeds
  Right readyView <- visitOnceCheckedST cap seeds (\rid => do
    modifySTRef order (rid ::)
    parents <- lookupNatMapOr users rid []
    nexts <- newSTVec 4
    forEachST parents (\p => do
      modifyIdTable pending p pred
      Just Z <- readIdTable pending p | _ => pure ()
      ignore (pushSTVec nexts p))
    toListSTVec nexts) | Left bad => pure (Left (ErrMissingRegion bad))
  Right _ <- visitST (\r => map (\seen => if seen then Right () else Left (ErrCyclicRegionTree r.rgnId))
                                (memberVisited readyView r.rgnId)) regions | Left err => pure (Left err)
  map (map concat) (mapCheckedST (orMissing ErrMissingRegion (lookupST calls)) (reverse !(readSTRef order)))

-- A tail in a value body still returns to this activation. Function
-- tails already target internal workers, so neither form of direct call
-- may re-enter this component through an original entry wrapper.
record Finished (0 table : LayoutTable) (0 members : SM.SortedMap FnId (SccMember table)) where
  constructor Closed
  body : Fragment table
  0 clear : find (inCycle members) body.graph.nodes = Nothing

finish : {0 table : LayoutTable} -> (members : SM.SortedMap FnId (SccMember table)) -> Fragment table -> Either FrameError (Finished table members)
finish members row with (find (inCycle members) row.graph.nodes) proof present
  _ | Just n = Left (BrokenFrame row.graph.fnName (ErrPhaseViolation PhPostFrames n.op n.nodeId))
  _ | Nothing = Right (Closed row present)

data Pieces : (0 table : LayoutTable) -> (0 members : SM.SortedMap FnId (SccMember table)) -> (0 sites : List UOpId) -> Type where
  Worker : Finished table members -> Pieces table members []
  Resume : ContRec table -> Finished table members -> Pieces table members more -> Pieces table members (u :: more)

splitAllST : {0 sigs : Callees} -> Nat -> Nat -> STRef s (Bound Functions) -> (layouts : LayoutTable) ->
             (members : SM.SortedMap FnId (SccMember layouts)) ->
             (source : FnGraph) -> CallCredits layouts sigs source -> SplitReads layouts source -> STFnArena s -> Fragment layouts ->
             (sites : List UOpId) -> ST s (Either FrameError (Pieces layouts members sites))
splitAllST _ _ _ _ members _ _ _ _ row [] = pure (map Worker (finish members row))
splitAllST scc tag next layouts members source credit reads arena (Built fg grants via) (u :: us) = do
  let broken : VerifyError -> ST s (Either FrameError (Pieces layouts members (u :: us)))
      broken = pure . Left . BrokenFrame fg.fnName
      stale = broken (ErrMissingNode u)
  Just call <- lookupNodeST arena u | Nothing => stale
  let InstCall fn = call.instr | _ => stale
  let Just callee = SM.lookup fn members | Nothing => stale
  Just rn <- lookupRegionST arena call.home | Nothing => stale
  let Just i = findStmtIdx u rn.stmts | Nothing => stale
  let (before, after) = splitAtStatement i rn
  cap <- readSTRef arena.nextRgn
  size <- readSTRef arena.nextNode

  -- Number the reachable suffix by discovery, including outer joins
  -- reached by jumps. Hold the actual immutable regions in that order.
  putRegionST arena after
  foundIds <- filter (/= rn.rgnId) <$> collectReachableRegionsST nodeRefRegions cap arena.nodeMap arena.rgnMap rn.rgnId
  putRegionST arena rn
  regions <- map reverse (foldListST (\acc, rid => map (maybe acc (:: acc)) (lookupRegionST arena rid)) [] foundIds)
  inside <- newSTBitSet cap
  forEachST foundIds (setBitST inside)

  -- The enclosing lexical scopes become the continuation root.
  prior <- newSTBitSet size
  scopes <- newSTNatMap cap
  parents <- newSTRef (the (List RegionNode) [])
  let enter : RegionNode -> ST s ()
      enter r = do
        forEachST r.params (setBitST prior)
        forEachST r.stmts (setBitST prior)
        insertST scopes r.rgnId rootId
        modifySTRef parents (r ::)
  enter before
  outer <- newSTRef rn.parent
  outerSeen <- newSTBitSet cap
  setBitST outerSeen rn.rgnId
  whileFuelST (S (length fg.regions)) $ do
    Just p <- readSTRef outer | Nothing => pure False
    ifST (p.ordinal >= cap.size) (pure False) $ do
      dup <- testBitST outerSeen p
      ifST dup (pure False) $ do
        setBitST outerSeen p
        Just r <- lookupRegionST arena p | Nothing => pure False
        enter r
        writeSTRef outer r.parent
        pure True
  Nothing <- readSTRef outer | Just lost => broken (ErrMissingRegion lost)
  spines <- readSTRef parents

  -- Close the suffix under pure uses. The reverse edges and the initial
  -- frontier are independent until the worklist starts draining.
  users <- newSTNatMap size
  defSeeds <- newSTVec 32
  forEachST (u :: after.term :: after.stmts) (\v => ignore (pushSTVec defSeeds v))
  forEachST regions (\r => forEachST r.params (\v => ignore (pushSTVec defSeeds v)))
  forEachST fg.nodes (\n => do
    whenST !(testBitST inside n.home) (ignore (pushSTVec defSeeds n.nodeId))
    whenST (floatingRecipe n && n.op /= OpConst) $
      unlessST !(testBitST prior n.nodeId) (indexReaders users n))
  dSeeds <- toListSTVec defSeeds
  Right localDefs <- visitOnceCheckedST size dSeeds (\v => lookupNatMapOr users v [])
    | Left bad => broken (ErrMissingNode bad)
  Right inputs <- bindCapturesST scc tag next layouts source credit reads arena call prior localDefs spines fg.nodes
    | Left err => pure (Left err)
  let BoundCaptures recordAt dest names params aliases prelude body = inputs

  -- Reserve the entire destination namespace before resolving forward
  -- edges. No partially relocated node or region enters the new graph.
  forEachST regions (numberValueST dest.nextRgn scopes . (.rgnId))
  forEachST regions (\r => forEachST r.args (numberValueST dest.nextNode names . argId))
  imports <- filterListST (testBitST inside . snd) (concatMap (.decls) spines)
  Right imported <- mapCheckedST (orMissing ErrMissingRegion (lookupST scopes) . snd) imports
    | Left err => broken err
  forEachST body (numberValueST dest.nextNode names . (.nodeId))
  Right code <- mapCheckedST (relocateNodeST names scopes) body | Left err => broken err
  Right children <- mapCheckedST (relocateRegionST names scopes) regions | Left err => broken err
  Right stmts <- mapCheckedST (orMissing ErrMissingNode (lookupST names) . (.nodeId)) prelude
    | Left err => broken err
  Right suffix <- relocateRegionST names scopes ({ args := [], parent := Nothing } after)
    | Left err => broken err
  moved <- filterListST (containsST names . fst . terminalGrant) grants
  Right copied <- mapCheckedST (copyGrantST names) moved | Left err => pure (Left (UnpaidFrame source.fnName err))
  forEachST code (putNodeST dest)
  let offset = length stmts
      start = MkRegionNode rootId Nothing RgnFnBody params (map (offset,) imported) stmts suffix.term
  putRegionST dest (appendRegion start suffix)
  forEachST children (putRegionST dest)
  resumed <- freezeFnArenaST dest

  -- Remove only owned regions. An outer join reached by a jump remains
  -- in the caller, even though it also appears in the continuation.
  remSeeds <- newSTVec 16
  let pushOwned : STVec s RegionId -> List (Nat, RegionId) -> List UOpId -> ST s ()
      pushOwned dst ds us = do
        forEachST ds (\(_, cr) => ignore (pushSTVec dst cr))
        forEachST us (\v =>
          whenJustST !(lookupNodeST arena v) (\nd =>
            forEachST (childRegionsOfNode nd) (\cr => ignore (pushSTVec dst cr))))
  pushOwned remSeeds rn.decls (after.term :: after.stmts)
  rSeeds <- toListSTVec remSeeds
  Right removedView <- visitOnceCheckedST cap rSeeds (\rid => do
    nexts <- newSTVec 8
    whenJustST !(lookupRegionST arena rid) (\r => pushOwned nexts r.decls (r.term :: r.stmts))
    deleteRegionST arena rid
    toListSTVec nexts) | Left bad => broken (ErrMissingRegion bad)
  (stores, saved) <- saveCapturesST arena rn.rgnId recordAt callee call.src
  putRegionST arena ({ decls := [], stmts := before.stmts ++ stores, term := fst (terminalGrant saved) } rn)
  forEachST fg.nodes (\n => do
    False <- memberVisited removedView n.home | True => deleteNodeST arena n.nodeId
    True <- memberVisited localDefs n.nodeId | False => pure ()
    unlessST !(testBitST inside n.home) (deleteNodeST arena n.nodeId))
  updated <- freezeFnArenaST arena
  kept <- filterListST (containsST arena.nodeMap . fst . terminalGrant) grants
  let Right cont = finish members (Built resumed copied aliases) | Left e => pure (Left e)
  Right tail <- splitAllST scc (S tag) next layouts members source credit reads arena (Built updated (saved :: kept) via) us
    | Left e => pure (Left e)
  pure (Right (Resume recordAt cont tail))

installST : {0 table : LayoutTable} -> {0 members : SM.SortedMap FnId (SccMember table)} ->
            {0 todo : List UOpId} -> (Fragment table -> ST s ()) -> Results table s -> Nat -> Pieces table members todo -> ST s (Either FrameError Nat)
installST add _ next (Worker worker) = do
  add worker.body
  pure (Right next)
installST add index next (Resume row cont rest) = do
  let Just (Element target same) = matching row.retTy (fromMaybe [] (SM.lookup (resultKey row.retTy) index))
    | Nothing => pure (Left (UnpaidFrame row.contName (ErrUnverifiedCredit row.callId CFInvalidFrameRoute)))
  modifySTRef target.resumes ((Element row same, cont.body.graph) ::)
  add cont.body
  installST add index (S next) rest

nativeEntriesST : {0 sigs : Callees} -> STRef s (Bound Functions) -> List (g : FnGraph ** CallCredits table sigs g) ->
                  ST s (SM.SortedMap FnId NativeEntry)
nativeEntriesST next cycle = do
  let eligible = indexFrom 0 (mapMaybe (\(g ** _) => if canRunNativeFast g then Just g else Nothing) cycle)
      count = length eligible
      place = SM.fromList (map (\(i, g) => (g.fnId, i)) eligible)
  adj <- newSTIdTable count (the (List Nat) [])
  groups <- newSTIdTable count (the (Maybe Nat) Nothing)
  forEachST eligible (\(i, g) =>
    writeIdTable adj i (mapMaybe (\n => directCall n >>= \ct => SM.lookup ct.callee place) g.nodes))
  forEachST (indexFrom 0 !(strongComponentsST adj)) (\(k, comp) => case comp of
    [i] => do
      peers <- readIdTableOr adj i []
      whenST (elem i peers) (writeIdTable groups i (Just k))
    _ => forEachST comp (\i => writeIdTable groups i (Just k)))
  foldListST (\entries, (i, g) => do
    Just (Just k) <- readIdTable groups i | _ => pure entries
    worker <- allotST next
    pure (SM.insert g.fnId (InGroup worker k) entries)) SM.empty eligible

lowerCyclicSccST : {0 sigs : Callees} -> Nat -> (layouts : LayoutTable) -> List (g : FnGraph ** CallCredits layouts sigs g) ->
                   STRef s (Bound Functions) -> STMap FnId s (FrameSlot layouts sigs) -> STRef s (List (FnId, FrameRole)) -> STVec s (Activation layouts) ->
                   ST s (Either FrameError Nat)
lowerCyclicSccST sccId layouts cycle next fns roles evidence = do
  results   <- newSTVec 4
  registry  <- newSTRef SM.empty
  native <- nativeEntriesST next cycle
  Right members <- mapCheckedST (\paid@(fg ** _) => do
    framed <- allotST next
    (frPeeled, mInit) <- peelAccumLoopInPlaceST ({ fnId := framed, fnName $= (++ "__fr"), retTy := TUnit } fg)
    Just group <- ensureResultST sccId next layouts results registry fg.retTy
      | Nothing => pure (Left (FrameTooWide fg.fnName))
    let fast = SM.lookup fg.fnId native
    overflow <- maybe (pure fg.fnId) (const (allotST next)) fast
    let entry : Entry group.dispatcher group.reply
        entry = Element (MkSccMember fg.fnId fg.fnName framed overflow fast fg.params group.reply group.dispatcher mInit)
                        (Refl, Refl)
    let Element mem _ = entry
    modifySTRef group.callers (entry ::)
    whenJustST fast (\_ => modifySTRef roles ((framed, Shadowed) ::) >> modifySTRef roles ((overflow, Overflow) ::))
    pure (Right (mem, frPeeled, paid))) cycle | Left err => pure (Left err)
  let memMap = SM.fromList (map (\(mem, _, _) => (mem.self, mem)) members)
      common = if allList (\(mem, _, _) => isJust mem.fast) members then Shadowed else Shared
  index <- readSTRef registry
  made <- newSTVec 4
  counter <- newSTRef 0
  Right _ <- visitST (\(mem, fr, (source ** credit)) => do
    Right (arena, returns) <- rewriteFrReturnsST mem memMap fr | Left err => pure (Left err)
    worker <- freezeFnArenaST arena
    Right order <- splitOrderST memMap arena returns worker.regions
      | Left err => pure (Left (BrokenFrame worker.fnName err))
    tag <- readSTRef counter
    let start : (sites : List UOpId) -> ST s (Either FrameError (Pieces layouts memMap sites))
        start [] = pure (map Worker (finish memMap (plain worker)))
        start sites = splitAllST sccId tag next layouts memMap source credit (prepareSplit layouts source) arena (plain worker) sites
    Right code <- start order | Left err => pure (Left err)
    let add : Fragment layouts -> ST s ()
        add row = do
          install fns row
          unlessST (null row.loans) (ignore (pushSTVec made row))
          unlessST (row.graph.fnId == mem.framed) (modifySTRef roles ((row.graph.fnId, common) ::))
    Right issued <- installST add index tag code | Left err => pure (Left err)
    map Right (writeSTRef counter issued)) members
    | Left err => pure (Left err)
  count <- readSTRef counter
  arms <- newSTNatMap (S count)
  rows <- toListSTVec results
  Right _ <- visitST (\group => do
    Right disp <- buildRetDispatcherST layouts group fns arms evidence | Left err => pure (Left err)
    modifySTRef roles ((group.dispatcher, common) ::)
    map Right (install fns disp)) rows | Left err => pure (Left err)
  Right _ <- visitST (\(mem, _, (source ** _)) => do
    let Just own = mem.fast | Nothing => pure (Right ())
    let Just fw = buildFastWorker layouts source mem own memMap
      | Nothing => pure (Left (BrokenFrame mem.name (ErrMissingRegion source.root)))
    map Right (install fns (plain fw))) members | Left err => pure (Left err)
  Right _ <- visitST (\row =>
    visitST (\grant => do
      Right act <- activationST arms row.graph.fnId grant
        | Left err => pure (Left (UnpaidFrame row.graph.fnName err))
      map Right (ignore (pushSTVec evidence act))) row.loans) !(toListSTVec made) | Left err => pure (Left err)
  pure (Right count)

public export
runFrameCyclePlanningWithStats : {0 sigs : Callees} -> (source : UIRModule) ->
  (layouts : LayoutTable) -> (counted : Counted layouts sigs source) ->
  Either FrameError (m : UIRModule ** (FrameStats, FrameLoans layouts sigs source counted m))
runFrameCyclePlanningWithStats mod0 layouts counted = runST (\s => do
  let end = mod0.nextFn
  fns <- newSTNatMap {s, a = FrameSlot layouts sigs} end
  forEachST (countedRows counted) (\paid@(g ** _) => insertST fns g.fnId (Original paid))
  next <- newSTRef end
  roles <- newSTRef []
  evidence <- newSTVec 4
  let resolve : FnId -> ST s (Either FrameError (g : FnGraph ** CallCredits layouts sigs g))
      resolve fn = do
        Just (Original row) <- lookupST fns fn | _ => pure (Left (MissingMember fn))
        pure (Right row)
      lower : Nat -> Nat -> List (List FnId) -> ST s (Either FrameError FrameStats)
      lower k ops [] = pure (Right (MkFrameStats k ops))
      lower k ops (group :: rest) = do
        Right cycle <- mapCheckedST resolve group | Left err => pure (Left err)
        Right added <- lowerCyclicSccST k layouts cycle next fns roles evidence | Left err => pure (Left err)
        lower (S k) (ops + added) rest
  Right stats <- lower 0 0 (frameGroups counted) | Left err => pure (Left err)
  rows <- map reverse (foldIdMap (\acc, _, slot => case slot of
    Original (g ** _) => plain g :: acc
    Generated row => row :: acc) [] fns)
  acts <- toListSTVec evidence
  last <- readSTRef next
  parts <- readSTRef roles
  pure (Right (MkUIRModule mod0.roots last mod0.sums mod0.closures (map graph rows) **
               (stats, Delivered acts (factsFrom Direct last parts) rows Refl Refl))))
