-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural call-graph Tarjan SCC detection for non-tail recursive call
||| cycles, thin sentinel-frame entry wrappers, return dispatchers
||| (`__idr_ret_s<N>_r<M>`) with pure-continuation inlining, and cyclic SCC
||| orchestration in flat O(1) `Linear.ST` (`STTables`).
module UOp.Pass.FrameCycles

import Data.Bits
import Data.Either
import Data.List
import Data.Maybe
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.InlineGraph
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.Layout
import UOp.Pass.Perceus
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import public UOp.Pass.FrameTransform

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

public export
zeroFrameStats : FrameStats
zeroFrameStats = MkFrameStats 0 0

-- Keep restoration rights attached to the generated dispatcher, even
-- while removing inlined continuations and renumbering functions.
plain : FnGraph -> Fragment
plain f = Built f [] []

export
data FrameLoans : (0 m : UIRModule) -> (0 layouts : LayoutTable) -> Type where
  Delivered : List Activation -> (rows : List Fragment) ->
              (0 exact : map Fragment.graph rows = m.fns) -> FrameLoans m table

export
activations : FrameLoans m table -> List Activation
activations (Delivered xs _ _) = xs

export
verifyFrameTransfersWith : ((g : FnGraph) -> ReadCheck -> Either OwnershipError (Destinations g)) ->
                           (layouts : LayoutTable) -> (m : UIRModule) ->
                           FrameLoans m layouts -> Either OwnershipError ()
verifyFrameTransfersWith check layouts m (Delivered _ rows _) =
  let sigs = indexSignatures (map graphSignature m.fns)
  in traverse_ (inspect sigs) rows
  where
    inspect : SortedMap String FnSig -> Fragment -> Either OwnershipError ()
    inspect sigs (Built fg loans via) = do
      let reads = prepareReadsWith (\u => Data.List.lookup u via) (\t => isTrackedLayoutTy t layouts) fg
      Right ok <- pure (check fg reads)
        | Left err => Left (ErrOwnershipInFunction fg.fnName err)
      let pins = heldAt loans
      Right () <- pure (verifyTransfersAt (\t, u => pins t u || anchored ok t u) reads sigs fg)
        | Left err => Left (ErrOwnershipInFunction fg.fnName err)
      Right ()

-- Helpers

retDispName : Nat -> Nat -> String
retDispName sccId rtIdx = "__idr_ret_s" ++ show sccId ++ "_r" ++ show rtIdx

ensureResultST : LayoutTable -> STVec s ResultFrame -> Ty -> ST s (Maybe (Nat, ResultFrame))
ensureResultST layouts vec ty = do
  n <- lenSTVec vec
  foundRef <- newSTRef (the (Maybe (Nat, ResultFrame)) Nothing)
  forRangeST 0 n (\i => do
    cur <- readSTRef foundRef
    whenST (isNothing cur) $ do
      mt <- readSTVec vec i
      whenJustST mt (\r => whenST (resultType r == ty) (writeSTRef foundRef (Just (i, r)))))
  mHit <- readSTRef foundRef
  case mHit of
    Just found => pure (Just found)
    Nothing => do
      let Just result = sentinel layouts ty | Nothing => pure Nothing
      idx <- pushSTVec vec result
      pure (Just (idx, result))

-- 1. Entry wrapper: pushes sentinel frame (tag=0), calls `__fr`, loads return slot, pops sentinel

buildEntryWrapperST : SccMember -> ST s (FnGraph, UOpId, List UOpId)
buildEntryWrapperST m = do
  arena <- newEmptyFnArenaST m.origName (resultType m.result) (length m.origParams + 12) 2
  initArg <- case m.loopInit of
    Nothing => pure (the (List UOpId) [])
    Just (iTy, iCv) => do
      ic <- appendFreshPureST arena 0 iTy 0 [] (InstConst iCv)
      pure [ic]
  paramIds <- bindFrameArgsST arena m.origParams
  (retVal, call, loads) <- callWorkerST arena m (initArg ++ paramIds)
  retId <- appendFreshTermST arena 0 TUnit 0 [retVal] InstReturn
  mR0b  <- lookupRegionST arena 0
  whenJustST mR0b (\r0 => putRegionST arena ({ term := retId } r0))
  pure (!(freezeFnArenaST arena), call, loads)

-- 2. Pure single-region continuation inlining directly into return dispatcher switch arm

tryInlinePureContST : RegionId -> List UOpId -> FnGraph -> STFnArena s -> ST s Bool
tryInlinePureContST rArm contArgs cfg dfgArena = do
  let [root] = cfg.regions | _ => pure False
  let True = null root.stmts && null root.decls && length root.args == length contArgs | False => pure False
  let Just exit = lookupNode root.term cfg.nodes | Nothing => pure False
  let body = cfg.nodes
  let True = exit.op == OpTailCall && all (\n => n.nodeId == root.term || opRole n.op == RolePure) body
    | False => pure False
  Just arm <- lookupRegionST dfgArena rArm | Nothing => pure False

  -- Assign the whole body before resolving uses. Until every source is
  -- mapped, the dispatcher must remain untouched for the ordinary call.
  base <- readSTRef dfgArena.nextNode
  let numbered = zip body [base .. base + length body]
  names <- fromListNatMap (definitionCapacity cfg) (zip root.params contArgs ++ map (\(n, i) => (n.nodeId, i)) numbered)
  Just target <- lookupNatMap names root.term | Nothing => pure False
  scopes <- fromListNatMap (S root.rgnId) [(root.rgnId, rArm)]
  Just code <- mapStrictST (relocateNodeST names scopes) body | Nothing => pure False
  forEachST code (putNodeST dfgArena)
  putRegionST dfgArena ({ term := target } arm)
  pure True

-- 3. Return dispatcher `__idr_ret_s<sccId>_r<rtIdx>(vVal : Owned retTy) -> Unit`

buildRetDispatcherST : Nat -> Nat -> ResultFrame -> STVec s Fragment -> List ContRec ->
                       STNatMap s () -> List (SccMember,UOpId,List UOpId) ->
                       STNatMap s ReturnPoint -> STVec s Activation -> ST s Fragment
buildRetDispatcherST sccId rtIdx result fnsVec conts removedConts entries arms evidence = do
  let retTy = resultType result
  dfgArena <- newEmptyFnArenaST (retDispName sccId rtIdx) TUnit 32 (length conts + 4)
  arg <- freshArgST dfgArena retTy Owned
  putRegionST dfgArena (MkRegionNode 0 Nothing RgnFnBody [arg] [] [] 0)
  let vVal = arg.argId
  top <- beginDispatchST dfgArena

  -- Arm 0: external caller sentinel frame
  rSent <- appendFreshChildRegionST dfgArena 0 RgnSwitchArm [] [] 0
  stores <- storeResultST dfgArena rSent top result vVal
  forEachST entries (\(m, call, loads) => whenST (m.index == rtIdx) $ do
    _ <- pushSTVec evidence (initialActivation dfgArena.fnName rSent result vVal stores m.origName call loads)
    pure ())
  uConst  <- emitConstUnitST dfgArena rSent
  sentRet <- appendFreshTermST dfgArena 0 TUnit rSent [uConst] InstReturn
  mRs <- lookupRegionST dfgArena rSent
  whenJustST mRs (\rs => putRegionST dfgArena ({ term := sentRet } rs))

  -- Continuation arms
  contArmsVec <- newSTVec (max 4 (length conts))
  restored <- newSTRef []
  forEachST conts (\cr =>
    whenST (cr.retTy == retTy) $ do
      rArm   <- appendFreshChildRegionST dfgArena 0 RgnSwitchArm [] [] 0
      (loaded, pins) <- restoreCapturesST dfgArena rArm top cr
      let contArgs = loaded ++ [vVal]
      mCfg <- readSTVec fnsVec cr.contFnIdx
      inlined <- case mCfg of
        Nothing  => pure False
        Just cfg => ifST (canInline cr) (tryInlinePureContST rArm contArgs cfg.graph dfgArena) (pure False)
      ifST inlined
        (insertNatMap removedConts cr.contFnIdx ())
        (do tcId <- emitFrameTailCallST dfgArena rArm contArgs cr.contName
            mRn <- lookupRegionST dfgArena rArm
            whenJustST mRn (\rn => putRegionST dfgArena ({ term := tcId } rn)))
      Just arm <- lookupRegionST dfgArena rArm | Nothing => pure ()
      modifySTRef restored (resumeAt arm.term pins)
      let action = if inlined then Inlined else Continue cr.contName
      insertNatMap arms cr.tag (Arm dfgArena.fnName rArm action loaded)
      _ <- pushSTVec contArmsVec (cast cr.tag, rArm)
      pure ())
  contArms <- toListSTVec contArmsVec

  rDef  <- appendFreshChildRegionST dfgArena 0 RgnSwitchArm [] [] 0
  failure <- appendFreshTermST dfgArena 0 TUnit rDef []
               (InstCrash CrashNoClauseMatched (MkLoc dfgArena.fnName 0 0))
  mRd   <- lookupRegionST dfgArena rDef
  whenJustST mRd (\rd => putRegionST dfgArena ({ term := failure } rd))

  let allArms = (0, rSent) :: contArms
  swId <- appendFreshTermST dfgArena 0 TUnit 0 [dispatchTag top] (InstSwitch allArms rDef)
  mR0  <- lookupRegionST dfgArena 0
  whenJustST mR0 (\r0 => putRegionST dfgArena ({ term := swId } r0))
  pure (Built !(freezeFnArenaST dfgArena) !(readSTRef restored) [])

-- 4. A closed accumulator loop can become the worker's entry.

matchPeelHeaderST : STFnArena s -> FnGraph -> ST s (Maybe (RegionId, RegionNode, Ty, ConstVal))
matchPeelHeaderST arena frFg = do
  Just root <- lookupRegionST arena frFg.root | Nothing => pure Nothing
  let ([], [(0, body)]) = (root.stmts, root.decls) | _ => pure Nothing
  Just jump <- lookupNodeST arena root.term | Nothing => pure Nothing
  Just loop <- lookupRegionST arena body | Nothing => pure Nothing
  let Just EnterLoop = transferClass frFg.root [] loop | _ => pure Nothing
  let (InstJump target, ini :: rest) = (jump.instr, jump.src) | _ => pure Nothing
  let acc :: args = loop.args | _ => pure Nothing
  let True = target == body && rest == root.params && map argSpec args == map argSpec root.args
    | False => pure Nothing
  Just value <- lookupNodeST arena ini | Nothing => pure Nothing
  let InstConst literal = value.instr | _ => pure Nothing
  pure (if value.ty == acc.argTy && isImmortalVal value
          then Just (body, loop, value.ty, literal) else Nothing)

peelAccumLoopInPlaceST : FnGraph -> ST s (FnGraph, Maybe (Ty, ConstVal))
peelAccumLoopInPlaceST frFg =
  ifST (any (\nd => nd.op == OpHole) frFg.nodes) (pure (frFg, Nothing)) $ do
    arena <- loadFnArenaST frFg
    mHdr  <- matchPeelHeaderST arena frFg
    case mHdr of
      Nothing => pure (frFg, Nothing)
      Just (loopR, loopRn, initTy, initCv) => do
        nCap0 <- readSTRef arena.nextNode
        rCap0 <- readSTRef arena.nextRgn
        let nCap = max 1 nCap0
        let rCap = max 1 rCap0
        inLoopRgnBS <- computeDescRgnsST arena.rgnMap frFg.regions rCap loopR
        inLoopNdBS  <- newSTBitSet nCap
        forEachST frFg.regions (\r => do
          inR <- testBitST inLoopRgnBS r.rgnId
          whenST inR (forEachST r.args (setBitST inLoopNdBS . argId)))
        forEachST frFg.nodes (\nd => do
          inR <- testBitST inLoopRgnBS nd.home
          whenST inR (setBitST inLoopNdBS nd.nodeId))
        closedRef <- newSTRef True
        forEachST frFg.nodes (\nd => do
          ok0 <- readSTRef closedRef
          whenST ok0 $ do
            inN <- testBitST inLoopNdBS nd.nodeId
            whenST inN $ do
              forEachST nd.src (\u => do
                ok1 <- readSTRef closedRef
                whenST ok1 $ do
                  sIn <- testBitST inLoopNdBS u
                  unlessST sIn (writeSTRef closedRef False))
              forEachST (nodeRefRegions nd) (\t => do
                ok2 <- readSTRef closedRef
                whenST ok2 $ do
                  tIn <- testBitST inLoopRgnBS t
                  unlessST tIn (writeSTRef closedRef False)))
        closed <- readSTRef closedRef
        ifST (not closed) (pure (frFg, Nothing)) $ do
          forEachST frFg.nodes (\nd => do
            let InstJump target = nd.instr | _ => pure ()
            whenST (target == loopR) $ do
              inN <- testBitST inLoopNdBS nd.nodeId
              whenST inN $
                putNodeST arena (mkTermNode nd.nodeId nfMustTail
                  TUnit nd.home nd.src (InstTailCall 0 frFg.fnName)).node)
          forEachST frFg.regions (\r => do
            inR <- testBitST inLoopRgnBS r.rgnId
            ifST inR
              (whenST (r.rgnId == loopR) $
                putRegionST arena ({ parent := Nothing, kind := RgnFnBody } r))
              (deleteRegionST arena r.rgnId))
          writeSTRef arena.rootRef loopR
          -- Keep original IDs: call credits are indexed before peeling.
          forEachST frFg.nodes (\n => do
            live <- testBitST inLoopNdBS n.nodeId
            unlessST live (deleteNodeST arena n.nodeId))
          pure (!(freezeFnArenaST arena), Just (initTy, initCv))

-- 5. Rewrite one cyclic SCC onto the contiguous LIFO frame stack

rewriteFrReturnsST : Nat -> SccMember -> StrMap SccMember -> FnGraph -> ST s FnGraph
rewriteFrReturnsST sccId selfMem memMap frFg0 = do
  let retDisp = retDispName sccId selfMem.index
  arena   <- loadFnArenaST frFg0
  rCap    <- readSTRef arena.nextRgn
  fnRetBS <- computeFnRetRgnsST arena.rgnMap frFg0.regions (max 1 rCap)
  forEachST frFg0.regions (\rn0 => do
    let rid = rn0.rgnId
    isFr <- testBitST fnRetBS rid
    whenST isFr $ do
      mRn <- lookupRegionST arena rid
      whenJustST mRn (\rn => do
        mTn <- lookupNodeST arena rn.term
        whenJustST mTn (\tn =>
          case tn.instr of
            InstReturn => do
              retArg <- case tn.src of
                          (v :: _) => pure v
                          []       => emitConstUnitST arena rid
              putNodeST arena (mkTermNode rn.term nfMustTail TUnit rid [retArg] (InstTailCall 0 retDisp)).node
            InstTailCall fid nm =>
              case smLookup nm memMap of
                Just callee => do
                  newSrc <- case callee.loopInit of
                    Nothing => pure tn.src
                    Just (iTy, iCv) => do
                      ic <- appendFreshPureST arena 0 iTy rid [] (InstConst iCv)
                      pure (ic :: tn.src)
                  putNodeST arena (mkTermNode tn.nodeId (tn.flags .|. nfMustTail)
                    TUnit rid newSrc (InstTailCall 0 callee.frName)).node
                Nothing =>
                  unlessST (nm == selfMem.frName) $ do
                    putNodeST arena (mkStmtNode tn.nodeId (tn.flags .&. complement nfMustTail)
                      (resultType selfMem.result) rid tn.src (InstCall fid nm)).node
                    tcId <- emitFrameTailCallST arena rid [rn.term] retDisp
                    putRegionST arena ({ stmts := rn.stmts ++ [rn.term], term := tcId } rn)
            _ => pure ())))
  freezeFnArenaST arena

-- A declaration may be shared by several suffixes. Finish the body before
-- any predecessor can copy it. Calls in one spine run last-to-first in the
-- planner: a split preserves the IDs of all preceding statements.
inCycle : StrMap SccMember -> UOpNode -> Bool
inCycle members n = case n.instr of
  InstCall _ fn => isJust (smLookup fn members)
  _ => False

splitOrderST : StrMap SccMember -> FnGraph -> ST s (List UOpId)
splitOrderST members fg = do
  arena <- loadFnArenaST fg
  cap <- readSTRef arena.nextRgn
  fnRet <- computeFnRetRgnsST arena.rgnMap fg.regions cap
  loops <- computeInLoopRgnsST arena.rgnMap fg.regions cap
  pending <- newSTIdTable cap (the Nat 0)
  users <- newSTNatMap cap
  ready <- newVisitWorklist cap
  forEachST fg.regions (\r => do
    let depend : RegionId -> ST s ()
        depend dest = do
          modifyIdTable pending r.rgnId S
          consNatMap users dest r.rgnId
    forEachST r.decls (depend . snd)
    forEachST (r.term :: r.stmts) (\u => do
      Just n <- lookupNodeST arena u | Nothing => pure ()
      case n.instr of
        -- The loop's declaration supplies the ownership edge. A backedge
        -- to an active loop does not introduce another region to split.
        InstJump to => do
          Just child <- lookupRegionST arena to | Nothing => pure ()
          unlessST (child.kind == RgnLoop) (depend to)
        _ => forEachST (nodeRefRegions n) depend)
    Z <- readIdTableOr pending r.rgnId 0 | S _ => pure ()
    _ <- pushWorklist ready r.rgnId
    pure ())
  sites <- newSTRef []
  drainVisitOnce ready (\rid => do
    Just r <- lookupRegionST arena rid | Nothing => pure ()
    stage <- testBitST fnRet rid
    loop <- testBitST loops rid
    whenST (stage && not loop) $ forEachST (reverse r.stmts) (\u => do
      Just n <- lookupNodeST arena u | Nothing => pure ()
      whenST (inCycle members n) (modifySTRef sites (u ::)))
    parents <- lookupNatMapOr users rid []
    forEachST parents (\p => do
      S n <- readIdTableOr pending p 0 | Z => pure ()
      writeIdTable pending p n
      whenST (n == 0) $ do
        _ <- pushWorklist ready p
        pure ()))
  pure (reverse !(readSTRef sites))

-- A delay's body runs in a separate evaluator, entered through force.
-- The native stack graph charges that edge to the forcing activation.
-- Loops and array bodies still execute here and cannot hide an unsplit call.
retainsCycle : StrMap SccMember -> FnGraph -> Bool
retainsCycle members fg = case filter (inCycle members) fg.nodes of
  [] => False
  calls => runST (\s => do
    let cap = regionCapacity fg
    regions <- newSTNatMap cap
    forEachST fg.regions (\r => insertNatMap regions r.rgnId r)
    deferred <- computeRgnPredSetST regions fg.regions cap (\r =>
      if r.kind == RgnMemo then RgnStopTrue
      else case r.parent of Nothing => RgnStopFalse; Just _ => RgnFollowParent)
    anyListST (\n => map not (testBitST deferred n.home)) calls)

record Finished (0 members : StrMap SccMember) where
  constructor Closed
  body : Fragment
  0 clear : retainsCycle members body.graph = False

finish : (members : StrMap SccMember) -> Fragment -> Either String (Finished members)
finish members row with (retainsCycle members row.graph) proof present
  _ | True = Left (row.graph.fnName ++ ": unsplit recursive call in continuation")
  _ | False = Right (Closed row present)

data Pieces : (0 members : StrMap SccMember) -> (0 sites : List UOpId) -> Type where
  Worker : Finished members -> Pieces members []
  Resume : ContRec -> Finished members -> Pieces members more -> Pieces members (u :: more)

splitAllST : Nat -> Nat -> Nat -> (members : StrMap SccMember) -> LayoutTable ->
             (source : FnGraph) -> CallCredits source -> ReadCheck -> Fragment ->
             (sites : List UOpId) -> ST s (Either String (Pieces members sites))
splitAllST _ _ _ members _ _ _ _ row [] = pure (map Worker (finish members row))
splitAllST scc tag idx members layouts source credit reads row (u :: us) = do
  Right split <- splitOneCyclicCallSiteST scc tag idx members layouts row
                   (\v => isRight (reads (const False) [v])) source credit u
    | Left e => pure (Left e)
  let Right cont = finish members split.newContFn | Left e => pure (Left e)
  Right tail <- splitAllST scc (S tag) (S idx) members layouts source credit reads split.updatedCaller us
    | Left e => pure (Left e)
  pure (Right (Resume split.newContRec cont tail))

installST : STVec s Fragment -> STVec s ContRec -> Pieces members todo -> ST s ()
installST fs _ (Worker worker) = do
  _ <- pushSTVec fs worker.body
  pure ()
installST fs rows (Resume row cont rest) = do
  _ <- pushSTVec fs cont.body
  _ <- pushSTVec rows row
  installST fs rows rest

lowerCyclicSccST : Nat -> List Nat -> LayoutTable -> STVec s Fragment -> STNatMap s () ->
                   STVec s (g : FnGraph ** CallCredits g) -> STVec s Activation -> ST s (Either String Nat)
lowerCyclicSccST sccId memberIdxs layouts fnsVec removedConts sources evidence = do
  start <- lenSTVec fnsVec
  memsVec   <- newSTVec (max 4 (length memberIdxs))
  frsVec    <- newSTVec (max 4 (length memberIdxs))
  results   <- newSTVec 4
  memMapRef <- newSTRef (the (StrMap SccMember) smEmpty)
  problem <- newSTRef (the (Maybe String) Nothing)
  forEachST memberIdxs (\fi => do
    mFg <- readSTVec fnsVec fi
    whenJustST mFg (\row => do
      let fg = row.graph
      let frName = fg.fnName ++ "__fr"
      let frBase = { fnName := frName, retTy := TUnit } fg
      (frPeeled, mInit) <- peelAccumLoopInPlaceST frBase
      Just (rtIdx, result) <- ensureResultST layouts results fg.retTy
        | Nothing => writeSTRef problem (Just (fg.fnName ++ ": result frame exceeds signed i64"))
      let mem = MkSccMember fi fg.fnName frName fg.params result rtIdx mInit
      _ <- pushSTVec memsVec mem
      _ <- pushSTVec frsVec frPeeled
      modifySTRef memMapRef (smInsert fg.fnName mem)))
  Nothing <- readSTRef problem | Just err => pure (Left err)
  members <- toListSTVec memsVec
  memMap  <- readSTRef memMapRef
  contsVec <- newSTVec 8
  mLen <- lenSTVec memsVec
  forRangeST 0 mLen (\i => do
    Nothing <- readSTRef problem | Just _ => pure ()
    Just mem <- readSTVec memsVec i | Nothing => writeSTRef problem (Just "missing SCC member")
    Just fr <- readSTVec frsVec i | Nothing => writeSTRef problem (Just "missing frame worker")
    Just (source ** credit) <- readSTVec sources mem.fnIdx
      | Nothing => writeSTRef problem (Just "missing original call credits")
    worker <- rewriteFrReturnsST sccId mem memMap fr
    order <- splitOrderST memMap worker
    next <- lenSTVec contsVec
    idx <- lenSTVec fnsVec
    let reads = prepareReads (\t => isTrackedLayoutTy t layouts) source
    Right code <- splitAllST sccId next idx memMap layouts source credit reads (plain worker) order
      | Left err => writeSTRef problem (Just err)
    installST fnsVec contsVec code)
  Nothing <- readSTRef problem | Just err => pure (Left err)
  end <- lenSTVec fnsVec
  conts <- toListSTVec contsVec
  wrappers <- mapListST (\m => do
    (ew, site, loads) <- buildEntryWrapperST m
    _ <- replaceSTVec fnsVec m.fnIdx (plain ew)
    pure (m,site,loads)) members
  arms <- newSTNatMap (S (length conts))
  retCnt <- lenSTVec results
  forRangeST 0 retCnt (\rtIdx => do
    Just rt <- readSTVec results rtIdx | Nothing => pure ()
    disp <- buildRetDispatcherST sccId rtIdx rt fnsVec conts removedConts wrappers arms evidence
    _ <- pushSTVec fnsVec disp
    pure ())
  -- A shared join can duplicate a physical save, but all copies resolve
  -- to the same typed dispatcher arm. Key the receipts by actual terminal.
  forRangeST start end (\i => do
    Just row <- readSTVec fnsVec i | Nothing => writeSTRef problem (Just "missing split worker")
    forEachST row.loans (\grant => do
      Just act <- activationST arms row.graph.fnName grant
        | Nothing => writeSTRef problem (Just "missing frame return arm")
      _ <- pushSTVec evidence act
      pure ()))
  Nothing <- readSTRef problem | Just err => pure (Left err)
  pure (Right (length conts))

-- 6. Top-level frame-cycle planning

||| Plan and lower every non-tail recursive call cycle onto the contiguous LIFO
||| frame stack with explicit frame operations and mandatory tail transfers.
public export
runFrameCyclePlanningWithStats : (source : UIRModule) -> (layouts : LayoutTable) -> Counted source ->
  Either String (m : UIRModule ** (FrameStats, FrameLoans m layouts))
runFrameCyclePlanningWithStats mod0 layouts counted = runST (\s => do
  cg           <- computeCallGraphST {s} mod0
  scratchBS    <- newSTBitSet (max 1 cg.nFns)
  fnsVec       <- fromListSTVec (map plain mod0.fns)
  sources      <- fromListSTVec (countedRows counted)
  evidence     <- newSTVec 4
  removedConts <- newSTNatMap (max 16 cg.nFns)
  sccIdRef     <- newSTRef (the Nat 0)
  cyclesRef    <- newSTRef (the Nat 0)
  opsRef       <- newSTRef (the Nat 0)
  failure <- newSTRef (the (Maybe String) Nothing)
  forEachST cg.sccs (\scc => do
    Nothing <- readSTRef failure | Just _ => pure ()
    hasNt <- sccHasIntraNonTailST cg scratchBS scc
    whenST hasNt $ do
      sccId <- readSTRef sccIdRef
      Right added <- lowerCyclicSccST sccId scc layouts fnsVec removedConts sources evidence
        | Left err => writeSTRef failure (Just err)
      writeSTRef sccIdRef (S sccId)
      modifySTRef cyclesRef S
      modifySTRef opsRef (+ added))
  Nothing <- readSTRef failure | Just err => pure (Left err)
  totalFns <- lenSTVec fnsVec
  outVec   <- newSTVec totalFns
  forRangeST 0 totalFns (\i => do
    isRem <- containsNatMap removedConts i
    unlessST isRem $ do
      mFg <- readSTVec fnsVec i
      whenJustST mFg (\fg => do _ <- pushSTVec outVec fg; pure ()))
  rows <- toListSTVec outVec
  cycles   <- readSTRef cyclesRef
  ops      <- readSTRef opsRef
  acts     <- toListSTVec evidence
  pure (Right (MkUIRModule mod0.entryName mod0.sums (map graph rows) **
               (MkFrameStats cycles ops, Delivered acts rows Refl))))
