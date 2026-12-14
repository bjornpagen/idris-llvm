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
record Fragment where
  constructor Built
  graph : FnGraph
  loans : List Restored

plain : FnGraph -> Fragment
plain f = Built f []

export
data FrameLoans : (0 m : UIRModule) -> (0 layouts : LayoutTable) -> Type where
  Delivered : (rows : List Fragment) ->
              (0 exact : map Fragment.graph rows = m.fns) -> FrameLoans m layouts

export
verifyFrameTransfers : (layouts : LayoutTable) -> (m : UIRModule) ->
                       FrameLoans m layouts -> Either OwnershipError ()
verifyFrameTransfers layouts m (Delivered rows _) =
  let sigs = indexSignatures (map graphSignature m.fns)
  in traverse_ (inspect sigs) rows
  where
    inspect : SortedMap String FnSig -> Fragment -> Either OwnershipError ()
    inspect sigs (Built fg loans) =
      let reads = prepareReads (\t => isTrackedLayoutTy t layouts) fg
          check = case loans of
            [] => reads
            _ => let pins = denseFromKeyed restoredId loans in
                 \credit => reads (\u => credit u || isJust (denseLookup u pins))
      in case verifyTransfers check sigs fg of
        Left err => Left (ErrOwnershipInFunction fg.fnName err)
        Right () => Right ()

-- Helpers

retDispName : Nat -> Nat -> String
retDispName sccId rtIdx = "__idr_ret_s" ++ show sccId ++ "_r" ++ show rtIdx

ensureResultST : LayoutTable -> STVec s ResultFrame -> Ty -> ST s (Nat, ResultFrame)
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
    Just found => pure found
    Nothing => do
      let result = sentinel layouts ty
      idx <- pushSTVec vec result
      pure (idx, result)

-- 1. Entry wrapper: pushes sentinel frame (tag=0), calls `__fr`, loads return slot, pops sentinel

buildEntryWrapperST : SccMember -> ST s FnGraph
buildEntryWrapperST m = do
  arena <- newEmptyFnArenaST m.origName (resultType m.result) (length m.origParams + 12) 2
  initArg <- case m.loopInit of
    Nothing => pure (the (List UOpId) [])
    Just (iTy, iCv) => do
      ic <- appendFreshPureST arena 0 iTy 0 [] (InstConst iCv)
      pure [ic]
  paramIds <- bindFrameArgsST arena m.origParams
  retVal <- callWorkerST arena m (initArg ++ paramIds)
  retId <- appendFreshTermST arena 0 TUnit 0 [retVal] InstReturn
  mR0b  <- lookupRegionST arena 0
  whenJustST mR0b (\r0 => putRegionST arena ({ term := retId } r0))
  freezeFnArenaST arena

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
                       STNatMap s () -> ST s Fragment
buildRetDispatcherST sccId rtIdx result fnsVec conts removedConts = do
  let retTy = resultType result
  dfgArena <- newEmptyFnArenaST (retDispName sccId rtIdx) TUnit 32 (length conts + 4)
  arg <- freshArgST dfgArena retTy Owned
  putRegionST dfgArena (MkRegionNode 0 Nothing RgnFnBody [arg] [] [] 0)
  let vVal = arg.argId
  top <- beginDispatchST dfgArena

  -- Arm 0: external caller sentinel frame
  rSent <- appendFreshChildRegionST dfgArena 0 RgnSwitchArm [] [] 0
  storeResultST dfgArena rSent top result vVal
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
      modifySTRef restored (pins ++)
      let contArgs = loaded ++ [vVal]
      mCfg <- readSTVec fnsVec cr.contFnIdx
      inlined <- case mCfg of
        Nothing  => pure False
        Just cfg => tryInlinePureContST rArm contArgs cfg.graph dfgArena
      ifST inlined
        (insertNatMap removedConts cr.contFnIdx ())
        (do tcId <- emitFrameTailCallST dfgArena rArm contArgs cr.contName
            mRn <- lookupRegionST dfgArena rArm
            whenJustST mRn (\rn => putRegionST dfgArena ({ term := tcId } rn)))
      _ <- pushSTVec contArmsVec (cast cr.tag, rArm)
      pure ())
  contArms <- toListSTVec contArmsVec

  -- Default arm: trusted unreachable
  rDef  <- appendFreshChildRegionST dfgArena 0 RgnSwitchArm [] [] 0
  unrId <- appendFreshTermST dfgArena 0 TUnit rDef [] (InstUnreachable True)
  mRd   <- lookupRegionST dfgArena rDef
  whenJustST mRd (\rd => putRegionST dfgArena ({ term := unrId } rd))

  let allArms = (0, rSent) :: contArms
  swId <- appendFreshTermST dfgArena 0 TUnit 0 [dispatchTag top] (InstSwitch allArms rDef)
  mR0  <- lookupRegionST dfgArena 0
  whenJustST mR0 (\r0 => putRegionST dfgArena ({ term := swId } r0))
  pure (Built !(freezeFnArenaST dfgArena) !(readSTRef restored))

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
        removedBS   <- newSTBitSet nCap
        forEachST frFg.regions (\r => do
          inR <- testBitST inLoopRgnBS r.rgnId
          whenST inR (forEachST r.args (setBitST inLoopNdBS . argId)))
        forEachST frFg.nodes (\nd => do
          inR <- testBitST inLoopRgnBS nd.home
          ifST inR (setBitST inLoopNdBS nd.nodeId) (setBitST removedBS nd.nodeId))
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
                putNodeST arena (mkTermNode nd.nodeId (nfMustTail .|. nfFrameStack)
                  TUnit nd.home nd.src (InstTailCall 0 frFg.fnName)).node)
          forEachST frFg.regions (\r => do
            inR <- testBitST inLoopRgnBS r.rgnId
            ifST inR
              (whenST (r.rgnId == loopR) $
                putRegionST arena ({ parent := Nothing, kind := RgnFnBody } r))
              (deleteRegionST arena r.rgnId))
          writeSTRef arena.rootRef loopR
          fgComp <- compactFnArenaST arena removedBS
          pure (fgComp, Just (initTy, initCv))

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
              putNodeST arena (mkTermNode rn.term (nfMustTail .|. nfFrameStack) TUnit rid [retArg] (InstTailCall 0 retDisp)).node
            InstTailCall fid nm =>
              case smLookup nm memMap of
                Just callee => do
                  newSrc <- case callee.loopInit of
                    Nothing => pure tn.src
                    Just (iTy, iCv) => do
                      ic <- appendFreshPureST arena 0 iTy rid [] (InstConst iCv)
                      pure (ic :: tn.src)
                  putNodeST arena (mkTermNode tn.nodeId (tn.flags .|. nfMustTail .|. nfFrameStack)
                    TUnit rid newSrc (InstTailCall 0 callee.frName)).node
                Nothing =>
                  unlessST (nm == selfMem.frName) $ do
                    putNodeST arena (mkStmtNode tn.nodeId (tn.flags .&. complement nfMustTail)
                      (resultType selfMem.result) rid tn.src (InstCall fid nm)).node
                    tcId <- emitFrameTailCallST arena rid [rn.term] retDisp
                    putRegionST arena ({ stmts := rn.stmts ++ [rn.term], term := tcId } rn)
            _ => pure ())))
  freezeFnArenaST arena

countCallsInFn : FnGraph -> Nat
countCallsInFn fg = go 0 fg.nodes
  where
    go : Nat -> List UOpNode -> Nat
    go acc [] = acc
    go acc (n :: ns) = go (if n.op == OpCall then S acc else acc) ns

lowerCyclicSccST : Nat -> List Nat -> LayoutTable -> STVec s Fragment -> STRef s Nat -> STNatMap s () ->
                   ST s (Either String (Bool, Nat))
lowerCyclicSccST sccId memberIdxs layouts fnsVec moduleCalls removedConts = do
  baseLen   <- lenSTVec fnsVec
  memsVec   <- newSTVec (max 4 (length memberIdxs))
  frsVec    <- newSTVec (max 4 (length memberIdxs))
  results   <- newSTVec 4
  memMapRef <- newSTRef (the (StrMap SccMember) smEmpty)
  forEachST memberIdxs (\fi => do
    mFg <- readSTVec fnsVec fi
    whenJustST mFg (\row => do
      let fg = row.graph
      let frName = fg.fnName ++ "__fr"
      let frBase = { fnName := frName, retTy := TUnit } fg
      (frPeeled, mInit) <- peelAccumLoopInPlaceST frBase
      (rtIdx, result) <- ensureResultST layouts results fg.retTy
      let mem = MkSccMember fi fg.fnName frName fg.params result rtIdx mInit
      _ <- pushSTVec memsVec mem
      _ <- pushSTVec frsVec frPeeled
      modifySTRef memMapRef (smInsert fg.fnName mem)))
  members <- toListSTVec memsVec
  memMap  <- readSTRef memMapRef
  workStk   <- newSTVec (max 8 (length members * 2))
  callsRef  <- newSTRef (the Nat 0)
  mLen <- lenSTVec memsVec
  forRangeST 0 mLen (\i => do
    mMem <- readSTVec memsVec i
    mFr  <- readSTVec frsVec i
    case (mMem, mFr) of
      (Just mem, Just fr) => do
        fr1 <- rewriteFrReturnsST sccId mem memMap fr
        modifySTRef callsRef (+ countCallsInFn fr1)
        frIdx <- pushSTVec fnsVec (plain fr1)
        _ <- pushSTVec workStk frIdx
        pure ()
      _ => pure ())
  -- Only wrappers replace functions below baseLen. Splits mutate the
  -- appended suffix, so a rollback leaves the original count intact.
  baseCalls <- readSTRef moduleCalls
  frCalls <- readSTRef callsRef
  let totalCallBound = S (16 * (baseCalls + frCalls) + 4 * length members + 64)
  contsVec   <- newSTVec 8
  nextTagRef <- newSTRef (the Nat 1)
  problem <- newSTRef (the (Maybe String) Nothing)
  whileFuelST totalCallBound $ do
    mIdx <- popSTVec workStk
    case mIdx of
      Nothing => pure False
      Just fIdx => do
        Just row <- readSTVec fnsVec fIdx
          | Nothing => do writeSTRef problem (Just "missing recursive worker"); pure False
        newContIdx <- lenSTVec fnsVec
        nextTag <- readSTRef nextTagRef
        let reads = prepareReads (\t => isTrackedLayoutTy t layouts) row.graph
        Right mRes <- splitOneCyclicCallSiteST sccId nextTag newContIdx memMap layouts row.graph
                        (\u => isRight (reads (const False) [u]))
          | Left err => do writeSTRef problem (Just err); pure False
        whenJustST mRes (\res => do
          _ <- replaceSTVec fnsVec fIdx (plain res.updatedCaller)
          _ <- pushSTVec fnsVec (plain res.newContFn)
          _ <- pushSTVec contsVec res.newContRec
          writeSTRef nextTagRef (S nextTag)
          _ <- pushSTVec workStk newContIdx
          _ <- pushSTVec workStk fIdx
          pure ())
        pure True
  Nothing <- readSTRef problem | Just err => pure (Left err)
  Z <- lenSTVec workStk | S _ => pure (Left ("unfinished frame splits in SCC " ++ show sccId))
  contCnt <- lenSTVec contsVec
  ifST (contCnt == 0)
    (do curLen <- lenSTVec fnsVec
        forRangeST baseLen curLen (\_ => do _ <- popSTVec fnsVec; pure ())
        pure (Right (False, 0)))
    (do forEachST members (\m => do
          ew <- buildEntryWrapperST m
          prev <- replaceSTVec fnsVec m.fnIdx (plain ew)
          whenJustST prev (\old =>
            modifySTRef moduleCalls (\n => minus n (countCallsInFn old.graph) + countCallsInFn ew)))
        conts  <- toListSTVec contsVec
        retCnt <- lenSTVec results
        forRangeST 0 retCnt (\rtIdx => do
          mRt <- readSTVec results rtIdx
          whenJustST mRt (\rt => do
            disp <- buildRetDispatcherST sccId rtIdx rt fnsVec conts removedConts
            _ <- pushSTVec fnsVec disp
            pure ()))
        -- A continuation can copy a shared join. Count the final suffix
        -- directly, including continuations retained until compaction.
        kept <- readSTRef moduleCalls
        totalCalls <- foldSTVecFrom baseLen (\n, _, row => n + countCallsInFn row.graph) kept fnsVec
        writeSTRef moduleCalls totalCalls
        pure (Right (True, contCnt)))

-- 6. Top-level frame-cycle planning

||| Plan and lower every non-tail recursive call cycle onto the contiguous LIFO
||| frame stack (`OpFrameOp` + `NF_MUST_TAIL` + `NF_FRAME_STACK`).
public export
runFrameCyclePlanningWithStats : UIRModule -> (layouts : LayoutTable) ->
  Either String (m : UIRModule ** (FrameStats, FrameLoans m layouts))
runFrameCyclePlanningWithStats mod0 layouts = runST (\s => do
  cg           <- computeCallGraphST {s} mod0
  scratchBS    <- newSTBitSet (max 1 cg.nFns)
  fnsVec       <- fromListSTVec (map plain mod0.fns)
  moduleCalls  <- newSTRef (foldl (\n, fg => n + countCallsInFn fg) 0 mod0.fns)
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
      Right (ok, added) <- lowerCyclicSccST sccId scc layouts fnsVec moduleCalls removedConts
        | Left err => writeSTRef failure (Just err)
      whenST ok $ do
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
  pure (Right (MkUIRModule mod0.entryName mod0.sums (map graph rows) **
               (MkFrameStats cycles ops, Delivered rows Refl))))

public export
runFrameCyclePlanning : UIRModule -> LayoutTable -> Either String UIRModule
runFrameCyclePlanning mod layouts = do
  (result ** _) <- runFrameCyclePlanningWithStats mod layouts
  Right result
