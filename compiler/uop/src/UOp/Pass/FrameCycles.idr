-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural call-graph Tarjan SCC detection for non-tail recursive call
||| cycles, thin sentinel-frame entry wrappers, return dispatchers
||| (`__idr_ret_s<N>_r<M>`) with pure-continuation inlining, and cyclic SCC
||| orchestration in flat O(1) `Linear.ST` (`STTables`).
module UOp.Pass.FrameCycles

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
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

-- Helpers

retDispName : Nat -> Nat -> String
retDispName sccId rtIdx = "__idr_ret_s" ++ show sccId ++ "_r" ++ show rtIdx

ensureRetTyST : STVec s Ty -> Ty -> ST s Nat
ensureRetTyST vec ty = do
  n <- lenSTVec vec
  foundRef <- newSTRef (the (Maybe Nat) Nothing)
  forRangeST 0 n (\i => do
    cur <- readSTRef foundRef
    whenST (isNothing cur) $ do
      mt <- readSTVec vec i
      whenJustST mt (\t => whenST (t == ty) (writeSTRef foundRef (Just i))))
  mHit <- readSTRef foundRef
  case mHit of
    Just idx => pure idx
    Nothing  => pushSTVec vec ty

-- 1. Entry wrapper: pushes sentinel frame (tag=0), calls `__fr`, loads return slot, pops sentinel

buildEntryWrapperST : SccMember -> LayoutTable -> ST s FnGraph
buildEntryWrapperST m layouts = do
  arena <- newEmptyFnArenaST m.origName m.origRetTy (length m.origParams + 12) 2
  initArg <- case m.loopInit of
    Nothing => pure (the (List UOpId) [])
    Just (iTy, iCv) => do
      ic <- appendFreshNodeST arena 0 iTy 0 [] (InstConst iCv)
      pure [ic]
  paramIdsVec <- newSTVec (max 4 (length m.origParams))
  forEachST m.origParams (\(ty, mode) => do
    pid <- addFrameFnParamST arena ty mode
    _ <- pushSTVec paramIdsVec pid
    pure ())
  paramIds <- toListSTVec paramIdsVec
  let pIds      = initArg ++ paramIds
  let retSz     = layoutTySize layouts m.origRetTy
  let slotBytes = if retSz > 0 then alignUpWord (max retSz kWordBytes) else 0
  let sentBytes = slotBytes + kWordBytes
  sfp <- emitFrameOpST arena 0 (TInt W64 Signed) FramePush sentBytes [] True
  c0  <- emitConstI64ST arena 0 0
  _   <- emitFrameOpST arena 0 TUnit FrameFieldStore slotBytes [sfp, c0] True
  callId <- appendFreshNodeST arena nfFrameStack TUnit 0 pIds (InstCall 0 m.frName)
  mR0a <- lookupRegionST arena 0
  whenJustST mR0a (\r0 => putRegionST arena ({ stmts := r0.stmts ++ [callId] } r0))
  retVal <- ifST (retSz > 0)
              (emitFrameOpST arena 0 m.origRetTy FrameFieldLoad 0 [sfp] True)
              (case m.origRetTy of
                 TSum sid => appendFreshNodeST arena 0 m.origRetTy 0 [] (InstConst (CAtom sid 0))
                 _        => emitConstUnitST arena 0)
  _     <- emitFrameOpST arena 0 TUnit FramePop sentBytes [] True
  retId <- appendFreshNodeST arena 0 TUnit 0 [retVal] InstReturn
  mR0b  <- lookupRegionST arena 0
  whenJustST mR0b (\r0 => putRegionST arena ({ term := retId } r0))
  freezeFnArenaST arena

-- 2. Pure single-region continuation inlining directly into return dispatcher switch arm

tryInlinePureContST : RegionId -> List UOpId -> FnGraph -> STFnArena s -> ST s Bool
tryInlinePureContST rArm contArgs cfg dfgArena =
  case cfg.regions of
    [r0] =>
      ifST (not (isNil r0.stmts) || length r0.params /= length contArgs) (pure False) $
        case lookupNode r0.term cfg.nodes of
          Nothing => pure False
          Just ct =>
            let allPure = ct.op == OpTailCall &&
                  all (\nd => nd.nodeId == ct.nodeId || nd.op == OpParam || opRole nd.op == RolePure) cfg.nodes
            in ifST (not allPure) (pure False) $ do
                 let nCap = max 4 (nextNodeIdT cfg)
                 nodeMap   <- newSTNatMap nCap
                 clonedIds <- newSTVec (max 4 (length cfg.nodes))
                 forEachST (zip r0.params contArgs) (\(p, a) => insertNatMap nodeMap p a)
                 forEachST cfg.nodes (\nd =>
                   unlessST (nd.op == OpParam) $ do
                     nid <- appendFreshNodeST dfgArena nd.flags nd.ty rArm nd.src nd.instr
                     insertNatMap nodeMap nd.nodeId nid
                     _ <- pushSTVec clonedIds nid
                     pure ())
                 cLen <- lenSTVec clonedIds
                 forRangeST 0 cLen (\i => do
                   mNid <- readSTVec clonedIds i
                   whenJustST mNid (\nid => do
                     mNd <- lookupNodeST dfgArena nid
                     whenJustST mNd (\nd => do
                       src' <- mapListST (\u => lookupNatMapOr nodeMap u u) nd.src
                       putNodeST dfgArena ({ src := src' } nd))))
                 newTerm <- lookupNatMapOr nodeMap ct.nodeId ct.nodeId
                 mArm <- lookupRegionST dfgArena rArm
                 case mArm of
                   Nothing => pure False
                   Just armRn => do
                     putRegionST dfgArena ({ term := newTerm } armRn)
                     pure True
    _ => pure False

-- 3. Return dispatcher `__idr_ret_s<sccId>_r<rtIdx>(vVal : Owned retTy) -> Unit`

buildRetDispatcherST : Nat -> Nat -> Ty -> STVec s FnGraph -> List ContRec ->
                       LayoutTable -> STNatMap s () -> ST s FnGraph
buildRetDispatcherST sccId rtIdx retTy fnsVec conts layouts removedConts = do
  dfgArena <- newEmptyFnArenaST (retDispName sccId rtIdx) TUnit 32 (length conts + 4)
  vVal   <- addFrameFnParamST dfgArena retTy Owned
  topId  <- emitFrameOpST dfgArena 0 (TInt W64 Signed) FrameTop 0 [] True
  tagPtr <- emitSubI64ST dfgArena 0 topId kWordBytes
  tagId  <- emitFrameOpST dfgArena 0 (TInt W64 Signed) FrameFieldLoad 0 [tagPtr] True

  -- Arm 0: external caller sentinel frame
  rSent <- appendFreshRegionST dfgArena (Just 0) RgnSwitchArm [] [] 0
  let retSz = layoutTySize layouts retTy
  whenST (retSz > 0) $ do
    let sentBytes = alignUpWord (max retSz kWordBytes) + kWordBytes
    retSlotPtr <- emitSubI64ST dfgArena rSent topId sentBytes
    _ <- emitFrameOpST dfgArena rSent TUnit FrameFieldStore 0 [retSlotPtr, vVal] True
    pure ()
  uConst  <- emitConstUnitST dfgArena rSent
  sentRet <- appendFreshNodeST dfgArena 0 TUnit rSent [uConst] InstReturn
  mRs <- lookupRegionST dfgArena rSent
  whenJustST mRs (\rs => putRegionST dfgArena ({ term := sentRet } rs))

  -- Continuation arms
  contArmsVec <- newSTVec (max 4 (length conts))
  forEachST conts (\cr =>
    whenST (cr.retTy == retTy) $ do
      rArm   <- appendFreshRegionST dfgArena (Just 0) RgnSwitchArm [] [] 0
      baseId <- emitSubI64ST dfgArena rArm topId cr.frameBytes
      loadedVec <- newSTVec (max 4 (length cr.fields))
      forEachST cr.fields (\(off, fTy) => do
        lid <- emitFrameOpST dfgArena rArm fTy FrameFieldLoad off [baseId] True
        _ <- pushSTVec loadedVec lid
        pure ())
      loaded <- toListSTVec loadedVec
      _ <- emitFrameOpST dfgArena rArm TUnit FramePop cr.frameBytes [] True
      let contArgs = loaded ++ [vVal]
      mCfg <- readSTVec fnsVec cr.contFnIdx
      inlined <- case mCfg of
        Nothing  => pure False
        Just cfg => tryInlinePureContST rArm contArgs cfg dfgArena
      ifST inlined
        (insertNatMap removedConts cr.contFnIdx ())
        (do tcId <- emitFrameTailCallST dfgArena rArm contArgs cr.contName
            mRn <- lookupRegionST dfgArena rArm
            whenJustST mRn (\rn => putRegionST dfgArena ({ term := tcId } rn)))
      _ <- pushSTVec contArmsVec (cast cr.tag, rArm)
      pure ())
  contArms <- toListSTVec contArmsVec

  -- Default arm: trusted unreachable
  rDef  <- appendFreshRegionST dfgArena (Just 0) RgnSwitchArm [] [] 0
  unrId <- appendFreshNodeST dfgArena 0 TUnit rDef [] (InstUnreachable True)
  mRd   <- lookupRegionST dfgArena rDef
  whenJustST mRd (\rd => putRegionST dfgArena ({ term := unrId } rd))

  let allArms = (0, rSent) :: contArms
  swId <- appendFreshNodeST dfgArena 0 TUnit 0 [tagId] (InstSwitch allArms rDef)
  mR0  <- lookupRegionST dfgArena 0
  whenJustST mR0 (\r0 => putRegionST dfgArena ({ term := swId } r0))
  freezeFnArenaST dfgArena

-- 4. Optional AccumLoop peeling into `__fr` worker (matching `FrameCycles.cpp`)

matchPeelHeaderST : STFnArena s -> FnGraph -> ST s (Maybe (RegionId, RegionNode, Ty, ConstVal))
matchPeelHeaderST arena frFg = do
  mRoot <- lookupRegionST arena frFg.root
  case mRoot of
    Nothing => pure Nothing
    Just rootRn =>
      case rootRn.stmts of
        [lpId] => do
          mLp  <- lookupNodeST arena lpId
          mJmp <- lookupNodeST arena rootRn.term
          case (mLp, mJmp) of
            (Just lpNd, Just jmpNd) =>
              case (lpNd.op, lpNd.arg, jmpNd.op, jmpNd.arg) of
                (OpLoop, ArgRegion loopR, OpJump, ArgJump jR) =>
                  ifST (jR /= loopR) (pure Nothing) $ do
                    mLoopRn <- lookupRegionST arena loopR
                    case mLoopRn of
                      Nothing => pure Nothing
                      Just loopRn =>
                        ifST (loopRn.kind /= RgnLoop || loopRn.parent /= Just frFg.root
                              || length jmpNd.src /= S (length rootRn.params)
                              || length loopRn.params /= length jmpNd.src)
                          (pure Nothing) $
                          case jmpNd.src of
                            (initId :: restArgs) =>
                              ifST (restArgs /= rootRn.params) (pure Nothing) $ do
                                mInit <- lookupNodeST arena initId
                                pure $ case mInit of
                                  Just initNd => case (initNd.op, initNd.arg) of
                                    (OpConst, ArgConst initCv) => Just (loopR, loopRn, initNd.ty, initCv)
                                    _                          => Nothing
                                  Nothing => Nothing
                            [] => pure Nothing
                _ => pure Nothing
            _ => pure Nothing
        _ => pure Nothing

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
              forEachST (argRegions nd.arg) (\t => do
                ok2 <- readSTRef closedRef
                whenST ok2 $ do
                  tIn <- testBitST inLoopRgnBS t
                  unlessST tIn (writeSTRef closedRef False)))
        closed <- readSTRef closedRef
        ifST (not closed) (pure (frFg, Nothing)) $ do
          newParamsVec <- newSTVec (max 4 (length loopRn.params))
          forEachST loopRn.params (\p => do
            mPn <- lookupNodeST arena p
            whenJustST mPn (\pn => do
              let mode = case pn.arg of ArgParamSlot _ m => m; _ => Owned
              _ <- pushSTVec newParamsVec (pn.ty, mode)
              pure ()))
          newParams <- toListSTVec newParamsVec
          forEachST frFg.nodes (\nd =>
            whenST (nd.op == OpJump && nd.arg == ArgJump loopR) $ do
              inN <- testBitST inLoopNdBS nd.nodeId
              whenST inN $
                putNodeST arena ({ flags := nfMustTail .|. nfFrameStack
                                 , ty := TUnit
                                 , instr := InstTailCall 0 frFg.fnName } nd))
          forEachST frFg.regions (\r => do
            inR <- testBitST inLoopRgnBS r.rgnId
            ifST inR
              (whenST (r.rgnId == loopR) $
                putRegionST arena ({ parent := Nothing, kind := RgnFnBody } r))
              (deleteRegionST arena r.rgnId))
          writeSTRef arena.rootRef loopR
          writeSTRef arena.paramsRef newParams
          fgComp <- compactFnArenaST arena removedBS
          pure (fgComp, Just (initTy, initCv))

-- 5. Rewrite one cyclic SCC onto the contiguous LIFO frame stack

rewriteFrReturnsST : Nat -> SccMember -> StrMap SccMember -> STVec s Ty -> FnGraph -> ST s FnGraph
rewriteFrReturnsST sccId selfMem memMap retTysVec frFg0 = do
  rtIdx <- ensureRetTyST retTysVec selfMem.origRetTy
  let retDisp = retDispName sccId rtIdx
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
          case (tn.op, tn.arg) of
            (OpReturn, _) => do
              retArg <- case tn.src of
                          (v :: _) => pure v
                          []       => emitConstUnitST arena rid
              putNodeST arena (MkUOpNode rn.term (nfMustTail .|. nfFrameStack) TUnit rid [retArg] (InstTailCall 0 retDisp))
            (OpTailCall, ArgCall fid nm) =>
              case smLookup nm memMap of
                Just callee => do
                  newSrc <- case callee.loopInit of
                    Nothing => pure tn.src
                    Just (iTy, iCv) => do
                      ic <- appendFreshNodeST arena 0 iTy rid [] (InstConst iCv)
                      pure (ic :: tn.src)
                  putNodeST arena ({ src := newSrc
                                   , instr := InstTailCall 0 callee.frName
                                   , flags := tn.flags .|. nfMustTail .|. nfFrameStack } tn)
                Nothing =>
                  unlessST (nm == selfMem.frName) $ do
                    putNodeST arena ({ instr := InstCall fid nm, ty := selfMem.origRetTy
                                     , flags := tn.flags .&. complement nfMustTail } tn)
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

lowerCyclicSccST : Nat -> List Nat -> LayoutTable -> STVec s FnGraph -> STRef s Nat -> STNatMap s () ->
                   ST s (Bool, Nat)
lowerCyclicSccST sccId memberIdxs layouts fnsVec moduleCalls removedConts = do
  baseLen   <- lenSTVec fnsVec
  memsVec   <- newSTVec (max 4 (length memberIdxs))
  frsVec    <- newSTVec (max 4 (length memberIdxs))
  memMapRef <- newSTRef (the (StrMap SccMember) smEmpty)
  forEachST memberIdxs (\fi => do
    mFg <- readSTVec fnsVec fi
    whenJustST mFg (\fg => do
      let frName = fg.fnName ++ "__fr"
      let frBase = { fnName := frName, retTy := TUnit } fg
      (frPeeled, mInit) <- peelAccumLoopInPlaceST frBase
      let mem = MkSccMember fi fg.fnName frName fg.params fg.retTy mInit
      _ <- pushSTVec memsVec mem
      _ <- pushSTVec frsVec frPeeled
      modifySTRef memMapRef (smInsert fg.fnName mem)))
  members <- toListSTVec memsVec
  memMap  <- readSTRef memMapRef
  retTysVec <- newSTVec 4
  workStk   <- newSTVec (max 8 (length members * 2))
  callsRef  <- newSTRef (the Nat 0)
  mLen <- lenSTVec memsVec
  forRangeST 0 mLen (\i => do
    mMem <- readSTVec memsVec i
    mFr  <- readSTVec frsVec i
    case (mMem, mFr) of
      (Just mem, Just fr) => do
        fr1 <- rewriteFrReturnsST sccId mem memMap retTysVec fr
        modifySTRef callsRef (+ countCallsInFn fr1)
        frIdx <- pushSTVec fnsVec fr1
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
  whileFuelST totalCallBound $ do
    mIdx <- popSTVec workStk
    case mIdx of
      Nothing => pure False
      Just fIdx => do
        mFg <- readSTVec fnsVec fIdx
        whenJustST mFg (\fg => do
          newContIdx <- lenSTVec fnsVec
          nextTag    <- readSTRef nextTagRef
          mRes <- splitOneCyclicCallSiteST sccId nextTag newContIdx memMap layouts fg
          whenJustST mRes (\res => do
            prev <- replaceSTVec fnsVec fIdx res.updatedCaller
            whenJustST prev (\_ => do
              _ <- pushSTVec fnsVec res.newContFn
              _ <- ensureRetTyST retTysVec res.callRetTy
              _ <- pushSTVec contsVec res.newContRec
              writeSTRef nextTagRef (S nextTag)
              _ <- pushSTVec workStk newContIdx
              _ <- pushSTVec workStk fIdx
              pure ())))
        pure True
  contCnt <- lenSTVec contsVec
  ifST (contCnt == 0)
    (do curLen <- lenSTVec fnsVec
        forRangeST baseLen curLen (\_ => do _ <- popSTVec fnsVec; pure ())
        pure (False, 0))
    (do forEachST members (\m => do
          ew <- buildEntryWrapperST m layouts
          prev <- replaceSTVec fnsVec m.fnIdx ew
          whenJustST prev (\old =>
            modifySTRef moduleCalls (\n => minus n (countCallsInFn old) + countCallsInFn ew)))
        conts  <- toListSTVec contsVec
        retCnt <- lenSTVec retTysVec
        forRangeST 0 retCnt (\rtIdx => do
          mRt <- readSTVec retTysVec rtIdx
          whenJustST mRt (\rt => do
            disp <- buildRetDispatcherST sccId rtIdx rt fnsVec conts layouts removedConts
            _ <- pushSTVec fnsVec disp
            pure ()))
        -- A continuation can copy a shared join. Count the final suffix
        -- directly, including continuations retained until compaction.
        kept <- readSTRef moduleCalls
        totalCalls <- foldSTVecFrom baseLen (\n, _, fg => n + countCallsInFn fg) kept fnsVec
        writeSTRef moduleCalls totalCalls
        pure (True, contCnt))

-- 6. Top-level frame-cycle planning

||| Plan and lower every non-tail recursive call cycle onto the contiguous LIFO
||| frame stack (`OpFrameOp` + `NF_MUST_TAIL` + `NF_FRAME_STACK`).
public export
runFrameCyclePlanningWithStats : UIRModule -> LayoutTable -> (UIRModule, FrameStats)
runFrameCyclePlanningWithStats mod0 layouts = runST (\s => do
  cg           <- computeCallGraphST {s} mod0
  scratchBS    <- newSTBitSet (max 1 cg.nFns)
  fnsVec       <- fromListSTVec mod0.fns
  moduleCalls  <- newSTRef (foldl (\n, fg => n + countCallsInFn fg) 0 mod0.fns)
  removedConts <- newSTNatMap (max 16 cg.nFns)
  sccIdRef     <- newSTRef (the Nat 0)
  cyclesRef    <- newSTRef (the Nat 0)
  opsRef       <- newSTRef (the Nat 0)
  forEachST cg.sccs (\scc => do
    hasNt <- sccHasIntraNonTailST cg scratchBS scc
    whenST hasNt $ do
      sccId <- readSTRef sccIdRef
      (ok, added) <- lowerCyclicSccST sccId scc layouts fnsVec moduleCalls removedConts
      whenST ok $ do
        writeSTRef sccIdRef (S sccId)
        modifySTRef cyclesRef S
        modifySTRef opsRef (+ added))
  totalFns <- lenSTVec fnsVec
  outVec   <- newSTVec totalFns
  forRangeST 0 totalFns (\i => do
    isRem <- containsNatMap removedConts i
    unlessST isRem $ do
      mFg <- readSTVec fnsVec i
      whenJustST mFg (\fg => do _ <- pushSTVec outVec fg; pure ()))
  fnsFinal <- toListSTVec outVec
  cycles   <- readSTRef cyclesRef
  ops      <- readSTRef opsRef
  pure ({ fns := fnsFinal } mod0, MkFrameStats cycles ops))

public export
runFrameCyclePlanning : UIRModule -> LayoutTable -> UIRModule
runFrameCyclePlanning mod layouts = Builtin.fst (runFrameCyclePlanningWithStats mod layouts)
