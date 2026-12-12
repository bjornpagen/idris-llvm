-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural function inlining, known-constructor arm peeling, chained
||| constructor-dispatch fusion, invariant constructor specialization,
||| non-escaping memo inlining, and pure CAF memoization backed by rank-2
||| `Linear.ST` flat O(1) tables (100% total, zero escape hatches).
module UOp.Pass.Inline

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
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
import public UOp.Pass.InlineFuse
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
  names <- readSTRef env.fnByNameRef
  let exposed : Ty -> UOpId -> Bool
      exposed (TSum _) u = any ((== u) . fst) fields
      exposed _ _ = False
  forwards <- anyListST (\nd => case nd.arg of
    ArgCall _ nm => do
      Just i <- pure (smLookup nm names) | Nothing => pure True
      Just target <- lookupST env.fnsTbl i | Nothing => pure True
      pure (passesToUniqueParam exposed target.params nd.src)
    _ => pure False) nodes
  pure $ if forwards && (length (filter (== arg) site.src) /= 1 ||
                         any (\nd => nd.nodeId /= site.nodeId && elem arg nd.src) caller.nodes)
           then Nothing else plan
preserveFieldOwners _ _ _ _ plan = pure plan

tryPeelAtST : STInlineEnv s -> Nat -> FnGraph -> Nat -> STTable s UOpNode ->
              STTable s RegionNode -> RegionId -> Nat -> UOpId -> Nat -> FnGraph ->
              Bool -> ST s (Maybe (FnGraph, Bool))
tryPeelAtST env callerIdx caller rLim cNM cRM curR si siteId ci callee isCall = do
  pc <- getPeelCountST env callerIdx ci
  ifST (pc >= 8) (pure Nothing) (do
    msNd <- lookupST cNM siteId
    case msNd of
      Nothing  => pure Nothing
      Just sNd => do
        inf <- lookupOrST env.infoTbl ci emptyInlineInfo
        case inf.switchParamIdx of
          Nothing    => pure Nothing
          Just swIdx =>
            case nthList swIdx sNd.src of
              Nothing   => pure Nothing
              Just argU => do
                kc <- findKnownConST rLim cNM cRM curR argU
                case kc of
                  Nothing               => pure Nothing
                  Just (sid, cid, flds) =>
                    case fastRootRegion callee >>= (\r => lookupNode r.term callee.nodes) of
                      Nothing     => pure Nothing
                      Just swTerm => do
                        let armR = switchArmFor swTerm (cast cid)
                        plan <- canPeelArmST callee armR swIdx sid cid flds isCall False
                        mPlan <- preserveFieldOwners env caller sNd argU plan
                        case mPlan of
                          Nothing     => pure Nothing
                          Just (MkPeelPlan fSubst _ regions) => do
                            let baseLen  = length caller.nodes
                                multiArm = isCall && length regions > 1
                            caller' <- ifST multiArm
                                         (spliceCallWithJoinST caller callee curR si sNd.src armR fSubst)
                                         (spliceSubgraphST caller callee curR armR sNd.src fSubst isCall si True)
                            let added = drop baseLen caller'.nodes
                            retireOrDecST env ci False added
                            incPeelCountST env callerIdx ci
                            modifySTRef env.statsRef (\st => { armsPeeled $= S } st)
                            pure (Just (caller', multiArm)))

reloadCallerTablesST : FnGraph -> STTable s UOpNode -> STTable s RegionNode -> ST s ()
reloadCallerTablesST g cNM cRM = do
  clearST cNM; clearST cRM
  forEachST g.nodes (\nd => insertST cNM nd.nodeId nd)
  forEachST g.regions (\rn => insertST cRM rn.rgnId rn)

processCallerST : TypeEnv -> STInlineEnv s -> Nat -> ST s Bool
processCallerST tenv env callerIdx = do
  dead <- containsST env.deadTbl callerIdx
  ifST dead (pure False) (do
    mCaller <- lookupST env.fnsTbl callerIdx
    case mCaller of
      Nothing      => pure False
      Just caller0 =>
        ifST (not (any isCallNode caller0.nodes)) (pure False) (do
          callerRef  <- newSTRef caller0
          changedRef <- newSTRef False
          cNM        <- loadNodeTblST caller0.nodes
          cRM        <- loadRgnTblST caller0.regions
          riRef      <- newSTRef (the Nat 0)
          let rFuel = S (length caller0.regions * 4 + 64)
          whileFuelST rFuel (do
            ri     <- readSTRef riRef
            caller <- readSTRef callerRef
            ifST (ri >= length caller.regions) (pure False) (do
              startSiRef <- newSTRef (the Nat 0)
              whileFuelST 64 (do
                clr     <- readSTRef callerRef
                startSi <- readSTRef startSiRef
                mrn     <- lookupST cRM ri
                case mrn of
                  Nothing => pure False
                  Just rn => do
                    let rLim      = S (length clr.regions)
                        stmtsFrom = if startSi == 0 then rn.stmts else drop startSi rn.stmts
                    hitRef <- newSTRef (the (Maybe (FnGraph, Bool, Nat)) Nothing)
                    siRef  <- newSTRef startSi
                    forEachST stmtsFrom (\sid => do
                      hit <- readSTRef hitRef
                      si  <- readSTRef siRef; writeSTRef siRef (S si)
                      whenST (isNothing hit) (do
                        msNd <- lookupST cNM sid
                        whenJustST msNd (\sNd =>
                          whenST (sNd.op == OpCall) (do
                            mTgt <- findCalleeTargetST env callerIdx sNd OpCall sNd.ty
                            whenJustST mTgt (\(ci, callee) => do
                              inf <- lookupOrST env.infoTbl ci emptyInlineInfo
                              cnt <- lookupOrST env.callCountTbl ci 0
                              let rSts = maybe 0 (\r => length r.stmts) (fastRootRegion callee)
                                  s1   = cnt == 1 && inf.isSingleUse1Rgn
                                  t1   = inf.isLeafTiny1Rgn && (rSts <= 16 || cnt <= 16)
                                  sSw  = cnt == 1 && inf.isSingleUseSwitch
                                  tSw  = inf.isLeafTinySwitch && inf.hasExitVal
                                         && (inf.hasMemoForce || cnt <= 16 || length callee.nodes <= 32)
                              ifST (s1 || t1 || inf.isTinyDelay) (do
                                let baseLen = length clr.nodes
                                clr' <- spliceSubgraphST clr callee ri callee.root sNd.src [] True si True
                                retireOrDecST env ci s1 (drop baseLen clr'.nodes)
                                modifySTRef env.statsRef (\st => { callsInlined $= S } st)
                                writeSTRef hitRef (Just (clr', False, si)))
                                (ifST (sSw || tSw) (do
                                  let baseLen = length clr.nodes
                                  clr' <- spliceCallWithJoinST clr callee ri si sNd.src callee.root []
                                  retireOrDecST env ci sSw (drop baseLen clr'.nodes)
                                  modifySTRef env.statsRef (\st => { callsInlined $= S } st)
                                  writeSTRef hitRef (Just (clr', True, si)))
                                  (do mP <- tryPeelAtST env callerIdx clr rLim cNM cRM ri si sid ci callee True
                                      whenJustST mP (\(clr', usedJoin) => writeSTRef hitRef (Just (clr', usedJoin, si))))))))))
                    mHit <- readSTRef hitRef
                    case mHit of
                      Just (clr', usedJoin, nextSi) => do
                        writeSTRef callerRef clr'; writeSTRef changedRef True
                        reloadCallerTablesST clr' cNM cRM
                        writeSTRef startSiRef (if usedJoin then length rn.stmts else nextSi)
                        pure True
                      Nothing => do
                        mtNd <- lookupST cNM rn.term
                        case mtNd of
                          Nothing  => pure False
                          Just tNd =>
                            ifST (tNd.op /= OpTailCall) (pure False) (do
                              mTgt <- findCalleeTargetST env callerIdx tNd OpTailCall clr.retTy
                              case mTgt of
                                Nothing           => pure False
                                Just (ci, callee) => do
                                  inf <- lookupOrST env.infoTbl ci emptyInlineInfo
                                  cnt <- lookupOrST env.callCountTbl ci 0
                                  let singleU = cnt == 1 && not inf.hasSingleUseBlock
                                  ifST (singleU || inf.isLeafTiny1Rgn || inf.isLeafTinySwitch || inf.isTinyLam1Rgn) (do
                                    let baseLen  = length clr.nodes
                                        oldStLen = length rn.stmts
                                    clr' <- spliceSubgraphST clr callee ri callee.root tNd.src [] False 0 True
                                    retireOrDecST env ci singleU (drop baseLen clr'.nodes)
                                    modifySTRef env.statsRef (\st => { tailCallsInlined $= S } st)
                                    writeSTRef callerRef clr'; writeSTRef changedRef True
                                    reloadCallerTablesST clr' cNM cRM
                                    writeSTRef startSiRef oldStLen
                                    pure True) (do
                                    mP <- tryPeelAtST env callerIdx clr rLim cNM cRM ri 0 rn.term ci callee False
                                    case mP of
                                      Nothing        => pure False
                                      Just (clr', _) => do
                                        writeSTRef callerRef clr'; writeSTRef changedRef True
                                        reloadCallerTablesST clr' cNM cRM
                                        writeSTRef startSiRef (length rn.stmts)
                                        pure True)))
              writeSTRef riRef (S ri)
              pure True))
          ch <- readSTRef changedRef
          ifST (not ch) (pure False) (do
            caller1 <- readSTRef callerRef
            subCallCountsST env caller1.nodes
            (cleanC, mCnt, jCnt) <- cleanupAfterInlineST tenv env.sumTbl caller1
            addCallCountsST env cleanC.nodes
            insertST env.fnsTbl callerIdx cleanC
            inf' <- classifyFnST cleanC
            insertST env.infoTbl callerIdx inf'
            modifySTRef env.statsRef (\st => { memosInlined $= (+ mCnt), joinsSimplified $= (+ jCnt) } st)
            pure True)))

runInlinePeelST : TypeEnv -> Nat -> STInlineEnv s -> ST s ()
runInlinePeelST tenv maxRounds env = do
  fnCnt0 <- readSTRef env.fnCountRef
  whenST (fnCnt0 >= 2) (
    whileFuelST maxRounds (do
      fnCnt   <- readSTRef env.fnCountRef
      anyPRef <- newSTRef False
      forRangeST 0 fnCnt (\i => do
        ch <- processCallerST tenv env i
        whenST ch (writeSTRef anyPRef True))
      readSTRef anyPRef))

||| Run the complete pre-rewrite inlining, peeling, dispatch fusion, invariant
||| constructor specialization, and non-escaping memo inlining pass.
public export
inlineModuleWithStats : TypeEnv -> UIRModule -> (UIRModule, InlineStats)
inlineModuleWithStats tenv mod0 = runST (\s => do
  sumTbl     <- buildSumCtorsTblST {s} mod0.sums
  initFnsVec <- newSTVec (length mod0.fns)
  j0Ref      <- newSTRef (the Nat 0)
  forEachST mod0.fns (\fg => do
    let g1 = normalizeDenseIds fg
    (g2, c2)  <- foldLocalConFieldsST sumTbl g1
    (g3, j)   <- simplifyJoinsST g2
    (g3b, c3) <- ifConvertPureSwitchesST g3
    (g4, c4)  <- collapseBoolSwitchesST g3b
    -- Skip conservativeDce on untouched large functions (>128 nodes) that
    -- cannot be inlined as callees; Rewrite runs full DCE immediately after.
    let g5 = if c2 || j > 0 || c3 || c4 || length g4.nodes <= 128 then conservativeDce tenv g4 else g4
    modifySTRef j0Ref (+ j)
    _ <- pushSTVec initFnsVec g5; pure ())
  initFns <- toListSTVec initFnsVec
  j0      <- readSTRef j0Ref
  env     <- buildInitialEnvST ({ fns := initFns } mod0) sumTbl j0
  fnCnt0  <- readSTRef env.fnCountRef
  whenST (fnCnt0 >= 2) (do
    runInlinePeelST tenv 64 env
    runFuseDispatchesST env
    runSpecializeCtorsST tenv (runInlinePeelST tenv 32) env)
  mod2 <- compactLiveFunctionsST env
  -- Final non-escaping memo inlining across every surviving function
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
