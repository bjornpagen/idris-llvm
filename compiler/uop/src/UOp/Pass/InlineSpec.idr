-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Invariant known-constructor parameter specialization (`buildSpecializedClone`
||| and `runSpecializeCtorsST`) backed by flat O(1) `Linear.ST` tables.
module UOp.Pass.InlineSpec

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineEnv
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Pass.InlineJoin
import UOp.Pass.InlineScore
import UOp.Pass.InlineSwitch
import UOp.Pass.Layout
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

public export
buildSpecializedCloneST : TypeEnv -> STTable s (List (List Ty)) -> FnGraph -> Nat -> Nat -> Nat ->
                          List Ty -> Nat -> String -> ST s FnGraph
buildSpecializedCloneST tenv sumTbl cal k sumId ctorId fieldTys newFnIdx newName = do
  let origName = cal.fnName
      rootPs   = maybe [] (.params) (fastRootRegion cal)
      oldPk    = fromMaybe 0 (nthList k rootPs)
      newFPs   = map (\ft => (ft, Owned)) fieldTys
      baseId   = length cal.nodes
  nextRef  <- newSTRef baseId
  newPsVec <- newSTVec (length fieldTys)
  mintVec  <- newSTVec (length fieldTys)
  forEachST fieldTys (\ft => do
    nid <- readSTRef nextRef; writeSTRef nextRef (S nid)
    _ <- pushSTVec newPsVec nid
    _ <- pushSTVec mintVec (MkUOpNode nid OpParam 0 ft cal.root [] (ArgParamSlot 0 Owned)); pure ())
  newPs    <- toListSTVec newPsVec
  mintedPs <- toListSTVec mintVec
  synId    <- readSTRef nextRef
  let params' = spliceReplace k newFPs cal.params
      rootPs' = spliceReplace k newPs rootPs
      synNd   = if null newPs
                  then MkUOpNode synId OpConst 0 (TSum sumId) cal.root [] (ArgConst (CAtom sumId ctorId))
                  else MkUOpNode synId OpCon 0 (TSum sumId) cal.root newPs (ArgCon sumId ctorId 0)
      allNds0 = cal.nodes ++ mintedPs ++ [synNd]
  slotTbl <- newSTTable (S synId)
  idxRef  <- newSTRef (the Nat 0)
  forEachST rootPs' (\pid => do i <- readSTRef idxRef; insertST slotTbl pid i; writeSTRef idxRef (S i))
  ndsRew <- mapListST (\nd => do
    ms <- lookupST slotTbl nd.nodeId
    let nd0 = case ms of
                Just idx => case nd.arg of ArgParamSlot _ m => { arg := ArgParamSlot idx m } nd; _ => nd
                Nothing  => nd
    pure (if nd0.nodeId == oldPk then
            MkUOpNode oldPk OpConst 0 TUnit cal.root [] (ArgConst CUnit)
          else if isCallNode nd0 && (case nd0.arg of ArgCall _ nm => nm == origName; _ => False) then
            { src := spliceReplace k newPs nd0.src, arg := ArgCall newFnIdx newName } nd0
          else
            { src := map (\sv => if sv == oldPk then synId else sv) nd0.src } nd0)) allNds0
  let rgsRew = map (\rr =>
        if rr.rgnId == cal.root
          then { params := rootPs', stmts := if null newPs then rr.stmts else synId :: rr.stmts } rr
          else rr) cal.regions
      g5 = MkFnGraph newName params' cal.retTy cal.root ndsRew rgsRew
  (g6, _)  <- foldLocalConFieldsST sumTbl g5
  (g7, _)  <- foldConstSwitchesST g6
  (g8, _)  <- simplifyJoinsST g7
  (g9, _)  <- foldLocalConFieldsST sumTbl g8
  (g9b, _) <- ifConvertPureSwitchesST g9
  (g10, _) <- collapseBoolSwitchesST g9b
  pure (conservativeDce tenv g10)

public export
buildSpecializedClone : TypeEnv -> UIRModule -> FnGraph -> Nat -> Nat -> Nat ->
                        List Ty -> Nat -> String -> FnGraph
buildSpecializedClone tenv mod cal k sumId ctorId fieldTys newFnIdx newName = runST (\s => do
  sumTbl <- buildSumCtorsTblST {s} mod.sums
  buildSpecializedCloneST tenv sumTbl cal k sumId ctorId fieldTys newFnIdx newName)

checkSpecUsefulST : STInlineEnv s -> FnGraph -> Nat -> UOpId -> Nat -> Nat -> Nat -> ST s Bool
checkSpecUsefulST env cal k pk sid cid nFlds = do
  let hasSelf = any (\nd => isCallNode nd && (case nd.arg of ArgCall _ nm => nm == cal.fnName; _ => False)) cal.nodes
  ifST (not hasSelf && length cal.nodes > 128) (pure False) (do
    okRef     <- newSTRef True
    usefulRef <- newSTRef False
    tgtCnt    <- newSTTable 8
    fnByName  <- readSTRef env.fnByNameRef
    forEachST cal.nodes (\nd => do
      ok <- readSTRef okRef
      whenST ok (
        ifST (nd.op == OpFrameOp || nd.op == OpLambda || nd.op == OpApply) (writeSTRef okRef False) (
        ifST (isCallNode nd && (case nd.arg of ArgCall _ nm => nm == cal.fnName; _ => False)) (
          whenST (length nd.src /= length cal.params || nthList k nd.src /= Just pk || length (filter (== pk) nd.src) /= 1)
            (writeSTRef okRef False)) (
        whenST (elem pk nd.src) (
          case (nd.op, nd.arg, nd.src) of
            (OpTag, _, [_]) => writeSTRef usefulRef True
            (OpField, ArgField asid acid afi, [_]) =>
              ifST (asid == sid)
                (whenST (acid == cid && afi < nFlds) (writeSTRef usefulRef True))
                (unlessST (nFlds == 0) (writeSTRef okRef False))
            _ =>
              ifST (isCallNode nd && length (filter (== pk) nd.src) == 1) (
                case nd.arg of
                  ArgCall _ nm =>
                    case smLookup nm fnByName of
                      Nothing => unlessST (nFlds == 0) (writeSTRef okRef False)
                      Just ti => do
                        dead <- containsST env.deadTbl ti
                        ifST dead (unlessST (nFlds == 0) (writeSTRef okRef False)) (do
                          mtcal <- lookupST env.fnsTbl ti
                          mtinf <- lookupST env.infoTbl ti
                          case (mtcal, mtinf) of
                            (Just tcal, Just tinf) =>
                              case tinf.switchParamIdx of
                                Just tsw =>
                                  ifST (nthList tsw nd.src == Just pk) (
                                    ifST (nFlds == 0) (writeSTRef usefulRef True) (
                                      case fastRootRegion tcal >>= (\r => lookupNode r.term tcal.nodes) of
                                        Nothing => writeSTRef okRef False
                                        Just swT => do
                                          let armR  = switchArmFor swT (cast cid)
                                              dummy = replicate nFlds 0
                                          curTc <- lookupOrST tgtCnt ti 0
                                          let tcNext = S curTc
                                          ifST (tcNext <= 8) (do
                                            mp <- canPeelArmST tcal armR tsw sid cid dummy (nd.op == OpCall) True
                                            case mp of
                                              Just _  => do insertST tgtCnt ti tcNext; writeSTRef usefulRef True
                                              Nothing => writeSTRef okRef False)
                                            (writeSTRef okRef False)))
                                    (unlessST (nFlds == 0) (writeSTRef okRef False))
                                Nothing =>
                                  ifST (not hasSelf && length tcal.nodes <= 144 && length tcal.regions <= 16 && not tinf.hasSingleUseBlock)
                                    (writeSTRef usefulRef True)
                                    (unlessST (nFlds == 0) (writeSTRef okRef False))
                            _ => unlessST (nFlds == 0) (writeSTRef okRef False))
                  _ => unlessST (nFlds == 0) (writeSTRef okRef False))
                (unlessST (nFlds == 0) (writeSTRef okRef False)))))))
    ok <- readSTRef okRef; u <- readSTRef usefulRef
    pure (ok && u))

trySiteInCallerST : TypeEnv -> STInlineEnv s -> Nat -> Nat -> STTable s UOpNode ->
                    STTable s RegionNode -> RegionId -> UOpId -> ST s (Maybe UOpNode)
trySiteInCallerST tenv env callerIdx rLim cNM cRM curR siteId = do
  msNd <- lookupST cNM siteId
  case msNd of
    Nothing  => pure Nothing
    Just sNd =>
      ifST (not (isCallNode sNd)) (pure Nothing) (
        case sNd.arg of
          ArgCall _ nm => do
            fnByName <- readSTRef env.fnByNameRef
            case smLookup nm fnByName of
              Nothing => pure Nothing
              Just calleeIdx =>
                ifST (calleeIdx == callerIdx) (pure Nothing) (do
                  dead <- containsST env.deadTbl calleeIdx
                  ifST dead (pure Nothing) (do
                    mCal  <- lookupST env.fnsTbl calleeIdx
                    mCinf <- lookupST env.infoTbl calleeIdx
                    case (mCal, mCinf) of
                      (Just cal, Just cinf) =>
                        case fastRootRegion cal of
                          Nothing    => pure Nothing
                          Just cRoot =>
                            ifST (cal.fnName == env.entryName || length cal.nodes > 144
                                  || length cal.regions > 16 || cinf.hasSingleUseBlock
                                  || length cal.params /= length sNd.src
                                  || length cRoot.params /= length cal.params)
                              (pure Nothing)
                              (do resRef <- newSTRef (the (Maybe UOpNode) Nothing)
                                  kRef   <- newSTRef (the Nat 0)
                                  forEachST cal.params (\(pty, pmode) => do
                                    done <- readSTRef resRef
                                    k    <- readSTRef kRef; writeSTRef kRef (S k)
                                    whenST (isNothing done && cinf.switchParamIdx /= Just k && pmode /= Unique) (
                                      whenJustST (nthList k sNd.src) (\argU => do
                                        kc <- findKnownConST rLim cNM cRM curR argU
                                        whenJustST kc (\(sid, cid, flds) =>
                                          whenST (pty == TSum sid && length flds <= 4 && length cal.params + length flds <= 13) (do
                                            mcs <- lookupST env.sumTbl sid
                                            whenJustST (mcs >>= nthList cid) (\ctorTys =>
                                              whenST (length ctorTys == length flds) (do
                                                existing <- lookupSpecST env calleeIdx k sid cid
                                                case existing of
                                                  Just (spIdx, spNm) => do
                                                    decCallCountST env calleeIdx; incCallCountST env spIdx
                                                    writeSTRef resRef (Just ({ src := spliceReplace k flds sNd.src, arg := ArgCall spIdx spNm } sNd))
                                                  Nothing => do
                                                    totSp <- readSTRef env.totalSpecsRef
                                                    whenST (totSp < 96) (
                                                      whenJustST (nthList k cRoot.params) (\pk => do
                                                        useful <- checkSpecUsefulST env cal k pk sid cid (length flds)
                                                        whenST useful (do
                                                          spIdx <- readSTRef env.fnCountRef
                                                          let spNm = cal.fnName ++ "__sp" ++ show totSp
                                                          clone <- buildSpecializedCloneST tenv env.sumTbl cal k sid cid ctorTys spIdx spNm
                                                          _     <- registerNewFnST env clone
                                                          decCallCountST env calleeIdx; incCallCountST env spIdx
                                                          insertSpecST env calleeIdx k sid cid (spIdx, spNm)
                                                          writeSTRef env.totalSpecsRef (S totSp)
                                                          modifySTRef env.statsRef (\st => { specsCreated $= S } st)
                                                          writeSTRef resRef (Just ({ src := spliceReplace k flds sNd.src, arg := ArgCall spIdx spNm } sNd))))))))))))
                                  readSTRef resRef)
                      _ => pure Nothing))
          _ => pure Nothing)

specCallerST : TypeEnv -> STInlineEnv s -> Nat -> ST s Bool
specCallerST tenv env callerIdx = do
  dead <- containsST env.deadTbl callerIdx
  ifST dead (pure False) (do
    mClr <- lookupST env.fnsTbl callerIdx
    case mClr of
      Nothing     => pure False
      Just caller =>
        ifST (not (any isCallNode caller.nodes)) (pure False) (do
          cNM <- loadNodeTblST caller.nodes
          cRM <- loadRgnTblST caller.regions
          let rLim = S (length caller.regions)
          chRef <- newSTRef False
          let scanSite : RegionId -> UOpId -> ST s ()
              scanSite rId u = do
                mnd <- trySiteInCallerST tenv env callerIdx rLim cNM cRM rId u
                whenJustST mnd (\nd' => do insertST cNM nd'.nodeId nd'; writeSTRef chRef True)
          forEachST caller.regions (\rn => do
            forEachST rn.stmts (scanSite rn.rgnId)
            scanSite rn.rgnId rn.term)
          ch <- readSTRef chRef
          ifST (not ch) (pure False) (do
            nds' <- mapListST (\nd => do mu <- lookupST cNM nd.nodeId; pure (fromMaybe nd mu)) caller.nodes
            let clr1 = { nodes := nds' } caller
            subCallCountsST env clr1.nodes
            let cleanC = conservativeDce tenv clr1
            addCallCountsST env cleanC.nodes
            insertST env.fnsTbl callerIdx cleanC
            inf' <- classifyFnST cleanC
            insertST env.infoTbl callerIdx inf'
            pure True)))

||| Specialize invariant known-constructor parameters (up to 8 rounds), calling
||| `peelAfterRound` after every round that made progress.
public export
runSpecializeCtorsST : TypeEnv -> (STInlineEnv s -> ST s ()) -> STInlineEnv s -> ST s ()
runSpecializeCtorsST tenv peelAfterRound env =
  whileFuelST 8 (do
    totSp <- readSTRef env.totalSpecsRef
    ifST (totSp >= 128) (pure False) (do
      base    <- readSTRef env.fnCountRef
      anyCRef <- newSTRef False
      forRangeST 0 base (\i => do
        ch <- specCallerST tenv env i
        whenST ch (writeSTRef anyCRef True))
      anyC  <- readSTRef anyCRef
      after <- readSTRef env.fnCountRef
      ifST (not anyC && after == base) (pure False) (do peelAfterRound env; pure True)))
