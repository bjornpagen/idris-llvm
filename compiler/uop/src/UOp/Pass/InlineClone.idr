-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Arm-peeling legality check (`canPeelArm`), region-cloning subgraph splicing
||| (`spliceSubgraph`), and multi-region non-tail join splicing
||| (`spliceCallWithJoin`) using O(1) `Linear.ST` remapping tables and bitsets.
module UOp.Pass.InlineClone

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

collectNodesInRgnsST : List RegionId -> STTable s (List UOpNode) -> ST s (List UOpNode)
collectNodesInRgnsST rs byRgn = do
  out <- newSTVec 32
  forEachST rs (\r => do
    mns <- lookupST byRgn r
    forEachST (fromMaybe [] mns) (\nd => do _ <- pushSTVec out nd; pure ()))
  toListSTVec out

public export
record PeelPlan where
  constructor MkPeelPlan
  substitutions : List (UOpId, UOpId)
  armNodes      : List UOpNode
  armRegions    : List RegionId

public export
canPeelArmST : FnGraph -> RegionId -> Nat -> Nat -> Nat -> List UOpId -> Bool -> Bool ->
               ST s (Maybe PeelPlan)
canPeelArmST callee armR swParamIdx sid cid fields isCall forbidP0Use = do
  let rCap = maxRgnCapI callee.regions
      nCap = maxNodeCapI callee.nodes
      rLim = S (length callee.regions)
  rm <- loadRgnTblST callee.regions
  mArm  <- lookupST rm armR
  mRoot <- lookupST rm callee.root
  case (mArm, mRoot) of
    (Just _, Just cRoot) => do
      cMap    <- buildChildRgnTblST False callee.regions
      subRgns <- collectSubtreeRegionsST rLim rCap cMap armR
      let maxRgns  : Nat = if isCall then 8 else 12
          maxNodes : Nat = if isCall then 40 else 48
      ifST (length subRgns > maxRgns) (pure Nothing) (
        case nthList swParamIdx cRoot.params of
          Nothing => pure Nothing
          Just p0 => do
            nm <- loadNodeTblST callee.nodes
            exitOk <- ifST (not isCall) (pure True) (
              anyListST (\sr => do
                msr <- lookupST rm sr
                case msr of
                  Nothing => pure False
                  Just r  => do
                    mtn <- lookupST nm r.term
                    pure (case mtn of
                            Just tn => (tn.op == OpReturn && length tn.src == 1)
                                       || (tn.op == OpTailCall && isCallNode tn)
                            Nothing => False)) subRgns)
            ifST (not exitOk) (pure Nothing) (do
              subBits   <- newSTBitSet rCap
              rootPBits <- newSTBitSet nCap
              forEachST subRgns (setBitST subBits)
              forEachST cRoot.params (setBitST rootPBits)
              byRgn    <- buildNodesByRgnTblST callee.nodes rCap
              subNodes <- collectNodesInRgnsST subRgns byRgn
              okRef    <- newSTRef True
              cntRef   <- newSTRef (the Nat 0)
              accVec   <- newSTVec 8
              let srcAllowed : UOpId -> ST s Bool
                  srcAllowed s =
                    ifST (forbidP0Use && s == p0) (pure False) (do
                      msn <- lookupST nm s
                      case msn of
                        Nothing => pure False
                        Just sn => do
                          inSub <- testBitST subBits sn.home
                          ifST inSub (pure True) (do
                            inRP <- testBitST rootPBits s
                            pure (inRP || (sn.home == callee.root && sn.op == OpConst))))
              forEachST subNodes (\nd => do
                ok <- readSTRef okRef
                whenST ok (do
                  cnt <- readSTRef cntRef
                  let cnt1 = S cnt
                  writeSTRef cntRef cnt1
                  ifST (cnt1 > maxNodes || isBlockOp nd.op || isNoClauseCrash nd)
                    (writeSTRef okRef False)
                    (case (nd.op, nd.arg, nd.src) of
                       (OpField, ArgField asid acid afi, [src0]) =>
                         ifST (src0 == p0 && asid == sid && acid == cid)
                           (case nthList afi fields of
                              Just fv => do _ <- pushSTVec accVec (nd.nodeId, fv); pure ()
                              Nothing => writeSTRef okRef False)
                           (do sa <- allListST srcAllowed nd.src; unlessST sa (writeSTRef okRef False))
                       _ => do sa <- allListST srcAllowed nd.src; unlessST sa (writeSTRef okRef False))))
              ok <- readSTRef okRef
              ifST ok (do acc <- toListSTVec accVec; pure (Just (MkPeelPlan acc subNodes subRgns))) (pure Nothing)))
    _ => pure Nothing

public export
canPeelArm : FnGraph -> RegionId -> Nat -> Nat -> Nat -> List UOpId -> Bool -> Bool ->
             Maybe (List (UOpId, UOpId))
canPeelArm callee armR swParamIdx sid cid fields isCall forbidP0Use =
  map substitutions $ runST (\s => canPeelArmST {s} callee armR swParamIdx sid cid fields isCall forbidP0Use)

data SpliceSite = SpliceTail | SpliceCall UOpId Ty

||| Checked subgraph splice returning `Nothing` if any callee `UOpId`/`RegionId`
||| fails to map cleanly into `caller` (never leaking stale callee handles or
||| fabricating `UOpId 0`/`TUnit` defaults).
public export
spliceSubgraphCheckedST : FnGraph -> FnGraph -> RegionId -> RegionId -> List UOpId ->
                          List (UOpId, UOpId) -> Bool -> Nat -> Bool -> ST s (Maybe FnGraph)
spliceSubgraphCheckedST caller callee curR entryR args fieldSubst isCall stmtPos killOldTerm = do
  let cRCap = maxRgnCapI callee.regions
      cNCap = maxNodeCapI callee.nodes
  cRM      <- loadRgnTblST callee.regions
  callerRM <- loadRgnTblST caller.regions
  mCRoot   <- lookupST cRM callee.root
  mCEntry  <- lookupST cRM entryR
  mCallerR <- lookupST callerRM curR
  case (mCRoot, mCEntry, mCallerR) of
    (Just cRoot, Just cEntry, Just callerR) =>
      ifST (length cRoot.params /= length args) (pure Nothing) (do
        let mSite : Maybe SpliceSite
            mSite = if not isCall then Just SpliceTail
                    else do
                      cid <- nthList stmtPos callerR.stmts
                      cnd <- lookupNode cid caller.nodes
                      Just (SpliceCall cid cnd.ty)
        case mSite of
          Nothing   => pure Nothing
          Just site => do
            cNM       <- loadNodeTblST callee.nodes
            cChildren <- buildChildRgnTblST False callee.regions
            subRgns   <- collectSubtreeRegionsST (S (length callee.regions)) cRCap cChildren entryR
            rMap      <- newSTTable cRCap
            insertST rMap entryR curR
            nextRRef  <- newSTRef (maxRgnCapI caller.regions)
            addedRVec <- newSTVec (length subRgns)
            forEachST subRgns (\cr =>
              whenST (cr /= entryR) (do
                mrn <- lookupST cRM cr
                whenJustST mrn (\rn => do
                  nr <- readSTRef nextRRef; writeSTRef nextRRef (S nr)
                  insertST rMap cr nr
                  _ <- pushSTVec addedRVec ({ rgnId := nr } rn); pure ())))
            addedRgns <- toListSTVec addedRVec
            fSubstTbl <- newSTTable cNCap
            nMap      <- newSTTable cNCap
            forEachST fieldSubst (\(k, v) => do insertST fSubstTbl k v; insertST nMap k v)
            forEachST (zip cRoot.params args) (\(k, v) => insertST nMap k v)
            cByRgn      <- buildNodesByRgnTblST callee.nodes cRCap
            subNodeList <- collectNodesInRgnsST subRgns cByRgn
            cloneCBits  <- newSTBitSet cNCap
            cloneCVec   <- newSTVec 8
            unlessST (entryR == callee.root) (
              forEachST subNodeList (\nd => do
                mapped <- containsST nMap nd.nodeId
                unlessST mapped (
                  forEachST nd.src (\sv => do
                    sMapped <- containsST nMap sv
                    unlessST sMapped (do
                      already <- testBitST cloneCBits sv
                      unlessST already (do
                        msn <- lookupST cNM sv
                        whenJustST msn (\sn =>
                          whenST (sn.home == callee.root && sn.op == OpConst) (do
                            setBitST cloneCBits sv; _ <- pushSTVec cloneCVec sn; pure ()))))))))
            cloneConstNodes <- toListSTVec cloneCVec
            let candNodes   = cloneConstNodes ++ subNodeList
                entryTermId = cEntry.term
            mEntryTerm <- lookupST cNM entryTermId
            let dropRet = isCall && maybe False (\tn => tn.op == OpReturn && length tn.src == 1) mEntryTerm
            nextNRef    <- newSTRef (maxNodeCapI caller.nodes)
            addedRawVec <- newSTVec (length candNodes)
            cloneOkRef  <- newSTRef True
            forEachST candNodes (\cn => do
              ok <- readSTRef cloneOkRef
              whenST ok (do
                mapped <- containsST nMap cn.nodeId
                unlessST (mapped || (dropRet && cn.nodeId == entryTermId)) (do
                  nid      <- readSTRef nextNRef; writeSTRef nextNRef (S nid)
                  isCC     <- testBitST cloneCBits cn.nodeId
                  mNewHome <- ifST isCC (pure (Just curR)) (lookupST rMap cn.home)
                  mInst    <- remapInstructionStrictST rMap cn.instr
                  case (mNewHome, mInst) of
                    (Just newHome, Just inst) =>
                      let mNd : Maybe UOpNode
                          mNd = case (site, cn.nodeId == entryTermId, inst) of
                                  (SpliceCall _ callTy, True, InstTailCall idx nm) =>
                                    Just (mkStmtNode nid (cn.flags .&. complement nfMustTailBit) callTy newHome cn.src (InstCall idx nm)).node
                                  _ => rebuildNodeChecked nid cn.flags cn.ty newHome cn.src inst
                      in case mNd of
                           Just nd => do insertST nMap cn.nodeId nid; _ <- pushSTVec addedRawVec nd; pure ()
                           Nothing => writeSTRef cloneOkRef False
                    _ => writeSTRef cloneOkRef False)))
            cloneOk <- readSTRef cloneOkRef
            ifST (not cloneOk) (pure Nothing) (do
              addedRaw    <- toListSTVec addedRawVec
              mAddedNodes <- mapStrictST (\nd => do
                mSs <- mapStrictST (lookupST nMap) nd.src
                pure (map (\ss' => { src := ss' } nd) mSs)) addedRaw
              let hasFSubst = not (null fieldSubst)
              mFixedRgns <- mapStrictST (\rn => do
                st0 <- ifST hasFSubst (filterListST (\sv => do h <- containsST fSubstTbl sv; pure (not h)) rn.stmts) (pure rn.stmts)
                mPm <- case rn.parent of
                         Nothing => pure Nothing
                         Just p  => lookupST rMap p
                mPs <- mapStrictST (lookupST nMap) rn.params
                mSs <- mapStrictST (lookupST nMap) st0
                mTm <- lookupST nMap rn.term
                pure (case (mPm, mPs, mSs, mTm) of
                        (Just pm, Just ps', Just ss', Just tm') =>
                          Just (mkChildRegion rn.rgnId pm rn.kind ps' ss' tm')
                        _ => Nothing)) addedRgns
              estRaw <- ifST hasFSubst (filterListST (\sv => do h <- containsST fSubstTbl sv; pure (not h)) cEntry.stmts) (pure cEntry.stmts)
              mEst0  <- mapStrictST (lookupST nMap) estRaw
              case (mAddedNodes, mFixedRgns, mEst0) of
                (Just addedNodes, Just fixedRgns, Just est0) =>
                  case site of
                    SpliceTail => do
                      mNewTerm <- lookupST nMap entryTermId
                      case mNewTerm of
                        Nothing => pure Nothing
                        Just newEntryTerm => do
                          let oldTerm = callerR.term
                              callerNodes1 = if killOldTerm
                                then map (\nd => if nd.nodeId == oldTerm
                                                   then mkUnitTombstoneNode oldTerm curR
                                                   else nd) caller.nodes
                                else caller.nodes
                              rgs' = map (\rn => if rn.rgnId == curR
                                                   then { stmts := rn.stmts ++ est0, term := newEntryTerm } rn
                                                   else rn) caller.regions ++ fixedRgns
                          pure (Just ({ nodes := callerNodes1 ++ addedNodes, regions := rgs' } caller))
                    SpliceCall callId _ => do
                      mMappedRet <- ifST dropRet
                        (case mEntryTerm of
                           Just tn => case tn.src of
                                        [v] => lookupST nMap v
                                        _   => pure Nothing
                           Nothing => pure Nothing)
                        (lookupST nMap entryTermId)
                      case mMappedRet of
                        Nothing => pure Nothing
                        Just mappedRet => do
                          let est = if dropRet then est0 else est0 ++ [mappedRet]
                              rewriteNd : UOpNode -> UOpNode
                              rewriteNd nd =
                                if nd.nodeId == callId then mkUnitTombstoneNode callId curR
                                else { src := map (\s => if s == callId then mappedRet else s) nd.src } nd
                              nds' = map rewriteNd caller.nodes ++ map rewriteNd addedNodes
                              rgs' = map (\rn => if rn.rgnId == curR
                                                   then { stmts := spliceReplace stmtPos est rn.stmts } rn
                                                   else rn) caller.regions ++ fixedRgns
                          pure (Just ({ nodes := nds', regions := rgs' } caller))
                _ => pure Nothing))
    _ => pure Nothing

||| Splice `callee`'s region subtree rooted at `entryR` into `caller` at `curR`.
||| Uses O(1) `Linear.ST` strict `rMap`/`nMap` tables for region cloning & SSA remapping.
public export
spliceSubgraphST : FnGraph -> FnGraph -> RegionId -> RegionId -> List UOpId ->
                   List (UOpId, UOpId) -> Bool -> Nat -> Bool -> ST s FnGraph
spliceSubgraphST caller callee curR entryR args fieldSubst isCall stmtPos killOldTerm =
  map (fromMaybe caller) (spliceSubgraphCheckedST caller callee curR entryR args fieldSubst isCall stmtPos killOldTerm)

public export
spliceSubgraph : FnGraph -> FnGraph -> RegionId -> RegionId -> List UOpId ->
                 List (UOpId, UOpId) -> Bool -> Nat -> Bool -> FnGraph
spliceSubgraph caller callee curR entryR args fieldSubst isCall stmtPos killOldTerm =
  runST (\s => spliceSubgraphST {s} caller callee curR entryR args fieldSubst isCall stmtPos killOldTerm)

||| Splice a multi-region non-tail call by moving post-call statements and
||| dependent pure nodes into a fresh `RgnJoin` and rewriting spliced callee
||| `OpReturn` / `OpTailCall` terminators into `OpJump -> joinR`.
public export
spliceCallWithJoinST : FnGraph -> FnGraph -> RegionId -> Nat -> List UOpId ->
                       RegionId -> List (UOpId, UOpId) -> ST s (Maybe FnGraph)
spliceCallWithJoinST caller callee curR stmtPos args entryR fieldSubst =
  case lookupRegion curR caller.regions of
    Nothing => pure Nothing
    Just callerR =>
      case nthList stmtPos callerR.stmts >>= (\cid => map (\cnd => (cid, cnd.ty)) (lookupNode cid caller.nodes)) of
        Nothing => pure Nothing
        Just (callId, callTy) => do
          let joinR  = maxRgnCapI caller.regions
              (beforeSt, afterAll) = splitAtN stmtPos callerR.stmts
              postSt = case afterAll of (_ :: xs) => xs; [] => []
              jParam = maxNodeCapI caller.nodes
              -- Return value forwarded into the continuation join is always Owned
              -- (matches OpCall return ownership; never fabricates Unique, never borrows).
              jParamNd = (mkParamNode jParam callTy joinR 0 Owned).node
              jInit  = mkChildRegion joinR curR RgnJoin [jParam] postSt callerR.term
              nds4   = map (\nd =>
                         if nd.nodeId == callId then mkUnitTombstoneNode callId curR
                         else { src := map (\s => if s == callId then jParam else s) nd.src } nd) caller.nodes
                       ++ [jParamNd]
              curRNodes = filter (\nd => nd.home == curR) nds4
          moved <- newSTBitSet (S (S jParam))
          setBitST moved jParam
          setBitST moved callerR.term
          forEachST postSt (setBitST moved)
          whileFuelST (S (length curRNodes)) (do
            chRef <- newSTRef False
            forEachST curRNodes (\nd => do
              inM <- testBitST moved nd.nodeId
              unlessST inM (do
                dep <- anyListST (testBitST moved) nd.src
                whenST dep (do setBitST moved nd.nodeId; writeSTRef chRef True)))
            readSTRef chRef)
          childKids <- newSTBitSet (S joinR)
          forEachST curRNodes (\nd => do
            inM <- testBitST moved nd.nodeId
            whenST inM (forEachST (argChildRegions nd.arg) (setBitST childKids)))
          let joinNdId = S jParam
              joinNd   = (mkStmtNode joinNdId 0 TUnit curR [] (InstJoin joinR)).node
          nds5 <- mapListST (\nd => do
            inM <- testBitST moved nd.nodeId
            pure (if inM then { home := joinR } nd else nd)) nds4
          rgs5 <- mapListST (\rn =>
            ifST (rn.rgnId == curR) (pure ({ stmts := beforeSt ++ [joinNdId] } rn)) (do
              ck <- testBitST childKids rn.rgnId
              pure (if ck && rn.parent == Just curR then { parent := Just joinR } rn else rn))) caller.regions
          let fg7 = { nodes := nds5 ++ [joinNd], regions := rgs5 ++ [jInit] } caller
              spliceBase = length fg7.nodes
          mFg8 <- spliceSubgraphCheckedST fg7 callee curR entryR args fieldSubst False 0 False
          case mFg8 of
            Nothing  => pure Nothing
            Just fg8 => do
              let splicedNds = drop spliceBase fg8.nodes
              nodeUpds   <- newSTTable (maxNodeCapI fg8.nodes)
              extraCalls <- newSTVec 8
              rgnAdds    <- newSTTable (maxRgnCapI fg8.regions)
              nextIdRef  <- newSTRef (maxNodeCapI fg8.nodes)
              chRef      <- newSTRef False
              hasRAdds   <- newSTRef False
              forEachST splicedNds (\nd => case nd.instr of
                InstReturn => whenST (length nd.src == 1) (do
                  insertST nodeUpds nd.nodeId (mkTermNode nd.nodeId 0 TUnit nd.home nd.src (InstJump joinR)).node
                  writeSTRef chRef True)
                InstTailCall idx nm => do
                  nid <- readSTRef nextIdRef; writeSTRef nextIdRef (S nid)
                  let cFlags = nd.flags .&. complement nfMustTailBit
                      callNd = (mkStmtNode nid cFlags callTy nd.home nd.src (InstCall idx nm)).node
                      jmpNd  = (mkTermNode nd.nodeId 0 TUnit nd.home [nid] (InstJump joinR)).node
                  insertST nodeUpds nd.nodeId jmpNd
                  _ <- pushSTVec extraCalls callNd
                  modifyST rgnAdds nd.home (\cur => Just (nid :: fromMaybe [] cur))
                  writeSTRef chRef True; writeSTRef hasRAdds True
                _ => pure ())
              ch <- readSTRef chRef
              ifST (not ch) (pure (Just fg8)) (do
                extra <- toListSTVec extraCalls
                nds'  <- mapListST (\nd => do mu <- lookupST nodeUpds nd.nodeId; pure (fromMaybe nd mu)) fg8.nodes
                hra   <- readSTRef hasRAdds
                rgs'  <- ifST (not hra) (pure fg8.regions) (
                           mapListST (\rn => do
                             ma <- lookupST rgnAdds rn.rgnId
                             pure (case ma of Nothing => rn; Just adds => { stmts := rn.stmts ++ reverse adds } rn)) fg8.regions)
                pure (Just ({ nodes := nds' ++ extra, regions := rgs' } fg8)))

public export
spliceCallWithJoin : FnGraph -> FnGraph -> RegionId -> Nat -> List UOpId ->
                     RegionId -> List (UOpId, UOpId) -> FnGraph
spliceCallWithJoin caller callee curR stmtPos args entryR fieldSubst =
  runST (\s => map (fromMaybe caller) (spliceCallWithJoinST {s} caller callee curR stmtPos args entryR fieldSubst))
