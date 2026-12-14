-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Inline one entry and its lexical children using an exact substitution.
||| Exits of isolated value bodies stay local to their activation.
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
import UOp.Pass.STTables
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
  let rCap = regionCapacity callee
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
            nm <- definitionTableST callee
            exitOk <- ifST (not isCall) (pure True) (
              anyListST (\sr => do
                msr <- lookupST rm sr
                case msr of
                  Nothing => pure False
                  Just r  => do
                    mtn <- lookupST nm r.term
                    pure (case mtn of
                            Just (Result tn) => (tn.op == OpReturn && length tn.src == 1)
                                       || (tn.op == OpTailCall && isCallNode tn)
                            _ => False)) subRgns)
            ifST (not exitOk) (pure Nothing) (do
              subBits   <- newSTBitSet rCap
              forEachST subRgns (setBitST subBits)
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
                        Just def => do
                          inSub <- testBitST subBits (defHome def)
                          let fromRoot = case def of
                                Argument r _ => r == callee.root
                                Result n => n.home == callee.root && n.op == OpConst
                          pure (inSub || fromRoot))
              forEachST subNodes (\nd => do
                ok <- readSTRef okRef
                whenST ok (do
                  cnt <- readSTRef cntRef
                  let cnt1 = S cnt
                  writeSTRef cntRef cnt1
                  ifST (cnt1 > maxNodes || isBlockOp nd.op || isNoClauseCrash nd)
                    (writeSTRef okRef False)
                    (case (nd.instr, nd.src) of
                       (InstField asid acid afi, [src0]) =>
                         ifST (src0 == p0 && asid == sid && acid == cid)
                           (case nthList afi fields of
                              Just fv => do _ <- pushSTVec accVec (nd.nodeId, fv); pure ()
                              Nothing => writeSTRef okRef False)
                           (do sa <- allListST srcAllowed nd.src; unlessST sa (writeSTRef okRef False))
                       _ => do sa <- allListST srcAllowed nd.src; unlessST sa (writeSTRef okRef False))))
              ok <- readSTRef okRef
              ifST ok (do acc <- toListSTVec accVec; pure (Just (MkPeelPlan acc subNodes subRgns))) (pure Nothing)))
    _ => pure Nothing

-- At a continuation splice the original exit has already moved to the
-- join. An ordinary tail splice retires it instead.
public export
data SpliceSite = ReplaceExit | MovedExit | BindAt Nat UOpId Ty

-- Keep inserted occurrences separate until the call census consumes them.
-- No splice needs a placeholder instruction to protect a numeric offset.
public export
record Splice where
  constructor Insert
  kept : List UOpNode
  added : List UOpNode
  blocks : List RegionNode
  next : UOpId

public export
spliceSubgraphCheckedST : FnGraph -> FnGraph -> RegionId -> RegionId -> List UOpId ->
                          List (UOpId, UOpId) -> SpliceSite -> ST s (Maybe Splice)
spliceSubgraphCheckedST caller callee curR entryR args fieldSubst site = do
  let cRCap = regionCapacity callee
      cNCap = definitionCapacity callee
  cRM      <- loadRgnTblST callee.regions
  callerRM <- loadRgnTblST caller.regions
  mCRoot   <- lookupST cRM callee.root
  mCEntry  <- lookupST cRM entryR
  mCallerR <- lookupST callerRM curR
  case (mCRoot, mCEntry, mCallerR) of
    (Just cRoot, Just cEntry, Just callerR) =>
      ifST (length cRoot.args /= length args || (entryR /= callee.root && not (null cEntry.args)))
        (pure Nothing) (do
        cNM       <- loadNodeTblST callee.nodes
        cChildren <- buildChildRgnTblST False callee.regions
        subRgns   <- collectSubtreeRegionsST (S (length callee.regions)) cRCap cChildren entryR
        rMap      <- newSTTable cRCap
        insertST rMap entryR curR
        nextRRef  <- newSTRef (regionCapacity caller)
        addedRVec <- newSTVec (length subRgns)
        forEachST subRgns (\cr =>
          whenST (cr /= entryR) (do
            mrn <- lookupST cRM cr
            whenJustST mrn (\rn => do
              nr <- readSTRef nextRRef; writeSTRef nextRRef (S nr)
              insertST rMap cr nr
              _ <- pushSTVec addedRVec rn; pure ())))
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
        let binding = case site of BindAt _ _ _ => True; _ => False
            dropRet = binding && maybe False (\tn => tn.op == OpReturn && length tn.src == 1) mEntryTerm
        True <- pure (not binding || dropRet || maybe False (\t => t.op == OpTailCall) mEntryTerm)
          | False => pure Nothing
        nextNRef    <- newSTRef (definitionCapacity caller)
        forEachST addedRgns (\r => forEachST r.args (\a => do
          i <- readSTRef nextNRef
          insertST nMap a.argId i
          writeSTRef nextNRef (S i)))
        -- Allocate all identities before mapping even one use. This
        -- covers forward references without provisional source handles.
        added <- newSTVec (length candNodes)
        forEachST candNodes (\n => do
          supplied <- containsST nMap n.nodeId
          unlessST (supplied || (dropRet && n.nodeId == entryTermId)) $ do
            i <- readSTRef nextNRef
            writeSTRef nextNRef (S i)
            insertST nMap n.nodeId i
            _ <- pushSTVec added n
            pure ())
        let move : UOpNode -> ST s (Maybe UOpNode)
            move n = do
              imported <- testBitST cloneCBits n.nodeId
              let src = if imported then {home := entryR} n else n
              Just nd <- relocateNodeST nMap rMap src | Nothing => pure Nothing
              pure $ Just $ case (site, n.nodeId == entryTermId, nd.instr) of
                (BindAt _ _ ty, True, InstTailCall idx nm) =>
                  (mkStmtNode nd.nodeId 0 ty nd.home nd.src (InstCall idx nm)).node
                _ => nd
        next <- readSTRef nextNRef
        mAddedNodes <- toListSTVec added >>= mapStrictST move
        let retain : RegionNode -> ST s RegionNode
            retain rn = ifST (null fieldSubst) (pure rn) $ do
              ss <- filterListST (\sv => map not (containsST fSubstTbl sv)) rn.stmts
              pure (retainBindings rn ss)
        mFixedRgns <- mapStrictST (\rn => retain rn >>= relocateRegionST nMap rMap) addedRgns
        entry <- retain cEntry
        mEst0 <- mapStrictST (lookupST nMap) entry.stmts
        mDecls <- mapStrictST (\(i, r) => map (map (\k => (i, k))) (lookupST rMap r)) entry.decls
        case (mAddedNodes, mFixedRgns, mEst0, mDecls) of
          (Just addedNodes, Just fixedRgns, Just est0, Just decls) =>
            case site of
              BindAt stmtPos callId _ => do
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
                        rewriteNd nd = { src := map (\x => if x == callId then mappedRet else x) nd.src } nd
                        nds' = map rewriteNd (filter (\n => n.nodeId /= callId) caller.nodes)
                        rgs' = map (\rn => if rn.rgnId == curR
                                             then spliceRegion stmtPos ({ stmts := est, decls := decls } entry) rn
                                             else rn) caller.regions ++ fixedRgns
                    pure (Just (Insert nds' addedNodes rgs' next))
              _ => do
                Just term <- lookupST nMap entryTermId | _ => pure Nothing
                let kept = case site of
                      ReplaceExit => filter (\n => n.nodeId /= callerR.term) caller.nodes
                      _ => caller.nodes
                    body = { stmts := est0, decls := decls, term := term } entry
                    rgs = map (\r => if r.rgnId == curR then appendRegion r body else r) caller.regions
                pure (Just (Insert kept addedNodes (rgs ++ fixedRgns) next))
          _ => pure Nothing)
    _ => pure Nothing

||| Splice a multi-region non-tail call by moving post-call statements and
||| dependent pure nodes into a fresh `RgnJoin` and rewriting spliced callee
||| `OpReturn` / `OpTailCall` terminators into `OpJump -> joinR`.
public export
spliceCallWithJoinST : FnGraph -> FnGraph -> RegionId -> Nat -> List UOpId ->
                       RegionId -> List (UOpId, UOpId) -> ST s (Maybe Splice)
spliceCallWithJoinST caller callee curR stmtPos args entryR fieldSubst =
  case lookupRegion curR caller.regions of
    Nothing => pure Nothing
    Just callerR =>
      case nthList stmtPos callerR.stmts >>= (\cid => map (\cnd => (cid, cnd.ty)) (lookupNode cid caller.nodes)) of
        Nothing => pure Nothing
        Just (callId, callTy) => do
          let joinR  = regionCapacity caller
              (before, after) = splitAtStatement stmtPos callerR
              jParam = definitionCapacity caller
              -- Return value forwarded into the continuation join is always Owned
              -- (matches OpCall return ownership; never fabricates Unique, never borrows).
              jInit  = MkRegionNode joinR (Just curR) RgnJoin [MkBlockArg jParam callTy Owned]
                                    after.decls after.stmts callerR.term
              nds4 = map (\n => {src := map (\x => if x == callId then jParam else x) n.src} n)
                         (filter (\n => n.nodeId /= callId) caller.nodes)
              curRNodes = filter (\nd => nd.home == curR) nds4
          moved <- newSTBitSet (S jParam)
          setBitST moved jParam
          setBitST moved callerR.term
          forEachST after.stmts (setBitST moved)
          whileFuelST (S (length curRNodes)) (do
            chRef <- newSTRef False
            forEachST curRNodes (\nd => do
              inM <- testBitST moved nd.nodeId
              unlessST inM (do
                dep <- anyListST (testBitST moved) nd.src
                whenST dep (do setBitST moved nd.nodeId; writeSTRef chRef True)))
            readSTRef chRef)
          childKids <- newSTBitSet (S joinR)
          forEachST after.decls (setBitST childKids . snd)
          forEachST curRNodes (\nd => do
            inM <- testBitST moved nd.nodeId
            whenST inM (forEachST (childRegionsOfNode nd) (setBitST childKids)))
          let holder = { decls $= (++ [(stmtPos, joinR)]) } before
          nds5 <- mapListST (\nd => do
            inM <- testBitST moved nd.nodeId
            pure (if inM then { home := joinR } nd else nd)) nds4
          rgs5 <- mapListST (\rn =>
            ifST (rn.rgnId == curR) (pure holder) (do
              ck <- testBitST childKids rn.rgnId
              pure (if ck && rn.parent == Just curR then { parent := Just joinR } rn else rn))) caller.regions
          let fg7 = { nodes := nds5, regions := rgs5 ++ [jInit] } caller
          Just edit <- spliceSubgraphCheckedST fg7 callee curR entryR args fieldSubst MovedExit
            | Nothing => pure Nothing
          -- A return from a range, memo or reduction finishes that
          -- activation. Only ordinary exits resume this continuation.
          let limit = maxRgnCapI edit.blocks
          children <- buildChildRgnTblST True edit.blocks
          active <- collectSubtreeRegionsST (S (length edit.blocks)) limit children curR
          here <- newSTBitSet limit
          forEachST active (setBitST here)
          next <- newSTRef edit.next
          -- Each region has one exit, hence at most one added call.
          calls <- newSTTable limit
          extra <- newSTVec 8
          let resume : UOpNode -> ST s UOpNode
              resume n = do
                True <- testBitST here n.home | False => pure n
                let jump = \us => (mkTermNode n.nodeId 0 TUnit n.home us (InstJump joinR)).node
                case n.instr of
                  InstReturn => pure (jump n.src)
                  InstTailCall i name => do
                    u <- readSTRef next
                    writeSTRef next (S u)
                    insertST calls n.home u
                    _ <- pushSTVec extra (mkStmtNode u 0 callTy n.home n.src (InstCall i name)).node
                    pure (jump [u])
                  _ => pure n
          nodes <- mapListST resume edit.added
          more <- toListSTVec extra
          ifST (null more) (pure (Just ({added := nodes} edit))) $ do
            fresh <- readSTRef next
            blocks <- mapListST (\r => do
              Just u <- lookupST calls r.rgnId | Nothing => pure r
              pure ({stmts $= (++ [u])} r)) edit.blocks
            pure (Just (Insert edit.kept (nodes ++ more) blocks fresh))
