-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Expand reset/reuse and check its branch-local ownership transfers.
module UOp.Pass.ExpandReuse

import Array.Core
import Data.Bits
import Data.Either
import Data.List.Elem
import Data.SortedMap.Dependent as DM
import Data.DPair
import Data.Nat
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedMap as SM
import Decidable.Equality
import Concurrent.Parallel
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.Borrow
import UOp.Pass.Destination
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import public UOp.Pass.DropSpec

%hide Prelude.(>>)
%default total

-- 1. Statistics & Linear.ST Cloning Helpers

public export
record ExpandReuseStats where
  constructor MkExpandReuseStats
  resetsExpanded, sameRegionExpanded, crossRegionExpanded, branchesEliminated, dupsRemovedOnHot, storesSkippedOnHot, coldConsEmitted : Nat

public export
Eq ExpandReuseStats where
  a == b = [a.resetsExpanded, a.sameRegionExpanded, a.crossRegionExpanded, a.branchesEliminated, a.dupsRemovedOnHot, a.storesSkippedOnHot, a.coldConsEmitted]
        == [b.resetsExpanded, b.sameRegionExpanded, b.crossRegionExpanded, b.branchesEliminated, b.dupsRemovedOnHot, b.storesSkippedOnHot, b.coldConsEmitted]

public export
Show ExpandReuseStats where
  show s = "ExpandReuse{exp=" ++ show s.resetsExpanded ++ ", same=" ++ show s.sameRegionExpanded ++ ", cross=" ++ show s.crossRegionExpanded
        ++ ", brSaved=" ++ show s.branchesEliminated ++ ", hotDupsSaved=" ++ show s.dupsRemovedOnHot ++ ", storesSkipped=" ++ show s.storesSkippedOnHot ++ ", coldCons=" ++ show s.coldConsEmitted ++ "}"

public export zeroExpandReuseStats : ExpandReuseStats; zeroExpandReuseStats = MkExpandReuseStats 0 0 0 0 0 0 0
public export addExpandReuseStats : ExpandReuseStats -> ExpandReuseStats -> ExpandReuseStats
addExpandReuseStats a b = MkExpandReuseStats (a.resetsExpanded + b.resetsExpanded) (a.sameRegionExpanded + b.sameRegionExpanded)
  (a.crossRegionExpanded + b.crossRegionExpanded) (a.branchesEliminated + b.branchesEliminated)
  (a.dupsRemovedOnHot + b.dupsRemovedOnHot) (a.storesSkippedOnHot + b.storesSkippedOnHot) (a.coldConsEmitted + b.coldConsEmitted)

public export popcount64 : Bits64 -> Nat
popcount64 = cast . countBits64

isSafeFlatStmt : UOpId -> UOpNode -> Bool
isSafeFlatStmt xId nd = nd.op /= OpReset && not (elem xId nd.src) && null (childRegionsOfNode nd)

collectMidPuresST : EditST s -> RegionId -> List UOpId -> ST s (List UOpNode)
collectMidPuresST st curR seedIds = do
  ids <- newSTRef (the (List UOpId) [])
  _ <- visitSlice st curR seedIds (\nd => unlessST (elem nd.nodeId seedIds)
    (modifySTRef ids (nd.nodeId ::)))
  reached <- readSTRef ids
  lookupNodesST st (sort reached)

noDeadOrCellRefST : LayoutTable -> EditST s -> UOpId -> KnownTag -> List FieldTransfer -> List UOpNode -> ST s Bool
noDeadOrCellRefST layouts st xId kt absorbed nds = do
  okRef <- newSTRef True
  forEachST nds (\nd => do
    ok <- readSTRef okRef
    whenST ok (forEachST nd.src (\u => do
      ok1 <- readSTRef okRef
      whenST ok1 (ifST (u == xId) (writeSTRef okRef False) (do
        mf <- fieldIdxOfCellST st xId kt u
        whenJustST mf (\(fi, fty) => whenST (isTrackedLayoutTy fty layouts && isNothing (transferred fi absorbed)) (writeSTRef okRef False)))))))
  readSTRef okRef
allocNodeIdsST : List UOpNode -> STNatMap s UOpId -> EditST s -> ST s ()
allocNodeIdsST ns mp st = forEachST ns (\nd => do nid <- freshNodeIdST st; insertNatMap mp nd.nodeId nid)
cloneFlatSliceST : RegionId -> List UOpNode -> List (UOpId, UOpId) -> EditST s -> ST s (STNatMap s UOpId)
cloneFlatSliceST dstR nodes initPairs st = do
  nCap <- nodeBoundST st; nMap <- fromListNatMap nCap initPairs; allocNodeIdsST nodes nMap st
  forEachST nodes (\nd => do
    nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId
    ss <- remapSrcM (\u => lookupNatMapOr nMap u u) nd.src
    putNodeST st (relabelNode nid dstR nd ss))
  pure nMap

-- 2. Mode 1 (Same-Region) & Mode 2 (Cross-Region Switch Subtree) Expansion

data ExpandPlan
  = PlanSameRegion UOpId UOpId UOpId KnownTag (List UOpId) (List UOpId) TailPlan (List FieldTransfer) (List UOpNode) Nat Nat Bits64 (List UOpId)
  | PlanCrossSubtree UOpId UOpId KnownTag (List UOpId) (List UOpId) (List FieldTransfer) (List UOpNode) (List RegionNode) (List UOpNode)

-- Every use of a cloned value must either move with the slice or be
-- consumed by the chosen continuation. Check only edges leaving it.
noEscapeST : EditST s -> Nat -> List UOpId -> List UOpNode -> List UOpId ->
             (UOpNode -> ST s Bool) -> ST s Bool
noEscapeST st cap ids ps post allowed = do
  cloned <- makeCloneBitsST cap ids ps
  -- A scheduled pure node is also a use by the continuation itself.
  True <- disjoint cloned post | False => pure False
  checkSources cloned (ids ++ map (.nodeId) ps)
  where
    disjoint : STBitSet s -> List UOpId -> ST s Bool
    disjoint _ [] = pure True
    disjoint bs (u :: us) = do
      False <- testBitST bs u | True => pure False
      disjoint bs us

    checkUsers : STBitSet s -> List UOpId -> ST s Bool
    checkUsers _ [] = pure True
    checkUsers bs (u :: us) = do
      inside <- testBitST bs u
      if inside then checkUsers bs us else do
        Just n <- nodeAtST st u | Nothing => pure False
        True <- allowed n | False => pure False
        checkUsers bs us

    checkSources : STBitSet s -> List UOpId -> ST s Bool
    checkSources _ [] = pure True
    checkSources bs (u :: us) = do
      uses <- usersOfST st u
      True <- checkUsers bs uses | False => pure False
      checkSources bs us

findExpandInRegionST : LayoutTable -> EditST s -> Nat -> Nat -> RegionNode -> ST s (Maybe ExpandPlan)
findExpandInRegionST layouts st nCap rCap rn = go [] rn.stmts
  where
    scanReuse : UOpId -> List UOpId -> List UOpId -> ST s (Maybe (List UOpId, UOpNode, List UOpId))
    scanReuse _ _ [] = pure Nothing
    scanReuse tokId rev (s :: ss) = do
      mnd <- nodeAtST st s
      maybe (scanReuse tokId (s :: rev) ss) (\nd => case (nd.op, nd.src) of
        (OpReuse, t :: _) => if t == tokId then pure (Just (reverse rev, nd, ss)) else scanReuse tokId (s :: rev) ss
        _ => scanReuse tokId (s :: rev) ss) mnd
    trySameRegion : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldTransfer -> ST s (Maybe ExpandPlan)
    trySameRegion resetId xId kt pre after absGrps = do
      mFound <- scanReuse resetId [] after
      maybe (pure Nothing) (\(midIds, rNd, postIds) => ifST (any (\(pos, _) => pos > length pre && pos <= S (length pre + length midIds)) rn.decls) (pure Nothing) (case (rNd.instr, rNd.src) of
        (InstReuse rSid rCid (TryReuse mask), _ :: fields) => do
          midNodes <- lookupNodesST st midIds
          ifST (not (all (isSafeFlatStmt xId) midNodes)) (pure Nothing) (do
            midPures <- collectMidPuresST st rn.rgnId midIds
            uses <- usersOfST st resetId
            let tokOnly = all (== rNd.nodeId) uses
            noEsc <- ifST tokOnly (noEscapeST st nCap midIds midPures (pre ++ postIds) (\n => pure (n.nodeId == rNd.nodeId))) (pure False)
            noDead <- ifST noEsc (noDeadOrCellRefST layouts st xId kt absGrps (rNd :: midNodes ++ midPures)) (pure False)
            let True = noDead | False => pure Nothing
            Just tail <- planTailST st rn (pre ++ midIds) postIds (Just rNd.nodeId) | Nothing => pure Nothing
            pure (Just (PlanSameRegion resetId rNd.nodeId xId kt pre midIds tail absGrps midPures rSid rCid mask fields)))
        _ => pure Nothing)) mFound
    tryCrossSubtree : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldTransfer -> ST s (Maybe ExpandPlan)
    tryCrossSubtree resetId xId kt pre midIds absGrps = do
      mtNd <- nodeAtST st rn.term
      maybe (pure Nothing) (\tNd => ifST (tNd.op /= OpSwitch || any (\(pos, _) => pos > length pre) rn.decls) (pure Nothing) (do
        midNodes <- lookupNodesST st midIds
        (descSet, descRgns) <- subtreeST st rCap (childRegionsOfNode tNd)
        let True = length descRgns <= 28 && all (isSafeFlatStmt xId) midNodes | False => pure Nothing
        descNodes <- regionNodesST st descRgns
        midPures <- collectMidPuresST st rn.rgnId (resetId :: midIds)
        let shapeOk = all (\r => r.kind == RgnSwitchArm || r.kind == RgnJoin) descRgns
                   && any (\n => n.op == OpReuse && case n.src of (t :: _) => t == resetId; _ => False) descNodes
                   && (length midNodes + length midPures + length descNodes + 1) <= 160
        ifST (not shapeOk) (pure Nothing) (do
          tokOkRef <- newSTRef True
          deps <- usersOfST st resetId
          consumers <- lookupNodesST st deps
          forEachST consumers (\n => do
            inD <- testBitST descSet n.home
            let okUse = inD && case (n.instr, n.src) of
                  (InstReuse _ _ _, t :: _) => t == resetId; (InstDrop DropMaybeToken, [t]) => t == resetId; _ => False
            unlessST okUse (writeSTRef tokOkRef False))
          tokOk <- readSTRef tokOkRef
          ifST (not tokOk) (pure Nothing) (do
            noEsc <- noEscapeST st nCap midIds midPures pre (\n => ifST (n.nodeId == tNd.nodeId) (pure True) (testBitST descSet n.home))
            noDead <- ifST noEsc (noDeadOrCellRefST layouts st xId kt absGrps (tNd :: midNodes ++ midPures ++ descNodes)) (pure False)
            pure (if noDead then Just (PlanCrossSubtree resetId xId kt pre midIds absGrps midPures descRgns descNodes) else Nothing))))) mtNd
    go : List UOpId -> List UOpId -> ST s (Maybe ExpandPlan)
    go _ [] = pure Nothing
    go preRev (sid :: rest) = do
      mnd <- nodeAtST st sid
      maybe (go (sid :: preRev) rest) (\nd => case (nd.instr, nd.src) of
        (InstReset ReleaseFields, [xId]) => do
          mkt <- editKnownTagST layouts st rCap rn.rgnId xId
          maybe (go (sid :: preRev) rest) (\kt => do
            let pre = reverse preRev
            aG <- collectAbsorbedDupsST layouts st xId kt pre
            mSame <- trySameRegion sid xId kt pre rest aG
            maybe (do mC <- tryCrossSubtree sid xId kt pre rest aG; maybe (go (sid :: preRev) rest) (pure . Just) mC) (pure . Just) mSame) mkt
        _ => go (sid :: preRev) rest) mnd

setupHotColdST : LayoutTable -> RegionId -> UOpId -> KnownTag -> List UOpId -> List FieldTransfer ->
                 RegionId -> RegionId -> EditST s -> ST s (List UOpId, UOpId, UOpId, List UOpId, Nat, List UOpId)
setupHotColdST layouts curR xId kt pre absGrps hotR coldR st = do
  nCap <- nodeBoundST st; absBits <- newSTBitSet nCap; forEachST (map dupId absGrps) (setBitST absBits)
  preAnc <- filterNotBitST absBits pre
  existingF <- anchoredFieldsOfCellST st xId kt preAnc; uniqNd <- freshStmtNodeST st TBool curR [xId] InstIsUnique
  (tokHot, hotPfx, _, savedHot) <- emitHotUnpackPrefixST layouts xId kt absGrps existingF hotR st
  coldPfx <- emitColdUnsharePrefixST xId absGrps coldR st; pure (preAnc, uniqNd, tokHot, hotPfx, savedHot, coldPfx)

-- Specializing the token proves it present. Only the matching
-- constructor may inherit the old tag and the skipped writes.
heldReuse : KnownTag -> Nat -> Nat -> Bits64 -> ReusePlan
heldReuse kt sid cid bits =
  if sid == kt.sumId && cid == kt.ctorId then SameCtor bits else RetagCell

applySameRegionST : LayoutTable -> RegionNode -> UOpId -> UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId ->
                    TailPlan -> List FieldTransfer -> List UOpNode -> Nat -> Nat -> Bits64 -> List UOpId -> EditST s -> ST s ExpandReuseStats
applySameRegionST layouts rn resetId reuseId xId kt pre midIds tail absGrps midPures rSid rCid uMask rFields st = do
  let curR = rn.rgnId
  midNodes <- lookupNodesST st midIds
  let plan = heldReuse kt rSid rCid uMask
  mDirectTerm <- directReturnTailST st tail reuseId
  hotR <- freshRgnIdST st; coldR <- freshRgnIdST st
  (preAnc, uniqNd, tokHot, hotPfx, savedHot, coldPfx) <- setupHotColdST layouts curR xId kt pre absGrps hotR coldR st
  nMapH <- cloneFlatSliceST hotR (midPures ++ midNodes) [(resetId, tokHot)] st; hFields <- remapIdsST nMapH rFields; hMids <- remapIdsST nMapH midIds
  resHot <- freshStmtNodeST st (TSum rSid) hotR (tokHot :: hFields) (InstReuse rSid rCid plan)
  nMapC <- cloneFlatSliceST coldR (midPures ++ midNodes) [] st; cFields <- remapIdsST nMapC rFields; cMids <- remapIdsST nMapC midIds
  resCold <- freshStmtNodeST st (TSum rSid) coldR cFields (InstCon rSid rCid FreshCell)
  swId <- freshTermNodeST st curR [uniqNd] (InstSwitch [(1, hotR)] coldR)
  case mDirectTerm of
    Just termId => do
      retH <- freshTermNodeST st hotR [resHot] InstReturn
      putRgnST st (MkRegionNode hotR (Just curR) RgnSwitchArm [] [] (hotPfx ++ hMids ++ [resHot]) retH)
      retC <- freshTermNodeST st coldR [resCold] InstReturn
      putRgnST st (MkRegionNode coldR (Just curR) RgnSwitchArm [] [] (coldPfx ++ cMids ++ [resCold]) retC)
      putRgnST st ({ stmts $= (++ [uniqNd]), term := swId } (retainBindings rn preAnc))
      delNodesST st (termId :: resetId :: reuseId :: (map dupId absGrps) ++ midIds ++ map (.nodeId) midPures)
    Nothing => do
      joinR <- freshRgnIdST st
      u <- freshNodeIdST st
      let resParam = MkBlockArg u (TSum rSid) Owned
      jmpH <- freshTermNodeST st hotR [resHot] (InstJump joinR)
      putRgnST st (MkRegionNode hotR (Just curR) RgnSwitchArm [] [] (hotPfx ++ hMids ++ [resHot]) jmpH)
      jmpC <- freshTermNodeST st coldR [resCold] (InstJump joinR)
      putRgnST st (MkRegionNode coldR (Just curR) RgnSwitchArm [] [] (coldPfx ++ cMids ++ [resCold]) jmpC)
      moveTailToJoinST tail joinR (Just (reuseId, resParam)) st
      putRgnST st (branchAt rn tail preAnc joinR uniqNd swId)
      delNodesST st (resetId :: reuseId :: (map dupId absGrps) ++ midIds ++ map (.nodeId) midPures)
  pure (MkExpandReuseStats 1 1 0 1 savedHot (popcount64 (reuseMask plan)) 1)

cloneSubtreeArmST : Bool -> UOpId -> KnownTag -> RegionId -> RegionId -> List UOpNode -> List UOpId -> UOpNode ->
                    List RegionNode -> List UOpNode -> UOpId -> List UOpId -> EditST s -> ST s (Nat, Nat)
cloneSubtreeArmST isHot resetId kt curR armR midPures midIds termNd descRgns descNodes tokHot pfxStmts st = do
  rCap <- regionBoundST st; nCap <- nodeBoundST st; midNodes <- lookupNodesST st midIds
  rMap <- fromListNatMap rCap [(curR, armR)]; forEachST descRgns (\r => do nr <- freshRgnIdST st; insertNatMap rMap r.rgnId nr)
  let skipCold : UOpNode -> Bool; skipCold n = not isHot && n.instr == InstDrop DropMaybeToken && n.src == [resetId]
      keptNodes = filter (not . skipCold) (midPures ++ midNodes ++ [termNd] ++ descNodes)
  nMap <- fromListNatMap nCap (if isHot then [(resetId, tokHot)] else []); allocNodeIdsST keptNodes nMap st
  forEachST descRgns (\r => forEachST r.args (\a => do u <- freshNodeIdST st; insertNatMap nMap a.argId u))
  skRef <- newSTRef (the Nat 0); cnRef <- newSTRef (the Nat 0)
  forEachST keptNodes (\nd => do
    nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId; hm <- lookupNatMapOr rMap nd.home nd.home
    let copyNode = do ss <- remapSrcM (\u => lookupNatMapOr nMap u u) nd.src
                      moved <- traverseNodeRegions (\r => lookupNatMapOr rMap r r) (relabelNode nid hm nd ss)
                      putNodeST st moved
    case (nd.instr, nd.src) of
      (InstReuse rSid rCid (TryReuse uMask), t :: fs) => ifST (t /= resetId) copyNode
        (ifST isHot
          (do fs' <- remapIdsST nMap fs
              let plan = heldReuse kt rSid rCid uMask
              putNodeST st (mkStmtNode nid (TSum rSid) hm (tokHot :: fs') (InstReuse rSid rCid plan)).node; modifySTRef skRef (+ popcount64 (reuseMask plan)))
          (do fs' <- remapIdsST nMap fs; putNodeST st (mkStmtNode nid (TSum rSid) hm fs' (InstCon rSid rCid FreshCell)).node; modifySTRef cnRef S))
      (InstDrop DropMaybeToken, [t]) => ifST (isHot && t == resetId)
        (putNodeST st (mkStmtNode nid TUnit hm [tokHot] (InstDrop DropToken)).node) copyNode
      _ => copyNode)
  mids' <- remapIdsST nMap midIds; tm' <- lookupNatMapOr nMap termNd.nodeId termNd.nodeId
  putRgnST st (MkRegionNode armR (Just curR) RgnSwitchArm [] [] (pfxStmts ++ mids') tm')
  forEachST descRgns (\r => do
    nr <- lookupNatMapOr rMap r.rgnId r.rgnId; par <- maybe (pure armR) (\p => lookupNatMapOr rMap p p) r.parent
    args <- mapListST (\a => do u <- lookupNatMapOr nMap a.argId a.argId; pure ({argId := u} a)) r.args
    rtm' <- lookupNatMapOr nMap r.term r.term; keptS <- newSTVec (length r.stmts)
    forEachST r.stmts (\u => do mu <- nodeAtST st u; unlessST (maybe False skipCold mu) (do _ <- pushSTVec keptS u; pure ()))
    ids <- toListSTVec keptS
    ss' <- remapIdsST nMap ids
    decls <- mapListST (\(i, child) => do c <- lookupNatMapOr rMap child child; pure (i, c)) (retainBindings r ids).decls
    putRgnST st (MkRegionNode nr (Just par) r.kind args decls ss' rtm'))
  sk <- readSTRef skRef; cn <- readSTRef cnRef; pure (sk, cn)

applyCrossSubtreeST : LayoutTable -> RegionNode -> UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId ->
                      List FieldTransfer -> List UOpNode -> List RegionNode -> List UOpNode -> EditST s -> ST s ExpandReuseStats
applyCrossSubtreeST layouts rn resetId xId kt pre midIds absGrps midPures descRgns descNodes st = do
  mTerm <- nodeAtST st rn.term
  maybe (pure zeroExpandReuseStats) (\termNd => do
    let curR = rn.rgnId
    hotR <- freshRgnIdST st; coldR <- freshRgnIdST st
    (preAnc, uniqNd, tokHot, hotPfx, savedHot, coldPfx) <- setupHotColdST layouts curR xId kt pre absGrps hotR coldR st
    (skips, _) <- cloneSubtreeArmST True resetId kt curR hotR midPures midIds termNd descRgns descNodes tokHot hotPfx st
    (_, coldCons) <- cloneSubtreeArmST False resetId kt curR coldR midPures midIds termNd descRgns descNodes tokHot coldPfx st
    swId <- freshTermNodeST st curR [uniqNd] (InstSwitch [(1, hotR)] coldR)
    putRgnST st ({ stmts $= (++ [uniqNd]), term := swId } (retainBindings rn preAnc))
    delNodesST st (resetId :: termNd.nodeId :: (map dupId absGrps) ++ midIds ++ map (.nodeId) midPures ++ map (.nodeId) descNodes)
    delRgnsST st (map (.rgnId) descRgns); pure (MkExpandReuseStats 1 0 1 coldCons savedHot skips coldCons)) mTerm

expandST : LayoutTable -> Nat -> EditST s -> ST s (Maybe ExpandReuseStats)
expandST layouts resets st =
  ifST (resets == 0) (pure Nothing) (do
    accRef <- newSTRef zeroExpandReuseStats
    cursor <- newSTRef Z
    whileFuelST (S resets) (do
      nCap <- nodeBoundST st; rCap <- regionBoundST st
      first <- readSTRef cursor
      mFound <- findSplitST st first rCap (findExpandInRegionST layouts st nCap rCap)
      case mFound of
        Nothing => pure False
        Just (rn, PlanSameRegion rId uId xId kt pre mid post aG mP rS rC mask fields) => do
          writeSTRef cursor rn.rgnId
          es <- applySameRegionST layouts rn rId uId xId kt pre mid post aG mP rS rC mask fields st; modifySTRef accRef (\a => addExpandReuseStats a es); pure True
        Just (rn, PlanCrossSubtree rId xId kt pre mid aG mP dR dN) => do
          writeSTRef cursor rn.rgnId
          es <- applyCrossSubtreeST layouts rn rId xId kt pre mid aG mP dR dN st; modifySTRef accRef (\a => addExpandReuseStats a es); pure True)
    stats <- readSTRef accRef
    pure (if stats.resetsExpanded == 0 then Nothing else Just stats))

public export expandResetReuseFnWithStats : LayoutTable -> FnGraph -> (FnGraph, ExpandReuseStats)
expandResetReuseFnWithStats layouts fg =
  let resets = foldl (\n, nd => if nd.instr == InstReset ReleaseFields then S n else n) 0 fg.nodes in
  if resets == 0 || isNil fg.regions then (fg, zeroExpandReuseStats)
  else runST (\s => do
    st <- initEditST {s} fg
    Just stats <- expandST layouts resets st | Nothing => pure (fg, zeroExpandReuseStats)
    g <- materializeFnST fg st
    pure (g, stats))

public export expandResetReuseWithStats : LayoutTable -> UIRModule -> (UIRModule, ExpandReuseStats)
expandResetReuseWithStats layouts mod =
  let (fns', st) = foldl (\(fs, acc), fg => let (fg', es) = expandResetReuseFnWithStats layouts fg in (fg' :: fs, addExpandReuseStats acc es)) (the (List FnGraph) [], zeroExpandReuseStats) mod.fns
  in ({ fns := reverse fns' } mod, st)
public export expandResetReuse : LayoutTable -> UIRModule -> UIRModule; expandResetReuse layouts mod = Builtin.fst (expandResetReuseWithStats layouts mod)

-- The editor may split the root's body but cannot issue new binders.
-- Retain the original arguments at their actual position in the inventory.
-- The equality below follows from construction, independently of Eq Ty.
rootBinders : (root : RegionId) -> (args : List BlockArg) -> List RegionNode ->
              Either VerifyError (Subset (List RegionNode)
                (\rs => map (.args) (lookupRegion root rs) = Just args))
rootBinders root args [] = Left (ErrMissingRegion root)
rootBinders root args (r :: rs) with (r.rgnId == root) proof here
  _ | True = do
    True <- pure (args == r.args) | False => Left (ErrBadRootRegion root)
    let 0 ok : (map (.args) (lookupRegion root
                  (MkRegionNode r.rgnId r.parent r.kind args r.decls r.stmts r.term :: rs)) = Just args)
        ok = rewrite here in Refl
    Right (Element (MkRegionNode r.rgnId r.parent r.kind args r.decls r.stmts r.term :: rs) ok)
  _ | False = do
    Element tail ok <- rootBinders root args rs
    let 0 same : (map (.args) (lookupRegion root (r :: tail)) = Just args)
        same = rewrite here in ok
    Right (Element (r :: tail) same)

newBody : (f : FnGraph) -> List UOpNode -> List RegionNode ->
          Either VerifyError (Subset FnGraph (\g => graphSignature g = graphSignature f))
newBody f ns rs = attach f.rootArgs Refl
  where
    attach : (binders : Maybe (List BlockArg)) -> (0 old : f.rootArgs = binders) ->
             Either VerifyError (Subset FnGraph (\g => graphSignature g = graphSignature f))
    attach Nothing _ = Left (ErrMissingRegion f.root)
    attach (Just args) old = do
      Element fresh now <- rootBinders f.root args rs
      Right (Element (MkFnGraph f.fnName f.retTy f.root ns fresh)
        (cong (\bindings => MkFnSig f.fnName (maybe [] (map argSpec) bindings) f.retTy)
              (trans now (sym old))))

-- Shallow resets are the sole reason the post-expansion ledger would
-- consult a different tag environment on the same body.
export
0 NoShallow : FnGraph -> Type
NoShallow f = filter Destination.takesFields f.nodes = []

-- Only edited or unlicensed rows enter the residual. Both accumulators
-- preserve source order. The continuation records that fact at zero cost.
commit : {0 source : List FnGraph} ->
         LayoutTable -> (graphs : List FnGraph) -> (batch : List Census) ->
         (0 exact : mapChunks functionBatch DropSpec.measureBody graphs = batch) ->
         (out, todo : List FnGraph) ->
         (0 resume : (xs, ys : List FnGraph) -> BodyEdits NoShallow graphs xs ys ->
                     BodyEdits NoShallow source (reverseOnto xs out) (reverseOnto ys todo)) ->
         Either VerifyError (BodyRevision NoShallow source)
commit _ [] [] _ out todo resume =
  Right (Revised (reverseOnto [] out) (reverseOnto [] todo) (resume [] [] Unedited))
commit _ [] (_ :: _) Refl _ _ _ impossible
commit _ (_ :: _) [] Refl _ _ _ impossible
commit layouts (f :: fs) (c :: cs) exact out todo resume
    with (withDrops layouts f c (fst (consInjective exact)) (expandST layouts))
  _ | Nothing = case c of
    Counts _ _ Z Z =>
      commit layouts fs cs (snd (consInjective exact)) (f :: out) todo
        (\xs, ys, rest => resume (f :: xs) ys
          (RetainedBody (noTransfers f (fst (consInjective exact))) rest))
    _ => commit layouts fs cs (snd (consInjective exact)) (f :: out) (f :: todo)
           (\xs, ys, rest => resume (f :: xs) (f :: ys) (ReplacedBody Refl rest))
  _ | Just (ns, rs) = case newBody f ns rs of
    Left err => Left (ErrInFunction f.fnName err)
    Right (Element g same) =>
      commit layouts fs cs (snd (consInjective exact)) (g :: out) (g :: todo)
        (\xs, ys, rest => resume (g :: xs) (g :: ys) (ReplacedBody same rest))

-- 3. Hot-Path Quantitative Analyzer & Specialized Perceus Ownership Verifier

-- A probe is an observation of the count, valid only until a possible
-- write. Each branch needs positive evidence for its own action.
data CellFact = NoCellFact | Probed UOpId UOpId | Unpack UOpId | Unshare UOpId

Eq CellFact where
  NoCellFact == NoCellFact = True
  Probed u x == Probed v y = u == v && x == y
  Unpack x == Unpack y = x == y
  Unshare x == Unshare y = x == y
  _ == _ = False

probeResult : SwitchFact -> Maybe Bool
probeResult (SoleKey 1) = Just True
probeResult (SoleKey 0) = Just False
probeResult ExcludesZero = Just True
probeResult ExcludesOne = Just False
probeResult _ = Nothing

branchFact : UOpId -> SwitchFact -> CellFact
branchFact x f = case probeResult f of
  Just True => Unpack x
  Just False => Unshare x
  Nothing => NoCellFact

public export
record ReuseMetrics where
  constructor MkReuseMetrics
  totalDups, totalDrops, unexpandedResets, unexpandedReuses, shallowResets, knownNonNullReuses, sameCtorReuses : Nat
  isUniqueSwitches, hotPathDups, hotPathDrops, maxMaskPopcount, minHotFieldWrites : Nat

public export measureReuseMetrics : FnGraph -> ReuseMetrics
measureReuseMetrics fg = runST (\s => do
  let nCap = definitionCapacity fg; rCap = regionCapacity fg
  nMap <- newSTNatMap {s} nCap; forEachST fg.nodes (\n => insertNatMap nMap n.nodeId n); rootsVec <- newSTVec {s} 8
  forEachST fg.nodes (\n => case (n.instr, n.src) of
    (InstSwitch arms defR, [sc]) => do
      Just candidate <- lookupNatMap nMap sc | Nothing => pure ()
      let (_, [x], InstIsUnique) = viewNode candidate | _ => pure ()
      forEachST (switchEntries arms defR) (\(r, fact) => whenST (branchFact x fact == Unpack x)
        (do _ <- pushSTVec rootsVec r; pure ()))
    _ => pure ())
  hotRoots <- toListSTVec rootsVec; hotRgns <- collectSubtreeRgnsST fg.regions rCap hotRoots; hDups <- newSTRef {s} (the Nat 0); hDrops <- newSTRef {s} (the Nat 0)
  forEachST fg.nodes (\n => do inH <- testBitST hotRgns n.home; whenST inH (ifST (n.op == OpDup) (modifySTRef hDups S) (whenST (n.op == OpDrop) (modifySTRef hDrops S))))
  hd <- readSTRef hDups; hdr <- readSTRef hDrops
  let uses = mapMaybe reuse fg.nodes
      held = count (needsToken . fst) uses
      same = map snd (filter (keepsTag . fst) uses)
      maxM = foldl (\m, p => max m (popcount64 (reuseMask (fst p)))) Z uses
      minW = case same of [] => Z; (r0 :: rs) => foldl min r0 rs
  pure (MkReuseMetrics (cnt (\n => n.op == OpDup)) (cnt (\n => n.op == OpDrop))
    (cnt (\n => n.instr == InstReset ReleaseFields)) (minus (length uses) held)
    (cnt (\n => case n.instr of InstReset (TakeFields _ _) => True; _ => False)) held
    (length same) (length hotRoots) hd hdr maxM minW))
  where
    cnt : (UOpNode -> Bool) -> Nat; cnt p = length (filter p fg.nodes)
    reuse : UOpNode -> Maybe (ReusePlan, Nat)
    reuse n = case (n.instr, n.src) of
      (InstReuse _ _ plan, _ :: fs) => Just (plan, minus (length fs) (popcount64 (reuseMask plan)))
      _ => Nothing

public export
SlotKey : Type
SlotKey = (UOpId, Nat, Nat, Nat)

-- A live name has one reference plus any duplicates. A non-null token
-- is linear. Its presence fact cannot outlive its only reference.
public export
data Credit = Copies Nat | NonNullToken Nat Nat

export
Eq Credit where
  Copies i == Copies j = i == j
  NonNullToken s c == NonNullToken t d = s == t && c == d
  _ == _ = False

positive : Credit -> Nat
positive (Copies k) = S k
positive (NonNullToken _ _) = 1

export
quantity : Maybe Credit -> Nat
quantity = maybe 0 positive

-- The dispatcher pays the first credit with its ordinary argument.
-- Neither that payment nor a saved bulk transfer can reissue a token.
afterFirst : Credit -> Maybe Credit
afterFirst (Copies (S k)) = Just (Copies k)
afterFirst _ = Nothing

record Change (0 available : Credit) (0 paid : Credit) where
  constructor Remainder
  left : Maybe Credit
  0 exact : positive available = positive paid + quantity left

withdraw : (available, paid : Credit) -> Maybe (Change available paid)
withdraw (NonNullToken s c) (NonNullToken t d) =
  if s == t && c == d then Just (Remainder Nothing Refl) else Nothing
withdraw (Copies _) (NonNullToken _ _) = Nothing
withdraw (NonNullToken _ _) (Copies Z) = Just (Remainder Nothing Refl)
withdraw (NonNullToken _ _) (Copies (S _)) = Nothing
withdraw (Copies Z) (Copies Z) = Just (Remainder Nothing Refl)
withdraw available@(Copies (S k)) (Copies Z) = Just (Remainder (afterFirst available) Refl)
withdraw (Copies n) (Copies (S k)) =
  let rest = case minus n (S k) of Z => Nothing; S j => Just (Copies j)
  in case decEq (S n) (S (S k) + quantity rest) of
    Yes exact => Just (Remainder rest exact)
    No _ => Nothing

-- The ordinary argument transfer accounts for the first reference.
-- The dispatcher pays exactly the remainder once, preserving slot order.
0 debitOne : Maybe Credit -> Maybe (Maybe Credit)
debitOne Nothing = Just Nothing
debitOne (Just k) = map (.left) (withdraw k (Copies 0))

0 firstDebit : (k : Maybe Credit) -> debitOne k = Just (k >>= ExpandReuse.afterFirst)
firstDebit Nothing = Refl
firstDebit (Just (NonNullToken _ _)) = Refl
firstDebit (Just (Copies 0)) = Refl
firstDebit (Just (Copies (S _))) = Refl

0 debitRest : Maybe Credit -> Maybe (Maybe Credit)
debitRest Nothing = Just Nothing
debitRest (Just k) = map (.left) (withdraw k k)

0 copiesPaid : (n : Nat) -> debitRest (Just (Copies n)) = Just Nothing
copiesPaid Z = Refl
copiesPaid (S n) with (decEq (S (S n)) (S (S n) + 0)) proof decision
  _ | Yes eq = rewrite sym (minusZeroN n) in rewrite decision in Refl
  _ | No contra = void (contra (sym (plusZeroRightNeutral _)))

0 secondDebit : (k : Maybe Credit) -> debitRest (k >>= ExpandReuse.afterFirst) = Just Nothing
secondDebit Nothing = Refl
secondDebit (Just (NonNullToken _ _)) = Refl
secondDebit (Just (Copies Z)) = Refl
secondDebit (Just (Copies (S k))) = copiesPaid k

0 Settles : List (Maybe Credit) -> List (Maybe Credit) -> Type
Settles counts rest =
  (map debitOne counts = map Just rest,
   map debitRest rest = replicate (length counts) (the (Maybe (Maybe Credit)) (Just Nothing)))

0 rowDebit : (counts : List (Maybe Credit)) -> Settles counts (map (>>= ExpandReuse.afterFirst) counts)
rowDebit [] = (Refl, Refl)
rowDebit (k :: ks) =
  let (first, rest) = rowDebit ks in
  (cong2 (::) (firstDebit k) first, cong2 (::) (secondDebit k) rest)

export
dispatchCredits : (counts : List (Maybe Credit)) -> Subset (List (Maybe Credit)) (Settles counts)
dispatchCredits counts = Element (map (>>= afterFirst) counts) (rowDebit counts)

-- A repeated child can observe a captured credit but must retain its
-- own copy before transferring it. Equality uses canonical key order.
record Balance where
  constructor Credits
  owned : SM.SortedMap UOpId Credit
  pinned : List UOpId
  freshLoad : Maybe UOpId
  fact : CellFact

Eq Balance where
  a == b = SM.toList a.owned == SM.toList b.owned &&
           a.pinned == b.pinned &&
           a.freshLoad == b.freshLoad && a.fact == b.fact

emptyBalance : Balance
emptyBalance = Credits SM.empty [] Nothing NoCellFact

deposit : Credit -> UOpId -> Balance -> Balance
deposit amount u b =
  let merged = case SM.lookup u b.owned of
        Nothing => amount
        Just old => Copies (positive old + minus (positive amount) 1)
  in {owned $= SM.insert u merged} b

grant : UOpId -> Balance -> Balance
grant = deposit (Copies 0)

nonNull : UOpId -> Balance -> Bool
nonNull u b = case SM.lookup u b.owned of Just (NonNullToken _ _) => True; _ => False

export
projection : Definition -> Maybe SlotKey
projection (Result n) = case (n.src, n.instr) of
  ([cell], InstField sid cid fi) => Just (cell,sid,cid,fi)
  _ => Nothing
projection _ = Nothing

public export
record Origins where
  constructor FromCall
  tags : SM.SortedMap UOpId KnownTag
  fields : SM.SortedMap UOpId SlotKey
  saved : SM.SortedMap UOpId UOpNode

public export
noOrigins : Origins
noOrigins = FromCall SM.empty SM.empty SM.empty

-- A reset claims one exact tag. Check its provenance independently
-- of the projection names, including tags transported by a frame.
resetTags : Origins -> LayoutTable -> (fg : FnGraph) -> PendingChecks fg -> SM.SortedMap UOpId KnownTag
resetTags origins layouts fg facts = case facts.shallowResets of
  [] => SM.empty
  resets => tagsFor resets
  where
    tagsFor : List UOpNode -> SM.SortedMap UOpId KnownTag
    tagsFor resets = runST $ \s => do
      let cap = definitionCapacity fg
          height = regionCapacity fg
      nodes <- fromListNatMap {s} cap (map (\n => (n.nodeId, n)) fg.nodes)
      args <- argumentTableST cap fg.regions
      blocks <- fromListNatMap height (map (\r => (r.rgnId, r)) fg.regions)
      tags <- newSTRef SM.empty
      forEachST resets $ \n => case n.src of
        x :: _ => do
          kt <- inferKnownTagST layouts nodes args blocks height n.home x
          whenJustST (kt <|> SM.lookup x origins.tags) (\k => modifySTRef tags (SM.insert n.nodeId k))
        _ => pure ()
      readSTRef tags

-- Each restored word carries its original multiplicity, independently
-- of the number of machine words used to represent it. Nothing denotes
-- a loan in a typed dispatcher slot. Charge a whole save at its terminal
-- so a child projection and its owner are read in the same environment.
public export
record FrameRights where
  constructor FrameRules
  grants : SM.SortedMap UOpId (List UOpId)
  via : List (UOpId, (UOpId, List UOpId))
  received : SM.SortedMap UOpId (Maybe Credit)
  sent : SM.SortedMap UOpId (List (UOpId, Credit))
  origins : Origins

public export
noFrameRights : FrameRights
noFrameRights = FrameRules SM.empty [] SM.empty SM.empty noOrigins

-- A live credit stops the search at this value. An uncounted view
-- instead depends on every possible backing value, including both
-- alternatives of a select. Missing or spent sources have no proof.
data Backing = Pinned | Spent | Through UOpId (List UOpId)

data Readable : (0 source : UOpId -> Backing) -> UOpId -> Type where
  Held : (0 ok : source u = Pinned) -> Readable source u
  Loan : (0 via : source u = Through v vs) ->
         (0 roots : All (Readable source) (v :: vs)) -> Readable source u

-- Evidence is tied to the exact credit query, so an invalidating
-- ownership operation cannot reuse the previous walk.
record ReadProof (0 source : UOpId -> Backing) (0 u : UOpId) where
  constructor Proven
  0 evidence : Readable source u

record CheckedReads (0 source : UOpId -> Backing) (0 us : List UOpId) where
  constructor ReadOK
  seen : DM.SortedDMap UOpId (\u => ReadProof source u)
  0 readable : All (Readable source) us

-- A credited projection terminates the path. Otherwise *any* parent
-- can be the actual backing, including the unselected arm of a Where.
data PathTo : (0 source : UOpId -> Backing) -> UOpId -> UOpId -> Type where
  ThisValue : PathTo source u u
  ViaParent : source u = Through v vs -> Elem p (v :: vs) ->
              PathTo source p x -> PathTo source u x

0 noDanglingRead : CheckedReads source us -> Elem u us ->
                   PathTo source u x -> source x = Spent -> Void
noDanglingRead reads atUse path dead = follow (indexAll atUse reads.readable) path dead
  where
    follow : Readable source a -> PathTo source a b -> source b = Spent -> Void
    follow (Held ok) ThisValue gone = case trans (sym ok) gone of Refl impossible
    follow (Loan via _) ThisValue gone = case trans (sym via) gone of Refl impossible
    follow (Held ok) (ViaParent via _ _) _ = case trans (sym ok) via of Refl impossible
    follow (Loan first roots) (ViaParent via atParent next) gone =
      case trans (sym first) via of Refl => follow (indexAll atParent roots) next gone

-- A simple projection path contains at most one occurrence of each
-- definition. Only proofs with all parents discharged enter the memo.
checkReads : Nat -> (source : UOpId -> Backing) ->
             DM.SortedDMap UOpId (\u => ReadProof source u) -> (us : List UOpId) ->
             Either OwnershipError (CheckedReads source us)
checkReads _ _ seen [] = Right (ReadOK seen [])
checkReads path source seen (u :: us) with (source u) proof origin
  _ | Spent = Left (ErrUseAfterConsume u)
  _ | Pinned = do
    ReadOK done rest <- checkReads path source seen us
    Right (ReadOK done (Held origin :: rest))
  _ | Through v vs = case DM.lookupPrecise u seen of
    Just (Proven known) => do
      ReadOK done rest <- checkReads path source seen us
      Right (ReadOK done (known :: rest))
    Nothing => case path of
      Z => Left (ErrUseAfterConsume u)
      S shorter => do
        ReadOK parents roots <- checkReads shorter source seen (v :: vs)
        ReadOK done rest <- checkReads path source (DM.insert u (Proven (Loan origin roots)) parents) us
        Right (ReadOK done (Loan origin roots :: rest))

-- A single sparse-ID table owns each definition and its read obligation.
-- Both projections are built from the same binder, including frame loans.
indexWith : Nat -> (Definition -> a) -> FnGraph -> DenseIndex a
indexWith cap make g = runST (\s => do
  slots <- newSTArray {s} cap (the (Maybe a) Nothing)
  forEachST g.nodes (\n => writeSTArrayNat slots n.nodeId (Just (make (Result n))))
  forEachST g.regions (\r => forEachST r.args (\arg =>
    writeSTArrayNat slots arg.argId (Just (make (Argument r.rgnId arg)))))
  pure (MkDenseIndex !(freezeSTArray slots)))

export
indexDefinitions : FnGraph -> DenseIndex Definition
indexDefinitions g = indexWith (definitionCapacity g) id g

record Values where
  constructor IndexedValues
  depth : Nat
  slots : DenseIndex (Definition, Backing)

valuesAt : FrameRights -> LayoutTable -> FnGraph -> Values
valuesAt rights layouts fg =
  let cap = definitionCapacity fg in
  IndexedValues cap (indexWith cap (\d => (d, support d)) fg)
  where
    support : Definition -> Backing
    support (Argument _ a) = case a.argMode of
      Borrow => case Data.List.lookup a.argId rights.via of
        Just (v, vs) => Through v vs
        Nothing => Pinned
      _ => if requiresCredit layouts a.argTy then Spent else Pinned
    support (Result n) =
      if isImmortalVal n || not (requiresCredit layouts n.ty) then Pinned
      else case loanParents n of [] => Spent; v :: vs => Through v vs

backingAt : Values -> (UOpId -> Bool) -> UOpId -> Backing
backingAt values credit u = case denseLookup u values.slots of
  Nothing => Spent
  Just (_, Pinned) => Pinned
  Just (_, support) => if credit u then Pinned else support

readValues : Values -> (UOpId -> Bool) -> List UOpId -> Either OwnershipError ()
readValues values credit us =
  map (const ()) (checkReads values.depth (backingAt values credit) DM.empty us)

-- Only the original function, without local credits or restored grants,
-- can establish that a spill is pinned across suspension.
export
data SplitReads : (0 table : LayoutTable) -> (0 g : FnGraph) -> Type where
  SourceReads : (values : Values) -> (0 exact : values = valuesAt UOp.Pass.ExpandReuse.noFrameRights table g) ->
                SplitReads table g

export
prepareSplit : (table : LayoutTable) -> (g : FnGraph) -> SplitReads table g
prepareSplit table g = SourceReads (valuesAt noFrameRights table g) Refl

export
readableAtSplit : SplitReads table g -> UOpId -> Bool
readableAtSplit (SourceReads values _) u = isRight (readValues values (const False) [u])

record Ledger where
  constructor Accounts
  values : Values
  blocks : DenseIndex RegionNode
  creditLayouts : LayoutTable
  payload : UOpNode -> UOpId -> Bool
  known : SM.SortedMap UOpId KnownTag
  signatures : Callees
  frames : FrameRights

Own : Type -> Type
Own = Either OwnershipError

definedAt : Ledger -> UOpId -> Maybe Definition
definedAt l u = map fst (denseLookup u l.values.slots)

receive : Ledger -> UOpId -> Balance -> Balance
receive l u b = case SM.lookup u l.frames.received of
  Nothing => grant u b
  Just Nothing => {pinned $= (u ::)} b
  Just (Just k) => deposit k u b

slot : Ledger -> UOpId -> Maybe SlotKey
slot l u = (definedAt l u >>= projection) <|> SM.lookup u l.frames.origins.fields

borrowable : Balance -> UOpId -> Bool
borrowable b u = isJust (SM.lookup u b.owned) || elem u b.pinned

spend : Ledger -> Credit -> Balance -> UOpId -> Own Balance
spend l amount b u = do
  Just d <- pure (definedAt l u) | Nothing => Left (ErrUseAfterConsume u)
  if not (requiresCredit l.creditLayouts (defTy d)) || immortal d then Right b
    else case SM.lookup u b.owned of
      Just available => do
        Just change <- pure (withdraw available amount) | Nothing => Left (ErrUseAfterConsume u)
        Right ({owned $= maybe (SM.delete u) (SM.insert u) change.left, fact := NoCellFact} b)
      Nothing => case d of
        Argument _ a => Left (if a.argMode == Borrow then ErrConsumeBorrowed u else ErrUseAfterConsume u)
        Result _ => Left (ErrUseAfterConsume u)
  where
    immortal : Definition -> Bool
    immortal (Result n) = isImmortalVal n
    immortal _ = False

debit : Ledger -> Balance -> UOpId -> Own Balance
debit l = spend l (Copies 0)

readAt : Ledger -> UOpNode -> Balance -> UOpId -> Bool
readAt l n b u = borrowable b u || l.payload n u

-- Read all actuals in the old environment. Arguments passed by loan
-- must still have backing after the last simultaneous transfer.
transfer : Ledger -> Balance -> OperandModes -> UOpNode -> Own Balance
transfer l b modes n = do
  (after, loans) <- foldOperandModes spend (b, []) modes n.src
  _ <- readValues l.values (readAt l n after) loans
  Right after
  where
    spend : (Balance,List UOpId) -> UOpId -> OwnershipMode -> Own (Balance,List UOpId)
    spend (s, xs) u Borrow = Right (s, u :: xs)
    spend (s, xs) u _ = do s' <- debit l s u; Right (s', xs)

callModes : Ledger -> UOpId -> String -> Own OperandModes
callModes l u nm = case lookupCallee nm l.signatures of
  Just sig => Right (BySignature sig.params)
  Nothing => Left (ErrUnverifiedCredit u (CFUnknownCallee nm))

-- The comparison is on machine IDs. Its successful result identifies
-- the entire logical key, even when the layout reordered the fields.
0 sameSlot : (found : Maybe SlotKey) -> (key : SlotKey) ->
             (found == Just key) = True -> found = Just key
sameSlot Nothing _ eq = absurd eq
sameSlot (Just (a,b,c,d)) (w,x,y,z) eq with (a == w) proof aw
  _ | False = absurd eq
  _ | True with (b == x) proof bx
    _ | False = absurd eq
    _ | True with (c == y) proof cy
      _ | False = absurd eq
      _ | True = cong Just (cong2 MkPair (equalNatSound a w aw)
           (cong2 MkPair (equalNatSound b x bx)
           (cong2 MkPair (equalNatSound c y cy) (equalNatSound d z eq))))

-- There is exactly one transition for each tracked slot in physical
-- order. Neither a missing name nor an extra credit can finish the row.
data Granted : Ledger -> UOpId -> Nat -> Nat -> List FieldSlot ->
               List UOpId -> Balance -> Balance -> Type where
  Settled : Granted l x s c [] [] b b
  Named : {0 f : FieldSlot} ->
          (0 key : slot l v = Just (x,s,c,f.logicalIdx)) ->
          (0 rest : Granted l x s c fs vs (grant v b) outgoing) ->
          Granted l x s c (f :: fs) (v :: vs) b outgoing

handoff : (l : Ledger) -> UOpId -> (cell : UOpId) -> (sid, cid : Nat) ->
          (planSlots : List FieldSlot) -> (witnessIds : List UOpId) -> (initial : Balance) ->
          Own (Subset Balance (Granted l cell sid cid planSlots witnessIds initial))
handoff l u cell sid cid planSlots witnessIds initial = give planSlots witnessIds initial id
  where
    give : (fs : List FieldSlot) -> (vs : List UOpId) -> (b : Balance) ->
           (0 done : {0 z : Balance} -> Granted l cell sid cid fs vs b z ->
                     Granted l cell sid cid planSlots witnessIds initial z) ->
           Own (Subset Balance (Granted l cell sid cid planSlots witnessIds initial))
    give [] [] b done = Right (Element b (done Settled))
    give (f :: fs) (v :: vs) b done with (slot l v == Just (cell,sid,cid,f.logicalIdx)) proof eq
      _ | True = give fs vs (grant v b) (\rest => done (Named (sameSlot _ _ eq) rest))
      _ | False = Left (ErrUnverifiedCredit v CFUnpackSlotMismatch)
    give _ _ _ _ = Left (ErrUnverifiedCredit u CFUnpackFieldCount)

-- Each transferred field is an actual use before retirement. Charge
-- the parent once, then credit exactly the ordered list of witnesses.
reset : Ledger -> UOpId -> ResetMode -> Balance -> UOpId -> List UOpId -> Own Balance
reset l u ReleaseFields b cell [] = grant u <$> debit l b cell
reset l u ReleaseFields _ _ _ = Left (ErrUnverifiedCredit u CFReleaseCarriesFields)
reset l u (TakeFields sid cid) b cell fields = do
  True <- pure (b.fact == Unpack cell) | False => Left (ErrShallowResetNotUnique u cell)
  Just kt <- pure (SM.lookup u l.known) | Nothing => Left (ErrShallowResetUnknownTag u cell)
  True <- pure (sid == kt.sumId && cid == kt.ctorId) | False => Left (ErrShallowResetUnknownTag u cell)
  spent <- debit l b cell
  Element final _ <- handoff l u cell sid cid (transferSlots l.creditLayouts kt) fields
                             (deposit (NonNullToken sid cid) u spent)
  Right final

-- A skipped write must name the very same field of the cell consumed
-- by this reset. After a suspension both ends are compared in the
-- original graph, never across two SSA namespaces.
unchanged : Ledger -> UOpId -> Nat -> Nat -> Bits64 -> Bits64 -> List UOpId -> Bool
unchanged _ _ _ _ 0 _ _ = True
unchanged l token s c mask holes fields = case definedAt l token of
  Just (Result n) => fromReset n (slot l)
  Just (Argument _ _) => case SM.lookup token l.frames.origins.saved of
    Just n => fromReset n (\u => SM.lookup u l.frames.origins.saved >>= projection . Result)
    Nothing => False
  Nothing => False
  where
    verify : Nat -> UOpId -> (UOpId -> Maybe SlotKey) -> Nat -> Bits64 -> Bits64 -> List UOpId -> Bool
    verify Z _ _ _ bits _ _ = bits == 0
    verify (S k) x atSlot i bits hbits fs =
      if bits == 0 then True
      else if (hbits .&. 1) /= 0
        then (bits .&. 1) == 0 && verify k x atSlot (S i) (shiftR bits 1) (shiftR hbits 1) fs
        else case fs of
          [] => False
          u :: us => ((bits .&. 1) == 0 || atSlot u == Just (x,s,c,i)) &&
                     verify k x atSlot (S i) (shiftR bits 1) (shiftR hbits 1) us

    fromReset : UOpNode -> (UOpId -> Maybe SlotKey) -> Bool
    fromReset n atSlot = case (n.src,n.instr) of
      (x :: _, InstReset _) => verify 64 x atSlot 0 mask holes fields
      _ => False

-- A managed load lends only to its immediately following retain.
-- A pending probe can cross pure work but cannot survive an RC change.
charge : Ledger -> Balance -> UOpNode -> Own Balance
charge l before n = do
  let u = n.nodeId
      st = {freshLoad := Nothing} before
      read : UOpId -> Bool
      read v = (n.op == OpDup && before.freshLoad == Just v) || borrowable st v
      stable = case (st.fact, n.instr) of
        (Unshare _, InstDup) => st
        (_, InstDup) => {fact := NoCellFact} st
        _ => if instInvalidatesHeapReads n.instr then {fact := NoCellFact} st else st
      produce : Balance -> Balance
      produce = if requiresCredit l.creditLayouts n.ty && not (isImmortalVal n) then grant u else id
  case (n.instr, n.src) of
    -- The original stack slot was moved into the loop. Its final take
    -- extracts the completed value, never a second copy of that credit.
    (InstHole HoleTake, [_]) => Right (produce stable)
    _ => do
      _ <- readValues l.values read n.src
      case n.instr of
        InstConst _ => Right (produce stable)
        InstAlu _ => Right stable
        InstCast _ => Right (if n.ty == TBig then produce stable else stable)
        InstWhere => Right stable
        InstGuard _ _ _ => Right stable
        InstSwitch _ _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpSwitch))
        InstCon _ _ _ => produce <$> foldlM (debit l) stable n.src
        InstField _ _ _ => Right stable
        InstTag => Right stable
        InstLambda _ _ => Left (ErrUnverifiedCredit u (CFUnloweredOp OpLambda))
        InstApply => Left (ErrUnverifiedCredit u (CFUnloweredOp OpApply))
        InstMemoDelay _ _ => Left (ErrUnverifiedCredit u (CFUnloweredOp OpMemoDelay))
        InstMemoForce _ => Left (ErrUnverifiedCredit u (CFUnloweredOp OpMemoForce))
        InstArrayBuild _ _ => Right (produce stable)
        InstArrayIndex => Right stable
        InstArrayView _ => Right stable
        InstRange _ _ => Right stable
        InstReduce _ _ _ => Right stable
        InstBarrier _ => Right stable
        InstAlloc _ => Right (produce stable)
        InstLoad => Right ({freshLoad := if requiresCredit l.creditLayouts n.ty then Just u else Nothing} stable)
        InstStore => Right stable
        InstExchange _ _ => do
          Just (loans, v) <- pure (exchangeTransfer n.src)
            | Nothing => Left (ErrUnverifiedCredit u CFInvalidExchange)
          after <- debit l stable v
          _ <- readValues l.values (borrowable after) loans
          Right (produce after)
        InstArrayUpdate _ => Right stable
        InstShuffle _ => Right stable
        InstDup => case n.src of
          [v] => do
            Just d <- pure (definedAt l v) | Nothing => Left (ErrUseAfterConsume v)
            False <- pure (isStrictlyLinearTy (defTy d)) | True => Left (ErrDupLinearCapability v)
            let keep = case d of Result val => not (isImmortalVal val); _ => True
            Right (if keep && requiresCredit l.creditLayouts (defTy d) then grant v stable else stable)
          _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpDup))
        InstDrop dk => case (dk, n.src) of
          (DropToken, [t]) => if nonNull t st then debit l stable t else Left (ErrDropTokenNotNonNull u t)
          (DropUnshare, [v]) =>
            if st.fact == Unshare v then debit l stable v
            else Left (if st.fact == Unpack v then ErrUnshareOnKnownUnique u v else ErrUnshareNotShared u v)
          (DropFull, [v]) => debit l stable v
          (DropUniqueDeep, [v]) => debit l stable v
          (DropMaybeToken, [v]) => debit l stable v
          _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpDrop))
        InstIsUnique => case n.src of
          [x] => Right ({fact := Probed u x} st)
          _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpIsUnique))
        InstReset mode => case n.src of
          v :: fields => reset l u mode st v fields
          [] => Left (ErrUnverifiedCredit u CFResetMissingCell)
        InstReuse sid cid plan => case n.src of
          t :: fs => do
            _ <- when (needsToken plan && not (nonNull t st))
                 (Left (ErrReuseKnownNonNullBadTok u t))
            _ <- when (keepsTag plan && SM.lookup t st.owned /= Just (NonNullToken sid cid))
                 (Left (ErrUnverifiedCredit u CFReuseTagMismatch))
            _ <- unless (unchanged l t sid cid (reuseMask plan) (reuseHoleMask plan) fs)
                   (Left (ErrUnverifiedCredit u CFReuseMaskUnchanged))
            produce <$> foldlM (debit l) stable n.src
          [] => Left (ErrUnverifiedCredit u (CFInvalidStmt OpReuse))
        InstHole hk => case hk of
          HoleFill => foldlM (debit l) stable n.src
          HoleRoot => Right (produce stable)
          HoleField _ => Right (produce stable)
          HoleTake => Left (ErrUnverifiedCredit u (CFInvalidStmt OpHole))
        InstFrameOp fk _ => case fk of
          FrameFieldLoad =>
            if requiresCredit l.creditLayouts n.ty then Right (receive l u stable) else Right stable
          FramePush => Right stable
          FramePop => Right stable
          FrameTop => Right stable
          FrameFieldStore => Right stable
        InstCall name => do modes <- callModes l u name; produce <$> transfer l stable modes n
        InstTailCall _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpTailCall))
        InstExtCall target => produce <$> transfer l stable (externalModes target (length n.src)) n
        InstReturn => Left (ErrUnverifiedCredit u (CFInvalidStmt OpReturn))
        InstJump _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpJump))
        InstCrash _ _ => Left (ErrUnverifiedCredit u (CFInvalidStmt OpCrash))

-- Only executable edges move rights. Declarations themselves are free.
-- The residual state is measured after debiting actuals and before
-- rebinding block arguments, so even a nullary jump checks captures.
Headers : Type
Headers = List (RegionId, Balance)

-- A call snapshot shares the persistent credit table. The callee result
-- has its own continuation parameter and can never be a capture.
Residual : Type
Residual = SM.SortedMap UOpId Credit

Sites : Type
Sites = SM.SortedMap UOpId (List Residual)

-- A call is observed after paying its actuals. The walk cannot inspect
-- the observation state, and no observer can change the running balance.
Observe : Type -> Type
Observe history = UOpId -> Residual -> history -> history

record Seen (0 history : Type) where
  constructor Visited
  blocks : SM.SortedMap RegionId (List (Headers, Balance))
  sites : history

bindArgument : Ledger -> Balance -> BlockArg -> Own Balance
bindArgument l b a =
  if a.argMode == Borrow then
    if isStrictlyLinearTy a.argTy then Left (ErrConsumeBorrowed a.argId) else Right b
    else Right (if requiresCredit l.creditLayouts a.argTy then receive l a.argId b else b)

-- Expand a multiset only to render the complete diagnostic.
leaks : Balance -> List UOpId
leaks b = concatMap (\(u,k) => replicate (positive k) u) (SM.toList b.owned)

finish : RegionId -> Balance -> Own ()
finish rid b = if null b.owned then Right () else Left (ErrLeakAtTerminator (leaks b) rid)

capture : Balance -> Balance
capture b = {pinned := map fst (SM.toList b.owned) ++ b.pinned} emptyBalance

walk : {0 history : Type} -> Observe history -> Ledger -> Nat -> Headers -> RegionId ->
       Balance -> Seen history -> Own (Seen history)
walk observe l depth headers rid entry seen = do
  Just r <- pure (denseLookup rid l.blocks) | Nothing => Left (ErrBranchOwnershipMismatch rid (leaks entry) [])
  let base = if isLabelKind r.kind then {fact := NoCellFact, freshLoad := Nothing} entry else entry
  case Data.List.lookup rid headers of
    Just invariant => if r.kind == RgnLoop && base == invariant then Right seen
                      else Left (ErrBranchOwnershipMismatch rid (leaks invariant) (leaks base))
    Nothing => case depth of
      Z => Left (ErrBranchOwnershipMismatch rid [] (leaks base))
      S less => do
        let arrivals = fromMaybe [] (SM.lookup rid seen.blocks)
        if elem (headers,base) arrivals then Right seen else do
          let more = if r.kind == RgnLoop then (rid,base) :: headers else headers
              visited = {blocks $= SM.insert rid ((headers,base) :: arrivals)} seen
          start <- foldlM (bindArgument l) base r.args
          (end, next) <- foldlM (step less) (start, visited) r.stmts
          t <- binding r.term
          _ <- readValues l.values (readAt l t end) t.src
          case (t.instr, t.src) of
            (InstReturn, _) => do
              rest <- foldlM (debit l) end t.src
              _ <- discharge t rest
              Right next
            (InstTailCall name, _) => do
              modes <- callModes l t.nodeId name
              rest <- transfer l end modes t
              _ <- discharge t rest
              Right next
            (InstSwitch arms def, [sc]) =>
              foldlM (\acc, (dest, fact) => walk observe l less more dest (arm end sc fact) acc)
                     next (switchEntries arms def)
            (InstJump dest, _) => do
              Just target <- pure (denseLookup dest l.blocks)
                | Nothing => Left (ErrBranchOwnershipMismatch dest t.src [])
              after <- transfer l end (ByArguments target.args) t
              walk observe l less more dest after next
            (InstCrash _ _, _) => Right next
            _ => Left (ErrUnverifiedCredit t.nodeId CFInvalidTerminator)
  where
    move : Balance -> (UOpId, Credit) -> Own Balance
    move b (u, k) = spend l k b u

    discharge : UOpNode -> Balance -> Own ()
    discharge t b = case SM.lookup t.nodeId l.frames.sent of
      Nothing => finish rid b
      Just us => do final <- foldlM move b us; finish rid final

    binding : UOpId -> Own UOpNode
    binding u = case definedAt l u of
      Just (Result n) => Right n
      _ => Left (ErrUnverifiedCredit u CFMissingInstruction)

    arm : Balance -> UOpId -> SwitchFact -> Balance
    arm st sc f = case st.fact of
      Probed u x => if u == sc then {fact := branchFact x f} st else st
      _ => st

    step : Nat -> (Balance, Seen history) -> UOpId -> Own (Balance, Seen history)
    step less (b, visited) u = do
      n <- binding u
      after <- charge l b n
      next <- foldlM (\acc, child => do
        Just body <- pure (denseLookup child l.blocks)
          | Nothing => Left (ErrBranchOwnershipMismatch child (leaks b) [])
        let initial = if isIsolatedKind body.kind then emptyBalance else capture b
        walk observe l less [] child initial acc) visited (childRegionsOfNode n)
      Right (after, if n.op == OpCall then {sites $= observe u after.owned} next else next)

||| A jump reads its entire actual vector in the old environment.
||| A Borrow slot must outlive every local credit that could move or
||| be spent in the destination. Assume that invariant on the source
||| slots, then check every edge, including repeats to an outer loop.
||| At the boundary the caller supplies the initial loans. A saved
||| frame can additionally pin a value at one particular transfer.
verifyTransfers : Ledger -> List UOpNode -> Own ()
verifyTransfers l = traverse_ incoming
  where
    authorized : UOpNode -> UOpId -> Bool
    authorized n u = l.payload n u ||
      maybe False (elem u) (SM.lookup n.nodeId l.frames.grants)

    recordLoan : List UOpId -> UOpId -> OwnershipMode -> Own (List UOpId)
    recordLoan loans u Borrow = Right (u :: loans)
    recordLoan loans _ _ = Right loans

    transfer : UOpNode -> OperandModes -> Own ()
    transfer n modes = do
      loans <- foldOperandModes recordLoan [] modes n.src
      case loans of
        [] => Right ()
        _ => readValues l.values (authorized n) loans

    incoming : UOpNode -> Own ()
    incoming n = case n.instr of
      InstJump bid => case denseLookup bid l.blocks of
        Nothing => Left (ErrBranchOwnershipMismatch bid n.src [])
        Just target => transfer n (ByArguments target.args)
      InstTailCall name => case lookupCallee name l.signatures of
        Nothing => Left (ErrUseAfterConsume n.nodeId)
        Just sig => transfer n (BySignature sig.params)
      _ => Right ()

checkBalance : Observe history -> history -> FrameRights -> LayoutTable ->
               SM.SortedMap UOpId KnownTag -> Callees ->
               (fg : FnGraph) -> Destinations fg -> Own history
checkBalance observe initial rights layouts known sigs fg ok = do
  let ledger = Accounts (valuesAt rights layouts fg) (denseFromKeyed (.rgnId) fg.regions)
                        layouts (anchored ok) known sigs rights
  seen <- walk observe ledger (length fg.regions) [] fg.root emptyBalance (Visited SM.empty initial)
  _ <- verifyTransfers ledger fg.nodes
  Right seen.sites

audit : Observe ()
audit _ _ () = ()

remember : Observe Sites
remember u paid sites = SM.insert u (paid :: fromMaybe [] (SM.lookup u sites)) sites

expanded : Observe history -> history -> FrameRights -> LayoutTable -> Callees ->
           (fg : FnGraph) -> PendingChecks fg -> Destinations fg -> Own history
expanded observe initial rights layouts sigs fg facts =
  checkBalance observe initial rights layouts (resetTags rights.origins layouts fg facts) sigs fg

-- The post-tail walk is the only consumer of suspended balances. The
-- graph, the layout, and the successful walk are erased indices.
export
data CallCredits : (0 table : LayoutTable) -> (0 g : FnGraph) -> Type where
  Discharged : {0 sigs : Callees} -> {0 facts : PendingChecks g} -> {0 dest : Destinations g} ->
               (0 exact : expanded ExpandReuse.audit () ExpandReuse.noFrameRights table sigs g facts dest = Right ()) ->
               CallCredits table g
  Saved : {0 sigs : Callees} -> {0 facts : PendingChecks g} -> {0 dest : Destinations g} -> (sites : Sites) ->
          (0 exact : expanded ExpandReuse.remember SM.empty ExpandReuse.noFrameRights table sigs g facts dest = Right sites) ->
          CallCredits table g

export
remainingAmount : CallCredits table g -> UOpId -> UOpId -> Either OwnershipError (Maybe Credit)
remainingAmount (Discharged _) site _ = Left (ErrUnverifiedCredit site CFMissingSuspension)
remainingAmount (Saved sites _) site u = do
  Just (b :: bs) <- pure (SM.lookup site sites)
    | _ => Left (ErrUnverifiedCredit site CFMissingSuspension)
  False <- pure (site == u) | True => Left (ErrUnverifiedCredit u CFCallResultNotCapture)
  foldlM agree (SM.lookup u b) bs
  where
    agree : Maybe Credit -> Residual -> Own (Maybe Credit)
    agree prior next = do
      let now = SM.lookup u next
      case (prior, now) of
        (Just (NonNullToken _ _), Just (Copies 0)) => Right now
        (Just (Copies 0), Just (NonNullToken _ _)) => Right prior
        _ => if prior == now then Right prior
               else Left (ErrUnverifiedCredit site (CFPathDependentCapture u))

export
remainingCredit : CallCredits table g -> UOpId -> UOpId -> Either OwnershipError Nat
remainingCredit cs site u = quantity <$> remainingAmount cs site u

0 paidBody : (g : FnGraph ** CallCredits table g) -> FnGraph
paidBody (g ** _) = g

-- The actual table consumed by the splitter. Its erased projection is
-- exactly the admitted source order, including acyclic members.
export
data Counted : (0 table : LayoutTable) -> (0 m : UIRModule) -> Type where
  CheckedCalls : (groups : List (List Nat)) -> (rows : List (g : FnGraph ** CallCredits table g)) ->
                 (0 exact : map ExpandReuse.paidBody rows = m.fns) -> Counted table m

export
countedRows : Counted table m -> List (g : FnGraph ** CallCredits table g)
countedRows (CheckedCalls _ rows _) = rows

export
frameGroups : Counted table m -> List (List Nat)
frameGroups (CheckedCalls groups _ _) = groups

-- Before reset expansion there are no shallow grants or open destinations.
verifyIndexed : LayoutTable -> Callees -> FnGraph -> Either OwnershipError ()
verifyIndexed layouts sigs fg =
  initialRow fg (checkBalance audit () noFrameRights layouts SM.empty sigs fg)

-- The independent census cannot fail. All initial charges still precede
-- any edits, in source order, with the first diagnostic unchanged.
0 splitCensus : {0 a,b : Census} -> {0 xs,ys : List Census} -> a :: xs = b :: ys -> (a = b, xs = ys)
splitCensus Refl = (Refl, Refl)

chargeRows : LayoutTable -> Callees -> (fs : List FnGraph) -> (batch : List Census) ->
             (0 exact : mapChunks functionBatch DropSpec.measureBody fs = batch) -> Either OwnershipError ()
chargeRows _ _ [] [] _ = Right ()
chargeRows _ _ [] (_ :: _) Refl impossible
chargeRows _ _ (_ :: _) [] Refl impossible
chargeRows table sigs (f :: fs) (c :: cs) exact =
  case measuredRow f (measuredNodes f c (fst (splitCensus exact)))
         (checkBalance audit () noFrameRights table SM.empty sigs f) of
    Left err => Left err
    Right () => chargeRows table sigs fs cs (snd (splitCensus exact))

0 chargedExactly : (table : LayoutTable) -> (sigs : Callees) -> (fs : List FnGraph) ->
                   (batch : List Census) -> (same : mapChunks functionBatch DropSpec.measureBody fs = batch) ->
                   chargeRows table sigs fs batch same =
                   firstResult (verifyIndexed table sigs) fs
chargedExactly table sigs [] _ Refl = Refl
chargedExactly table sigs (f :: fs) _ Refl with (verifyIndexed table sigs f) proof answer
  _ | Left err =
    rewrite trans (measuredExactly f (measuredNodes f (measureBody f) Refl)
      (checkBalance audit () noFrameRights table SM.empty sigs f)) answer in Refl
  _ | Right () =
    rewrite trans (measuredExactly f (measuredNodes f (measureBody f) Refl)
      (checkBalance audit () noFrameRights table SM.empty sigs f)) answer in
    chargedExactly table sigs fs _ Refl

export
data Charged : (0 table : LayoutTable) -> (0 sigs : Callees) -> (0 fs : List FnGraph) -> Type where
  Accepted : (batch : List Census) -> (0 same : mapChunks functionBatch DropSpec.measureBody fs = batch) ->
             (0 paid : firstResult (verifyIndexed table sigs) fs = Right ()) -> Charged table sigs fs

export
verifyModulePerceus : (table : LayoutTable) -> (m : UIRModule) ->
                      (p : LinkedProof PhPostMemory imports m) ->
                      Either OwnershipError (Charged table (linkedSignatures p) m.fns)
verifyModulePerceus table m p with (mapChunks functionBatch (\f => census Z Z Z Z f.nodes) m.fns) proof same
  _ | batch with (chargeRows table (linkedSignatures p) m.fns batch same) proof valid
    _ | Left err = Left err
    _ | Right () = Right (Accepted batch same
       (trans (sym (chargedExactly table (linkedSignatures p) m.fns batch same)) valid))

export
runDropSpecAndExpandReuse : (table : LayoutTable) -> (m : UIRModule) ->
                            Charged table sigs m.fns -> Either VerifyError (BodyRevision NoShallow m.fns)
runDropSpecAndExpandReuse table m (Accepted batch same _) =
  commit table m.fns batch same [] [] (\_, _, rest => rest)

-- Only cyclic components with a non-tail edge can suspend. Preserve the
-- exact component order for frame lowering and check every body in source
-- order, independently of which calls need a persistent balance.
frameDemand : UIRModule -> (List (List Nat), DenseIndex ())
frameDemand m = runST (\s => do
  cg <- computeCallGraphST {s} m
  groups <- newSTVec 4
  members <- newSTArray cg.nFns (the (Maybe ()) Nothing)
  forSuspendingST cg (\scc => do
    _ <- pushSTVec groups scc
    forEachST scc (\i => writeSTArrayNat members i (Just ())))
  pure (!(toListSTVec groups), MkDenseIndex !(freezeSTArray members)))

recordSites : Bool -> (table : LayoutTable) -> Callees -> (g : FnGraph) -> PendingChecks g ->
              Destinations g -> Own (CallCredits table g)
recordSites False table sigs g facts dest with (expanded audit () noFrameRights table sigs g facts dest) proof exact
  _ | Left err = Left err
  _ | Right () = Right (Discharged {sigs} {facts} {dest} exact)
recordSites True table sigs g facts dest with (expanded remember SM.empty noFrameRights table sigs g facts dest) proof exact
  _ | Left err = Left err
  _ | Right sites = Right (Saved {sigs} {facts} {dest} sites exact)

export
verifySpecializations : (layouts : LayoutTable) -> (m : UIRModule) -> LinkedProof PhPostTRMC imports m ->
                        Either (String, OwnershipError) (Counted layouts m)
verifySpecializations layoutTable m linked = do
  let (groups, members) = frameDemand m
  Element rows exact <- collect (linkedSignatures linked) members 0 m.fns
  Right (CheckedCalls groups rows exact)
  where
    collect : Callees -> DenseIndex () -> Nat -> (gs : List FnGraph) ->
              Either (String, OwnershipError) (Subset
                (List (g : FnGraph ** CallCredits layoutTable g)) (\rows => map ExpandReuse.paidBody rows = gs))
    collect _ _ _ [] = Right (Element [] Refl)
    collect sigs members i (g :: gs) = do
      let keep = isJust (denseLookup i members)
      let facts = pendingChecks g
      balance <- linkedRow layoutTable m.entryName sigs g facts (recordSites keep layoutTable sigs g facts)
      Element rest same <- collect sigs members (S i) gs
      Right (Element ((g ** balance) :: rest) (cong (g ::) same))

export
verifyRestored : FrameRights -> LayoutTable -> Callees -> (fg : FnGraph) ->
                 PendingChecks fg -> Destinations fg -> Either OwnershipError ()
verifyRestored = expanded audit ()

specialized : LayoutTable -> String -> Callees -> FnGraph -> Either (String, OwnershipError) ()
specialized layouts entry sigs f =
  let facts = pendingChecks f in
  linkedRow layouts entry sigs f facts (verifyRestored noFrameRights layouts sigs f facts)

-- Without a shallow reset, the two walks have identical rights, layout,
-- tag map and signature environment. A successful standalone check has
-- also proved the absence of any open destination.
0 kept : (table : LayoutTable) -> (entry : String) -> (sigs : Callees) ->
         (f : FnGraph) -> NoShallow f -> verifyIndexed table sigs f = Right () ->
         specialized table entry sigs f = Right ()
kept table entry sigs f none ok =
  trans (cong (\tags => linkedRow table entry sigs f (pendingChecks f)
                  (checkBalance audit () noFrameRights table tags sigs f)) noTags)
        (initialPaid table entry sigs f (checkBalance audit () noFrameRights table SM.empty sigs f) ok)
  where
    0 noTags : resetTags ExpandReuse.noFrameRights.origins table f (pendingChecks f) = SM.empty
    noTags = rewrite trans (sym (pendingChecks f).exactResets) none in Refl

-- The residual scan returns the first *full* post-expansion diagnostic.
-- A signature change cannot silently invalidate the earlier charge.
export
checkSpecializations : (table : LayoutTable) -> (m : UIRModule) ->
                       (0 prior : LinkedProof PhPostMemory imports m) ->
                       (0 paid : Charged table (linkedSignatures prior) m.fns) ->
                       (r : BodyRevision NoShallow m.fns) ->
                       (linked : LinkedProof PhPostMemory imports (revisedModule m r)) ->
                       Subset (Either (String, OwnershipError) ())
                         (\answer => answer = firstResult
                           (specialized table m.entryName (linkedSignatures linked)) r.bodies)
checkSpecializations table m prior (Accepted _ _ paid) r admission =
  Element (firstResult (specialized table m.entryName (linkedSignatures admission)) r.pending) exact
  where
    0 exact : firstResult (specialized table m.entryName (linkedSignatures admission)) r.pending =
              firstResult (specialized table m.entryName (linkedSignatures admission)) r.bodies
    exact =
      rewrite revisedSignatures m r prior admission in
      residual (verifyIndexed table (linkedSignatures prior))
               (specialized table m.entryName (linkedSignatures prior))
               (kept table m.entryName (linkedSignatures prior))
               r.edits paid
