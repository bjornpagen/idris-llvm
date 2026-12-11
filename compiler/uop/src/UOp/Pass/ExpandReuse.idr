-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lean 4 `ExpandResetReuse` + `FP^2` Selective Field Reuse (`expandResetReuse`)
||| over the closed 45-op UOp IR (zero new opcodes) backed by flat O(1)
||| `Linear.ST` arenas (`EditST`), unified pipeline driver, hot-path metrics,
||| and the strict specialized Perceus linear ownership verifier.
module UOp.Pass.ExpandReuse

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow
import UOp.Pass.STTables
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

public export
record DropSpecFullStats where { constructor MkDropSpecFullStats; expandStats : ExpandReuseStats; dropStats : DropSpecStats }
public export Eq DropSpecFullStats where a == b = a.expandStats == b.expandStats && a.dropStats == b.dropStats
public export Show DropSpecFullStats where show s = show s.expandStats ++ " | " ++ show s.dropStats

public export popcount64 : Bits64 -> Nat
popcount64 = go 64 0 where
  go : Nat -> Nat -> Bits64 -> Nat
  go Z acc _ = acc
  go (S k) acc v = if v == 0 then acc else go k (if prim__and_Bits64 v 1 /= 0 then S acc else acc) (prim__shr_Bits64 v 1)

isSafeFlatStmt : UOpId -> UOpNode -> Bool
isSafeFlatStmt xId nd = not (elem xId nd.src) && case nd.op of
  OpLoop => False; OpJoin => False; OpReset => False; OpWait => False; OpLambda => False
  OpMemoDelay => False; OpArrayBuild => False; OpRange => False; OpReduce => False; OpArrayUpdate => False; _ => True

collectMidPuresST : EditST s -> RegionId -> List UOpId -> ST s (List UOpNode)
collectMidPuresST st curR seedIds = do
  nCap <- readSTRef st.nextNode; allN <- valuesNatMap st.nodeMap; pureDeps <- newSTNatMap nCap
  let ps = filter (\n => n.home == curR && opRole n.op == RolePure) allN
  forEachST ps (\n => forEachST n.src (\u => consNatMap pureDeps u n.nodeId))
  wl <- newVisitWorklist nCap; pushAllWorklist wl seedIds
  drainVisitOnce wl (\u => do ds <- lookupNatMapOr pureDeps u []; pushAllWorklist wl ds)
  filterBitVecST (visitedSet wl) (.nodeId) ps

noDeadOrCellRefST : LayoutTable -> STNatMap s UOpNode -> UOpId -> KnownTag -> List FieldDupGroup -> List UOpNode -> ST s Bool
noDeadOrCellRefST layouts nMap xId kt absorbed nds = do
  okRef <- newSTRef True
  forEachST nds (\nd => do
    ok <- readSTRef okRef
    whenST ok (forEachST nd.src (\u => do
      ok1 <- readSTRef okRef
      whenST ok1 (ifST (u == xId) (writeSTRef okRef False) (do
        mf <- fieldIdxOfCellST nMap xId kt u
        whenJustST mf (\(fi, fty) => whenST (isTrackedLayoutTy fty layouts && isNothing (lookupDupGroup fi absorbed)) (writeSTRef okRef False)))))))
  readSTRef okRef
allocNodeIdsST : List UOpNode -> STNatMap s UOpId -> EditST s -> ST s ()
allocNodeIdsST ns mp st = forEachST ns (\nd => do nid <- readSTRef st.nextNode; writeSTRef st.nextNode (S nid); insertNatMap mp nd.nodeId nid)
cloneFlatSliceST : RegionId -> List UOpNode -> List (UOpId, UOpId) -> EditST s -> ST s (STNatMap s UOpId)
cloneFlatSliceST dstR nodes initPairs st = do
  nCap <- readSTRef st.nextNode; nMap <- fromListNatMap nCap initPairs; allocNodeIdsST nodes nMap st
  forEachST nodes (\nd => do nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId; ss <- remapIdsST nMap nd.src; putNodeST st (MkUOpNode nid nd.op nd.flags nd.ty dstR ss nd.arg))
  pure nMap

-- 2. Mode 1 (Same-Region) & Mode 2 (Cross-Region Switch Subtree) Expansion

data ExpandPlan
  = PlanSameRegion UOpId UOpId UOpId KnownTag (List UOpId) (List UOpId) (List UOpId) (List FieldDupGroup) (List UOpId) (List UOpNode) Nat Nat
  | PlanCrossSubtree UOpId UOpId KnownTag (List UOpId) (List UOpId) (List FieldDupGroup) (List UOpId) (List UOpNode) (List RegionNode) (List UOpNode)

anyInBitST : STBitSet s -> List UOpId -> ST s Bool
anyInBitST _ [] = pure False
anyInBitST bs (u :: us) = do b <- testBitST bs u; ifST b (pure True) (anyInBitST bs us)
noEscapeST : STBitSet s -> (UOpNode -> ST s Bool) -> List UOpNode -> ST s Bool
noEscapeST cIds ok allNodes = do
  good <- newSTRef True
  forEachST allNodes (\n => do g <- readSTRef good; whenST g (do al <- ok n; unlessST al (do inC <- testBitST cIds n.nodeId; unlessST inC (do e <- anyInBitST cIds n.src; whenST e (writeSTRef good False)))))
  readSTRef good

findExpandInRegionST : LayoutTable -> EditST s -> Nat -> Nat -> List UOpNode -> List RegionNode -> RegionNode -> ST s (Maybe ExpandPlan)
findExpandInRegionST layouts st nCap rCap allNodes allRgns rn = go [] rn.stmts
  where
    scanReuse : UOpId -> List UOpId -> List UOpId -> ST s (Maybe (List UOpId, UOpNode, List UOpId))
    scanReuse _ _ [] = pure Nothing
    scanReuse tokId rev (s :: ss) = do
      mnd <- lookupNatMap st.nodeMap s
      maybe (scanReuse tokId (s :: rev) ss) (\nd => case (nd.op, nd.src) of
        (OpReuse, t :: _) => if t == tokId then pure (Just (reverse rev, nd, ss)) else scanReuse tokId (s :: rev) ss
        _ => scanReuse tokId (s :: rev) ss) mnd
    trySameRegion : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldDupGroup -> List UOpId -> ST s (Maybe ExpandPlan)
    trySameRegion resetId xId kt pre after absGrps absIds = do
      mFound <- scanReuse resetId [] after
      maybe (pure Nothing) (\(midIds, rNd, postIds) => ifST (length midIds > 24) (pure Nothing) (case rNd.arg of
        ArgReuse rSid rCid _ => do
          midNodes <- lookupNodesST st.nodeMap midIds
          ifST (not (all (isSafeFlatStmt xId) midNodes)) (pure Nothing) (do
            midPures <- collectMidPuresST st rn.rgnId midIds; cIds <- makeCloneBitsST nCap midIds midPures
            let tokOnly = all (\n => n.nodeId == rNd.nodeId || not (elem resetId n.src)) allNodes
            noEsc <- ifST tokOnly (noEscapeST cIds (\n => pure (n.nodeId == rNd.nodeId)) allNodes) (pure False)
            noDead <- ifST noEsc (noDeadOrCellRefST layouts st.nodeMap xId kt absGrps (rNd :: midNodes ++ midPures)) (pure False)
            pure (if noDead then Just (PlanSameRegion resetId rNd.nodeId xId kt pre midIds postIds absGrps absIds midPures rSid rCid) else Nothing))
        _ => pure Nothing)) mFound
    tryCrossSubtree : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldDupGroup -> List UOpId -> ST s (Maybe ExpandPlan)
    tryCrossSubtree resetId xId kt pre midIds absGrps absIds = do
      mtNd <- lookupNatMap st.nodeMap rn.term
      maybe (pure Nothing) (\tNd => ifST (tNd.op /= OpSwitch || length midIds > 16) (pure Nothing) (do
        midNodes <- lookupNodesST st.nodeMap midIds; descSet <- collectSubtreeRgnsST allRgns rCap (childRegionsOfNode tNd)
        descRgns <- filterBitVecST descSet (.rgnId) allRgns; descNodes <- filterBitVecST descSet (.home) allNodes
        midPures <- collectMidPuresST st rn.rgnId (resetId :: midIds)
        let shapeOk = all (\r => r.kind == RgnSwitchArm || r.kind == RgnJoin) descRgns
                   && all (isSafeFlatStmt xId) midNodes && all (\n => n.op /= OpWait && n.op /= OpLoop) descNodes
                   && any (\n => n.op == OpReuse && case n.src of (t :: _) => t == resetId; _ => False) descNodes
                   && length descRgns <= 12 && (length midNodes + length midPures + length descNodes + 1) <= 48
        ifST (not shapeOk) (pure Nothing) (do
          tokOkRef <- newSTRef True
          forEachST allNodes (\n => whenST (elem resetId n.src) (do
            inD <- testBitST descSet n.home
            let okUse = inD && case (n.op, n.arg, n.src) of
                  (OpReuse, _, t :: _) => t == resetId; (OpDrop, ArgDrop DropMaybeToken, [t]) => t == resetId; _ => False
            unlessST okUse (writeSTRef tokOkRef False)))
          tokOk <- readSTRef tokOkRef
          ifST (not tokOk) (pure Nothing) (do
            cIds <- makeCloneBitsST nCap midIds midPures
            noEsc <- noEscapeST cIds (\n => ifST (n.nodeId == tNd.nodeId) (pure True) (testBitST descSet n.home)) allNodes
            noDead <- ifST noEsc (noDeadOrCellRefST layouts st.nodeMap xId kt absGrps (tNd :: midNodes ++ midPures ++ descNodes)) (pure False)
            pure (if noDead then Just (PlanCrossSubtree resetId xId kt pre midIds absGrps absIds midPures descRgns descNodes) else Nothing))))) mtNd
    go : List UOpId -> List UOpId -> ST s (Maybe ExpandPlan)
    go _ [] = pure Nothing
    go preRev (sid :: rest) = do
      mnd <- lookupNatMap st.nodeMap sid
      maybe (go (sid :: preRev) rest) (\nd => case (nd.op, nd.src) of
        (OpReset, [xId]) => ifST (hasFlagBit nd.flags nfShallowReset) (go (sid :: preRev) rest) (do
          mkt <- inferKnownTagST layouts st.nodeMap st.rgnMap rCap rn.rgnId xId
          maybe (go (sid :: preRev) rest) (\kt => do
            let pre = reverse preRev
            (aG, aI) <- collectAbsorbedDupsST layouts st.nodeMap xId kt pre
            mSame <- trySameRegion sid xId kt pre rest aG aI
            maybe (do mC <- tryCrossSubtree sid xId kt pre rest aG aI; maybe (go (sid :: preRev) rest) (pure . Just) mC) (pure . Just) mSame) mkt)
        _ => go (sid :: preRev) rest) mnd

setupHotColdST : LayoutTable -> RegionId -> UOpId -> KnownTag -> List UOpId -> List FieldDupGroup ->
                 List UOpId -> RegionId -> RegionId -> EditST s -> ST s (List UOpId, UOpId, UOpId, List UOpId, Nat, List UOpId)
setupHotColdST layouts curR xId kt pre absGrps absIds hotR coldR st = do
  nCap <- readSTRef st.nextNode; absBits <- newSTBitSet nCap; forEachST absIds (setBitST absBits)
  preKeep <- filterNotBitST absBits pre; preAnc <- anchorCellFieldsST st curR xId kt preKeep
  existingF <- anchoredFieldsOfCellST st.nodeMap xId kt preAnc; uniqNd <- freshNodeST st OpIsUnique 0 TBool curR [xId] ArgNone
  (tokHot, hotPfx, _, savedHot) <- emitHotUnpackPrefixST layouts xId kt absGrps existingF hotR st
  coldPfx <- emitColdUnsharePrefixST xId absGrps coldR st; pure (preAnc, uniqNd, tokHot, hotPfx, savedHot, coldPfx)

applySameRegionST : LayoutTable -> RegionNode -> UOpId -> UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId ->
                    List UOpId -> List FieldDupGroup -> List UOpId -> List UOpNode -> Nat -> Nat -> EditST s -> ST s ExpandReuseStats
applySameRegionST layouts rn resetId reuseId xId kt pre midIds postIds absGrps absIds midPures rSid rCid st = do
  let curR = rn.rgnId
  midNodes <- lookupNodesST st.nodeMap midIds; mrNd <- lookupNatMap st.nodeMap reuseId
  let rFields = maybe [] (\n => case n.src of (_ :: fs) => fs; [] => []) mrNd
  uMask <- computeUnchangedMaskST st.nodeMap xId kt rSid rCid rFields
  let reuseFl = nfReuseKnownNonNull .|. (if rSid == kt.sumId && rCid == kt.ctorId then nfReuseSameCtor else 0)
  joinR <- freshRgnIdST st; hotR <- freshRgnIdST st; coldR <- freshRgnIdST st
  joinNd <- freshNodeST st OpJoin 0 TUnit curR [] (ArgRegion joinR); resParam <- freshNodeST st OpParam 0 (TSum rSid) joinR [] (ArgParamSlot 0 Owned)
  (preAnc, uniqNd, tokHot, hotPfx, savedHot, coldPfx) <- setupHotColdST layouts curR xId kt pre absGrps absIds hotR coldR st
  nMapH <- cloneFlatSliceST hotR (midPures ++ midNodes) [(resetId, tokHot)] st; hFields <- remapIdsST nMapH rFields; hMids <- remapIdsST nMapH midIds
  resHot <- freshNodeST st OpReuse reuseFl (TSum rSid) hotR (tokHot :: hFields) (ArgReuse rSid rCid uMask); jmpH <- freshNodeST st OpJump 0 TUnit hotR [resHot] (ArgJump joinR)
  putRgnST st (MkRegionNode hotR (Just curR) RgnSwitchArm [] (hotPfx ++ hMids ++ [resHot]) jmpH)
  nMapC <- cloneFlatSliceST coldR (midPures ++ midNodes) [] st; cFields <- remapIdsST nMapC rFields; cMids <- remapIdsST nMapC midIds
  resCold <- freshNodeST st OpCon 0 (TSum rSid) coldR cFields (ArgCon rSid rCid 0); jmpC <- freshNodeST st OpJump 0 TUnit coldR [resCold] (ArgJump joinR)
  putRgnST st (MkRegionNode coldR (Just curR) RgnSwitchArm [] (coldPfx ++ cMids ++ [resCold]) jmpC)
  swId <- freshNodeST st OpSwitch 0 TUnit curR [uniqNd] (ArgSwitch [(1, hotR)] coldR)
  moveTailToJoinST curR joinR [resParam] postIds rn.term [(reuseId, resParam)] st
  putRgnST st ({ stmts := preAnc ++ [joinNd, uniqNd], term := swId } rn)
  delNodesST st (resetId :: reuseId :: absIds ++ midIds ++ map (.nodeId) midPures)
  pure (MkExpandReuseStats 1 1 0 1 savedHot (popcount64 uMask) 1)

cloneSubtreeArmST : Bool -> UOpId -> UOpId -> KnownTag -> RegionId -> RegionId -> List UOpNode -> List UOpId -> UOpNode ->
                    List RegionNode -> List UOpNode -> UOpId -> List UOpId -> EditST s -> ST s (Nat, Nat)
cloneSubtreeArmST isHot resetId xId kt curR armR midPures midIds termNd descRgns descNodes tokHot pfxStmts st = do
  rCap <- readSTRef st.nextRgn; nCap <- readSTRef st.nextNode; midNodes <- lookupNodesST st.nodeMap midIds
  rMap <- fromListNatMap rCap [(curR, armR)]; forEachST descRgns (\r => do nr <- freshRgnIdST st; insertNatMap rMap r.rgnId nr)
  let skipCold : UOpNode -> Bool; skipCold n = not isHot && n.op == OpDrop && n.arg == ArgDrop DropMaybeToken && n.src == [resetId]
      keptNodes = filter (not . skipCold) (midPures ++ midNodes ++ [termNd] ++ descNodes)
  nMap <- fromListNatMap nCap (if isHot then [(resetId, tokHot)] else []); allocNodeIdsST keptNodes nMap st
  skRef <- newSTRef (the Nat 0); cnRef <- newSTRef (the Nat 0)
  forEachST keptNodes (\nd => do
    nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId; hm <- lookupNatMapOr rMap nd.home nd.home; arg1 <- remapArgRgnsST rMap nd.arg
    case (nd.op, nd.arg, nd.src) of
      (OpReuse, ArgReuse rSid rCid _, t :: fs) => ifST (t /= resetId)
        (do ss <- remapIdsST nMap nd.src; putNodeST st (MkUOpNode nid nd.op nd.flags nd.ty hm ss arg1))
        (ifST isHot
          (do uMask <- computeUnchangedMaskST st.nodeMap xId kt rSid rCid fs; fs' <- remapIdsST nMap fs
              let flH = nfReuseKnownNonNull .|. (if rSid == kt.sumId && rCid == kt.ctorId then nfReuseSameCtor else 0)
              putNodeST st (MkUOpNode nid OpReuse flH nd.ty hm (tokHot :: fs') (ArgReuse rSid rCid uMask)); modifySTRef skRef (+ popcount64 uMask))
          (do fs' <- remapIdsST nMap fs; putNodeST st (MkUOpNode nid OpCon 0 nd.ty hm fs' (ArgCon rSid rCid 0)); modifySTRef cnRef S))
      (OpDrop, ArgDrop DropMaybeToken, [t]) => ifST (isHot && t == resetId)
        (putNodeST st (MkUOpNode nid OpDrop 0 nd.ty hm [tokHot] (ArgDrop DropToken)))
        (do ss <- remapIdsST nMap nd.src; putNodeST st (MkUOpNode nid nd.op nd.flags nd.ty hm ss arg1))
      _ => do ss <- remapIdsST nMap nd.src; putNodeST st (MkUOpNode nid nd.op nd.flags nd.ty hm ss arg1))
  mids' <- remapIdsST nMap midIds; tm' <- lookupNatMapOr nMap termNd.nodeId termNd.nodeId
  putRgnST st (MkRegionNode armR (Just curR) RgnSwitchArm [] (pfxStmts ++ mids') tm')
  forEachST descRgns (\r => do
    nr <- lookupNatMapOr rMap r.rgnId r.rgnId; par <- maybe (pure Nothing) (\p => map Just (lookupNatMapOr rMap p p)) r.parent
    ps' <- remapIdsST nMap r.params; rtm' <- lookupNatMapOr nMap r.term r.term; keptS <- newSTVec (length r.stmts)
    forEachST r.stmts (\u => do mu <- lookupNatMap st.nodeMap u; unlessST (maybe False skipCold mu) (do u' <- lookupNatMapOr nMap u u; _ <- pushSTVec keptS u'; pure ()))
    ss' <- toListSTVec keptS; putRgnST st (MkRegionNode nr par r.kind ps' ss' rtm'))
  sk <- readSTRef skRef; cn <- readSTRef cnRef; pure (sk, cn)

applyCrossSubtreeST : LayoutTable -> RegionNode -> UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId ->
                      List FieldDupGroup -> List UOpId -> List UOpNode -> List RegionNode -> List UOpNode -> EditST s -> ST s ExpandReuseStats
applyCrossSubtreeST layouts rn resetId xId kt pre midIds absGrps absIds midPures descRgns descNodes st = do
  mTerm <- lookupNatMap st.nodeMap rn.term
  maybe (pure zeroExpandReuseStats) (\termNd => do
    let curR = rn.rgnId
    hotR <- freshRgnIdST st; coldR <- freshRgnIdST st
    (preAnc, uniqNd, tokHot, hotPfx, savedHot, coldPfx) <- setupHotColdST layouts curR xId kt pre absGrps absIds hotR coldR st
    (skips, _) <- cloneSubtreeArmST True resetId xId kt curR hotR midPures midIds termNd descRgns descNodes tokHot hotPfx st
    (_, coldCons) <- cloneSubtreeArmST False resetId xId kt curR coldR midPures midIds termNd descRgns descNodes tokHot coldPfx st
    swId <- freshNodeST st OpSwitch 0 TUnit curR [uniqNd] (ArgSwitch [(1, hotR)] coldR)
    putRgnST st ({ stmts := preAnc ++ [uniqNd], term := swId } rn)
    delNodesST st (resetId :: termNd.nodeId :: absIds ++ midIds ++ map (.nodeId) midPures ++ map (.nodeId) descNodes)
    delRgnsST st (map (.rgnId) descRgns); pure (MkExpandReuseStats 1 0 1 coldCons savedHot skips coldCons)) mTerm

public export expandResetReuseFnWithStats : LayoutTable -> FnGraph -> (FnGraph, ExpandReuseStats)
expandResetReuseFnWithStats layouts fg =
  if isNil fg.nodes || isNil fg.regions then (fg, zeroExpandReuseStats)
  else runST (\s => do
    st <- initEditST {s} fg; accRef <- newSTRef {s} zeroExpandReuseStats
    whileFuelST (S (length (filter (\n => n.op == OpReset && not (hasFlagBit n.flags nfShallowReset)) fg.nodes))) (do
      nCap <- readSTRef st.nextNode; rCap <- readSTRef st.nextRgn; allN <- valuesNatMap st.nodeMap; allR <- valuesNatMap st.rgnMap
      mFound <- findAny st nCap rCap allN allR allR
      case mFound of
        Nothing => pure False
        Just (rn, PlanSameRegion rId uId xId kt pre mid post aG aI mP rS rC) => do
          es <- applySameRegionST layouts rn rId uId xId kt pre mid post aG aI mP rS rC st; modifySTRef accRef (\a => addExpandReuseStats a es); pure True
        Just (rn, PlanCrossSubtree rId xId kt pre mid aG aI mP dR dN) => do
          es <- applyCrossSubtreeST layouts rn rId xId kt pre mid aG aI mP dR dN st; modifySTRef accRef (\a => addExpandReuseStats a es); pure True)
    stats <- readSTRef accRef
    ifST (stats.resetsExpanded == 0) (pure (fg, stats)) (do fg' <- materializeFnST fg st; pure (fg', stats)))
  where
    findAny : EditST s -> Nat -> Nat -> List UOpNode -> List RegionNode -> List RegionNode -> ST s (Maybe (RegionNode, ExpandPlan))
    findAny _ _ _ _ _ [] = pure Nothing
    findAny st nCap rCap allN allR (rn :: rs) = do mp <- findExpandInRegionST layouts st nCap rCap allN allR rn; maybe (findAny st nCap rCap allN allR rs) (\pl => pure (Just (rn, pl))) mp

public export expandResetReuseWithStats : LayoutTable -> UIRModule -> (UIRModule, ExpandReuseStats)
expandResetReuseWithStats layouts mod =
  let (fns', st) = foldl (\(fs, acc), fg => let (fg', es) = expandResetReuseFnWithStats layouts fg in (fg' :: fs, addExpandReuseStats acc es)) ([], zeroExpandReuseStats) mod.fns
  in ({ fns := reverse fns' } mod, st)
public export expandResetReuse : LayoutTable -> UIRModule -> UIRModule; expandResetReuse layouts mod = Builtin.fst (expandResetReuseWithStats layouts mod)
public export runDropSpecAndExpandReuseWithStats : LayoutTable -> UIRModule -> (UIRModule, DropSpecFullStats)
runDropSpecAndExpandReuseWithStats layouts mod0 = let (mod1, eSt) = expandResetReuseWithStats layouts mod0; (mod2, dSt) = specializeDropsWithStats layouts mod1 in (mod2, MkDropSpecFullStats eSt dSt)
public export runDropSpecAndExpandReuse : LayoutTable -> UIRModule -> UIRModule; runDropSpecAndExpandReuse layouts mod = Builtin.fst (runDropSpecAndExpandReuseWithStats layouts mod)

-- 3. Hot-Path Quantitative Analyzer & Specialized Perceus Ownership Verifier

public export
record ReuseMetrics where
  constructor MkReuseMetrics
  totalDups, totalDrops, unexpandedResets, unexpandedReuses, shallowResets, knownNonNullReuses, sameCtorReuses : Nat
  isUniqueSwitches, hotPathDups, hotPathDrops, maxMaskPopcount, minHotFieldWrites : Nat

public export measureReuseMetrics : FnGraph -> ReuseMetrics
measureReuseMetrics fg = runST (\s => do
  let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes; rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
  nMap <- newSTNatMap {s} nCap; forEachST fg.nodes (\n => insertNatMap nMap n.nodeId n); rootsVec <- newSTVec {s} 8
  forEachST fg.nodes (\n => case (n.op, n.arg, n.src) of
    (OpSwitch, ArgSwitch arms _, [sc]) => do msn <- lookupNatMap nMap sc; whenJustST msn (\sn => whenST (sn.op == OpIsUnique) (forEachST arms (\(k, r) => whenST (k == 1) (do _ <- pushSTVec rootsVec r; pure ()))))
    _ => pure ())
  hotRoots <- toListSTVec rootsVec; hotRgns <- collectSubtreeRgnsST fg.regions rCap hotRoots; hDups <- newSTRef {s} (the Nat 0); hDrops <- newSTRef {s} (the Nat 0)
  forEachST fg.nodes (\n => do inH <- testBitST hotRgns n.home; whenST inH (ifST (n.op == OpDup) (modifySTRef hDups S) (whenST (n.op == OpDrop) (modifySTRef hDrops S))))
  hd <- readSTRef hDups; hdr <- readSTRef hDrops
  let reuseNodes = filter (\n => n.op == OpReuse) fg.nodes
      maxM = foldl (\m, n => case n.arg of ArgReuse _ _ mk => max m (popcount64 mk); _ => m) Z reuseNodes
      minW = case filter (\n => hasFlagBit n.flags nfReuseSameCtor) reuseNodes of [] => Z; (r0 :: rs) => foldl (\mn, n => min mn (writesOf n)) (writesOf r0) rs
  pure (MkReuseMetrics (cnt (\n => n.op == OpDup)) (cnt (\n => n.op == OpDrop))
    (cnt (\n => n.op == OpReset && not (hasFlagBit n.flags nfShallowReset))) (cnt (\n => n.op == OpReuse && not (hasFlagBit n.flags nfReuseKnownNonNull)))
    (cnt (\n => n.op == OpReset && hasFlagBit n.flags nfShallowReset)) (cnt (\n => n.op == OpReuse && hasFlagBit n.flags nfReuseKnownNonNull))
    (cnt (\n => n.op == OpReuse && hasFlagBit n.flags nfReuseSameCtor)) (length hotRoots) hd hdr maxM minW))
  where
    cnt : (UOpNode -> Bool) -> Nat; cnt p = length (filter p fg.nodes)
    writesOf : UOpNode -> Nat; writesOf n = case n.arg of ArgReuse _ _ mk => minus (minus (length n.src) 1) (popcount64 mk); _ => Z

public export
data SpecOwnershipError
  = BaseOwnErr OwnershipError | ErrShallowResetNotUnique UOpId UOpId | ErrShallowResetUnknownTag UOpId UOpId
  | ErrDropTokenNotNonNull UOpId UOpId | ErrUnshareOnKnownUnique UOpId UOpId
  | ErrReuseKnownNonNullBadTok UOpId UOpId | ErrUnpackedSlotLeak (List (UOpId, Nat, Nat, Nat)) RegionId

public export
Show SpecOwnershipError where
  show (BaseOwnErr e) = show e; show (ErrShallowResetNotUnique u c) = "shallow reset v" ++ show u ++ " non-unique v" ++ show c
  show (ErrShallowResetUnknownTag u c) = "shallow reset v" ++ show u ++ " unknown tag v" ++ show c
  show (ErrDropTokenNotNonNull u t) = "drop.token v" ++ show u ++ " non-proven v" ++ show t
  show (ErrUnshareOnKnownUnique u c) = "drop.unshare v" ++ show u ++ " on unique v" ++ show c
  show (ErrReuseKnownNonNullBadTok u t) = "reuse[nonnull] v" ++ show u ++ " non-proven v" ++ show t
  show (ErrUnpackedSlotLeak sls r) = "leaked unpacked slots " ++ show sls ++ " at r" ++ show r

SlotKey : Type; SlotKey = (UOpId, Nat, Nat, Nat)
record SpecOwnState where { constructor MkSpecOwnState; owned : List (UOpId, Nat); borrowed, knownUnique, nonNullToks : List UOpId; slots : List (SlotKey, Nat) }

addOrdCnt : UOpId -> List (UOpId, Nat) -> List (UOpId, Nat)
addOrdCnt u [] = [(u, 1)]; addOrdCnt u ((k, c) :: rs) = if u < k then (u, 1) :: (k, c) :: rs else if u == k then (k, S c) :: rs else (k, c) :: addOrdCnt u rs
decOrdCnt : UOpId -> List (UOpId, Nat) -> Maybe (List (UOpId, Nat))
decOrdCnt _ [] = Nothing; decOrdCnt u ((k, Z) :: rs) = if u == k then Nothing else map ((k, Z) ::) (decOrdCnt u rs)
decOrdCnt u ((k, S m) :: rs) = if u < k then Nothing else if u == k then Just (if m == 0 then rs else (k, m) :: rs) else map ((k, S m) ::) (decOrdCnt u rs)
insOrd : UOpId -> List UOpId -> List UOpId; insOrd u [] = [u]; insOrd u (k :: rs) = if u < k then u :: k :: rs else if u == k then k :: rs else k :: insOrd u rs
delOrd : UOpId -> List UOpId -> List UOpId; delOrd _ [] = []; delOrd u (k :: rs) = if u < k then k :: rs else if u == k then rs else k :: delOrd u rs
memOrd : UOpId -> List UOpId -> Bool; memOrd _ [] = False; memOrd u (k :: rs) = if u < k then False else if u == k then True else memOrd u rs
decSlot : SlotKey -> List (SlotKey, Nat) -> Maybe (List (SlotKey, Nat))
decSlot _ [] = Nothing; decSlot k ((k', S n) :: rs) = if k == k' then Just (if n == 0 then rs else (k', n) :: rs) else map ((k', S n) ::) (decSlot k rs)
decSlot k (p :: rs) = map (p ::) (decSlot k rs)
addSlot : SlotKey -> List (SlotKey, Nat) -> List (SlotKey, Nat)
addSlot k [] = [(k, 1)]; addSlot k ((k', n) :: rs) = if k == k' then (k', S n) :: rs else (k', n) :: addSlot k rs

foldE : (b -> a -> Either e b) -> b -> List a -> Either e b; foldE _ acc [] = Right acc; foldE f acc (x :: xs) = f acc x >>= (\a1 => foldE f a1 xs)
bindEST : ST s (Either e a) -> (a -> ST s (Either e b)) -> ST s (Either e b); bindEST ma f = do r <- ma; case r of Left e => pure (Left e); Right x => f x
foldEST : (b -> a -> ST s (Either e b)) -> b -> List a -> ST s (Either e b); foldEST _ acc [] = pure (Right acc); foldEST f acc (x :: xs) = bindEST (f acc x) (\a1 => foldEST f a1 xs)

||| Strict specialized Perceus linear ownership verifier (`knownUnique` on
||| `nfShallowReset`, non-null provenance on `DropToken`/`nfReuseKnownNonNull`,
||| non-uniqueness on `DropUnshare`, and linear unpacked-slot conservation).
public export verifyPerceusSpecialized : Phase -> LayoutTable -> List FnSig -> FnGraph -> Either SpecOwnershipError ()
verifyPerceusSpecialized ph layouts sigs fg =
  if phaseOrd ph < phaseOrd PhPostMemory then Right ()
  else runST (\s => do
    let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes; rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
    nMap <- newSTNatMap {s} nCap; rMap <- newSTNatMap {s} rCap; memo <- newSTNatMap {s} rCap
    forEachST fg.nodes (\n => insertNatMap nMap n.nodeId n); forEachST fg.regions (\r => insertNatMap rMap r.rgnId r)
    checkRgn nMap rMap memo rCap (S (length fg.regions)) fg.root (MkSpecOwnState [] [] [] [] []))
  where
    StateKey : Type; StateKey = (List (UOpId, Nat), List UOpId, List UOpId, List UOpId, List (SlotKey, Nat))
    addO : UOpId -> SpecOwnState -> SpecOwnState; addO u st = { owned := addOrdCnt u st.owned } st
    isOwnedTy : Ty -> Bool; isOwnedTy ty = isTrackedLayoutTy ty layouts || isStrictlyLinearTy ty
    consOne : STNatMap s UOpNode -> SpecOwnState -> UOpId -> ST s (Either SpecOwnershipError SpecOwnState)
    consOne nMap st u = map (maybe (Right st) (\nd => if isImmortalVal nd || not (isOwnedTy nd.ty) then Right st else case decOrdCnt u st.owned of
      Just ow' => Right ({ owned := ow' } st)
      Nothing => case (nd.op, nd.arg, nd.src) of
        (OpField, ArgField sid cid fi, [c]) => maybe (Left (BaseOwnErr (if memOrd u st.borrowed then ErrConsumeBorrowed u else ErrUseAfterConsume u))) (\sls' => Right ({ slots := sls' } st)) (decSlot (c, sid, cid, fi) st.slots)
        _ => Left (BaseOwnErr (if memOrd u st.borrowed then ErrConsumeBorrowed u else ErrUseAfterConsume u)))) (lookupNatMap nMap u)
    consModes : STNatMap s UOpNode -> List (UOpId, OwnershipMode) -> SpecOwnState -> ST s (Either SpecOwnershipError SpecOwnState)
    consModes nMap xs st = foldEST (\s, (u, m) => if m == Borrow then pure (Right s) else consOne nMap s u) st xs
    consCall : STNatMap s UOpNode -> UOpId -> Ty -> List UOpId -> List OwnershipMode -> SpecOwnState -> ST s (Either SpecOwnershipError SpecOwnState)
    consCall nMap uid ty srcs ms st = map (map (\s => if isOwnedTy ty then addO uid s else s)) (consModes nMap (zip srcs ms) st)
    bindP : STNatMap s UOpNode -> List UOpId -> SpecOwnState -> ST s SpecOwnState
    bindP nMap ps st0 = do
      ref <- newSTRef st0
      forEachST ps (\p => do
        mnd <- lookupNatMap nMap p
        whenJustST mnd (\nd => case nd.arg of
          ArgParamSlot _ Borrow => modifySTRef ref (\st => { borrowed := insOrd p st.borrowed } st)
          ArgParamSlot _ _ => whenST (isOwnedTy nd.ty) (modifySTRef ref (addO p))
          _ => pure ()))
      readSTRef ref
    chkExit : RegionId -> SpecOwnState -> Either SpecOwnershipError ()
    chkExit rid st = case st.owned of
      l@(_ :: _) => Left (BaseOwnErr (ErrLeakAtTerminator (map Builtin.fst l) rid))
      [] => case st.slots of [] => Right (); ls => Left (ErrUnpackedSlotLeak (map Builtin.fst ls) rid)
    stepOne : STNatMap s UOpNode -> STNatMap s RegionNode -> Nat -> SpecOwnState -> UOpId -> ST s (Either SpecOwnershipError SpecOwnState)
    stepOne nMap rMap rCap st uid = do
      mnd <- lookupNatMap nMap uid
      maybe (pure (Right st)) (\nd => case nd.op of
        OpDup => case nd.src of
          [v] => map (maybe (Right st) (\vnd => if isStrictlyLinearTy vnd.ty then Left (BaseOwnErr (ErrDupLinearCapability v))
            else Right (if isTrackedLayoutTy vnd.ty layouts then { knownUnique := delOrd v st.knownUnique } (addO v st) else st))) (lookupNatMap nMap v)
          _ => pure (Right st)
        OpDrop => case (nd.arg, nd.src) of
          (ArgDrop DropToken, [v]) => if not (memOrd v st.nonNullToks) then pure (Left (ErrDropTokenNotNonNull uid v)) else consOne nMap st v
          (ArgDrop DropUnshare, [v]) => if memOrd v st.knownUnique then pure (Left (ErrUnshareOnKnownUnique uid v)) else consOne nMap st v
          (_, [v]) => consOne nMap st v; _ => pure (Right st)
        OpReset => case nd.src of
          [cell] => bindEST (consOne nMap st cell) (\st1 => if not (hasFlagBit nd.flags nfShallowReset) then pure (Right (addO uid st1))
            else if not (memOrd cell st.knownUnique) then pure (Left (ErrShallowResetNotUnique uid cell))
            else map (maybe (Left (ErrShallowResetUnknownTag uid cell)) (\kt => Right ({ nonNullToks := insOrd uid st1.nonNullToks
              , slots := foldl (\a, s => if isTrackedLayoutTy s.ty layouts then addSlot (cell, kt.sumId, kt.ctorId, s.logicalIdx) a else a) st1.slots (ctorFields kt.ctor) } (addO uid st1)))) (inferKnownTagST layouts nMap rMap rCap nd.home cell))
          _ => pure (Right st)
        OpReuse => case nd.src of
          (tok :: fs) => if hasFlagBit nd.flags nfReuseKnownNonNull && not (memOrd tok st.nonNullToks) then pure (Left (ErrReuseKnownNonNullBadTok uid tok))
            else bindEST (consOne nMap st tok) (\s1 => map (map (addO uid)) (foldEST (consOne nMap) s1 fs))
          _ => pure (Right st)
        OpCon => map (map (\s => if isStaticCellFlag nd.flags || not (isTrackedLayoutTy nd.ty layouts) then s else addO uid s)) (foldEST (consOne nMap) st nd.src)
        OpCall => case nd.arg of ArgCall _ nm => maybe (pure (Right st)) (\sig => consCall nMap uid nd.ty nd.src (map Builtin.snd sig.params) st) (lookupFnSigByName nm sigs); _ => pure (Right st)
        OpExtCall => case nd.arg of ArgExtSym sid nm => maybe (pure (Right st)) (\bs => consCall nMap uid nd.ty nd.src (map Builtin.snd (builtinExtSym bs).params) st) (resolveBuiltinSym sid nm); _ => pure (Right st)
        OpStrWrite => case nd.src of (b :: _) => map (map (addO uid)) (consOne nMap st b); _ => pure (Right st)
        OpStrConcat => pure (Right (addO uid st)); OpAlloc => pure (Right (if isTrackedLayoutTy nd.ty layouts then addO uid st else st))
        OpCast => pure (Right (if nd.ty == TBig then addO uid st else st)); _ => pure (Right st)) mnd
    mutual
      mapModes : STNatMap s UOpNode -> List UOpId -> ST s (List OwnershipMode)
      mapModes _ [] = pure []
      mapModes nMap (p :: ps) = do mpn <- lookupNatMap nMap p; map (maybe Owned (\pn => case pn.arg of ArgParamSlot _ md => md; _ => Owned) mpn ::) (mapModes nMap ps)
      checkTerm : STNatMap s UOpNode -> STNatMap s RegionNode -> STNatMap s (List StateKey) -> Nat -> Nat -> RegionId -> UOpId -> SpecOwnState -> ST s (Either SpecOwnershipError ())
      checkTerm nMap rMap memo rCap fuel rid tid st = do
        mtn <- lookupNatMap nMap tid
        maybe (pure (Right ())) (\tn => case tn.op of
          OpReturn => map (>>= chkExit rid) (case tn.src of [v] => consOne nMap st v; _ => pure (Right st))
          OpTailCall => case tn.arg of
            ArgCall _ nm => map (>>= chkExit rid) (maybe (foldEST (consOne nMap) st tn.src) (\sig => consModes nMap (zip tn.src (map Builtin.snd sig.params)) st) (lookupFnSigByName nm sigs))
            _ => pure (Right ())
          OpSwitch => case (tn.arg, tn.src) of
            (ArgSwitch arms defR, [sc]) => do
              msn <- lookupNatMap nMap sc
              let mU = msn >>= (\sn => case (sn.op, sn.src) of (OpIsUnique, [x]) => Just x; _ => Nothing)
                  setU : Bool -> SpecOwnState; setU u = maybe st (\x => if u then { knownUnique := insOrd x st.knownUnique } st else { knownUnique := delOrd x st.knownUnique } st) mU
              bindEST (foldEST (\_, (k, ar) => checkRgn nMap rMap memo rCap fuel ar (setU (k == 1))) () arms) (\_ => checkRgn nMap rMap memo rCap fuel defR (setU False))
            _ => pure (Right ())
          OpWait => case tn.arg of ArgWait r1 r2 => bindEST (checkRgn nMap rMap memo rCap fuel r1 st) (\_ => checkRgn nMap rMap memo rCap fuel r2 st); _ => pure (Right ())
          OpJump => case tn.arg of
            ArgJump tr => do
              mtrn <- lookupNatMap rMap tr
              maybe (pure (Right ())) (\trn => ifST (trn.kind /= RgnJoin) (pure (Right ())) (do
                ms <- mapModes nMap trn.params
                bindEST (consModes nMap (zip tn.src ms) st) (\sA => do
                  let key : StateKey = (sA.owned, sA.borrowed, sA.knownUnique, sA.nonNullToks, sA.slots)
                  seen <- lookupNatMapOr memo tr []
                  ifST (elem key seen) (pure (Right ())) (do insertNatMap memo tr (key :: seen); checkRgn nMap rMap memo rCap fuel tr sA)))) mtrn
            _ => pure (Right ())
          _ => pure (Right ())) mtn
      checkRgn : STNatMap s UOpNode -> STNatMap s RegionNode -> STNatMap s (List StateKey) -> Nat -> Nat -> RegionId -> SpecOwnState -> ST s (Either SpecOwnershipError ())
      checkRgn _ _ _ _ Z _ _ = pure (Right ())
      checkRgn nMap rMap memo rCap (S fuel) rid stIn = do
        mrn <- lookupNatMap rMap rid
        maybe (pure (Right ())) (\rn => do stP <- bindP nMap rn.params stIn; bindEST (foldEST (stepOne nMap rMap rCap) stP rn.stmts) (\s1 => checkTerm nMap rMap memo rCap fuel rid rn.term s1)) mrn

public export verifyModulePerceusSpecialized : Phase -> LayoutTable -> UIRModule -> Either SpecOwnershipError ()
verifyModulePerceusSpecialized ph layouts m = foldE (\_, fg => verifyPerceusSpecialized ph layouts (map (\f => MkFnSig f.fnName f.params f.retTy) m.fns) fg) () m.fns
