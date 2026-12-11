-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lean 4 `ExpandResetReuse` + `FP^2` Selective Field Reuse (`expandResetReuse`)
||| over the closed 45-op UOp IR (zero new opcodes), unified pipeline driver
||| (`runDropSpecAndExpandReuse`), hot-path metrics, and the strict specialized
||| Perceus linear ownership verifier (`verifyPerceusSpecialized`).
module UOp.Pass.ExpandReuse

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow
import public UOp.Pass.DropSpec

%default total

-- 1. Statistics & Cloning Helpers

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
record DropSpecFullStats where
  constructor MkDropSpecFullStats
  expandStats : ExpandReuseStats; dropStats : DropSpecStats

public export
Eq DropSpecFullStats where a == b = a.expandStats == b.expandStats && a.dropStats == b.dropStats
public export
Show DropSpecFullStats where show s = show s.expandStats ++ " | " ++ show s.dropStats

public export popcount64 : Bits64 -> Nat
popcount64 = go 64 0 where
  go : Nat -> Nat -> Bits64 -> Nat
  go Z acc _ = acc
  go (S k) acc v = if v == 0 then acc else go k (if prim__and_Bits64 v 1 /= 0 then S acc else acc) (prim__shr_Bits64 v 1)

isSafeFlatStmt : UOpId -> UOpNode -> Bool
isSafeFlatStmt xId nd = not (elem xId nd.src) && case nd.op of
  OpLoop => False; OpJoin => False; OpReset => False; OpWait => False; OpLambda => False
  OpMemoDelay => False; OpArrayBuild => False; OpRange => False; OpReduce => False; OpArrayUpdate => False; _ => True

collectMidPures : EditState -> RegionId -> List UOpId -> List UOpNode
collectMidPures st curR seedIds =
  let ps = filter (\n => n.home == curR && opRole n.op == RolePure) (nmValues st.nodeMap)
      ds = foldl (\a, _ => foldl (\b, n => if any (\u => nsMember u b) n.src then nsInsert n.nodeId b else b) a ps) (nsFromList seedIds) ps
  in filter (\n => nsMember n.nodeId ds) ps

noDeadOrCellRef : LayoutTable -> NatMap UOpNode -> UOpId -> KnownTag -> List FieldDupGroup -> List UOpNode -> Bool
noDeadOrCellRef layouts nMap xId kt absorbed = not . any (\nd => any (\u => u == xId || maybe False (\(fi, fty) => isTrackedLayoutTy fty layouts && isNothing (lookupDupGroup fi absorbed)) (fieldIdxOfCell nMap xId kt u)) nd.src)

allocNodeIds : List UOpNode -> NatMap UOpId -> EditState -> (NatMap UOpId, EditState)
allocNodeIds ns m0 st0 = foldl (\(m, st), nd => (nmInsert nd.nodeId st.nextNode m, { nextNode := S st.nextNode } st)) (m0, st0) ns

cloneFlatSlice : RegionId -> List UOpNode -> NatMap UOpId -> EditState -> (NatMap UOpId, EditState)
cloneFlatSlice dstR nodes initMap st0 =
  let (nMap, st1) = allocNodeIds nodes initMap st0
  in (nMap, foldl (\st, nd => putNode (MkUOpNode (fromMaybe nd.nodeId (nmLookup nd.nodeId nMap)) nd.op nd.flags nd.ty dstR (remapIds nMap nd.src) nd.arg) st) st1 nodes)

-- 2. Mode 1 (Same-Region) & Mode 2 (Cross-Region Switch Subtree) Expansion

data ExpandPlan
  = PlanSameRegion UOpId UOpId UOpId KnownTag (List UOpId) (List UOpId) (List UOpId) (List FieldDupGroup) NatSet (List UOpNode) Nat Nat
  | PlanCrossSubtree UOpId UOpId KnownTag (List UOpId) (List UOpId) (List FieldDupGroup) NatSet (List UOpNode) (List RegionNode) (List UOpNode)

findExpandInRegion : LayoutTable -> EditState -> RegionNode -> Maybe ExpandPlan
findExpandInRegion layouts st rn = go [] rn.stmts
  where
    allNodes : List UOpNode; allNodes = nmValues st.nodeMap
    allRgns  : List RegionNode; allRgns = nmValues st.rgnMap
    scanReuse : UOpId -> List UOpId -> List UOpId -> Maybe (List UOpId, UOpNode, List UOpId)
    scanReuse _ _ [] = Nothing
    scanReuse tokId rev (s :: ss) = case nmLookup s st.nodeMap of
      Just nd => case (nd.op, nd.src) of (OpReuse, t :: _) => if t == tokId then Just (reverse rev, nd, ss) else scanReuse tokId (s :: rev) ss; _ => scanReuse tokId (s :: rev) ss
      Nothing => scanReuse tokId (s :: rev) ss
    noEscape : NatSet -> (UOpNode -> Bool) -> Bool
    noEscape cIds ok = all (\n => ok n || nsMember n.nodeId cIds || not (any (\u => nsMember u cIds) n.src)) allNodes
    trySameRegion : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldDupGroup -> NatSet -> Maybe ExpandPlan
    trySameRegion resetId xId kt pre after absGrps absIds = do
      (midIds, rNd, postIds) <- scanReuse resetId [] after
      if length midIds > 24 then Nothing else do
        (rSid, rCid) <- case rNd.arg of ArgReuse s c _ => Just (s, c); _ => Nothing
        let midNodes = mapMaybe (\u => nmLookup u st.nodeMap) midIds
        if not (all (isSafeFlatStmt xId) midNodes) then Nothing else do
          let midPures = collectMidPures st rn.rgnId midIds; cloneIds = nsFromList (midIds ++ map (.nodeId) midPures)
              tokOnly = all (\n => n.nodeId == rNd.nodeId || not (elem resetId n.src)) allNodes
          if tokOnly && noEscape cloneIds (\n => n.nodeId == rNd.nodeId) && noDeadOrCellRef layouts st.nodeMap xId kt absGrps (rNd :: midNodes ++ midPures)
            then Just (PlanSameRegion resetId rNd.nodeId xId kt pre midIds postIds absGrps absIds midPures rSid rCid) else Nothing
    tryCrossSubtree : UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId -> List FieldDupGroup -> NatSet -> Maybe ExpandPlan
    tryCrossSubtree resetId xId kt pre midIds absGrps absIds = nmLookup rn.term st.nodeMap >>= (\tNd =>
      if tNd.op /= OpSwitch || length midIds > 16 then Nothing else
        let midNodes = mapMaybe (\u => nmLookup u st.nodeMap) midIds
            descSet = collectSubtreeRgns allRgns (nsFromList (childRegionsOfNode tNd))
            descRgns = filter (\r => nsMember r.rgnId descSet) allRgns; descNodes = filter (\n => nsMember n.home descSet) allNodes
            midPures = collectMidPures st rn.rgnId (resetId :: midIds); cloneIds = nsFromList (midIds ++ map (.nodeId) midPures)
            ok = all (\r => r.kind == RgnSwitchArm || r.kind == RgnJoin) descRgns
              && all (isSafeFlatStmt xId) midNodes && all (\n => n.op /= OpWait && n.op /= OpLoop) descNodes
              && any (\n => n.op == OpReuse && case n.src of (t :: _) => t == resetId; _ => False) descNodes
              && all (\n => not (elem resetId n.src) || (nsMember n.home descSet && case (n.op, n.arg, n.src) of
                   (OpReuse, _, t :: _) => t == resetId; (OpDrop, ArgDrop DropMaybeToken, [t]) => t == resetId; _ => False)) allNodes
              && noEscape cloneIds (\n => n.nodeId == tNd.nodeId || nsMember n.home descSet)
              && length descRgns <= 12 && (length midNodes + length midPures + length descNodes + 1) <= 48
              && noDeadOrCellRef layouts st.nodeMap xId kt absGrps (tNd :: midNodes ++ midPures ++ descNodes)
        in if ok then Just (PlanCrossSubtree resetId xId kt pre midIds absGrps absIds midPures descRgns descNodes) else Nothing)
    go : List UOpId -> List UOpId -> Maybe ExpandPlan
    go _ [] = Nothing
    go preRev (sid :: rest) = case nmLookup sid st.nodeMap of
      Just nd => case (nd.op, nd.src) of
        (OpReset, [xId]) => if hasFlagBit nd.flags nfShallowReset then go (sid :: preRev) rest
          else case inferKnownTag layouts st.nodeMap st.rgnMap allRgns rn.rgnId xId of
            Nothing => go (sid :: preRev) rest
            Just kt => let pre = reverse preRev; (aG, aI) = collectAbsorbedDups layouts st.nodeMap xId kt pre
              in maybe (maybe (go (sid :: preRev) rest) Just (tryCrossSubtree sid xId kt pre rest aG aI)) Just (trySameRegion sid xId kt pre rest aG aI)
        _ => go (sid :: preRev) rest
      Nothing => go (sid :: preRev) rest

setupHotCold : LayoutTable -> NatMap UOpNode -> RegionId -> UOpId -> KnownTag -> List UOpId -> List FieldDupGroup ->
               NatSet -> RegionId -> RegionId -> EditState -> (List UOpId, UOpId, UOpId, List UOpId, Nat, List UOpId, EditState)
setupHotCold layouts origNMap curR xId kt pre absGrps absIds hotR coldR st0 =
  let preAnc = anchorCellFields origNMap curR xId kt (filter (\u => not (nsMember u absIds)) pre)
      (uniqNd, st1) = freshNode OpIsUnique 0 TBool curR [xId] ArgNone st0
      (tokHot, hotPfx, _, savedHot, st2) = emitHotUnpackPrefix layouts xId kt absGrps (anchoredFieldsOfCell origNMap xId kt preAnc) hotR st1
      (coldPfx, st3) = emitColdUnsharePrefix xId absGrps coldR st2
  in (preAnc, uniqNd, tokHot, hotPfx, savedHot, coldPfx, st3)

applySameRegion : LayoutTable -> RegionNode -> UOpId -> UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId ->
                  List UOpId -> List FieldDupGroup -> NatSet -> List UOpNode -> Nat -> Nat -> EditState -> (EditState, ExpandReuseStats)
applySameRegion layouts rn resetId reuseId xId kt pre midIds postIds absGrps absIds midPures rSid rCid st0 =
  let curR = rn.rgnId; origNMap = st0.nodeMap; midNodes = mapMaybe (\u => nmLookup u origNMap) midIds
      rFields = maybe [] (\n => case n.src of (_ :: fs) => fs; [] => []) (nmLookup reuseId origNMap)
      uMask = computeUnchangedMask origNMap xId kt rSid rCid rFields
      reuseFl = nfReuseKnownNonNull .|. (if rSid == kt.sumId && rCid == kt.ctorId then nfReuseSameCtor else 0)
      joinR = st0.nextRgn; hotR = S joinR; coldR = S hotR; st1 = { nextRgn := S coldR } st0
      (joinNd, st2) = freshNode OpJoin 0 TUnit curR [] (ArgRegion joinR) st1
      (resParam, st3) = freshNode OpParam 0 (TSum rSid) joinR [] (ArgParamSlot 0 Owned) st2
      (preAnc, uniqNd, tokHot, hotPfx, savedHot, coldPfx, st4) = setupHotCold layouts origNMap curR xId kt pre absGrps absIds hotR coldR st3
      (nMapH, st5) = cloneFlatSlice hotR (midPures ++ midNodes) (nmInsert resetId tokHot nmEmpty) st4
      (resHot, st6) = freshNode OpReuse reuseFl (TSum rSid) hotR (tokHot :: remapIds nMapH rFields) (ArgReuse rSid rCid uMask) st5
      (jmpH, st7) = freshNode OpJump 0 TUnit hotR [resHot] (ArgJump joinR) st6
      (nMapC, st8) = cloneFlatSlice coldR (midPures ++ midNodes) nmEmpty (putRgn (MkRegionNode hotR (Just curR) RgnSwitchArm [] (hotPfx ++ remapIds nMapH midIds ++ [resHot]) jmpH) st7)
      (resCold, st9) = freshNode OpCon 0 (TSum rSid) coldR (remapIds nMapC rFields) (ArgCon rSid rCid 0) st8
      (jmpC, st10) = freshNode OpJump 0 TUnit coldR [resCold] (ArgJump joinR) st9
      (swId, st11) = freshNode OpSwitch 0 TUnit curR [uniqNd] (ArgSwitch [(1, hotR)] coldR) (putRgn (MkRegionNode coldR (Just curR) RgnSwitchArm [] (coldPfx ++ remapIds nMapC midIds ++ [resCold]) jmpC) st10)
      st12 = moveTailToJoin curR joinR [resParam] postIds rn.term (nmInsert reuseId resParam nmEmpty) st11
      deadIds = foldl (\s, u => nsInsert u s) (nsInsert resetId (nsInsert reuseId absIds)) (midIds ++ map (.nodeId) midPures)
  in (delNodes deadIds (putRgn ({ stmts := preAnc ++ [joinNd, uniqNd], term := swId } rn) st12), MkExpandReuseStats 1 1 0 1 savedHot (popcount64 uMask) 1)

cloneSubtreeArm : Bool -> UOpId -> UOpId -> KnownTag -> RegionId -> RegionId -> List UOpNode -> List UOpId -> UOpNode ->
                  List RegionNode -> List UOpNode -> NatMap UOpNode -> UOpId -> List UOpId -> EditState -> (EditState, Nat, Nat)
cloneSubtreeArm isHot resetId xId kt curR armR midPures midIds termNd descRgns descNodes origNMap tokHot pfxStmts st0 =
  let (rMap, st1) = foldl (\(rm, st), r => (nmInsert r.rgnId st.nextRgn rm, { nextRgn := S st.nextRgn } st)) (nmInsert curR armR nmEmpty, st0) descRgns
      keptNodes = filter (not . skipCold) (midPures ++ mapMaybe (\u => nmLookup u origNMap) midIds ++ [termNd] ++ descNodes)
      (nMap, st2) = allocNodeIds keptNodes (if isHot then nmInsert resetId tokHot nmEmpty else nmEmpty) st1
      (st3, skips, cons) = foldl (emitOne rMap nMap) (st2, 0, 0) keptNodes
      st4 = putRgn (MkRegionNode armR (Just curR) RgnSwitchArm [] (pfxStmts ++ remapIds nMap midIds) (fromMaybe termNd.nodeId (nmLookup termNd.nodeId nMap))) st3
      st5 = foldl (\st, r =>
              let nr = fromMaybe r.rgnId (nmLookup r.rgnId rMap); par = map (\p => fromMaybe p (nmLookup p rMap)) r.parent
                  ss = remapIds nMap (filter (\u => not (maybe False skipCold (nmLookup u origNMap))) r.stmts)
              in putRgn (MkRegionNode nr par r.kind (remapIds nMap r.params) ss (fromMaybe r.term (nmLookup r.term nMap))) st) st4 descRgns
  in (st5, skips, cons)
  where
    skipCold : UOpNode -> Bool
    skipCold n = not isHot && n.op == OpDrop && n.arg == ArgDrop DropMaybeToken && n.src == [resetId]
    emitOne : NatMap RegionId -> NatMap UOpId -> (EditState, Nat, Nat) -> UOpNode -> (EditState, Nat, Nat)
    emitOne rm nm (st, sk, cn) nd =
      let nid = fromMaybe nd.nodeId (nmLookup nd.nodeId nm); hm = fromMaybe nd.home (nmLookup nd.home rm); arg1 = remapArgRgns rm nd.arg
          (nd', dSk, dCn) = the (UOpNode, Nat, Nat) $ case (nd.op, nd.arg, nd.src) of
            (OpReuse, ArgReuse rSid rCid _, t :: fs) => if t /= resetId then (MkUOpNode nid nd.op nd.flags nd.ty hm (remapIds nm nd.src) arg1, 0, 0)
              else if isHot then
                let uMask = computeUnchangedMask origNMap xId kt rSid rCid fs
                    flH = nfReuseKnownNonNull .|. (if rSid == kt.sumId && rCid == kt.ctorId then nfReuseSameCtor else 0)
                in (MkUOpNode nid OpReuse flH nd.ty hm (tokHot :: remapIds nm fs) (ArgReuse rSid rCid uMask), popcount64 uMask, 0)
              else (MkUOpNode nid OpCon 0 nd.ty hm (remapIds nm fs) (ArgCon rSid rCid 0), 0, 1)
            (OpDrop, ArgDrop DropMaybeToken, [t]) => if isHot && t == resetId
              then (MkUOpNode nid OpDrop 0 nd.ty hm [tokHot] (ArgDrop DropToken), 0, 0)
              else (MkUOpNode nid nd.op nd.flags nd.ty hm (remapIds nm nd.src) arg1, 0, 0)
            _ => (MkUOpNode nid nd.op nd.flags nd.ty hm (remapIds nm nd.src) arg1, 0, 0)
      in (putNode nd' st, sk + dSk, cn + dCn)

applyCrossSubtree : LayoutTable -> RegionNode -> UOpId -> UOpId -> KnownTag -> List UOpId -> List UOpId ->
                    List FieldDupGroup -> NatSet -> List UOpNode -> List RegionNode -> List UOpNode -> EditState -> (EditState, ExpandReuseStats)
applyCrossSubtree layouts rn resetId xId kt pre midIds absGrps absIds midPures descRgns descNodes st0 =
  maybe (st0, zeroExpandReuseStats) (\termNd =>
    let curR = rn.rgnId; origNMap = st0.nodeMap; hotR = st0.nextRgn; coldR = S hotR; st1 = { nextRgn := S coldR } st0
        (preAnc, uniqNd, tokHot, hotPfx, savedHot, coldPfx, st2) = setupHotCold layouts origNMap curR xId kt pre absGrps absIds hotR coldR st1
        (st3, skips, _) = cloneSubtreeArm True resetId xId kt curR hotR midPures midIds termNd descRgns descNodes origNMap tokHot hotPfx st2
        (st4, _, coldCons) = cloneSubtreeArm False resetId xId kt curR coldR midPures midIds termNd descRgns descNodes origNMap tokHot coldPfx st3
        (swId, st5) = freshNode OpSwitch 0 TUnit curR [uniqNd] (ArgSwitch [(1, hotR)] coldR) st4
        deadN = foldl (\s, u => nsInsert u s) (nsInsert resetId (nsInsert termNd.nodeId absIds)) (midIds ++ map (.nodeId) midPures ++ map (.nodeId) descNodes)
    in (delRgns (nsFromList (map (.rgnId) descRgns)) (delNodes deadN (putRgn ({ stmts := preAnc ++ [uniqNd], term := swId } rn) st5)),
        MkExpandReuseStats 1 0 1 coldCons savedHot skips coldCons)) (nmLookup rn.term st0.nodeMap)

public export
expandResetReuseFnWithStats : LayoutTable -> FnGraph -> (FnGraph, ExpandReuseStats)
expandResetReuseFnWithStats layouts fg =
  if isNil fg.nodes || isNil fg.regions then (fg, zeroExpandReuseStats)
  else let (stF, stats) = iterate (S (length (filter (\n => n.op == OpReset && not (hasFlagBit n.flags nfShallowReset)) fg.nodes))) (initEdit fg) zeroExpandReuseStats
       in if stats.resetsExpanded == 0 then (fg, stats) else (materializeFn fg stF, stats)
  where
    findAny : EditState -> List RegionNode -> Maybe (RegionNode, ExpandPlan)
    findAny _ [] = Nothing
    findAny st (rn :: rs) = maybe (findAny st rs) (\pl => Just (rn, pl)) (findExpandInRegion layouts st rn)
    iterate : Nat -> EditState -> ExpandReuseStats -> (EditState, ExpandReuseStats)
    iterate Z st acc = (st, acc)
    iterate (S f) st acc = case findAny st (nmValues st.rgnMap) of
      Nothing => (st, acc)
      Just (rn, PlanSameRegion rId uId xId kt pre mid post aG aI mP rS rC) =>
        let (st1, es) = applySameRegion layouts rn rId uId xId kt pre mid post aG aI mP rS rC st in iterate f st1 (addExpandReuseStats acc es)
      Just (rn, PlanCrossSubtree rId xId kt pre mid aG aI mP dR dN) =>
        let (st1, es) = applyCrossSubtree layouts rn rId xId kt pre mid aG aI mP dR dN st in iterate f st1 (addExpandReuseStats acc es)

public export expandResetReuseWithStats : LayoutTable -> UIRModule -> (UIRModule, ExpandReuseStats)
expandResetReuseWithStats layouts mod =
  let (fns', st) = foldl (\(fs, acc), fg => let (fg', es) = expandResetReuseFnWithStats layouts fg in (fg' :: fs, addExpandReuseStats acc es)) ([], zeroExpandReuseStats) mod.fns
  in ({ fns := reverse fns' } mod, st)
public export expandResetReuse : LayoutTable -> UIRModule -> UIRModule
expandResetReuse layouts mod = Builtin.fst (expandResetReuseWithStats layouts mod)
public export runDropSpecAndExpandReuseWithStats : LayoutTable -> UIRModule -> (UIRModule, DropSpecFullStats)
runDropSpecAndExpandReuseWithStats layouts mod0 =
  let (mod1, eSt) = expandResetReuseWithStats layouts mod0; (mod2, dSt) = specializeDropsWithStats layouts mod1
  in (mod2, MkDropSpecFullStats eSt dSt)
public export runDropSpecAndExpandReuse : LayoutTable -> UIRModule -> UIRModule
runDropSpecAndExpandReuse layouts mod = Builtin.fst (runDropSpecAndExpandReuseWithStats layouts mod)

-- 3. Hot-Path Quantitative Analyzer & Specialized Perceus Ownership Verifier

public export
record ReuseMetrics where
  constructor MkReuseMetrics
  totalDups, totalDrops, unexpandedResets, unexpandedReuses, shallowResets, knownNonNullReuses, sameCtorReuses : Nat
  isUniqueSwitches, hotPathDups, hotPathDrops, maxMaskPopcount, minHotFieldWrites : Nat

public export measureReuseMetrics : FnGraph -> ReuseMetrics
measureReuseMetrics fg =
  let nMap = nmFromList (map (\n => (n.nodeId, n)) fg.nodes); reuseNodes = filter (\n => n.op == OpReuse) fg.nodes
      hotRoots = concatMap (\n => case (n.op, n.arg, n.src) of
        (OpSwitch, ArgSwitch arms _, [sc]) => maybe [] (\sn => if sn.op == OpIsUnique then map Builtin.snd (filter (\p => Builtin.fst p == 1) arms) else []) (nmLookup sc nMap)
        _ => []) fg.nodes
      hotRgns = collectSubtreeRgns fg.regions (nsFromList hotRoots)
      maxM = foldl (\m, n => case n.arg of ArgReuse _ _ mk => max m (popcount64 mk); _ => m) Z reuseNodes
      minW = case filter (\n => hasFlagBit n.flags nfReuseSameCtor) reuseNodes of [] => Z; (r0 :: rs) => foldl (\mn, n => min mn (writesOf n)) (writesOf r0) rs
  in MkReuseMetrics (cnt (\n => n.op == OpDup)) (cnt (\n => n.op == OpDrop))
       (cnt (\n => n.op == OpReset && not (hasFlagBit n.flags nfShallowReset))) (cnt (\n => n.op == OpReuse && not (hasFlagBit n.flags nfReuseKnownNonNull)))
       (cnt (\n => n.op == OpReset && hasFlagBit n.flags nfShallowReset)) (cnt (\n => n.op == OpReuse && hasFlagBit n.flags nfReuseKnownNonNull))
       (cnt (\n => n.op == OpReuse && hasFlagBit n.flags nfReuseSameCtor)) (length hotRoots)
       (cnt (\n => n.op == OpDup && nsMember n.home hotRgns)) (cnt (\n => n.op == OpDrop && nsMember n.home hotRgns)) maxM minW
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
record SpecOwnState where
  constructor MkSpecOwnState
  owned : NatMap Nat; borrowed, knownUnique, nonNullToks : NatSet; slots : List (SlotKey, Nat)

foldE : (b -> a -> Either e b) -> b -> List a -> Either e b
foldE _ acc [] = Right acc
foldE f acc (x :: xs) = f acc x >>= (\acc1 => foldE f acc1 xs)

rmSet : Nat -> NatSet -> NatSet; rmSet k s = nsFromList (filter (/= k) (map Builtin.fst (nmToList s)))
decSlot : SlotKey -> List (SlotKey, Nat) -> Maybe (List (SlotKey, Nat))
decSlot _ [] = Nothing
decSlot k ((k', S n) :: rs) = if k == k' then Just (if n == 0 then rs else (k', n) :: rs) else map ((k', S n) ::) (decSlot k rs)
decSlot k (p :: rs) = map (p ::) (decSlot k rs)
addSlot : SlotKey -> List (SlotKey, Nat) -> List (SlotKey, Nat)
addSlot k [] = [(k, 1)]
addSlot k ((k', n) :: rs) = if k == k' then (k', S n) :: rs else (k', n) :: addSlot k rs

||| Strict specialized Perceus linear ownership verifier (`knownUnique` on
||| `nfShallowReset`, non-null provenance on `DropToken`/`nfReuseKnownNonNull`,
||| non-uniqueness on `DropUnshare`, and linear unpacked-slot conservation).
public export
verifyPerceusSpecialized : Phase -> LayoutTable -> List FnSig -> FnGraph -> Either SpecOwnershipError ()
verifyPerceusSpecialized ph layouts sigs fg =
  if phaseOrd ph < phaseOrd PhPostMemory then Right ()
  else let nMap = nmFromList (map (\n => (n.nodeId, n)) fg.nodes); rMap = nmFromList (map (\r => (r.rgnId, r)) fg.regions)
       in map (const ()) (checkRgn nMap rMap (S (length fg.regions)) fg.root (MkSpecOwnState nmEmpty nsEmpty nsEmpty nsEmpty []) nmEmpty)
  where
    StateKey : Type; StateKey = (List (UOpId, Nat), List UOpId, List UOpId, List UOpId, List (SlotKey, Nat))
    sKey : SpecOwnState -> StateKey
    sKey st = (filter (\(_, c) => c > 0) (nmToList st.owned), map Builtin.fst (nmToList st.borrowed),
               map Builtin.fst (nmToList st.knownUnique), map Builtin.fst (nmToList st.nonNullToks), filter (\(_, c) => c > 0) st.slots)
    addO : UOpId -> SpecOwnState -> SpecOwnState; addO u st = { owned := nmAdd u 1 st.owned } st
    isOwnedTy : Ty -> Bool; isOwnedTy ty = isTrackedLayoutTy ty layouts || isStrictlyLinearTy ty
    consOne : NatMap UOpNode -> SpecOwnState -> UOpId -> Either SpecOwnershipError SpecOwnState
    consOne nMap st u = case nmLookup u nMap of
      Nothing => Right st
      Just nd => if isImmortalVal nd || not (isOwnedTy nd.ty) then Right st else case nmLookup u st.owned of
        Just (S m) => Right ({ owned := nmInsert u m st.owned } st)
        _ => case (nd.op, nd.arg, nd.src) of
          (OpField, ArgField sid cid fi, [c]) => maybe (Left (BaseOwnErr (if nsMember u st.borrowed then ErrConsumeBorrowed u else ErrUseAfterConsume u))) (\sls' => Right ({ slots := sls' } st)) (decSlot (c, sid, cid, fi) st.slots)
          _ => Left (BaseOwnErr (if nsMember u st.borrowed then ErrConsumeBorrowed u else ErrUseAfterConsume u))
    consModes : NatMap UOpNode -> List (UOpId, OwnershipMode) -> SpecOwnState -> Either SpecOwnershipError SpecOwnState
    consModes nMap xs st = foldE (\s, (u, m) => if m == Borrow then Right s else consOne nMap s u) st xs
    consCall : NatMap UOpNode -> UOpId -> Ty -> List UOpId -> List OwnershipMode -> SpecOwnState -> Either SpecOwnershipError SpecOwnState
    consCall nMap uid ty srcs ms st = map (\s => if isOwnedTy ty then addO uid s else s) (consModes nMap (zip srcs ms) st)
    bindP : NatMap UOpNode -> List UOpId -> SpecOwnState -> SpecOwnState
    bindP nMap ps st0 = foldl (\st, p => maybe st (\nd => case nd.arg of
      ArgParamSlot _ Borrow => { borrowed := nsInsert p st.borrowed } st
      ArgParamSlot _ _ => if isOwnedTy nd.ty then addO p st else st; _ => st) (nmLookup p nMap)) st0 ps
    chkExit : RegionId -> SpecOwnState -> Either SpecOwnershipError ()
    chkExit rid st = case map Builtin.fst (filter (\(_, c) => c > 0) (nmToList st.owned)) of
      l@(_ :: _) => Left (BaseOwnErr (ErrLeakAtTerminator l rid))
      [] => case map Builtin.fst (filter (\(_, c) => c > 0) st.slots) of [] => Right (); ls => Left (ErrUnpackedSlotLeak ls rid)
    stepOne : NatMap UOpNode -> NatMap RegionNode -> SpecOwnState -> UOpId -> Either SpecOwnershipError SpecOwnState
    stepOne nMap rMap st uid = maybe (Right st) (\nd => case nd.op of
      OpDup => case nd.src of
        [v] => maybe (Right st) (\vnd => if isStrictlyLinearTy vnd.ty then Left (BaseOwnErr (ErrDupLinearCapability v))
          else Right (if isTrackedLayoutTy vnd.ty layouts then { knownUnique := rmSet v st.knownUnique } (addO v st) else st)) (nmLookup v nMap)
        _ => Right st
      OpDrop => case (nd.arg, nd.src) of
        (ArgDrop DropToken, [v]) => if not (nsMember v st.nonNullToks) then Left (ErrDropTokenNotNonNull uid v) else consOne nMap st v
        (ArgDrop DropUnshare, [v]) => if nsMember v st.knownUnique then Left (ErrUnshareOnKnownUnique uid v) else consOne nMap st v
        (_, [v]) => consOne nMap st v; _ => Right st
      OpReset => case nd.src of
        [cell] => consOne nMap st cell >>= (\st1 => if not (hasFlagBit nd.flags nfShallowReset) then Right (addO uid st1)
          else if not (nsMember cell st.knownUnique) then Left (ErrShallowResetNotUnique uid cell)
          else maybe (Left (ErrShallowResetUnknownTag uid cell)) (\kt => Right ({ nonNullToks := nsInsert uid st1.nonNullToks
                 , slots := foldl (\a, s => if isTrackedLayoutTy s.ty layouts then addSlot (cell, kt.sumId, kt.ctorId, s.logicalIdx) a else a) st1.slots (ctorFields kt.ctor) } (addO uid st1)))
                 (inferKnownTag layouts nMap rMap fg.regions nd.home cell))
        _ => Right st
      OpReuse => case nd.src of
        (tok :: fs) => if hasFlagBit nd.flags nfReuseKnownNonNull && not (nsMember tok st.nonNullToks) then Left (ErrReuseKnownNonNullBadTok uid tok)
          else consOne nMap st tok >>= (\s1 => map (addO uid) (foldE (consOne nMap) s1 fs))
        _ => Right st
      OpCon => map (\s => if isStaticCellFlag nd.flags || not (isTrackedLayoutTy nd.ty layouts) then s else addO uid s) (foldE (consOne nMap) st nd.src)
      OpCall => case nd.arg of ArgCall _ nm => maybe (Right st) (\sig => consCall nMap uid nd.ty nd.src (map Builtin.snd sig.params) st) (lookupFnSigByName nm sigs); _ => Right st
      OpExtCall => case nd.arg of ArgExtSym sid nm => maybe (Right st) (\bs => consCall nMap uid nd.ty nd.src (map Builtin.snd (builtinExtSym bs).params) st) (resolveBuiltinSym sid nm); _ => Right st
      OpStrWrite => case nd.src of (b :: _) => map (addO uid) (consOne nMap st b); _ => Right st
      OpStrConcat => Right (addO uid st); OpAlloc => Right (if isTrackedLayoutTy nd.ty layouts then addO uid st else st)
      OpCast => Right (if nd.ty == TBig then addO uid st else st); _ => Right st) (nmLookup uid nMap)
    mutual
      checkTerm : NatMap UOpNode -> NatMap RegionNode -> Nat -> RegionId -> UOpId -> SpecOwnState -> NatMap (List StateKey) -> Either SpecOwnershipError (NatMap (List StateKey))
      checkTerm nMap rMap fuel rid tid st memo = maybe (Right memo) (\tn => case tn.op of
        OpReturn => (case tn.src of [v] => consOne nMap st v; _ => Right st) >>= (\sE => map (const memo) (chkExit rid sE))
        OpTailCall => case tn.arg of
          ArgCall _ nm => maybe (foldE (consOne nMap) st tn.src) (\sig => consModes nMap (zip tn.src (map Builtin.snd sig.params)) st) (lookupFnSigByName nm sigs) >>= (\sE => map (const memo) (chkExit rid sE))
          _ => Right memo
        OpSwitch => case (tn.arg, tn.src) of
          (ArgSwitch arms defR, [sc]) =>
            let mU : Maybe UOpId; mU = nmLookup sc nMap >>= (\sn => case (sn.op, sn.src) of (OpIsUnique, [x]) => Just x; _ => Nothing)
                setU : Bool -> SpecOwnState; setU u = maybe st (\x => if u then { knownUnique := nsInsert x st.knownUnique } st else { knownUnique := rmSet x st.knownUnique } st) mU
            in foldE (\m, (k, ar) => checkRgn nMap rMap fuel ar (setU (k == 1)) m) memo arms >>= checkRgn nMap rMap fuel defR (setU False)
          _ => Right memo
        OpWait => case tn.arg of ArgWait r1 r2 => checkRgn nMap rMap fuel r1 st memo >>= checkRgn nMap rMap fuel r2 st; _ => Right memo
        OpJump => case tn.arg of
          ArgJump tr => maybe (Right memo) (\trn => if trn.kind /= RgnJoin then Right memo else do
            sA <- consModes nMap (zip tn.src (map (\p => maybe Owned (\pn => case pn.arg of ArgParamSlot _ m => m; _ => Owned) (nmLookup p nMap)) trn.params)) st
            let key = sKey sA
            if elem key (fromMaybe [] (nmLookup tr memo)) then Right memo
              else map (\m1 => nmInsert tr (key :: fromMaybe [] (nmLookup tr m1)) m1) (checkRgn nMap rMap fuel tr sA memo)) (nmLookup tr rMap)
          _ => Right memo
        _ => Right memo) (nmLookup tid nMap)
      checkRgn : NatMap UOpNode -> NatMap RegionNode -> Nat -> RegionId -> SpecOwnState -> NatMap (List StateKey) -> Either SpecOwnershipError (NatMap (List StateKey))
      checkRgn _ _ Z _ _ memo = Right memo
      checkRgn nMap rMap (S fuel) rid stIn memo = maybe (Right memo) (\rn => foldE (stepOne nMap rMap) (bindP nMap rn.params stIn) rn.stmts >>= (\s1 => checkTerm nMap rMap fuel rid rn.term s1 memo)) (nmLookup rid rMap)

public export verifyModulePerceusSpecialized : Phase -> LayoutTable -> UIRModule -> Either SpecOwnershipError ()
verifyModulePerceusSpecialized ph layouts m = foldE (\_, fg => verifyPerceusSpecialized ph layouts (map (\f => MkFnSig f.fnName f.params f.retTy) m.fns) fg) () m.fns
