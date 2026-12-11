-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural function inlining, known-constructor arm peeling, chained
||| constructor-dispatch fusion, invariant constructor specialization,
||| non-escaping memo inlining, and pure CAF memoization (100% total, zero
||| escape hatches, zero stringly-typed runtime symbols).
module UOp.Pass.Inline

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Props
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Dce
import public UOp.Pass.InlineUtil
import public UOp.Pass.InlineJoin

%default total

public export
record InlineStats where
  constructor MkInlineStats
  callsInlined     : Nat
  tailCallsInlined : Nat
  armsPeeled       : Nat
  dispatchesFused  : Nat
  specsCreated     : Nat
  memosInlined     : Nat
  cafsMemoized     : Nat
  joinsSimplified  : Nat

public export
emptyInlineStats : InlineStats
emptyInlineStats = MkInlineStats 0 0 0 0 0 0 0 0

public export
Eq InlineStats where
  a == b = a.callsInlined == b.callsInlined
        && a.tailCallsInlined == b.tailCallsInlined
        && a.armsPeeled == b.armsPeeled
        && a.dispatchesFused == b.dispatchesFused
        && a.specsCreated == b.specsCreated
        && a.memosInlined == b.memosInlined
        && a.cafsMemoized == b.cafsMemoized
        && a.joinsSimplified == b.joinsSimplified

public export
Show InlineStats where
  show s = "inline(calls=" ++ show s.callsInlined
        ++ ",tails=" ++ show s.tailCallsInlined
        ++ ",peels=" ++ show s.armsPeeled
        ++ ",fused=" ++ show s.dispatchesFused
        ++ ",specs=" ++ show s.specsCreated
        ++ ",memos=" ++ show s.memosInlined
        ++ ",cafs=" ++ show s.cafsMemoized
        ++ ",joins=" ++ show s.joinsSimplified ++ ")"

-- Helpers

conservativeDce : TypeEnv -> FnGraph -> FnGraph
conservativeDce tenv fg =
  Builtin.fst (dceAndCompactFn tenv (\_ => MkEffects True True True True True) (\_ => True) fg)

isManagedCapTy : Ty -> Bool
isManagedCapTy (TSum _)     = True
isManagedCapTy TStr         = True
isManagedCapTy TBig         = True
isManagedCapTy (TClosure _) = True
isManagedCapTy (TMemo _)    = True
isManagedCapTy THandle      = True
isManagedCapTy (TArray _ _) = True
isManagedCapTy (TLArray _ _) = True
isManagedCapTy (TIOArray _) = True
isManagedCapTy TBuffer      = True
isManagedCapTy TBuilder     = True
isManagedCapTy (TProd es)   = anyManaged es
  where
    anyManaged : List Ty -> Bool
    anyManaged [] = False
    anyManaged (x :: xs) = isManagedCapTy x || anyManaged xs
isManagedCapTy _            = False

findStmtIdx : UOpId -> List UOpId -> Maybe Nat
findStmtIdx target xs = go 0 xs
  where
    go : Nat -> List UOpId -> Maybe Nat
    go _ [] = Nothing
    go i (x :: rest) = if x == target then Just i else go (S i) rest

-- 1. Non-escaping memo inlining (`inlineNonEscapingMemos`)

isNonCafMemoDelay : UOpNode -> Bool
isNonCafMemoDelay nd =
  case (nd.op, nd.arg) of
    (OpMemoDelay, ArgMemoDelay False _) => True
    _ => False

buildReachUseInfo : NatSet -> List UOpNode -> NatMap (Nat, UOpId)
buildReachUseInfo reachSet nds = goNodes nds nmEmpty
  where
    addSrcs : UOpId -> List UOpId -> NatMap (Nat, UOpId) -> NatMap (Nat, UOpId)
    addSrcs _ [] acc = acc
    addSrcs userId (s :: ss) acc =
      let next = case nmLookup s acc of
                   Nothing     => (1, userId)
                   Just (c, _) => (S c, userId)
      in addSrcs userId ss (nmInsert s next acc)

    goNodes : List UOpNode -> NatMap (Nat, UOpId) -> NatMap (Nat, UOpId)
    goNodes [] acc = acc
    goNodes (nd :: rest) acc =
      if nsMember nd.home reachSet
        then goNodes rest (addSrcs nd.nodeId nd.src acc)
        else goNodes rest acc

||| Inline single-use non-CAF `OpMemoDelay` directly into its single
||| `OpMemoForce` when no intervening use of a managed capture exists and the
||| memo body has no `OpTailCall`.
public export
inlineNonEscapingMemos : FnGraph -> (FnGraph, Nat)
inlineNonEscapingMemos fg0 =
  if null fg0.regions || not (any isNonCafMemoDelay fg0.nodes)
    then (fg0, 0)
    else
      let fg1 = normalizeDenseIds fg0
      in go (S (length fg1.nodes)) fg1 0
  where
    canAscendTo : Nat -> NatMap RegionNode -> RegionId -> RegionId -> Bool
    canAscendTo Z _ cur tgt = cur == tgt
    canAscendTo (S fuel) rm cur tgt =
      if cur == tgt then True
      else case nmLookup cur rm of
             Just rn =>
               if rn.kind == RgnSwitchArm || rn.kind == RgnJoin then
                 case rn.parent of
                   Just p  => canAscendTo fuel rm p tgt
                   Nothing => False
               else False
             Nothing => False

    hasSharedCapBetween : NatMap UOpNode -> List UOpId -> List UOpId -> Nat -> Nat -> Bool
    hasSharedCapBetween nm caps stmts si fi =
      let between = take (minus fi (S si)) (drop (S si) stmts)
      in any (\cap =>
           maybe False (\cnd => isManagedCapTy cnd.ty) (nmLookup cap nm) &&
           any (\s => maybe False (\snd => elem cap snd.src) (nmLookup s nm)) between) caps

    tryOneMemo : FnGraph -> Nat -> NatMap UOpNode -> NatMap RegionNode ->
                 NatMap (Nat, UOpId) -> RegionId -> Nat -> UOpId -> Maybe FnGraph
    tryOneMemo g rLim nm rm useMap mR si mId =
      case nmLookup mId nm of
        Nothing => Nothing
        Just mNd =>
          case (mNd.op, mNd.arg) of
            (OpMemoDelay, ArgMemoDelay False memoR) =>
              case nmLookup mId useMap of
                Just (1, fId) =>
                  case nmLookup fId nm of
                    Just fNd =>
                      case (fNd.op, fNd.src) of
                        (OpMemoForce, [fArg]) =>
                          if fArg /= mId || memoR == fNd.home || memoR == mR then Nothing
                          else case (nmLookup memoR rm, nmLookup fNd.home rm) of
                                 (Just memoRn, Just fRn) =>
                                   if length memoRn.params /= length mNd.src then Nothing
                                   else case findStmtIdx fNd.nodeId fRn.stmts of
                                          Nothing => Nothing
                                          Just fi =>
                                            if fNd.home == mR && fi <= si then Nothing
                                            else if fNd.home == mR && fi > S si && hasSharedCapBetween nm mNd.src fRn.stmts si fi then Nothing
                                            else if not (canAscendTo rLim rm fNd.home mR) then Nothing
                                            else
                                              let cMapAll = buildChildRgnMap False g.regions
                                                  subRgns = collectSubtreeRegionsM rLim cMapAll memoR
                                                  subSet  = nsFromList subRgns
                                                  hasTC   = any (\nd => nsMember nd.home subSet && nd.op == OpTailCall) g.nodes
                                              in if hasTC then Nothing
                                                 else
                                                   let fUses      = maybe 0 Builtin.fst (nmLookup fNd.nodeId useMap)
                                                       fTermNd    = nmLookup fRn.term nm
                                                       mTermNd    = nmLookup memoRn.term nm
                                                       termTakesF = (S fi == length fRn.stmts) && fUses == 1 &&
                                                                    maybe False (\t => t.src == [fNd.nodeId]) fTermNd
                                                       isTailF    = termTakesF && maybe False (\t => t.op == OpReturn) fTermNd
                                                       isJumpF    = termTakesF && maybe False (\t => t.op == OpJump) fTermNd
                                                       isSingleR  = length subRgns == 1 &&
                                                                    maybe False (\t => t.op == OpReturn && length t.src == 1) mTermNd
                                                   in if not isTailF && not isJumpF && not isSingleR then Nothing
                                                      else
                                                        let inRetSet =
                                                              if isJumpF && not isSingleR then
                                                                nsFromList (collectSubtreeRegionsM rLim (buildChildRgnMap True g.regions) memoR)
                                                              else nsEmpty
                                                            pSubMap = nmFromList (zip memoRn.params mNd.src)
                                                            jumpTgt = case fTermNd of
                                                                        Just ft => case ft.arg of
                                                                                     ArgJump j => j
                                                                                     _ => 0
                                                                        Nothing => 0
                                                            replacesTerm = isTailF || (isJumpF && not isSingleR)
                                                            retVal =
                                                              if replacesTerm then 0
                                                              else case mTermNd of
                                                                     Just mt => case mt.src of
                                                                                  (v :: _) => fromMaybe v (nmLookup v pSubMap)
                                                                                  []       => memoRn.term
                                                                     Nothing => memoRn.term
                                                            killed0 = nsInsert fNd.nodeId (nsInsert mId (nsFromList memoRn.params))
                                                            killed  = if replacesTerm
                                                                        then nsInsert fRn.term killed0
                                                                        else nsInsert memoRn.term killed0
                                                            nds1 = map (\nd =>
                                                              if nsMember nd.nodeId killed then
                                                                MkUOpNode nd.nodeId OpConst 0 TUnit nd.home [] (ArgConst CUnit)
                                                              else
                                                                let nd1 =
                                                                      if nsMember nd.home subSet then
                                                                        let s1 = map (\s => fromMaybe s (nmLookup s pSubMap)) nd.src
                                                                            n1 = { src := s1 } nd
                                                                            n2 = if isJumpF && not isSingleR && nsMember nd.home inRetSet
                                                                                    && n1.op == OpReturn && length n1.src == 1
                                                                                   then MkUOpNode n1.nodeId OpJump 0 TUnit n1.home n1.src (ArgJump jumpTgt)
                                                                                   else n1
                                                                        in if n2.home == memoR && isNothing (nmLookup n2.nodeId pSubMap)
                                                                             then { home := fNd.home } n2
                                                                             else n2
                                                                      else nd
                                                                in if not replacesTerm then
                                                                     { src := map (\s => if s == fNd.nodeId then retVal else s) nd1.src } nd1
                                                                   else nd1) g.nodes
                                                            rgs1 = map (\rn =>
                                                              if rn.rgnId == memoR then
                                                                MkRegionNode memoR Nothing memoRn.kind [] [] 0
                                                              else
                                                                let rn0 = if rn.parent == Just memoR then { parent := Just fNd.home } rn else rn
                                                                    rn1 = if rn0.rgnId == fNd.home then
                                                                            let st' = spliceReplace fi memoRn.stmts rn0.stmts
                                                                                tm' = if replacesTerm then memoRn.term else rn0.term
                                                                            in { stmts := st', term := tm' } rn0
                                                                          else rn0
                                                                    rn2 = if rn1.rgnId == mR
                                                                            then { stmts := filter (/= mId) rn1.stmts } rn1
                                                                            else rn1
                                                                in rn2) g.regions
                                                        in Just ({ nodes := nds1, regions := rgs1 } g)
                                 _ => Nothing
                        _ => Nothing
                    Nothing => Nothing
                _ => Nothing
            _ => Nothing

    tryStmts : FnGraph -> Nat -> NatMap UOpNode -> NatMap RegionNode -> NatMap (Nat, UOpId) ->
               RegionId -> Nat -> List UOpId -> Maybe FnGraph
    tryStmts _ _ _ _ _ _ _ [] = Nothing
    tryStmts g rLim nm rm useMap mR si (s :: ss) =
      case tryOneMemo g rLim nm rm useMap mR si s of
        Just g' => Just g'
        Nothing => tryStmts g rLim nm rm useMap mR (S si) ss

    tryRgns : FnGraph -> Nat -> NatMap UOpNode -> NatMap RegionNode -> NatMap (Nat, UOpId) ->
              List RegionId -> Maybe FnGraph
    tryRgns _ _ _ _ _ [] = Nothing
    tryRgns g rLim nm rm useMap (r :: rs) =
      case nmLookup r rm of
        Nothing => tryRgns g rLim nm rm useMap rs
        Just rn =>
          case tryStmts g rLim nm rm useMap r 0 rn.stmts of
            Just g' => Just g'
            Nothing => tryRgns g rLim nm rm useMap rs

    go : Nat -> FnGraph -> Nat -> (FnGraph, Nat)
    go Z g cnt = (g, cnt)
    go (S fuel) g cnt =
      if not (any isNonCafMemoDelay g.nodes) then (g, cnt)
      else
        let nm       = buildNodeMap g
            rm       = buildRgnMap g
            rLim     = S (length g.regions)
            reach    = collectReachableRegionsM rLim nm rm g.root
            reachSet = nsFromList reach
            useMap   = buildReachUseInfo reachSet g.nodes
        in case tryRgns g rLim nm rm useMap reach of
             Just g1 => go fuel g1 (S cnt)
             Nothing => (g, cnt)

-- 2. Chained constructor-dispatch fusion (`buildFusedDispatch`)

public export
buildFusedDispatch : FnGraph -> FnGraph -> String -> Maybe FnGraph
buildFusedDispatch calA calB name =
  let rmA = buildRgnMap calA
      rmB = buildRgnMap calB
      nmA = buildNodeMap calA
      nmB = buildNodeMap calB
  in case (nmLookup calA.root rmA, nmLookup calB.root rmB) of
       (Just rA, Just rB) =>
         case (nmLookup rA.term nmA, nmLookup rB.term nmB, rA.params, rB.params) of
           (Just swA, Just swB, (pA0 :: _), (_ :: _)) =>
             case (swA.op, swA.arg, swB.op, swB.arg) of
               (OpSwitch, ArgSwitch armsA defA, OpSwitch, ArgSwitch _ _) =>
                 let extraBParamSpec = drop 1 calB.params
                     outParams = calA.params ++ extraBParamSpec
                     (pIds, pNodes) = mkParams 0 outParams
                     pMapA = nmFromList (zip rA.params (take (length rA.params) pIds))
                     extraBIds = drop (length rA.params) pIds
                     tagId = length pNodes
                     p0Out = fromMaybe 0 (nmLookup pA0 pMapA)
                     tagNd = MkUOpNode tagId OpTag 0 (TInt W32 Unsigned) 0 [p0Out] ArgNone
                     r0    = MkRegionNode 0 Nothing RgnFnBody pIds [tagId] 0
                     g0    = MkFnGraph name outParams calB.retTy 0 (pNodes ++ [tagNd]) [r0]
                 in do
                   (armsOut, armCache1, g1) <- emitArms nmA rmA armsA swB pMapA extraBIds nmEmpty g0
                   (defOut, _, g2) <- emitOneArm nmA rmA defA swB pMapA extraBIds armCache1 g1
                   let (swId, g3) = addDenseNode OpSwitch 0 TUnit 0 [tagId] (ArgSwitch armsOut defOut) g2
                       r0' = case lookupRegion 0 g3.regions of
                               Just r  => { term := swId } r
                               Nothing => { term := swId } r0
                   Just ({ regions := replaceRegion r0' g3.regions } g3)
               _ => Nothing
           _ => Nothing
       _ => Nothing
  where
    mkParams : Nat -> List (Ty, OwnershipMode) -> (List UOpId, List UOpNode)
    mkParams _ [] = ([], [])
    mkParams idx ((t, m) :: rest) =
      let (ids, nds) = mkParams (S idx) rest
      in (idx :: ids, MkUOpNode idx OpParam 0 t 0 [] (ArgParamSlot idx m) :: nds)

    cloneArmStmts : NatMap UOpNode -> RegionId -> UOpId -> List UOpId -> NatMap UOpId ->
                    Nat -> List UOpNode -> List UOpId ->
                    Maybe (NatMap UOpId, List UOpId, Nat, List UOpNode)
    cloneArmStmts _ _ _ [] lMap nextId ndsRev stRev = Just (lMap, reverse stRev, nextId, ndsRev)
    cloneArmStmts nmA dstArm retValA (s :: ss) lMap nextId ndsRev stRev =
      if s == retValA then cloneArmStmts nmA dstArm retValA ss lMap nextId ndsRev stRev
      else case nmLookup s nmA of
             Nothing => Nothing
             Just nd =>
               case traverse (\x => nmLookup x lMap) nd.src of
                 Nothing => Nothing
                 Just newSrc =>
                   let cp = MkUOpNode nextId nd.op nd.flags nd.ty dstArm newSrc nd.arg
                   in cloneArmStmts nmA dstArm retValA ss (nmInsert s nextId lMap) (S nextId) (cp :: ndsRev) (nextId :: stRev)

    mapConFields : NatMap UOpNode -> RegionId -> List UOpId -> NatMap UOpId ->
                   Nat -> List UOpNode -> List UOpId ->
                   Maybe (List UOpId, NatMap UOpId, Nat, List UOpNode)
    mapConFields _ _ [] lMap nextId ndsRev fRev = Just (reverse fRev, lMap, nextId, ndsRev)
    mapConFields nmA dstArm (f :: fs) lMap nextId ndsRev fRev =
      case nmLookup f lMap of
        Just mf => mapConFields nmA dstArm fs lMap nextId ndsRev (mf :: fRev)
        Nothing =>
          case nmLookup f nmA of
            Just cf =>
              if cf.op == OpConst then
                let cp = MkUOpNode nextId cf.op cf.flags cf.ty dstArm cf.src cf.arg
                in mapConFields nmA dstArm fs (nmInsert f nextId lMap) (S nextId) (cp :: ndsRev) (nextId :: fRev)
              else Nothing
            Nothing => Nothing

    emitOneArm : NatMap UOpNode -> NatMap RegionNode -> RegionId -> UOpNode ->
                 NatMap UOpId -> List UOpId -> NatMap RegionId -> FnGraph ->
                 Maybe (RegionId, NatMap RegionId, FnGraph)
    emitOneArm nmA rmA srcArm swB pMapA extraBIds cache g =
      case nmLookup srcArm cache of
        Just dstArm => Just (dstArm, cache, g)
        Nothing =>
          case nmLookup srcArm rmA of
            Nothing => Nothing
            Just rnA =>
              let dstArm = length g.regions
                  newR   = MkRegionNode dstArm (Just 0) RgnSwitchArm [] [] 0
                  g1     = { regions := g.regions ++ [newR] } g
                  cache1 = nmInsert srcArm dstArm cache
              in case nmLookup rnA.term nmA of
                   Nothing => Nothing
                   Just tnA =>
                     if tnA.op == OpUnreachable || tnA.op == OpCrash then
                       let (tid, g2) = addDenseNode tnA.op tnA.flags tnA.ty dstArm [] tnA.arg g1
                           rn' = { term := tid } newR
                       in Just (dstArm, cache1, { regions := replaceRegion rn' g2.regions } g2)
                     else case tnA.src of
                            [retValA] =>
                              case nmLookup retValA nmA of
                                Nothing => Nothing
                                Just rv =>
                                  do (lMap, stIds, nextId1, ndsRev1) <- cloneArmStmts nmA dstArm retValA rnA.stmts pMapA (length g1.nodes) [] []
                                     (sid, cid) <- matchConOrAtom rv
                                     (mappedFields, _, _, ndsRev2) <-
                                       if rv.op == OpCon
                                         then mapConFields nmA dstArm rv.src lMap nextId1 ndsRev1 []
                                         else Just ([], lMap, nextId1, ndsRev1)
                                     let rnSt = { stmts := stIds } newR
                                         g4   = { nodes := g1.nodes ++ reverse ndsRev2
                                                , regions := replaceRegion rnSt g1.regions } g1
                                         armB = switchArmFor swB (cast cid)
                                     fSubst <- canPeelArm calB armB 0 sid cid mappedFields False True
                                     let g5 = spliceSubgraph g4 calB dstArm armB (0 :: extraBIds) fSubst False 0 False
                                     Just (dstArm, cache1, g5)
                            _ => Nothing

    emitArms : NatMap UOpNode -> NatMap RegionNode -> List (Integer, RegionId) -> UOpNode ->
               NatMap UOpId -> List UOpId -> NatMap RegionId -> FnGraph ->
               Maybe (List (Integer, RegionId), NatMap RegionId, FnGraph)
    emitArms _ _ [] _ _ _ cache g = Just ([], cache, g)
    emitArms nmA rmA ((k, ar) :: rest) swB pMapA extraBIds cache g = do
      (dst, cache1, g1) <- emitOneArm nmA rmA ar swB pMapA extraBIds cache g
      (restOut, cache2, g2) <- emitArms nmA rmA rest swB pMapA extraBIds cache1 g1
      Just ((k, dst) :: restOut, cache2, g2)

-- 3. Invariant constructor parameter specialization (`buildSpecializedClone`)

buildSpecializedCloneWithSumMap : TypeEnv -> NatMap (List (List Ty)) -> FnGraph -> Nat -> Nat -> Nat ->
                                  List Ty -> Nat -> String -> FnGraph
buildSpecializedCloneWithSumMap tenv sumMap cal k sumId ctorId fieldTys newFnIdx newName =
  let origName = cal.fnName
      rootPs   = maybe [] (.params) (lookupRegion cal.root cal.regions)
      oldPk    = fromMaybe 0 (nthList k rootPs)
      newFPs   = map (\ft => (ft, Owned)) fieldTys
      baseId   = length cal.nodes
      (newPs, mintedPs, nextId1) = mintNewParams baseId fieldTys [] []
      params'  = spliceReplace k newFPs cal.params
      rootPs'  = spliceReplace k newPs rootPs
      slotMap  = buildSlotMap 0 rootPs' nmEmpty
      synId    = nextId1
      synNd    =
        if null newPs
          then MkUOpNode synId OpConst 0 (TSum sumId) cal.root [] (ArgConst (CAtom sumId ctorId))
          else MkUOpNode synId OpCon 0 (TSum sumId) cal.root newPs (ArgCon sumId ctorId 0)
      allNds0  = cal.nodes ++ mintedPs ++ [synNd]
      ndsRew   = map (\nd =>
        let nd0 = case nmLookup nd.nodeId slotMap of
                    Just idx => case nd.arg of
                                  ArgParamSlot _ m => { arg := ArgParamSlot idx m } nd
                                  _ => nd
                    Nothing => nd
        in if nd0.nodeId == oldPk then
             MkUOpNode oldPk OpConst 0 TUnit cal.root [] (ArgConst CUnit)
           else if isCallNode nd0 && (case nd0.arg of ArgCall _ nm => nm == origName; _ => False) then
             { src := spliceReplace k newPs nd0.src, arg := ArgCall newFnIdx newName } nd0
           else
             { src := map (\s => if s == oldPk then synId else s) nd0.src } nd0) allNds0
      rgsRew   = map (\rr =>
        if rr.rgnId == cal.root then
          let st' = if null newPs then rr.stmts else synId :: rr.stmts
          in { params := rootPs', stmts := st' } rr
        else rr) cal.regions
      g5  = MkFnGraph newName params' cal.retTy cal.root ndsRew rgsRew
      g6  = Builtin.fst (foldLocalConFieldsWithMap sumMap g5)
      g7  = Builtin.fst (foldConstSwitches g6)
      g8  = Builtin.fst (simplifyJoins g7)
      g9  = Builtin.fst (foldLocalConFieldsWithMap sumMap g8)
      g9b = Builtin.fst (ifConvertPureSwitches g9)
      g10 = Builtin.fst (collapseBoolSwitches g9b)
  in conservativeDce tenv g10
  where
    mintNewParams : Nat -> List Ty -> List UOpId -> List UOpNode -> (List UOpId, List UOpNode, Nat)
    mintNewParams nid [] idsRev ndsRev = (reverse idsRev, reverse ndsRev, nid)
    mintNewParams nid (ft :: fts) idsRev ndsRev =
      let pNd = MkUOpNode nid OpParam 0 ft cal.root [] (ArgParamSlot 0 Owned)
      in mintNewParams (S nid) fts (nid :: idsRev) (pNd :: ndsRev)

    buildSlotMap : Nat -> List UOpId -> NatMap Nat -> NatMap Nat
    buildSlotMap _ [] acc = acc
    buildSlotMap idx (pid :: rest) acc = buildSlotMap (S idx) rest (nmInsert pid idx acc)

public export
buildSpecializedClone : TypeEnv -> UIRModule -> FnGraph -> Nat -> Nat -> Nat ->
                        List Ty -> Nat -> String -> FnGraph
buildSpecializedClone tenv mod cal k sumId ctorId fieldTys newFnIdx newName =
  buildSpecializedCloneWithSumMap tenv (buildSumCtorsMap mod.sums) cal k sumId ctorId fieldTys newFnIdx newName

-- 4. Pure CAF memoization (`memoizePureCafs`)

isPureCafRetTy : NatMap (List (List Ty)) -> Nat -> Ty -> Bool
isPureCafRetTy sumMap bound rootTy = go bound [rootTy] nsEmpty
  where
    pushAll : List Ty -> List Ty -> List Ty
    pushAll [] wl = wl
    pushAll (x :: xs) wl = x :: pushAll xs wl

    pushCtors : List (List Ty) -> List Ty -> List Ty
    pushCtors [] wl = wl
    pushCtors (fs :: cs) wl = pushAll fs (pushCtors cs wl)

    go : Nat -> List Ty -> NatSet -> Bool
    go _ [] _ = True
    go Z _ _ = False
    go (S fuel) (t :: wl) seen =
      case t of
        TSum sid =>
          case nmLookup sid sumMap of
            Nothing => False
            Just ctors =>
              if nsMember sid seen then go fuel wl seen
              else go fuel (pushCtors ctors wl) (nsInsert sid seen)
        TProd es => go fuel (pushAll es wl) seen
        TMemo a  => go fuel (a :: wl) seen
        TBool    => go fuel wl seen
        TInt _ _ => go fuel wl seen
        TF32     => go fuel wl seen
        TF64     => go fuel wl seen
        TChar    => go fuel wl seen
        TBig     => go fuel wl seen
        TStr     => go fuel wl seen
        TUnit    => go fuel wl seen
        _        => False

isLoopKind : RegionKind -> Bool
isLoopKind RgnLoop       = True
isLoopKind RgnRangeBody  = True
isLoopKind RgnReduceBody = True
isLoopKind RgnArrayBody  = True
isLoopKind _             = False

buildInLoopRgnSet : FnGraph -> NatSet
buildInLoopRgnSet fg =
  let rm   = buildRgnMap fg
      rLim = S (length fg.regions)
  in go rLim rm fg.regions nsEmpty
  where
    rgnInLoopM : Nat -> NatMap RegionNode -> RegionId -> Bool
    rgnInLoopM Z _ _ = False
    rgnInLoopM (S fuel) rm r =
      case nmLookup r rm of
        Nothing => False
        Just rn =>
          if isLoopKind rn.kind then True
          else case rn.parent of
                 Just p  => rgnInLoopM fuel rm p
                 Nothing => False

    go : Nat -> NatMap RegionNode -> List RegionNode -> NatSet -> NatSet
    go _ _ [] acc = acc
    go rLim rm (rn :: rest) acc =
      if rgnInLoopM rLim rm rn.rgnId
        then go rLim rm rest (nsInsert rn.rgnId acc)
        else go rLim rm rest acc

-- Kosaraju's O((V + E) log V) SCC cycle membership set
computeInCycleSet : Nat -> NatMap (List Nat) -> NatSet
computeInCycleSet nFns edges =
  let (postOrder, _) = fwdAll 0 nFns nsEmpty []
      revEdges       = buildRev (nmToList edges) nmEmpty
      (inCyc, _)     = revAll postOrder revEdges nsEmpty nsEmpty
  in inCyc
  where
    pushEnter : List Nat -> List (Bool, Nat) -> List (Bool, Nat)
    pushEnter [] stk = stk
    pushEnter (v :: vs) stk = (False, v) :: pushEnter vs stk

    fwdDfs : Nat -> List (Bool, Nat) -> NatSet -> List Nat -> (List Nat, NatSet)
    fwdDfs _ [] vis post = (post, vis)
    fwdDfs Z _ vis post = (post, vis)
    fwdDfs (S fuel) ((True, u) :: stk) vis post = fwdDfs fuel stk vis (u :: post)
    fwdDfs (S fuel) ((False, u) :: stk) vis post =
      if nsMember u vis then fwdDfs fuel stk vis post
      else
        let nbrs = fromMaybe [] (nmLookup u edges)
        in fwdDfs fuel (pushEnter nbrs ((True, u) :: stk)) (nsInsert u vis) post

    fwdAll : Nat -> Nat -> NatSet -> List Nat -> (List Nat, NatSet)
    fwdAll _ Z vis post = (post, vis)
    fwdAll i (S rem) vis post =
      if nsMember i vis then fwdAll (S i) rem vis post
      else
        let (post1, vis1) = fwdDfs (S (nFns * 4 + 16)) [(False, i)] vis post
        in fwdAll (S i) rem vis1 post1

    addRevList : Nat -> List Nat -> NatMap (List Nat) -> NatMap (List Nat)
    addRevList _ [] acc = acc
    addRevList u (v :: vs) acc = addRevList u vs (nmCons v u acc)

    buildRev : List (Nat, List Nat) -> NatMap (List Nat) -> NatMap (List Nat)
    buildRev [] acc = acc
    buildRev ((u, vs) :: rest) acc = buildRev rest (addRevList u vs acc)

    revDfs : Nat -> NatMap (List Nat) -> List Nat -> NatSet -> List Nat -> (List Nat, NatSet)
    revDfs _ _ [] vis comp = (comp, vis)
    revDfs Z _ _ vis comp = (comp, vis)
    revDfs (S fuel) revE (u :: stk) vis comp =
      if nsMember u vis then revDfs fuel revE stk vis comp
      else
        let nbrs = fromMaybe [] (nmLookup u revE)
        in revDfs fuel revE (nbrs ++ stk) (nsInsert u vis) (u :: comp)

    hasSelfLoop : Nat -> Bool
    hasSelfLoop u = elem u (fromMaybe [] (nmLookup u edges))

    insertComp : List Nat -> NatSet -> NatSet
    insertComp [] s = s
    insertComp (x :: xs) s = insertComp xs (nsInsert x s)

    revAll : List Nat -> NatMap (List Nat) -> NatSet -> NatSet -> (NatSet, NatSet)
    revAll [] _ vis cyc = (cyc, vis)
    revAll (u :: us) revE vis cyc =
      if nsMember u vis then revAll us revE vis cyc
      else
        let (comp, vis1) = revDfs (S (nFns * 4 + 16)) revE [u] vis []
            cyc1 = case comp of
                     []        => cyc
                     [single]  => if hasSelfLoop single then nsInsert single cyc else cyc
                     _         => insertComp comp cyc
        in revAll us revE vis1 cyc1

||| Wrap pure multi-call / in-loop 0-parameter work-doing CAFs in a shared
||| `OpMemoDelay True` + `OpMemoForce MemoShared` thunk.
public export
memoizePureCafs : TypeEnv -> UIRModule -> (UIRModule, Nat)
memoizePureCafs tenv mod =
  let (hasForkOrWait, hasCand) = scanQuick mod.fns False False
  in if null mod.fns || hasForkOrWait || not hasCand then (mod, 0)
     else
       let nFns      = length mod.fns
           fnNameMap = buildNameIdx 0 mod.fns smEmpty
           uniqTys   = collectUniqTys mod.fns []
           (edges, callSites, inLoopSet) = buildCallGraph 0 mod.fns fnNameMap nmEmpty nmEmpty nsEmpty
           inCycleSet = computeInCycleSet nFns edges
           seeds      = collectSeeds 0 nFns inCycleSet callSites inLoopSet []
           mayMulti   = closeForward nFns edges seeds
           sumMap     = buildSumCtorsMap mod.sums
           sumBound   = S (length mod.sums * 8 + 32)
           -- Only compute local effects when at least one function passes every
           -- cheap syntactic CAF predicate.
           hasEligible = anyEligible 0 mod.fns inCycleSet mayMulti uniqTys sumMap sumBound
       in if not hasEligible then (mod, 0)
          else
            let localEffs = buildLocalEffs 0 mod.fns nmEmpty
                (fns', cnt) = transformFns 0 mod.fns nFns edges localEffs inCycleSet mayMulti uniqTys sumMap sumBound
            in ({ fns := fns' } mod, cnt)
  where
    isWaitOrFork : UOpNode -> Bool
    isWaitOrFork nd =
      nd.op == OpWait ||
      case (nd.op, nd.arg) of
        (OpExtCall, ArgExtSym sid nm) =>
          case resolveBuiltinSym sid nm of
            Just bs => (builtinExtSym bs).flags.isFork
            Nothing => False
        _ => False

    scanQuick : List FnGraph -> Bool -> Bool -> (Bool, Bool)
    scanQuick [] fw cand = (fw, cand)
    scanQuick (fg :: rest) fw cand =
      let fw1   = fw || any isWaitOrFork fg.nodes
          cand1 = cand || (null fg.params && fg.fnName /= mod.entryName && fg.retTy /= TUnit && not (null fg.regions))
      in if fw1 then (True, cand1) else scanQuick rest fw1 cand1

    buildNameIdx : Nat -> List FnGraph -> StrMap Nat -> StrMap Nat
    buildNameIdx _ [] acc = acc
    buildNameIdx i (f :: fs) acc = buildNameIdx (S i) fs (smInsert f.fnName i acc)

    collectUniqTys : List FnGraph -> List Ty -> List Ty
    collectUniqTys [] acc = acc
    collectUniqTys (fg :: rest) acc =
      let acc1 = foldl (\a, (t, m) => if m == Unique then t :: a else a) acc fg.params
      in collectUniqTys rest acc1

    buildCallGraph : Nat -> List FnGraph -> StrMap Nat ->
                     NatMap (List Nat) -> NatMap Nat -> NatSet ->
                     (NatMap (List Nat), NatMap Nat, NatSet)
    buildCallGraph _ [] _ eMap cMap lpSet = (eMap, cMap, lpSet)
    buildCallGraph u (fg :: rest) nameMap eMap cMap lpSet =
      let loopRgns = buildInLoopRgnSet fg
          (tgtsRev, cMap1, lpSet1) = scanCallNodes fg.nodes loopRgns nameMap [] cMap lpSet
          eMap1 = nmInsert u (reverse tgtsRev) eMap
      in buildCallGraph (S u) rest nameMap eMap1 cMap1 lpSet1
      where
        scanCallNodes : List UOpNode -> NatSet -> StrMap Nat ->
                        List Nat -> NatMap Nat -> NatSet ->
                        (List Nat, NatMap Nat, NatSet)
        scanCallNodes [] _ _ ts cm lps = (ts, cm, lps)
        scanCallNodes (nd :: ns) lRgns nMap ts cm lps =
          if isCallNode nd then
            case nd.arg of
              ArgCall _ nm =>
                case smLookup nm nMap of
                  Just ci =>
                    let lps1 = if nsMember nd.home lRgns then nsInsert ci lps else lps
                    in scanCallNodes ns lRgns nMap (ci :: ts) (nmAdd ci 1 cm) lps1
                  Nothing => scanCallNodes ns lRgns nMap ts cm lps
              _ => scanCallNodes ns lRgns nMap ts cm lps
          else scanCallNodes ns lRgns nMap ts cm lps

    collectSeeds : Nat -> Nat -> NatSet -> NatMap Nat -> NatSet -> List Nat -> List Nat
    collectSeeds _ Z _ _ _ acc = acc
    collectSeeds u (S rem) inCyc cSites inLp acc =
      if nsMember u inCyc || fromMaybe 0 (nmLookup u cSites) >= 2 || nsMember u inLp
        then collectSeeds (S u) rem inCyc cSites inLp (u :: acc)
        else collectSeeds (S u) rem inCyc cSites inLp acc

    closeForward : Nat -> NatMap (List Nat) -> List Nat -> NatSet
    closeForward n edges init = go (S (n * 4 + 16)) init (nsFromList init)
      where
        pushUnvis : List Nat -> List Nat -> NatSet -> (List Nat, NatSet)
        pushUnvis [] stk vis = (stk, vis)
        pushUnvis (v :: vs) stk vis =
          if nsMember v vis then pushUnvis vs stk vis
          else pushUnvis vs (v :: stk) (nsInsert v vis)

        go : Nat -> List Nat -> NatSet -> NatSet
        go _ [] vis = vis
        go Z _ vis = vis
        go (S fuel) (u :: stk) vis =
          let nbrs = fromMaybe [] (nmLookup u edges)
              (stk1, vis1) = pushUnvis nbrs stk vis
          in go fuel stk1 vis1

    alreadyMemoized : FnGraph -> Bool
    alreadyMemoized fg =
      case lookupRegion fg.root fg.regions of
        Just rr =>
          case rr.stmts of
            [s0, s1] =>
              case (lookupNode s0 fg.nodes, lookupNode s1 fg.nodes) of
                (Just n0, Just n1) =>
                  case (n0.op, n0.arg, n1.op) of
                    (OpMemoDelay, ArgMemoDelay True _, OpMemoForce) => True
                    _ => False
                _ => False
            _ => False
        Nothing => False

    cafBodyOk : FnGraph -> Bool
    cafBodyOk fg =
      let bad = any (\nd =>
                  (nd.flags .&. nfGpuKernelBit) /= 0 ||
                  (isBlockOp nd.op && nd.op /= OpMemoDelay && nd.op /= OpLoop) ||
                  nd.op == OpLoad || nd.op == OpStore || nd.op == OpExchange ||
                  nd.op == OpSwap || nd.op == OpBarrier) fg.nodes
          work = any (\nd =>
                  nd.op == OpCall || nd.op == OpTailCall || nd.op == OpLoop ||
                  nd.op == OpStrConcat || nd.op == OpExtCall) fg.nodes
      in not bad && work

    syntacticCafOk : Nat -> FnGraph -> NatSet -> NatSet -> List Ty ->
                     NatMap (List (List Ty)) -> Nat -> Bool
    syntacticCafOk fi fg inCycle mayMulti uniqTys sumMap sumBound =
      null fg.params && fg.fnName /= mod.entryName && fg.retTy /= TUnit
      && not (null fg.regions) && not (nsMember fi inCycle) && nsMember fi mayMulti
      && not (alreadyMemoized fg)
      && cafBodyOk fg
      && isPureCafRetTy sumMap sumBound fg.retTy
      && not (elem fg.retTy uniqTys)

    anyEligible : Nat -> List FnGraph -> NatSet -> NatSet -> List Ty ->
                  NatMap (List (List Ty)) -> Nat -> Bool
    anyEligible _ [] _ _ _ _ _ = False
    anyEligible fi (fg :: rest) inCycle mayMulti uniqTys sumMap sumBound =
      syntacticCafOk fi fg inCycle mayMulti uniqTys sumMap sumBound
      || anyEligible (S fi) rest inCycle mayMulti uniqTys sumMap sumBound

    -- Exact local non-call IO/EXIT/WAIT check matching `UOp.Props.nodeLocalEffects`.
    fnHasLocalImpure : FnGraph -> Bool
    fnHasLocalImpure fg = go fg.nodes
      where
        go : List UOpNode -> Bool
        go [] = False
        go (nd :: rest) =
          let imp = case nd.op of
                      OpWait     => True
                      OpApply    => True
                      OpDrop     => hasEffectfulDrop tenv nd.ty
                      OpCall     => case nd.arg of ArgCall _ _ => False; _ => True
                      OpTailCall => case nd.arg of ArgCall _ _ => False; _ => True
                      OpExtCall  =>
                        case nd.arg of
                          ArgExtSym sid nm =>
                            case resolveBuiltinSym sid nm of
                              Just bs =>
                                let e = (builtinExtSym bs).effects
                                in e.io || e.exit || e.wait
                              Nothing => True
                          _ => True
                      _ => False
          in imp || go rest

    buildLocalEffs : Nat -> List FnGraph -> NatMap Bool -> NatMap Bool
    buildLocalEffs _ [] acc = acc
    buildLocalEffs i (fg :: rest) acc =
      buildLocalEffs (S i) rest (nmInsert i (fnHasLocalImpure fg) acc)

    -- Since effect join is associative/commutative/idempotent OR, a function has
    -- IO|EXIT|WAIT iff any node reachable from it in the call graph does.
    reachesImpure : Nat -> NatMap (List Nat) -> NatMap Bool -> Nat -> Bool
    reachesImpure nFns edges localImp start = go (S (nFns * 4 + 16)) [start] nsEmpty
      where
        go : Nat -> List Nat -> NatSet -> Bool
        go _ [] _ = False
        go Z _ _ = True
        go (S fuel) (u :: stk) vis =
          if nsMember u vis then go fuel stk vis
          else if fromMaybe True (nmLookup u localImp) then True
          else
            let nbrs = fromMaybe [] (nmLookup u edges)
            in go fuel (nbrs ++ stk) (nsInsert u vis)

    wrapCaf : FnGraph -> FnGraph
    wrapCaf fg0 =
      let fg1     = normalizeDenseIds fg0
          oldRoot = fg1.root
          sub     = collectSubtreeRegions True fg1 oldRoot
          fg2     = foldl (\g, r =>
                      case lookupRegion r g.regions >>= (\rn => lookupNode rn.term g.nodes) of
                        Just tn =>
                          if tn.op == OpTailCall && isCallNode tn
                            then demoteTailCall tn.nodeId r g.retTy OpReturn ArgNone g
                            else g
                        Nothing => g) fg1 sub
          newRoot = length fg2.regions
          mId     = length fg2.nodes
          fId     = S mId
          rId     = S fId
          mNd     = MkUOpNode mId OpMemoDelay 0 (TMemo fg2.retTy) newRoot [] (ArgMemoDelay True oldRoot)
          fNd     = MkUOpNode fId OpMemoForce 0 fg2.retTy newRoot [mId] (ArgMemoForce MemoShared (MkLoc "" 0 0))
          rNd     = MkUOpNode rId OpReturn 0 TUnit newRoot [fId] ArgNone
          rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [mId, fId] rId
          rgs'    = map (\rn => if rn.rgnId == oldRoot
                                  then { kind := RgnMemo, parent := Just newRoot } rn
                                  else rn) fg2.regions ++ [rootRgn]
      in { root := newRoot, nodes := fg2.nodes ++ [mNd, fNd, rNd], regions := rgs' } fg2

    transformFns : Nat -> List FnGraph -> Nat -> NatMap (List Nat) -> NatMap Bool ->
                   NatSet -> NatSet -> List Ty -> NatMap (List (List Ty)) -> Nat -> (List FnGraph, Nat)
    transformFns _ [] _ _ _ _ _ _ _ _ = ([], 0)
    transformFns fi (fg :: rest) nFns edges localImp inCycle mayMulti uniqTys sumMap sumBound =
      let canCaf = syntacticCafOk fi fg inCycle mayMulti uniqTys sumMap sumBound
                   && not (reachesImpure nFns edges localImp fi)
                   && not (hasEffectfulDrop tenv fg.retTy)
          fg' = if canCaf then wrapCaf fg else fg
          d   = the Nat (if canCaf then 1 else 0)
          (rs, cnt) = transformFns (S fi) rest nFns edges localImp inCycle mayMulti uniqTys sumMap sumBound
      in (fg' :: rs, d + cnt)

-- 5. Module-wide indexed inliner, peeler, dispatch fuser, and ctor specializer

record InlineEnv where
  constructor MkInlineEnv
  entryName  : String
  sums       : List (Nat, List (List Ty))
  sumMap     : NatMap (List (List Ty))
  fns        : NatMap FnGraph
  fnCount    : Nat
  fnByName   : StrMap Nat
  dead       : NatSet
  callCount  : NatMap Nat
  infos      : NatMap FnInlineInfo
  peelCounts : NatMap (NatMap Nat)
  fusedCache : NatMap (NatMap (Nat, String))
  specCache  : NatMap (NatMap (NatMap (NatMap (Nat, String))))
  totalSpecs : Nat
  stats      : InlineStats
  anyModFns  : Bool

getPeelCount : Nat -> Nat -> NatMap (NatMap Nat) -> Nat
getPeelCount callerIdx ci mp =
  case nmLookup callerIdx mp of
    Nothing  => 0
    Just sub => fromMaybe 0 (nmLookup ci sub)

incPeelCount : Nat -> Nat -> NatMap (NatMap Nat) -> NatMap (NatMap Nat)
incPeelCount callerIdx ci mp =
  let sub = fromMaybe nmEmpty (nmLookup callerIdx mp)
  in nmInsert callerIdx (nmAdd ci 1 sub) mp

lookupFused : Nat -> Nat -> NatMap (NatMap (Nat, String)) -> Maybe (Nat, String)
lookupFused a b mp = nmLookup a mp >>= nmLookup b

insertFused : Nat -> Nat -> (Nat, String) -> NatMap (NatMap (Nat, String)) -> NatMap (NatMap (Nat, String))
insertFused a b v mp =
  let sub = fromMaybe nmEmpty (nmLookup a mp)
  in nmInsert a (nmInsert b v sub) mp

lookupSpec : Nat -> Nat -> Nat -> Nat ->
             NatMap (NatMap (NatMap (NatMap (Nat, String)))) -> Maybe (Nat, String)
lookupSpec f k s c mp = nmLookup f mp >>= nmLookup k >>= nmLookup s >>= nmLookup c

insertSpec : Nat -> Nat -> Nat -> Nat -> (Nat, String) ->
             NatMap (NatMap (NatMap (NatMap (Nat, String)))) ->
             NatMap (NatMap (NatMap (NatMap (Nat, String))))
insertSpec f k s c v mp =
  let m1 = fromMaybe nmEmpty (nmLookup f mp)
      m2 = fromMaybe nmEmpty (nmLookup k m1)
      m3 = fromMaybe nmEmpty (nmLookup s m2)
  in nmInsert f (nmInsert k (nmInsert s (nmInsert c v m3) m2) m1) mp

countFnCallsToMap : StrMap Nat -> List UOpNode -> NatMap Nat -> NatMap Nat
countFnCallsToMap _ [] acc = acc
countFnCallsToMap fnByName (nd :: rest) acc =
  if isCallNode nd then
    case nd.arg of
      ArgCall _ nm =>
        case smLookup nm fnByName of
          Just ci => countFnCallsToMap fnByName rest (nmAdd ci 1 acc)
          Nothing => countFnCallsToMap fnByName rest acc
      _ => countFnCallsToMap fnByName rest acc
  else countFnCallsToMap fnByName rest acc

subFnCallsFromMap : StrMap Nat -> List UOpNode -> NatMap Nat -> NatMap Nat
subFnCallsFromMap _ [] acc = acc
subFnCallsFromMap fnByName (nd :: rest) acc =
  if isCallNode nd then
    case nd.arg of
      ArgCall _ nm =>
        case smLookup nm fnByName of
          Just ci => subFnCallsFromMap fnByName rest (nmSub ci 1 acc)
          Nothing => subFnCallsFromMap fnByName rest acc
      _ => subFnCallsFromMap fnByName rest acc
  else subFnCallsFromMap fnByName rest acc

buildInitialEnv : UIRModule -> Nat -> InlineEnv
buildInitialEnv mod j0 =
  let sumMap   = buildSumCtorsMap mod.sums
      (fnsMap, fnCnt, nameMap, infoMap) = indexAll 0 mod.fns nmEmpty smEmpty nmEmpty
      cMap0    = case smLookup mod.entryName nameMap of
                   Just ei => nmInsert ei (the Nat 2) nmEmpty
                   Nothing => nmEmpty
      cMap     = foldl (\acc, fg => countFnCallsToMap nameMap fg.nodes acc) cMap0 mod.fns
  in MkInlineEnv mod.entryName mod.sums sumMap fnsMap fnCnt nameMap nsEmpty cMap infoMap
                 nmEmpty nmEmpty nmEmpty 0 ({ joinsSimplified := j0 } emptyInlineStats) False
  where
    indexAll : Nat -> List FnGraph -> NatMap FnGraph -> StrMap Nat -> NatMap FnInlineInfo ->
               (NatMap FnGraph, Nat, StrMap Nat, NatMap FnInlineInfo)
    indexAll i [] fm nm im = (fm, i, nm, im)
    indexAll i (fg :: rest) fm nm im =
      indexAll (S i) rest (nmInsert i fg fm) (smInsert fg.fnName i nm) (nmInsert i (classifyFn fg) im)

cleanupAfterInline : TypeEnv -> NatMap (List (List Ty)) -> FnGraph -> (FnGraph, Nat, Nat)
cleanupAfterInline tenv sumMap fg =
  let (g1, mCnt) = inlineNonEscapingMemos fg
      g1b        = Builtin.fst (ifConvertPureSwitches g1)
      (g2, j1)   = simplifyJoins g1b
      g3         = Builtin.fst (foldLocalConFieldsWithMap sumMap g2)
      g4         = Builtin.fst (foldConstSwitches g3)
      g4b        = Builtin.fst (ifConvertPureSwitches g4)
      (g5, j2)   = simplifyJoins g4b
      g6         = Builtin.fst (collapseBoolSwitches g5)
  in (conservativeDce tenv g6, mCnt, j1 + j2)

fastRootRegion : FnGraph -> Maybe RegionNode
fastRootRegion f =
  case f.regions of
    []        => Nothing
    (r0 :: _) => if r0.rgnId == f.root then Just r0 else lookupRegion f.root f.regions

findCalleeTarget : InlineEnv -> Nat -> UOpNode -> Op -> Ty -> Maybe (Nat, FnGraph)
findCalleeTarget env callerIdx nd expectOp expRet =
  if nd.op /= expectOp then Nothing
  else case nd.arg of
         ArgCall _ nm =>
           case smLookup nm env.fnByName of
             Nothing => Nothing
             Just ci =>
               if ci == callerIdx || nsMember ci env.dead then Nothing
               else case nmLookup ci env.fns of
                      Nothing => Nothing
                      Just f  =>
                        case fastRootRegion f of
                          Just rr =>
                            if f.retTy == expRet && length rr.params == length nd.src
                              then Just (ci, f)
                              else Nothing
                          Nothing => Nothing
         _ => Nothing

-- Caller-level inlining/peeling pass (cleans up & re-classifies ONCE per changed caller!)
runInlinePeelEnv : TypeEnv -> Nat -> InlineEnv -> InlineEnv
runInlinePeelEnv tenv maxRounds env0 =
  if env0.fnCount < 2 then env0
  else rounds maxRounds env0
  where
    retireOrDec : InlineEnv -> Nat -> Bool -> List UOpNode -> InlineEnv
    retireOrDec env ci dropFn addedNodes =
      if dropFn then
        let fns1 = case nmLookup ci env.fns of
                     Just cf => nmInsert ci ({ nodes := [], regions := [] } cf) env.fns
                     Nothing => env.fns
        in { fns       := fns1
           , dead      := nsInsert ci env.dead
           , callCount := nmInsert ci 0 env.callCount
           , infos     := nmInsert ci emptyInlineInfo env.infos
           , anyModFns := True
           } env
      else
        let cc1 = nmSub ci 1 env.callCount
            cc2 = countFnCallsToMap env.fnByName addedNodes cc1
        in { callCount := cc2 } env

    tryPeelAt : InlineEnv -> Nat -> FnGraph -> Nat -> NatMap UOpNode -> NatMap RegionNode ->
                RegionId -> Nat -> UOpId -> Nat -> FnGraph -> Bool ->
                Maybe (FnGraph, InlineEnv, Bool)
    tryPeelAt env callerIdx caller rLim cNM cRM curR si siteId ci callee isCall =
      if getPeelCount callerIdx ci env.peelCounts >= 8 then Nothing
      else case nmLookup siteId cNM of
             Nothing => Nothing
             Just sNd =>
               let inf = fromMaybe emptyInlineInfo (nmLookup ci env.infos)
               in case inf.switchParamIdx of
                    Nothing => Nothing
                    Just swIdx =>
                      case nthList swIdx sNd.src >>= findKnownConM rLim cNM cRM curR of
                        Nothing => Nothing
                        Just (sid, cid, flds) =>
                          case lookupRegion callee.root callee.regions >>= (\r => lookupNode r.term callee.nodes) of
                            Nothing => Nothing
                            Just swTerm =>
                              let armR = switchArmFor swTerm (cast cid)
                              in case canPeelArm callee armR swIdx sid cid flds isCall False of
                                   Nothing => Nothing
                                   Just fSubst =>
                                     let baseLen = length caller.nodes
                                         multiArm = isCall && length (collectSubtreeRegions False callee armR) > 1
                                         caller' =
                                           if multiArm
                                             then spliceCallWithJoin caller callee curR si sNd.src armR fSubst
                                             else spliceSubgraph caller callee curR armR sNd.src fSubst isCall si True
                                         added = drop baseLen caller'.nodes
                                         env1 = retireOrDec env ci False added
                                         env2 = { peelCounts := incPeelCount callerIdx ci env1.peelCounts
                                                , stats      := { armsPeeled $= S } env1.stats } env1
                                     in Just (caller', env2, multiArm)

    -- Process one caller function across all its regions, building cNM/cRM ONCE
    -- and only rebuilding on an actual splice, then clean up ONCE if changed.
    processCaller : Nat -> InlineEnv -> (InlineEnv, Bool)
    processCaller callerIdx env =
      if nsMember callerIdx env.dead then (env, False)
      else case nmLookup callerIdx env.fns of
             Nothing => (env, False)
             Just caller0 =>
               if not (any isCallNode caller0.nodes) then (env, False)
               else
                 let cNM0  = buildNodeMap caller0
                     cRM0  = buildRgnMap caller0
                     rLim0 = S (length caller0.regions)
                     rFuel = S (length caller0.regions * 4 + 64)
                     (caller1, env1, changed) = stepRegions rFuel 0 caller0 rLim0 cNM0 cRM0 env False
                 in if not changed then (env1, False)
                    else
                      let ccBefore = subFnCallsFromMap env1.fnByName caller1.nodes env1.callCount
                          (cleanC, mCnt, jCnt) = cleanupAfterInline tenv env1.sumMap caller1
                          ccAfter  = countFnCallsToMap env1.fnByName cleanC.nodes ccBefore
                          env2 = { fns       := nmInsert callerIdx cleanC env1.fns
                                 , callCount := ccAfter
                                 , infos     := nmInsert callerIdx (classifyFn cleanC) env1.infos
                                 , stats     := { memosInlined $= (+ mCnt), joinsSimplified $= (+ jCnt) } env1.stats
                                 } env1
                      in (env2, True)
      where
        tryStmtsFrom : RegionId -> Nat -> List UOpId -> FnGraph ->
                       Nat -> NatMap UOpNode -> NatMap RegionNode -> InlineEnv ->
                       Maybe (FnGraph, InlineEnv, Bool, Nat)
        tryStmtsFrom _ _ [] _ _ _ _ _ = Nothing
        tryStmtsFrom curR si (sid :: rest) caller rLim cNM cRM curEnv =
          case nmLookup sid cNM of
            Nothing => tryStmtsFrom curR (S si) rest caller rLim cNM cRM curEnv
            Just sNd =>
              if sNd.op /= OpCall then tryStmtsFrom curR (S si) rest caller rLim cNM cRM curEnv
              else case findCalleeTarget curEnv callerIdx sNd OpCall sNd.ty of
                Nothing => tryStmtsFrom curR (S si) rest caller rLim cNM cRM curEnv
                Just (ci, callee) =>
                  let inf  = fromMaybe emptyInlineInfo (nmLookup ci curEnv.infos)
                      cnt  = fromMaybe 0 (nmLookup ci curEnv.callCount)
                      rSts = maybe 0 (\r => length r.stmts) (fastRootRegion callee)
                      s1   = cnt == 1 && inf.isSingleUse1Rgn
                      t1   = inf.isLeafTiny1Rgn && (rSts <= 16 || cnt <= 16)
                      sSw  = cnt == 1 && inf.isSingleUseSwitch
                      tSw  = inf.isLeafTinySwitch && inf.hasExitVal
                             && (inf.hasMemoForce || cnt <= 16 || length callee.nodes <= 32)
                  in if s1 || t1 || inf.isTinyDelay then
                       let baseLen = length caller.nodes
                           caller' = spliceSubgraph caller callee curR callee.root sNd.src [] True si True
                           added   = drop baseLen caller'.nodes
                           env1    = retireOrDec curEnv ci s1 added
                           env2    = { stats := { callsInlined $= S } env1.stats } env1
                       in Just (caller', env2, False, si)
                     else if sSw || tSw then
                       let baseLen = length caller.nodes
                           caller' = spliceCallWithJoin caller callee curR si sNd.src callee.root []
                           added   = drop baseLen caller'.nodes
                           env1    = retireOrDec curEnv ci sSw added
                           env2    = { stats := { callsInlined $= S } env1.stats } env1
                       in Just (caller', env2, True, si)
                     else case tryPeelAt curEnv callerIdx caller rLim cNM cRM curR si sid ci callee True of
                            Just (caller', env', usedJoin) => Just (caller', env', usedJoin, si)
                            Nothing => tryStmtsFrom curR (S si) rest caller rLim cNM cRM curEnv

        stepOneRgn : Nat -> RegionId -> Nat -> FnGraph ->
                     Nat -> NatMap UOpNode -> NatMap RegionNode -> InlineEnv -> Bool ->
                     (FnGraph, Nat, NatMap UOpNode, NatMap RegionNode, InlineEnv, Bool)
        stepOneRgn Z _ _ caller rLim cNM cRM curEnv ch = (caller, rLim, cNM, cRM, curEnv, ch)
        stepOneRgn (S fuel) curR startSi caller rLim cNM cRM curEnv ch =
          case nmLookup curR cRM of
            Nothing => (caller, rLim, cNM, cRM, curEnv, ch)
            Just rn =>
              let stmtsFrom = if startSi == 0 then rn.stmts else drop startSi rn.stmts
              in case tryStmtsFrom curR startSi stmtsFrom caller rLim cNM cRM curEnv of
                   Just (caller', env', usedJoin, nextSi) =>
                     let cNM'  = buildNodeMap caller'
                         cRM'  = buildRgnMap caller'
                         rLim' = S (length caller'.regions)
                     in if usedJoin
                          then stepOneRgn fuel curR (length rn.stmts) caller' rLim' cNM' cRM' env' True
                          else stepOneRgn fuel curR nextSi caller' rLim' cNM' cRM' env' True
                   Nothing =>
                     case nmLookup rn.term cNM of
                       Nothing => (caller, rLim, cNM, cRM, curEnv, ch)
                       Just tNd =>
                         if tNd.op /= OpTailCall then (caller, rLim, cNM, cRM, curEnv, ch)
                         else case findCalleeTarget curEnv callerIdx tNd OpTailCall caller.retTy of
                           Nothing => (caller, rLim, cNM, cRM, curEnv, ch)
                           Just (ci, callee) =>
                             let inf = fromMaybe emptyInlineInfo (nmLookup ci curEnv.infos)
                                 cnt = fromMaybe 0 (nmLookup ci curEnv.callCount)
                                 singleU = cnt == 1 && not inf.hasSingleUseBlock
                             in if singleU || inf.isLeafTiny1Rgn || inf.isLeafTinySwitch || inf.isTinyLam1Rgn then
                                  let baseLen = length caller.nodes
                                      oldStLen = length rn.stmts
                                      caller' = spliceSubgraph caller callee curR callee.root tNd.src [] False 0 True
                                      added   = drop baseLen caller'.nodes
                                      env1    = retireOrDec curEnv ci singleU added
                                      env2    = { stats := { tailCallsInlined $= S } env1.stats } env1
                                      cNM'    = buildNodeMap caller'
                                      cRM'    = buildRgnMap caller'
                                      rLim'   = S (length caller'.regions)
                                  in stepOneRgn fuel curR oldStLen caller' rLim' cNM' cRM' env2 True
                                else case tryPeelAt curEnv callerIdx caller rLim cNM cRM curR 0 rn.term ci callee False of
                                       Just (caller', env', _) =>
                                         let cNM'  = buildNodeMap caller'
                                             cRM'  = buildRgnMap caller'
                                             rLim' = S (length caller'.regions)
                                         in stepOneRgn fuel curR (length rn.stmts) caller' rLim' cNM' cRM' env' True
                                       Nothing => (caller, rLim, cNM, cRM, curEnv, ch)

        stepRegions : Nat -> Nat -> FnGraph ->
                      Nat -> NatMap UOpNode -> NatMap RegionNode -> InlineEnv -> Bool ->
                      (FnGraph, InlineEnv, Bool)
        stepRegions Z _ caller _ _ _ curEnv ch = (caller, curEnv, ch)
        stepRegions (S fuel) ri caller rLim cNM cRM curEnv ch =
          if ri >= length caller.regions then (caller, curEnv, ch)
          else
            let (caller1, rLim1, cNM1, cRM1, env1, ch1) = stepOneRgn 64 ri 0 caller rLim cNM cRM curEnv ch
            in stepRegions fuel (S ri) caller1 rLim1 cNM1 cRM1 env1 ch1

    sweepCallers : Nat -> Nat -> InlineEnv -> Bool -> (InlineEnv, Bool)
    sweepCallers _ Z env anyP = (env, anyP)
    sweepCallers i (S rem) env anyP =
      let (env1, ch) = processCaller i env
      in sweepCallers (S i) rem env1 (anyP || ch)

    rounds : Nat -> InlineEnv -> InlineEnv
    rounds Z env = env
    rounds (S r) env =
      let (env1, anyP) = sweepCallers 0 env.fnCount env False
      in if anyP then rounds r env1 else env1

-- Chained Con-dispatch fusion pass (single-pass per caller, fast-exit if 0 ConDispatch fns)
runFuseDispatchesEnv : InlineEnv -> InlineEnv
runFuseDispatchesEnv env0 =
  if not (anyHasConDispatch (nmToList env0.infos)) then env0
  else go 8 0 env0
  where
    anyHasConDispatch : List (Nat, FnInlineInfo) -> Bool
    anyHasConDispatch [] = False
    anyHasConDispatch ((_, inf) :: rest) = inf.isConDispatch || anyHasConDispatch rest

    buildUseCountMap : List UOpNode -> NatMap Nat
    buildUseCountMap nds = goN nds nmEmpty
      where
        addS : List UOpId -> NatMap Nat -> NatMap Nat
        addS [] acc = acc
        addS (u :: us) acc = addS us (nmAdd u 1 acc)

        goN : List UOpNode -> NatMap Nat -> NatMap Nat
        goN [] acc = acc
        goN (nd :: rest) acc = goN rest (addS nd.src acc)

    fuseInCaller : Nat -> InlineEnv -> (InlineEnv, Bool)
    fuseInCaller callerIdx env =
      if nsMember callerIdx env.dead then (env, False)
      else case nmLookup callerIdx env.fns of
             Nothing => (env, False)
             Just caller =>
               if not (any isCallNode caller.nodes) then (env, False)
               else
                 let cNM   = buildNodeMap caller
                     uses  = buildUseCountMap caller.nodes
                     (caller', env', anyF) = scanRgns caller.regions caller cNM uses env False
                 in if not anyF then (env', False)
                    else
                      let env1 = { fns   := nmInsert callerIdx caller' env'.fns
                                 , infos := nmInsert callerIdx (classifyFn caller') env'.infos } env'
                      in (env1, True)
      where
        findSecondCall : NatMap UOpNode -> RegionNode -> UOpId -> List UOpId -> Maybe (UOpId, UOpNode)
        findSecondCall cNM rn s1 rest =
          case findInStmts rest of
            Just res => Just res
            Nothing  =>
              case nmLookup rn.term cNM of
                Just tn => if tn.op == OpTailCall && head' tn.src == Just s1 then Just (rn.term, tn) else Nothing
                Nothing => Nothing
          where
            findInStmts : List UOpId -> Maybe (UOpId, UOpNode)
            findInStmts [] = Nothing
            findInStmts (u :: us) =
              case nmLookup u cNM of
                Just nu => if nu.op == OpCall && head' nu.src == Just s1 then Just (u, nu) else findInStmts us
                Nothing => findInStmts us

        scanStmts : RegionNode -> List UOpId -> List UOpId -> FnGraph -> NatMap UOpNode ->
                    NatMap Nat -> InlineEnv -> Bool ->
                    (List UOpId, FnGraph, NatMap UOpNode, InlineEnv, Bool)
        scanStmts _ [] keptRev clr cNM _ curEnv ch = (reverse keptRev, clr, cNM, curEnv, ch)
        scanStmts rn (s1 :: rest) keptRev clr cNM uses curEnv ch =
          case nmLookup s1 cNM of
            Nothing => scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
            Just n1 =>
              if fromMaybe 0 (nmLookup s1 uses) /= 1 || n1.op /= OpCall then
                scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
              else case n1.arg of
                     ArgCall _ nmA =>
                       case smLookup nmA curEnv.fnByName of
                         Nothing => scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
                         Just calAIdx =>
                           if nsMember calAIdx curEnv.dead || not (maybe False (.isConDispatch) (nmLookup calAIdx curEnv.infos)) then
                             scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
                           else case findSecondCall cNM rn s1 rest of
                                  Nothing => scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
                                  Just (s2, n2) =>
                                    case n2.arg of
                                      ArgCall _ nmB =>
                                        case smLookup nmB curEnv.fnByName of
                                          Nothing => scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
                                          Just calBIdx =>
                                            if nsMember calBIdx curEnv.dead
                                               || (maybe Nothing (.switchParamIdx) (nmLookup calBIdx curEnv.infos)) /= Just 0 then
                                              scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
                                            else case (nmLookup calAIdx curEnv.fns, nmLookup calBIdx curEnv.fns) of
                                                   (Just fA, Just fB) =>
                                                     if length fA.params /= length n1.src || length fB.params /= length n2.src then
                                                       scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
                                                     else
                                                       let mFused : Maybe (Nat, String, InlineEnv)
                                                           mFused =
                                                             case lookupFused calAIdx calBIdx curEnv.fusedCache of
                                                               Just (fIdx, fNm) => Just (fIdx, fNm, curEnv)
                                                               Nothing =>
                                                                 let fNm  = "__idris_fused_" ++ show calAIdx ++ "_" ++ show calBIdx
                                                                     fIdx = curEnv.fnCount
                                                                 in case buildFusedDispatch fA fB fNm of
                                                                      Nothing => Nothing
                                                                      Just fusedFg =>
                                                                        let cc1 = countFnCallsToMap curEnv.fnByName fusedFg.nodes curEnv.callCount
                                                                            env1 = { fns        := nmInsert fIdx fusedFg curEnv.fns
                                                                                   , fnCount    := S fIdx
                                                                                   , fnByName   := smInsert fNm fIdx curEnv.fnByName
                                                                                   , infos      := nmInsert fIdx (classifyFn fusedFg) curEnv.infos
                                                                                   , callCount  := cc1
                                                                                   , fusedCache := insertFused calAIdx calBIdx (fIdx, fNm) curEnv.fusedCache
                                                                                   , anyModFns  := True
                                                                                   } curEnv
                                                                        in Just (fIdx, fNm, env1)
                                                       in case mFused of
                                                            Nothing => scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
                                                            Just (fIdx, fNm, env1) =>
                                                              let newSrc = n1.src ++ drop 1 n2.src
                                                                  n2'    = { src := newSrc, arg := ArgCall fIdx fNm } n2
                                                                  k1     = MkUOpNode s1 OpConst 0 TUnit rn.rgnId [] (ArgConst CUnit)
                                                                  cNM'   = nmInsert s1 k1 (nmInsert s2 n2' cNM)
                                                                  cc'    = nmAdd fIdx 1 (nmSub calBIdx 1 (nmSub calAIdx 1 env1.callCount))
                                                                  env2   = { callCount := cc'
                                                                           , stats     := { dispatchesFused $= S } env1.stats } env1
                                                              in scanStmts rn rest keptRev clr cNM' uses env2 True
                                                   _ => scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
                                      _ => scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch
                     _ => scanStmts rn rest (s1 :: keptRev) clr cNM uses curEnv ch

        scanRgns : List RegionNode -> FnGraph -> NatMap UOpNode -> NatMap Nat ->
                   InlineEnv -> Bool -> (FnGraph, InlineEnv, Bool)
        scanRgns rns clr cNM uses curEnv ch = goR rns [] cNM curEnv ch
          where
            goR : List RegionNode -> List RegionNode -> NatMap UOpNode -> InlineEnv -> Bool ->
                  (FnGraph, InlineEnv, Bool)
            goR [] rnsRev nm1 e1 c1 =
              if not c1 then (clr, e1, False)
              else
                let nds' = map (\nd => fromMaybe nd (nmLookup nd.nodeId nm1)) clr.nodes
                in ({ nodes := nds', regions := reverse rnsRev } clr, e1, True)
            goR (rn :: rest) rnsRev nm1 e1 c1 =
              let (st', _, nm2, e2, c2) = scanStmts rn rn.stmts [] clr nm1 uses e1 False
                  rn' = if c2 then { stmts := st' } rn else rn
              in goR rest (rn' :: rnsRev) nm2 e2 (c1 || c2)

    sweepRange : Nat -> Nat -> InlineEnv -> InlineEnv
    sweepRange _ Z env = env
    sweepRange i (S rem) env =
      let (env1, _) = fuseInCaller i env
      in sweepRange (S i) rem env1

    go : Nat -> Nat -> InlineEnv -> InlineEnv
    go Z _ env = env
    go (S fuel) scanFrom env =
      let base = env.fnCount
      in if scanFrom >= base then env
         else
           let env1 = sweepRange scanFrom (minus base scanFrom) env
           in if env1.fnCount == base then env1
              else go fuel base env1

-- Invariant known-constructor specialization (up to 8 rounds, single-pass per caller, DCE only changed callers)
runSpecializeCtorsEnv : TypeEnv -> InlineEnv -> InlineEnv
runSpecializeCtorsEnv tenv env0 = rounds 8 env0
  where
    checkSpecUseful : InlineEnv -> FnGraph -> Nat -> UOpId -> Nat -> Nat -> Nat -> Bool
    checkSpecUseful env cal k pk sid cid nFlds =
      let hasSelf = any (\nd => isCallNode nd && (case nd.arg of ArgCall _ nm => nm == cal.fnName; _ => False)) cal.nodes
      in if not hasSelf && length cal.nodes > 128 then False
         else go cal.nodes hasSelf False nmEmpty
      where
        go : List UOpNode -> Bool -> Bool -> NatMap Nat -> Bool
        go [] _ useful _ = useful
        go (nd :: rest) hasSelf useful tgtCnt =
          if nd.op == OpFrameOp || nd.op == OpLambda || nd.op == OpApply then False
          else if isCallNode nd && (case nd.arg of ArgCall _ nm => nm == cal.fnName; _ => False) then
            if length nd.src /= length cal.params || nthList k nd.src /= Just pk
               || length (filter (== pk) nd.src) /= 1
              then False
              else go rest hasSelf useful tgtCnt
          else if not (elem pk nd.src) then go rest hasSelf useful tgtCnt
          else case (nd.op, nd.arg, nd.src) of
                 (OpTag, _, [_]) => go rest hasSelf True tgtCnt
                 (OpField, ArgField asid acid afi, [_]) =>
                   if asid == sid then go rest hasSelf (useful || (acid == cid && afi < nFlds)) tgtCnt
                   else if nFlds == 0 then go rest hasSelf useful tgtCnt else False
                 _ =>
                   if isCallNode nd && length (filter (== pk) nd.src) == 1 then
                     case nd.arg of
                       ArgCall _ nm =>
                         case smLookup nm env.fnByName of
                           Just ti =>
                             if nsMember ti env.dead then
                               if nFlds == 0 then go rest hasSelf useful tgtCnt else False
                             else case (nmLookup ti env.fns, nmLookup ti env.infos) of
                               (Just tcal, Just tinf) =>
                                 case tinf.switchParamIdx of
                                   Just tsw =>
                                     if nthList tsw nd.src == Just pk then
                                       if nFlds == 0 then go rest hasSelf True tgtCnt
                                       else case lookupRegion tcal.root tcal.regions >>= (\r => lookupNode r.term tcal.nodes) of
                                              Just swT =>
                                                let armR = switchArmFor swT (cast cid)
                                                    dummy = replicate nFlds 0
                                                    tcNext = S (fromMaybe 0 (nmLookup ti tgtCnt))
                                                in if tcNext <= 8 then
                                                     case canPeelArm tcal armR tsw sid cid dummy (nd.op == OpCall) True of
                                                       Just _  => go rest hasSelf True (nmInsert ti tcNext tgtCnt)
                                                       Nothing => False
                                                   else False
                                              Nothing => False
                                     else if nFlds == 0 then go rest hasSelf useful tgtCnt else False
                                   Nothing =>
                                     if not hasSelf && length tcal.nodes <= 144 && length tcal.regions <= 16
                                        && not tinf.hasSingleUseBlock
                                       then go rest hasSelf True tgtCnt
                                       else if nFlds == 0 then go rest hasSelf useful tgtCnt else False
                               _ => if nFlds == 0 then go rest hasSelf useful tgtCnt else False
                           Nothing => if nFlds == 0 then go rest hasSelf useful tgtCnt else False
                       _ => if nFlds == 0 then go rest hasSelf useful tgtCnt else False
                   else if nFlds == 0 then go rest hasSelf useful tgtCnt else False

    trySiteInCaller : Nat -> Nat -> NatMap UOpNode -> NatMap RegionNode ->
                      RegionId -> UOpId -> InlineEnv ->
                      Maybe (UOpNode, InlineEnv)
    trySiteInCaller callerIdx rLim cNM cRM curR siteId env =
      case nmLookup siteId cNM of
        Nothing => Nothing
        Just sNd =>
          if not (isCallNode sNd) then Nothing
          else case sNd.arg of
                 ArgCall _ nm =>
                   case smLookup nm env.fnByName of
                     Nothing => Nothing
                     Just calleeIdx =>
                       if calleeIdx == callerIdx || nsMember calleeIdx env.dead then Nothing
                       else case (nmLookup calleeIdx env.fns, nmLookup calleeIdx env.infos) of
                              (Just cal, Just cinf) =>
                                case fastRootRegion cal of
                                  Nothing => Nothing
                                  Just cRoot =>
                                    if cal.fnName == env.entryName || length cal.nodes > 144
                                       || length cal.regions > 16 || cinf.hasSingleUseBlock
                                       || length cal.params /= length sNd.src
                                       || length cRoot.params /= length cal.params
                                      then Nothing
                                      else tryParamK sNd calleeIdx cal cinf cRoot 0 cal.params
                              _ => Nothing
                 _ => Nothing
      where
        tryParamK : UOpNode -> Nat -> FnGraph -> FnInlineInfo -> RegionNode ->
                    Nat -> List (Ty, OwnershipMode) -> Maybe (UOpNode, InlineEnv)
        tryParamK _ _ _ _ _ _ [] = Nothing
        tryParamK sNd calleeIdx cal cinf cRoot k ((pty, pmode) :: ps) =
          if cinf.switchParamIdx == Just k || pmode == Unique
            then tryParamK sNd calleeIdx cal cinf cRoot (S k) ps
            else case nthList k sNd.src >>= findKnownConM rLim cNM cRM curR of
                   Nothing => tryParamK sNd calleeIdx cal cinf cRoot (S k) ps
                   Just (sid, cid, flds) =>
                     if pty /= TSum sid || length flds > 4 || length cal.params + length flds > 13
                       then tryParamK sNd calleeIdx cal cinf cRoot (S k) ps
                       else case nmLookup sid env.sumMap >>= nthList cid of
                              Nothing => tryParamK sNd calleeIdx cal cinf cRoot (S k) ps
                              Just ctorTys =>
                                if length ctorTys /= length flds
                                  then tryParamK sNd calleeIdx cal cinf cRoot (S k) ps
                                  else
                                    let existing = case lookupSpec calleeIdx k sid cid env.specCache of
                                                     Just (si, snm) => if nsMember si env.dead then Nothing else Just (si, snm)
                                                     Nothing => Nothing
                                    in case existing of
                                         Just (spIdx, spNm) =>
                                           let nd'  = { src := spliceReplace k flds sNd.src, arg := ArgCall spIdx spNm } sNd
                                               cc'  = nmAdd spIdx 1 (nmSub calleeIdx 1 env.callCount)
                                               env' = { callCount := cc' } env
                                           in Just (nd', env')
                                         Nothing =>
                                           if env.totalSpecs >= 96 then tryParamK sNd calleeIdx cal cinf cRoot (S k) ps
                                           else case nthList k cRoot.params of
                                                  Nothing => tryParamK sNd calleeIdx cal cinf cRoot (S k) ps
                                                  Just pk =>
                                                    if not (checkSpecUseful env cal k pk sid cid (length flds))
                                                      then tryParamK sNd calleeIdx cal cinf cRoot (S k) ps
                                                      else
                                                        let spIdx = env.fnCount
                                                            spNm  = cal.fnName ++ "__sp" ++ show env.totalSpecs
                                                            clone = buildSpecializedCloneWithSumMap tenv env.sumMap cal k sid cid ctorTys spIdx spNm
                                                            nd'   = { src := spliceReplace k flds sNd.src, arg := ArgCall spIdx spNm } sNd
                                                            cc1   = countFnCallsToMap (smInsert spNm spIdx env.fnByName) clone.nodes
                                                                      (nmAdd spIdx 1 (nmSub calleeIdx 1 env.callCount))
                                                            env'  = { fns        := nmInsert spIdx clone env.fns
                                                                    , fnCount    := S spIdx
                                                                    , fnByName   := smInsert spNm spIdx env.fnByName
                                                                    , infos      := nmInsert spIdx (classifyFn clone) env.infos
                                                                    , callCount  := cc1
                                                                    , specCache  := insertSpec calleeIdx k sid cid (spIdx, spNm) env.specCache
                                                                    , totalSpecs := S env.totalSpecs
                                                                    , stats      := { specsCreated $= S } env.stats
                                                                    , anyModFns  := True
                                                                    } env
                                                        in Just (nd', env')

    specCaller : Nat -> InlineEnv -> (InlineEnv, Bool)
    specCaller callerIdx env =
      if nsMember callerIdx env.dead then (env, False)
      else case nmLookup callerIdx env.fns of
             Nothing => (env, False)
             Just caller =>
               if not (any isCallNode caller.nodes) then (env, False)
               else
                 let cNM  = buildNodeMap caller
                     cRM  = buildRgnMap caller
                     rLim = S (length caller.regions)
                     (cNM1, env1, ch) = scanRgns callerIdx rLim cRM caller.regions cNM env False
                 in if not ch then (env1, False)
                    else
                      let nds'    = map (\nd => fromMaybe nd (nmLookup nd.nodeId cNM1)) caller.nodes
                          clr1    = { nodes := nds' } caller
                          cc0     = subFnCallsFromMap env1.fnByName clr1.nodes env1.callCount
                          cleanC  = conservativeDce tenv clr1
                          cc1     = countFnCallsToMap env1.fnByName cleanC.nodes cc0
                          env2    = { fns       := nmInsert callerIdx cleanC env1.fns
                                    , callCount := cc1
                                    , infos     := nmInsert callerIdx (classifyFn cleanC) env1.infos
                                    } env1
                      in (env2, True)
      where
        scanSites : Nat -> Nat -> NatMap RegionNode -> RegionId -> List UOpId ->
                    NatMap UOpNode -> InlineEnv -> Bool -> (NatMap UOpNode, InlineEnv, Bool)
        scanSites _ _ _ _ [] cNM e ch = (cNM, e, ch)
        scanSites cIdx rLim cRM rId (u :: us) cNM e ch =
          case trySiteInCaller cIdx rLim cNM cRM rId u e of
            Nothing        => scanSites cIdx rLim cRM rId us cNM e ch
            Just (nd', e') => scanSites cIdx rLim cRM rId us (nmInsert nd'.nodeId nd' cNM) e' True

        scanRgns : Nat -> Nat -> NatMap RegionNode -> List RegionNode ->
                   NatMap UOpNode -> InlineEnv -> Bool -> (NatMap UOpNode, InlineEnv, Bool)
        scanRgns _ _ _ [] cNM e ch = (cNM, e, ch)
        scanRgns cIdx rLim cRM (rn :: rs) cNM e ch =
          let (cNM1, e1, ch1) = scanSites cIdx rLim cRM rn.rgnId rn.stmts cNM e ch
              (cNM2, e2, ch2) = scanSites cIdx rLim cRM rn.rgnId [rn.term] cNM1 e1 ch1
          in scanRgns cIdx rLim cRM rs cNM2 e2 ch2

    sweepSpec : Nat -> Nat -> InlineEnv -> Bool -> (InlineEnv, Bool)
    sweepSpec _ Z env anyC = (env, anyC)
    sweepSpec i (S rem) env anyC =
      let (env1, ch) = specCaller i env
      in sweepSpec (S i) rem env1 (anyC || ch)

    rounds : Nat -> InlineEnv -> InlineEnv
    rounds Z env = env
    rounds (S r) env =
      if env.totalSpecs >= 128 then env
      else
        let base = env.fnCount
            (env1, anyC) = sweepSpec 0 base env False
        in if not anyC && env1.fnCount == base then env1
           else rounds r (runInlinePeelEnv tenv 32 env1)

-- Prune dead functions & reindex every ArgCall fnIdx to dense 0..M-1
compactLiveFunctionsEnv : InlineEnv -> UIRModule
compactLiveFunctionsEnv env =
  let liveFns = collectLive 0 env.fnCount []
  in if not env.anyModFns then MkUIRModule env.entryName env.sums liveFns
     else
       let nameMap = buildNameMap 0 liveFns smEmpty
           reidx   = map (\fg =>
                       { nodes := map (\nd =>
                           if isCallNode nd then
                             case nd.arg of
                               ArgCall _ nm =>
                                 case smLookup nm nameMap of
                                   Just ni => { arg := ArgCall ni nm } nd
                                   Nothing => nd
                               _ => nd
                           else nd) fg.nodes } fg) liveFns
       in MkUIRModule env.entryName env.sums reidx
  where
    collectLive : Nat -> Nat -> List FnGraph -> List FnGraph
    collectLive _ Z acc = reverse acc
    collectLive i (S rem) acc =
      if nsMember i env.dead then collectLive (S i) rem acc
      else case nmLookup i env.fns of
             Just fg => collectLive (S i) rem (fg :: acc)
             Nothing => collectLive (S i) rem acc

    buildNameMap : Nat -> List FnGraph -> StrMap Nat -> StrMap Nat
    buildNameMap _ [] acc = acc
    buildNameMap i (f :: fs) acc = buildNameMap (S i) fs (smInsert f.fnName i acc)

||| Run the complete pre-rewrite inlining, peeling, dispatch fusion, invariant
||| constructor specialization, and non-escaping memo inlining pass.
public export
inlineModuleWithStats : TypeEnv -> UIRModule -> (UIRModule, InlineStats)
inlineModuleWithStats tenv mod0 =
  let sumMap0 = buildSumCtorsMap mod0.sums
      -- Initial per-fn cleanup (dense IDs, local con/field folding, joins, bool switches, DCE)
      (initFns, j0) = cleanInit sumMap0 mod0.fns
      mod1 = { fns := initFns } mod0
      env0 = buildInitialEnv mod1 j0
      env1 = if env0.fnCount < 2 then env0 else runInlinePeelEnv tenv 64 env0
      env2 = if env1.fnCount < 2 then env1 else runFuseDispatchesEnv env1
      env3 = if env2.fnCount < 2 then env2 else runSpecializeCtorsEnv tenv env2
      mod2 = compactLiveFunctionsEnv env3
      -- Final non-escaping memo inlining across every surviving function
      (fnsFinal, mFinal) = inlineMemosAll mod2.fns
      modFinal = { fns := fnsFinal } mod2
      statsFinal = { memosInlined $= (+ mFinal) } env3.stats
  in (modFinal, statsFinal)
  where
    cleanInit : NatMap (List (List Ty)) -> List FnGraph -> (List FnGraph, Nat)
    cleanInit _ [] = ([], 0)
    cleanInit sMap (fg :: rest) =
      let g1       = normalizeDenseIds fg
          (g2, c2) = foldLocalConFieldsWithMap sMap g1
          (g3, j)  = simplifyJoins g2
          (g3b, c3) = ifConvertPureSwitches g3
          (g4, c4) = collapseBoolSwitches g3b
          -- Skip conservativeDce on untouched large functions (>128 nodes) that
          -- cannot be inlined as callees; Rewrite runs full DCE immediately after.
          g5 = if c2 || j > 0 || c3 || c4 || length g4.nodes <= 128
                 then conservativeDce tenv g4
                 else g4
          (rs, jr) = cleanInit sMap rest
      in (g5 :: rs, j + jr)

    inlineMemosAll : List FnGraph -> (List FnGraph, Nat)
    inlineMemosAll [] = ([], 0)
    inlineMemosAll (fg :: rest) =
      let (fg1, m1) = inlineNonEscapingMemos fg
          fg2 = if m1 > 0 then conservativeDce tenv fg1 else fg1
          (rs, mr) = inlineMemosAll rest
      in (fg2 :: rs, m1 + mr)

public export
inlineModule : TypeEnv -> UIRModule -> UIRModule
inlineModule tenv = Builtin.fst . inlineModuleWithStats tenv
