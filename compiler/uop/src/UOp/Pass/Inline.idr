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

natsTo : Nat -> List Nat
natsTo n = go 0 n
  where
    go : Nat -> Nat -> List Nat
    go _ Z = []
    go i (S k) = i :: go (S i) k

withIdx : List a -> List (Nat, a)
withIdx xs = go 0 xs
  where
    go : Nat -> List a -> List (Nat, a)
    go _ [] = []
    go i (y :: ys) = (i, y) :: go (S i) ys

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

countReachableUses : List RegionId -> List UOpNode -> UOpId -> (Nat, Maybe UOpId)
countReachableUses reach nds target = foldl step (0, Nothing) nds
  where
    step : (Nat, Maybe UOpId) -> UOpNode -> (Nat, Maybe UOpId)
    step (cnt, lastU) nd =
      if not (elem nd.home reach) then (cnt, lastU)
      else let c = length (filter (== target) nd.src)
           in if c == 0 then (cnt, lastU) else (cnt + c, Just nd.nodeId)

-- 1. Non-escaping memo inlining (`inlineNonEscapingMemos`)

||| Inline single-use non-CAF `OpMemoDelay` directly into its single
||| `OpMemoForce` when no intervening use of a managed capture exists and the
||| memo body has no `OpTailCall`.
public export
inlineNonEscapingMemos : FnGraph -> (FnGraph, Nat)
inlineNonEscapingMemos fg0 =
  let fg1 = normalizeDenseIds fg0
  in if null fg1.regions then (fg1, 0)
     else go (S (length fg1.nodes)) fg1 0
  where
    canAscendTo : FnGraph -> RegionId -> RegionId -> Bool
    canAscendTo g cur tgt = step (S (length g.regions)) cur
      where
        step : Nat -> RegionId -> Bool
        step Z r = r == tgt
        step (S fuel) r =
          if r == tgt then True
          else case lookupRegion r g.regions of
                 Just rn =>
                   if rn.kind == RgnSwitchArm || rn.kind == RgnJoin then
                     case rn.parent of
                       Just p  => step fuel p
                       Nothing => False
                   else False
                 Nothing => False

    hasSharedCapBetween : FnGraph -> List UOpId -> List UOpId -> Nat -> Nat -> Bool
    hasSharedCapBetween g caps stmts si fi =
      let between = take (minus fi (S si)) (drop (S si) stmts)
      in any (\cap =>
           maybe False (\cnd => isManagedCapTy cnd.ty) (lookupNode cap g.nodes) &&
           any (\s => maybe False (\snd => elem cap snd.src) (lookupNode s g.nodes)) between) caps

    tryOneMemo : FnGraph -> List RegionId -> RegionId -> Nat -> UOpId -> Maybe FnGraph
    tryOneMemo g reach mR si mId =
      let (uCnt, mUser) = countReachableUses reach g.nodes mId
      in if uCnt /= 1 then Nothing
         else case (lookupNode mId g.nodes, mUser >>= (\u => lookupNode u g.nodes)) of
                (Just mNd, Just fNd) =>
                  case (mNd.op, mNd.arg, fNd.op, fNd.src) of
                    (OpMemoDelay, ArgMemoDelay False memoR, OpMemoForce, [fArg]) =>
                      if fArg /= mId || memoR == fNd.home || memoR == mR then Nothing
                      else case (lookupRegion memoR g.regions, lookupRegion fNd.home g.regions) of
                             (Just memoRn, Just fRn) =>
                               if length memoRn.params /= length mNd.src then Nothing
                               else case findStmtIdx fNd.nodeId fRn.stmts of
                                      Nothing => Nothing
                                      Just fi =>
                                        if fNd.home == mR && fi <= si then Nothing
                                        else if fNd.home == mR && fi > S si && hasSharedCapBetween g mNd.src fRn.stmts si fi then Nothing
                                        else if not (canAscendTo g fNd.home mR) then Nothing
                                        else
                                          let subRgns = collectSubtreeRegions False g memoR
                                              hasTC   = any (\nd => elem nd.home subRgns && nd.op == OpTailCall) g.nodes
                                          in if hasTC then Nothing
                                             else
                                               let (fUses, _) = countReachableUses reach g.nodes fNd.nodeId
                                                   fTermNd    = lookupNode fRn.term g.nodes
                                                   mTermNd    = lookupNode memoRn.term g.nodes
                                                   termTakesF = (S fi == length fRn.stmts) && fUses == 1 &&
                                                                maybe False (\t => t.src == [fNd.nodeId]) fTermNd
                                                   isTailF    = termTakesF && maybe False (\t => t.op == OpReturn) fTermNd
                                                   isJumpF    = termTakesF && maybe False (\t => t.op == OpJump) fTermNd
                                                   isSingleR  = length subRgns == 1 &&
                                                                maybe False (\t => t.op == OpReturn && length t.src == 1) mTermNd
                                               in if not isTailF && not isJumpF && not isSingleR then Nothing
                                                  else
                                                    let inRetScope = if isJumpF && not isSingleR
                                                                       then collectSubtreeRegions True g memoR
                                                                       else []
                                                        pSub = zip memoRn.params mNd.src
                                                        jumpTgt = case fTermNd of
                                                                    Just ft => case ft.arg of
                                                                                 ArgJump j => j
                                                                                 _ => 0
                                                                    Nothing => 0
                                                        nds1 = map (\nd =>
                                                          if not (elem nd.home subRgns) then nd
                                                          else
                                                            let s1 = map (\s => fromMaybe s (lookupAssoc s pSub)) nd.src
                                                                nd1 = { src := s1 } nd
                                                                nd2 = if isJumpF && not isSingleR && elem nd.home inRetScope
                                                                         && nd1.op == OpReturn && length nd1.src == 1
                                                                        then MkUOpNode nd1.nodeId OpJump 0 TUnit nd1.home nd1.src (ArgJump jumpTgt)
                                                                        else nd1
                                                            in if nd2.home == memoR && isNothing (lookupAssoc nd2.nodeId pSub)
                                                                 then { home := fNd.home } nd2
                                                                 else nd2) g.nodes
                                                        rgs1 = map (\rn => if rn.parent == Just memoR then { parent := Just fNd.home } rn else rn) g.regions
                                                        g1   = { nodes := nds1, regions := rgs1 } g
                                                        fRn1 = case lookupRegion fNd.home g1.regions of
                                                                 Just r  => { stmts := spliceReplace fi memoRn.stmts r.stmts } r
                                                                 Nothing => fRn
                                                        g2   = { regions := replaceRegion fRn1 g1.regions } g1
                                                        g3   = if isTailF || (isJumpF && not isSingleR) then
                                                                 let fRn2 = { term := memoRn.term } fRn1
                                                                 in killNode fRn.term fNd.home ({ regions := replaceRegion fRn2 g2.regions } g2)
                                                               else
                                                                 let retVal = case lookupNode memoRn.term g2.nodes of
                                                                                Just mt => case mt.src of (v :: _) => v; [] => memoRn.term
                                                                                Nothing => memoRn.term
                                                                 in killNode memoRn.term memoR (replaceAllUses fNd.nodeId retVal g2)
                                                        g4   = killNode fNd.nodeId fNd.home g3
                                                        g5   = foldl (\acc, p => killNode p memoR acc) g4 memoRn.params
                                                        deadM = MkRegionNode memoR Nothing memoRn.kind [] [] 0
                                                        g6   = { regions := replaceRegion deadM g5.regions } g5
                                                        g7   = case lookupRegion mR g6.regions of
                                                                 Just mr => { regions := replaceRegion ({ stmts := filter (/= mId) mr.stmts } mr) g6.regions } g6
                                                                 Nothing => g6
                                                    in Just (killNode mId mR g7)
                             _ => Nothing
                    _ => Nothing
                _ => Nothing

    tryStmts : FnGraph -> List RegionId -> RegionId -> Nat -> List UOpId -> Maybe FnGraph
    tryStmts _ _ _ _ [] = Nothing
    tryStmts g reach mR si (s :: ss) =
      case tryOneMemo g reach mR si s of
        Just g' => Just g'
        Nothing => tryStmts g reach mR (S si) ss

    tryRgns : FnGraph -> List RegionId -> List RegionId -> Maybe FnGraph
    tryRgns _ _ [] = Nothing
    tryRgns g reach (r :: rs) =
      case lookupRegion r g.regions of
        Nothing => tryRgns g reach rs
        Just rn =>
          case tryStmts g reach r 0 rn.stmts of
            Just g' => Just g'
            Nothing => tryRgns g reach rs

    go : Nat -> FnGraph -> Nat -> (FnGraph, Nat)
    go Z g cnt = (g, cnt)
    go (S fuel) g cnt =
      let reach = collectReachableRegions g
      in case tryRgns g reach reach of
           Just g1 => go fuel g1 (S cnt)
           Nothing => (g, cnt)

-- 2. Chained constructor-dispatch fusion (`buildFusedDispatch`)

public export
buildFusedDispatch : FnGraph -> FnGraph -> String -> Maybe FnGraph
buildFusedDispatch calA calB name =
  case (lookupRegion calA.root calA.regions, lookupRegion calB.root calB.regions) of
    (Just rA, Just rB) =>
      case (lookupNode rA.term calA.nodes, lookupNode rB.term calB.nodes, rA.params, rB.params) of
        (Just swA, Just swB, (pA0 :: _), (_ :: _)) =>
          case (swA.op, swA.arg, swB.op, swB.arg) of
            (OpSwitch, ArgSwitch armsA defA, OpSwitch, ArgSwitch _ _) =>
              let extraBParamSpec = drop 1 calB.params
                  outParams = calA.params ++ extraBParamSpec
                  (pIds, pNodes) = mkParams 0 outParams
                  pMapA = zip rA.params (take (length rA.params) pIds)
                  extraBIds = drop (length rA.params) pIds
                  tagId = length pNodes
                  p0Out = fromMaybe 0 (lookupAssoc pA0 pMapA)
                  tagNd = MkUOpNode tagId OpTag 0 (TInt W32 Unsigned) 0 [p0Out] ArgNone
                  r0    = MkRegionNode 0 Nothing RgnFnBody pIds [tagId] 0
                  g0    = MkFnGraph name outParams calB.retTy 0 (pNodes ++ [tagNd]) [r0]
              in do
                (armsOut, armCache1, g1) <- emitArms armsA swB pMapA extraBIds [] g0
                (defOut, _, g2) <- emitOneArm defA swB pMapA extraBIds armCache1 g1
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

    cloneArmStmts : RegionId -> UOpId -> List UOpId -> List (UOpId, UOpId) -> FnGraph ->
                    Maybe (List (UOpId, UOpId), List UOpId, FnGraph)
    cloneArmStmts _ _ [] lMap g = Just (lMap, [], g)
    cloneArmStmts dstArm retValA (s :: ss) lMap g =
      if s == retValA then cloneArmStmts dstArm retValA ss lMap g
      else case lookupNode s calA.nodes of
             Nothing => Nothing
             Just nd =>
               case traverse (\x => lookupAssoc x lMap) nd.src of
                 Nothing => Nothing
                 Just newSrc =>
                   let (nid, g1) = addDenseNode nd.op nd.flags nd.ty dstArm newSrc nd.arg g
                   in do (lMap', st', g2) <- cloneArmStmts dstArm retValA ss ((s, nid) :: lMap) g1
                         Just (lMap', nid :: st', g2)

    mapConFields : RegionId -> List UOpId -> List (UOpId, UOpId) -> FnGraph ->
                   Maybe (List UOpId, List (UOpId, UOpId), FnGraph)
    mapConFields _ [] lMap g = Just ([], lMap, g)
    mapConFields dstArm (f :: fs) lMap g =
      case lookupAssoc f lMap of
        Just mf =>
          do (rest, lMap', g') <- mapConFields dstArm fs lMap g
             Just (mf :: rest, lMap', g')
        Nothing =>
          case lookupNode f calA.nodes of
            Just cf =>
              if cf.op == OpConst then
                let (nid, g1) = addDenseNode cf.op cf.flags cf.ty dstArm cf.src cf.arg g
                in do (rest, lMap', g2) <- mapConFields dstArm fs ((f, nid) :: lMap) g1
                      Just (nid :: rest, lMap', g2)
              else Nothing
            Nothing => Nothing

    emitOneArm : RegionId -> UOpNode -> List (UOpId, UOpId) -> List UOpId ->
                 List (RegionId, RegionId) -> FnGraph ->
                 Maybe (RegionId, List (RegionId, RegionId), FnGraph)
    emitOneArm srcArm swB pMapA extraBIds cache g =
      case lookupAssoc srcArm cache of
        Just dstArm => Just (dstArm, cache, g)
        Nothing =>
          case lookupRegion srcArm calA.regions of
            Nothing => Nothing
            Just rnA =>
              let dstArm = length g.regions
                  newR   = MkRegionNode dstArm (Just 0) RgnSwitchArm [] [] 0
                  g1     = { regions := g.regions ++ [newR] } g
                  cache1 = (srcArm, dstArm) :: cache
              in case lookupNode rnA.term calA.nodes of
                   Nothing => Nothing
                   Just tnA =>
                     if tnA.op == OpUnreachable || tnA.op == OpCrash then
                       let (tid, g2) = addDenseNode tnA.op tnA.flags tnA.ty dstArm [] tnA.arg g1
                           rn' = { term := tid } newR
                       in Just (dstArm, cache1, { regions := replaceRegion rn' g2.regions } g2)
                     else case tnA.src of
                            [retValA] =>
                              case lookupNode retValA calA.nodes of
                                Nothing => Nothing
                                Just rv =>
                                  do (lMap, stIds, g2) <- cloneArmStmts dstArm retValA rnA.stmts pMapA g1
                                     let rnSt = { stmts := stIds } newR
                                         g3 = { regions := replaceRegion rnSt g2.regions } g2
                                     (sid, cid) <- matchConOrAtom rv
                                     (mappedFields, _, g4) <-
                                       if rv.op == OpCon
                                         then mapConFields dstArm rv.src lMap g3
                                         else Just ([], lMap, g3)
                                     let armB = switchArmFor swB (cast cid)
                                     fSubst <- canPeelArm calB armB 0 sid cid mappedFields False True
                                     let g5 = spliceSubgraph g4 calB dstArm armB (0 :: extraBIds) fSubst False 0 False
                                     Just (dstArm, cache1, g5)
                            _ => Nothing

    emitArms : List (Integer, RegionId) -> UOpNode -> List (UOpId, UOpId) -> List UOpId ->
               List (RegionId, RegionId) -> FnGraph ->
               Maybe (List (Integer, RegionId), List (RegionId, RegionId), FnGraph)
    emitArms [] _ _ _ cache g = Just ([], cache, g)
    emitArms ((k, ar) :: rest) swB pMapA extraBIds cache g = do
      (dst, cache1, g1) <- emitOneArm ar swB pMapA extraBIds cache g
      (restOut, cache2, g2) <- emitArms rest swB pMapA extraBIds cache1 g1
      Just ((k, dst) :: restOut, cache2, g2)

-- 3. Invariant constructor parameter specialization (`buildSpecializedClone`)

public export
buildSpecializedClone : TypeEnv -> UIRModule -> FnGraph -> Nat -> Nat -> Nat ->
                        List Ty -> Nat -> String -> FnGraph
buildSpecializedClone tenv mod cal k sumId ctorId fieldTys newFnIdx newName =
  let origName = cal.fnName
      rootPs   = maybe [] (.params) (lookupRegion cal.root cal.regions)
      oldPk    = fromMaybe 0 (nthList k rootPs)
      newFPs   = map (\ft => (ft, Owned)) fieldTys
      (newPs, g1) = mintNewParams fieldTys ({ fnName := newName } cal)
      params'  = spliceReplace k newFPs g1.params
      rootPs'  = spliceReplace k newPs rootPs
      ndsSlot  = renumberSlots 0 rootPs' g1.nodes
      g2       = { params := params', nodes := ndsSlot } g1
      (synId, g3) =
        if null newPs
          then addDenseNode OpConst 0 (TSum sumId) g2.root [] (ArgConst (CAtom sumId ctorId)) g2
          else addDenseNode OpCon 0 (TSum sumId) g2.root newPs (ArgCon sumId ctorId 0) g2
      g4 = case lookupRegion g3.root g3.regions of
             Just rr =>
               let st' = if null newPs then rr.stmts else synId :: rr.stmts
               in { regions := replaceRegion ({ params := rootPs', stmts := st' } rr) g3.regions } g3
             Nothing => g3
      ndsRew = map (\nd =>
        if isCallNode nd && (case nd.arg of ArgCall _ nm => nm == origName; _ => False) then
          { src := spliceReplace k newPs nd.src, arg := ArgCall newFnIdx newName } nd
        else
          { src := map (\s => if s == oldPk then synId else s) nd.src } nd) g4.nodes
      g5  = killNode oldPk g4.root ({ nodes := ndsRew } g4)
      g6  = foldLocalConFields mod g5
      g7  = Builtin.fst (foldConstSwitches g6)
      g8  = Builtin.fst (simplifyJoins g7)
      g9  = foldLocalConFields mod g8
      g9b = Builtin.fst (ifConvertPureSwitches g9)
      g10 = Builtin.fst (collapseBoolSwitches g9b)
  in conservativeDce tenv g10
  where
    mintNewParams : List Ty -> FnGraph -> (List UOpId, FnGraph)
    mintNewParams [] g = ([], g)
    mintNewParams (ft :: fts) g =
      let (pid, g1) = addDenseNode OpParam 0 ft g.root [] (ArgParamSlot 0 Owned) g
          (pids, g2) = mintNewParams fts g1
      in (pid :: pids, g2)

    renumberSlots : Nat -> List UOpId -> List UOpNode -> List UOpNode
    renumberSlots _ [] nds = nds
    renumberSlots idx (pid :: rest) nds =
      let nds' = case lookupNode pid nds of
                   Just nd => case nd.arg of
                                ArgParamSlot _ m => replaceNode ({ arg := ArgParamSlot idx m } nd) nds
                                _ => nds
                   Nothing => nds
      in renumberSlots (S idx) rest nds'

-- 4. Pure CAF memoization (`memoizePureCafs`)

isPureCafRetTy : UIRModule -> Ty -> Bool
isPureCafRetTy mod rootTy = go (S (length mod.sums * 8 + 32)) [rootTy] []
  where
    go : Nat -> List Ty -> List Nat -> Bool
    go _ [] _ = True
    go Z _ _ = False
    go (S fuel) (t :: wl) seen =
      case t of
        TSum sid =>
          case findSumCtors sid mod.sums of
            Nothing => False
            Just ctors =>
              if elem sid seen then go fuel wl seen
              else go fuel (concat ctors ++ wl) (sid :: seen)
        TProd es => go fuel (es ++ wl) seen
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

rgnInLoop : FnGraph -> RegionId -> Bool
rgnInLoop fg start = go (S (length fg.regions)) start
  where
    go : Nat -> RegionId -> Bool
    go Z _ = False
    go (S fuel) r =
      case lookupRegion r fg.regions of
        Nothing => False
        Just rn =>
          if isLoopKind rn.kind then True
          else case rn.parent of
                 Just p  => go fuel p
                 Nothing => False

||| Wrap pure multi-call / in-loop 0-parameter work-doing CAFs in a shared
||| `OpMemoDelay True` + `OpMemoForce MemoShared` thunk.
public export
memoizePureCafs : TypeEnv -> UIRModule -> (UIRModule, Nat)
memoizePureCafs tenv mod =
  let hasForkOrWait = any (\fg => any isWaitOrFork fg.nodes) mod.fns
  in if null mod.fns || hasForkOrWait then (mod, 0)
     else
       let nFns      = length mod.fns
           allIdx    = natsTo nFns
           fnNameIdx = map (\(i, f) => (f.fnName, i)) (withIdx mod.fns)
           uniqTys   = concatMap (\fg => map Builtin.fst (filter (\p => Builtin.snd p == Unique) fg.params)) mod.fns
           edges     = buildEdges 0 mod.fns fnNameIdx
           inCycle   = filter (\u => canReachInOneOrMore nFns edges u u) allIdx
           callSites = countCallSites edges
           inLoop    = collectInLoopCalls mod.fns fnNameIdx
           seeds     = filter (\u => elem u inCycle || fromMaybe 0 (lookupAssoc u callSites) >= 2 || elem u inLoop) allIdx
           mayMulti  = closeForward nFns edges seeds
           effList   = computeFnEffects tenv mod.fns
           (fns', cnt) = transformFns 0 mod.fns inCycle mayMulti uniqTys effList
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

    buildEdges : Nat -> List FnGraph -> List (String, Nat) -> List (Nat, List Nat)
    buildEdges _ [] _ = []
    buildEdges u (fg :: rest) nameMap =
      let tgts = mapMaybe (\nd =>
                   if isCallNode nd then
                     case nd.arg of
                       ArgCall _ nm => lookupAssoc nm nameMap
                       _ => Nothing
                   else Nothing) fg.nodes
      in (u, tgts) :: buildEdges (S u) rest nameMap

    canReachInOneOrMore : Nat -> List (Nat, List Nat) -> Nat -> Nat -> Bool
    canReachInOneOrMore n edges start target =
      let init = fromMaybe [] (lookupAssoc start edges)
      in bfs (S n) init []
      where
        bfs : Nat -> List Nat -> List Nat -> Bool
        bfs _ [] _ = False
        bfs Z _ _ = False
        bfs (S fuel) (x :: xs) vis =
          if x == target then True
          else if elem x vis then bfs fuel xs vis
          else bfs fuel (xs ++ fromMaybe [] (lookupAssoc x edges)) (x :: vis)

    incCount : Nat -> List (Nat, Nat) -> List (Nat, Nat)
    incCount k [] = [(k, 1)]
    incCount k ((a, c) :: rest) = if k == a then (a, S c) :: rest else (a, c) :: incCount k rest

    countCallSites : List (Nat, List Nat) -> List (Nat, Nat)
    countCallSites = foldl (\acc, (_, vs) => foldl (\a, v => incCount v a) acc vs) []

    collectInLoopCalls : List FnGraph -> List (String, Nat) -> List Nat
    collectInLoopCalls fns nameMap =
      foldl (\acc, fg =>
        foldl (\a, nd =>
          if isCallNode nd && rgnInLoop fg nd.home then
            case nd.arg of
              ArgCall _ nm => maybe a (\i => addUniq i a) (lookupAssoc nm nameMap)
              _ => a
          else a) acc fg.nodes) [] fns

    closeForward : Nat -> List (Nat, List Nat) -> List Nat -> List Nat
    closeForward n edges init = go (S n) init init
      where
        go : Nat -> List Nat -> List Nat -> List Nat
        go _ [] vis = vis
        go Z _ vis = vis
        go (S fuel) (u :: q) vis =
          let nexts = filter (\v => not (elem v vis)) (fromMaybe [] (lookupAssoc u edges))
          in go fuel (q ++ nexts) (vis ++ nexts)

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
          fg3     = case lookupRegion oldRoot fg2.regions of
                      Just oldR =>
                        { regions := replaceRegion ({ kind := RgnMemo, parent := Just newRoot } oldR) fg2.regions } fg2
                      Nothing => fg2
          (mId, fg4) = addDenseNode OpMemoDelay 0 (TMemo fg3.retTy) newRoot [] (ArgMemoDelay True oldRoot) fg3
          (fId, fg5) = addDenseNode OpMemoForce 0 fg4.retTy newRoot [mId] (ArgMemoForce MemoShared (MkLoc "" 0 0)) fg4
          (rId, fg6) = addDenseNode OpReturn 0 TUnit newRoot [fId] ArgNone fg5
          rootRgn    = MkRegionNode newRoot Nothing RgnFnBody [] [mId, fId] rId
      in { root := newRoot, regions := fg6.regions ++ [rootRgn] } fg6

    transformFns : Nat -> List FnGraph -> List Nat -> List Nat -> List Ty ->
                   List (String, Effects) -> (List FnGraph, Nat)
    transformFns _ [] _ _ _ _ = ([], 0)
    transformFns fi (fg :: rest) inCycle mayMulti uniqTys effList =
      let eff = fromMaybe (MkEffects True True True True True) (lookupAssoc fg.fnName effList)
          canCaf = null fg.params && fg.fnName /= mod.entryName && fg.retTy /= TUnit
                   && not (null fg.regions) && not (elem fi inCycle) && elem fi mayMulti
                   && not eff.io && not eff.exit && not eff.wait
                   && not (hasEffectfulDrop tenv fg.retTy)
                   && isPureCafRetTy mod fg.retTy
                   && not (elem fg.retTy uniqTys)
                   && not (alreadyMemoized fg)
                   && cafBodyOk fg
          fg' = if canCaf then wrapCaf fg else fg
          d   = the Nat (if canCaf then 1 else 0)
          (rs, cnt) = transformFns (S fi) rest inCycle mayMulti uniqTys effList
      in (fg' :: rs, d + cnt)

-- 5. Module-wide inliner, peeler, dispatch fuser, and ctor specializer

record ModState where
  constructor MkModState
  mod        : UIRModule
  dead       : List Nat
  peelCounts : List ((Nat, Nat), Nat)
  specCache  : List ((Nat, Nat, Nat, Nat), (Nat, String))
  totalSpecs : Nat
  stats      : InlineStats

fnCallCounts : UIRModule -> List Nat -> List (Nat, Nat)
fnCallCounts mod dead =
  let indexed = withIdx mod.fns
      nameIdx = mapMaybe (\(i, f) => if elem i dead then Nothing else Just (f.fnName, i)) indexed
      base    = map (\(i, f) => (i, the Nat (if f.fnName == mod.entryName && not (elem i dead) then 2 else 0))) indexed
  in foldl (\acc, (i, fg) =>
       if elem i dead then acc
       else foldl (\a, nd =>
              if isCallNode nd then
                case nd.arg of
                  ArgCall _ nm =>
                    case lookupAssoc nm nameIdx of
                      Just ci => inc ci a
                      Nothing => a
                  _ => a
              else a) acc fg.nodes) base indexed
  where
    inc : Nat -> List (Nat, Nat) -> List (Nat, Nat)
    inc _ [] = []
    inc k ((a, c) :: rest) = if k == a then (a, S c) :: rest else (a, c) :: inc k rest

lookupPeel : (Nat, Nat) -> List ((Nat, Nat), Nat) -> Nat
lookupPeel k ps = fromMaybe 0 (lookupAssoc k ps)

incPeel : (Nat, Nat) -> List ((Nat, Nat), Nat) -> List ((Nat, Nat), Nat)
incPeel k [] = [(k, 1)]
incPeel k ((a, c) :: rest) = if k == a then (a, S c) :: rest else (a, c) :: incPeel k rest

cleanupAfterInline : TypeEnv -> UIRModule -> FnGraph -> (FnGraph, Nat, Nat)
cleanupAfterInline tenv mod fg =
  let (g1, mCnt) = inlineNonEscapingMemos fg
      (g2, j1)   = simplifyJoins g1
      g3         = foldLocalConFields mod g2
      g4         = Builtin.fst (foldConstSwitches g3)
      (g5, j2)   = simplifyJoins g4
      g5b        = Builtin.fst (ifConvertPureSwitches g5)
      g6         = Builtin.fst (collapseBoolSwitches g5b)
  in (conservativeDce tenv g6, mCnt, j1 + j2)

findCalleeIdx : UIRModule -> List Nat -> Nat -> UOpNode -> Op -> Ty -> Maybe Nat
findCalleeIdx mod dead callerIdx nd expectOp expRet =
  if nd.op /= expectOp then Nothing
  else case nd.arg of
         ArgCall _ nm => findByName 0 mod.fns nm
         _            => Nothing
  where
    findByName : Nat -> List FnGraph -> String -> Maybe Nat
    findByName _ [] _ = Nothing
    findByName idx (f :: fs) nm =
      if f.fnName == nm then
        if idx == callerIdx || elem idx dead then Nothing
        else case lookupRegion f.root f.regions of
               Just rr =>
                 if f.retTy == expRet && length rr.params == length nd.src
                   then Just idx
                   else Nothing
               Nothing => Nothing
      else findByName (S idx) fs nm

-- One inlining/peeling step across a single caller function
tryStepCaller : TypeEnv -> ModState -> List (Nat, Nat) -> List (Nat, FnInlineInfo) -> Nat ->
                Maybe ModState
tryStepCaller tenv st counts infos callerIdx =
  if elem callerIdx st.dead then Nothing
  else case nthList callerIdx st.mod.fns of
         Nothing => Nothing
         Just caller => tryRgns caller caller.regions
  where
    getInfo : Nat -> FnInlineInfo
    getInfo i = fromMaybe emptyInlineInfo (lookupAssoc i infos)

    getCount : Nat -> Nat
    getCount i = fromMaybe 0 (lookupAssoc i counts)

    commitCaller : FnGraph -> Maybe Nat -> (InlineStats -> InlineStats) ->
                   List ((Nat, Nat), Nat) -> ModState
    commitCaller caller' retireIdx updStats peels' =
      let dead'  = maybe st.dead (\ci => addUniq ci st.dead) retireIdx
          fns1   = case retireIdx of
                     Just ci =>
                       case nthList ci st.mod.fns of
                         Just cf => setNth ci ({ nodes := [], regions := [] } cf) st.mod.fns
                         Nothing => st.mod.fns
                     Nothing => st.mod.fns
          (cleanC, mCnt, jCnt) = cleanupAfterInline tenv st.mod caller'
          fns2   = setNth callerIdx cleanC fns1
          st'    = updStats ({ memosInlined $= (+ mCnt), joinsSimplified $= (+ jCnt) } st.stats)
      in { mod := { fns := fns2 } st.mod, dead := dead', peelCounts := peels', stats := st' } st

    tryPeelAt : FnGraph -> RegionId -> Nat -> UOpId -> Nat -> Bool -> Maybe ModState
    tryPeelAt caller curR si siteId ci isCall =
      let pKey = (callerIdx, ci)
      in if lookupPeel pKey st.peelCounts >= 8 then Nothing
         else case (lookupNode siteId caller.nodes, nthList ci st.mod.fns) of
                (Just sNd, Just callee) =>
                  case (getInfo ci).switchParamIdx of
                    Nothing => Nothing
                    Just swIdx =>
                      case nthList swIdx sNd.src >>= findKnownCon caller curR of
                        Nothing => Nothing
                        Just (sid, cid, flds) =>
                          case lookupRegion callee.root callee.regions >>= (\r => lookupNode r.term callee.nodes) of
                            Nothing => Nothing
                            Just swTerm =>
                              let armR = switchArmFor swTerm (cast cid)
                              in case canPeelArm callee armR swIdx sid cid flds isCall False of
                                   Nothing => Nothing
                                   Just fSubst =>
                                     let caller' =
                                           if isCall && length (collectSubtreeRegions False callee armR) > 1
                                             then spliceCallWithJoin caller callee curR si sNd.src armR fSubst
                                             else spliceSubgraph caller callee curR armR sNd.src fSubst isCall si True
                                     in Just (commitCaller caller' Nothing ({ armsPeeled $= S }) (incPeel pKey st.peelCounts))
                _ => Nothing

    tryStmts : FnGraph -> RegionId -> Nat -> List UOpId -> Maybe ModState
    tryStmts _ _ _ [] = Nothing
    tryStmts caller curR si (sid :: rest) =
      case lookupNode sid caller.nodes of
        Nothing => tryStmts caller curR (S si) rest
        Just sNd =>
          case findCalleeIdx st.mod st.dead callerIdx sNd OpCall sNd.ty of
            Nothing => tryStmts caller curR (S si) rest
            Just ci =>
              case nthList ci st.mod.fns of
                Nothing => tryStmts caller curR (S si) rest
                Just callee =>
                  let inf  = getInfo ci
                      cnt  = getCount ci
                      rSts = maybe 0 (\r => length r.stmts) (lookupRegion callee.root callee.regions)
                      s1   = cnt == 1 && inf.isSingleUse1Rgn
                      t1   = inf.isLeafTiny1Rgn && (rSts <= 16 || cnt <= 16)
                      sSw  = cnt == 1 && inf.isSingleUseSwitch
                      tSw  = inf.isLeafTinySwitch && inf.hasExitVal
                             && (inf.hasMemoForce || cnt <= 16 || length callee.nodes <= 32)
                  in if s1 || t1 || inf.isTinyDelay then
                       let caller' = spliceSubgraph caller callee curR callee.root sNd.src [] True si True
                       in Just (commitCaller caller' (if s1 then Just ci else Nothing) ({ callsInlined $= S }) st.peelCounts)
                     else if sSw || tSw then
                       let caller' = spliceCallWithJoin caller callee curR si sNd.src callee.root []
                       in Just (commitCaller caller' (if sSw then Just ci else Nothing) ({ callsInlined $= S }) st.peelCounts)
                     else case tryPeelAt caller curR si sid ci True of
                            Just st' => Just st'
                            Nothing  => tryStmts caller curR (S si) rest

    tryRgns : FnGraph -> List RegionNode -> Maybe ModState
    tryRgns _ [] = Nothing
    tryRgns caller (rn :: rest) =
      case tryStmts caller rn.rgnId 0 rn.stmts of
        Just st' => Just st'
        Nothing =>
          case lookupNode rn.term caller.nodes of
            Nothing => tryRgns caller rest
            Just tNd =>
              case findCalleeIdx st.mod st.dead callerIdx tNd OpTailCall caller.retTy of
                Nothing => tryRgns caller rest
                Just ci =>
                  case nthList ci st.mod.fns of
                    Nothing => tryRgns caller rest
                    Just callee =>
                      let inf = getInfo ci
                          cnt = getCount ci
                          singleU = cnt == 1 && not inf.hasSingleUseBlock
                      in if singleU || inf.isLeafTiny1Rgn || inf.isLeafTinySwitch || inf.isTinyLam1Rgn then
                           let caller' = spliceSubgraph caller callee rn.rgnId callee.root tNd.src [] False 0 True
                           in Just (commitCaller caller' (if singleU then Just ci else Nothing) ({ tailCallsInlined $= S }) st.peelCounts)
                         else case tryPeelAt caller rn.rgnId 0 rn.term ci False of
                                Just st' => Just st'
                                Nothing  => tryRgns caller rest

runInlinePeel : TypeEnv -> Nat -> ModState -> ModState
runInlinePeel _ Z st = st
runInlinePeel tenv (S fuel) st =
  let counts = fnCallCounts st.mod st.dead
      infos  = map (\(i, f) => (i, if elem i st.dead then emptyInlineInfo else classifyFn f))
                   (withIdx st.mod.fns)
  in case tryAll 0 (length st.mod.fns) counts infos of
       Nothing  => st
       Just st1 => runInlinePeel tenv fuel st1
  where
    tryAll : Nat -> Nat -> List (Nat, Nat) -> List (Nat, FnInlineInfo) -> Maybe ModState
    tryAll _ Z _ _ = Nothing
    tryAll i (S rem) counts infos =
      case tryStepCaller tenv st counts infos i of
        Just st1 => Just st1
        Nothing  => tryAll (S i) rem counts infos

-- Chained Con-dispatch fusion pass
runFuseDispatches : ModState -> ModState
runFuseDispatches st0 = go 8 st0 []
  where
    findByName : Nat -> List FnGraph -> List Nat -> String -> Maybe Nat
    findByName _ [] _ _ = Nothing
    findByName i (f :: fs) dead nm =
      if f.fnName == nm && not (elem i dead) then Just i else findByName (S i) fs dead nm

    countNodeUses : FnGraph -> UOpId -> Nat
    countNodeUses fg u = foldl (\a, nd => a + length (filter (== u) nd.src)) 0 fg.nodes

    tryFuseInCaller : ModState -> List (Nat, FnInlineInfo) -> List ((Nat, Nat), (Nat, String)) ->
                      Nat -> Maybe (ModState, List ((Nat, Nat), (Nat, String)))
    tryFuseInCaller st infos cache callerIdx =
      if elem callerIdx st.dead then Nothing
      else case nthList callerIdx st.mod.fns of
             Nothing => Nothing
             Just caller => tryRgns caller caller.regions
      where
        tryStmts : FnGraph -> RegionNode -> Nat -> List UOpId ->
                   Maybe (ModState, List ((Nat, Nat), (Nat, String)))
        tryStmts _ _ _ [] = Nothing
        tryStmts caller rn si (s1 :: rest) =
          case lookupNode s1 caller.nodes of
            Just n1 =>
              if countNodeUses caller s1 /= 1 || n1.op /= OpCall then tryStmts caller rn (S si) rest
              else case n1.arg of
                     ArgCall _ nmA =>
                       case findByName 0 st.mod.fns st.dead nmA of
                         Nothing => tryStmts caller rn (S si) rest
                         Just calAIdx =>
                           if not (maybe False (.isConDispatch) (lookupAssoc calAIdx infos))
                             then tryStmts caller rn (S si) rest
                             else
                               let candS2 =
                                     case find (\u => maybe False (\nu => nu.op == OpCall && head' nu.src == Just s1) (lookupNode u caller.nodes)) rest of
                                       Just u  => Just u
                                       Nothing =>
                                         case lookupNode rn.term caller.nodes of
                                           Just tn => if tn.op == OpTailCall && head' tn.src == Just s1 then Just rn.term else Nothing
                                           Nothing => Nothing
                               in case candS2 >>= (\u => map (\nu => (u, nu)) (lookupNode u caller.nodes)) of
                                    Nothing => tryStmts caller rn (S si) rest
                                    Just (s2, n2) =>
                                      case n2.arg of
                                        ArgCall _ nmB =>
                                          case findByName 0 st.mod.fns st.dead nmB of
                                            Nothing => tryStmts caller rn (S si) rest
                                            Just calBIdx =>
                                              if (maybe Nothing (.switchParamIdx) (lookupAssoc calBIdx infos)) /= Just 0
                                                then tryStmts caller rn (S si) rest
                                                else case (nthList calAIdx st.mod.fns, nthList calBIdx st.mod.fns) of
                                                       (Just fA, Just fB) =>
                                                         if length fA.params /= length n1.src || length fB.params /= length n2.src
                                                           then tryStmts caller rn (S si) rest
                                                           else
                                                             let fKey = (calAIdx, calBIdx)
                                                             in case lookupAssoc fKey cache of
                                                                  Just (fIdx, fNm) => Just (rewriteCall caller rn si s1 n1 s2 n2 fIdx fNm st.mod.fns st, cache)
                                                                  Nothing =>
                                                                    let fNm  = "__idris_fused_" ++ show calAIdx ++ "_" ++ show calBIdx
                                                                        fIdx = length st.mod.fns
                                                                    in case buildFusedDispatch fA fB fNm of
                                                                         Nothing => tryStmts caller rn (S si) rest
                                                                         Just fusedFg =>
                                                                           let cache' = (fKey, (fIdx, fNm)) :: cache
                                                                               fns'   = st.mod.fns ++ [fusedFg]
                                                                           in Just (rewriteCall caller rn si s1 n1 s2 n2 fIdx fNm fns' st, cache')
                                                       _ => tryStmts caller rn (S si) rest
                                        _ => tryStmts caller rn (S si) rest
                     _ => tryStmts caller rn (S si) rest
            Nothing => tryStmts caller rn (S si) rest
          where
            rewriteCall : FnGraph -> RegionNode -> Nat -> UOpId -> UOpNode -> UOpId -> UOpNode ->
                          Nat -> String -> List FnGraph -> ModState -> ModState
            rewriteCall clr rgn idx1 id1 nd1 id2 nd2 fIdx fNm fnsBase curSt =
              let newSrc = nd1.src ++ drop 1 nd2.src
                  nd2'   = { src := newSrc, arg := ArgCall fIdx fNm } nd2
                  rgn'   = { stmts := removeAt idx1 rgn.stmts } rgn
                  clr1   = killNode id1 rgn.rgnId ({ nodes := replaceNode nd2' clr.nodes
                                                   , regions := replaceRegion rgn' clr.regions } clr)
                  fns2   = setNth callerIdx clr1 fnsBase
              in { mod := { fns := fns2 } curSt.mod
                 , stats := { dispatchesFused $= S } curSt.stats } curSt

        tryRgns : FnGraph -> List RegionNode -> Maybe (ModState, List ((Nat, Nat), (Nat, String)))
        tryRgns _ [] = Nothing
        tryRgns caller (rn :: rest) =
          case tryStmts caller rn 0 rn.stmts of
            Just res => Just res
            Nothing  => tryRgns caller rest

    go : Nat -> ModState -> List ((Nat, Nat), (Nat, String)) -> ModState
    go Z st _ = st
    go (S fuel) st cache =
      let infos = map (\(i, f) => (i, if elem i st.dead then emptyInlineInfo else classifyFn f))
                      (withIdx st.mod.fns)
      in case tryAll 0 (length st.mod.fns) infos of
           Nothing => st
           Just (st1, cache1) => go fuel st1 cache1
      where
        tryAll : Nat -> Nat -> List (Nat, FnInlineInfo) -> Maybe (ModState, List ((Nat, Nat), (Nat, String)))
        tryAll _ Z _ = Nothing
        tryAll i (S rem) infos =
          case tryFuseInCaller st infos cache i of
            Just res => Just res
            Nothing  => tryAll (S i) rem infos

-- Invariant known-constructor specialization (up to 8 rounds, per-round DCE + inline/peel)
runSpecializeCtors : TypeEnv -> ModState -> ModState
runSpecializeCtors tenv st0 = rounds 8 st0
  where
    findByName : Nat -> List FnGraph -> List Nat -> String -> Maybe Nat
    findByName _ [] _ _ = Nothing
    findByName i (f :: fs) dead nm =
      if f.fnName == nm && not (elem i dead) then Just i else findByName (S i) fs dead nm

    checkSpecUseful : UIRModule -> List Nat -> List (Nat, FnInlineInfo) -> FnGraph ->
                      Nat -> UOpId -> Nat -> Nat -> Nat -> Bool
    checkSpecUseful mod dead infos cal k pk sid cid nFlds =
      let hasSelf = any (\nd => isCallNode nd && (case nd.arg of ArgCall _ nm => nm == cal.fnName; _ => False)) cal.nodes
      in if not hasSelf && length cal.nodes > 128 then False
         else go cal.nodes hasSelf False
      where
        go : List UOpNode -> Bool -> Bool -> Bool
        go [] _ useful = useful
        go (nd :: rest) hasSelf useful =
          if nd.op == OpFrameOp || nd.op == OpLambda || nd.op == OpApply then False
          else if isCallNode nd && (case nd.arg of ArgCall _ nm => nm == cal.fnName; _ => False) then
            if length nd.src /= length cal.params || nthList k nd.src /= Just pk
               || length (filter (== pk) nd.src) /= 1
              then False
              else go rest hasSelf useful
          else if not (elem pk nd.src) then go rest hasSelf useful
          else case (nd.op, nd.arg, nd.src) of
                 (OpTag, _, [_]) => go rest hasSelf True
                 (OpField, ArgField asid acid afi, [_]) =>
                   if asid == sid then go rest hasSelf (useful || (acid == cid && afi < nFlds))
                   else if nFlds == 0 then go rest hasSelf useful else False
                 _ =>
                   if isCallNode nd && length (filter (== pk) nd.src) == 1 then
                     case nd.arg of
                       ArgCall _ nm =>
                         case findByName 0 mod.fns dead nm of
                           Just ti =>
                             case (nthList ti mod.fns, lookupAssoc ti infos) of
                               (Just tcal, Just tinf) =>
                                 case tinf.switchParamIdx of
                                   Just tsw =>
                                     if nthList tsw nd.src == Just pk then
                                       if nFlds == 0 then go rest hasSelf True
                                       else case lookupRegion tcal.root tcal.regions >>= (\r => lookupNode r.term tcal.nodes) of
                                              Just swT =>
                                                let armR = switchArmFor swT (cast cid)
                                                    dummy = replicate nFlds 0
                                                in case canPeelArm tcal armR tsw sid cid dummy (nd.op == OpCall) True of
                                                     Just _  => go rest hasSelf True
                                                     Nothing => False
                                              Nothing => False
                                     else if nFlds == 0 then go rest hasSelf useful else False
                                   Nothing =>
                                     if not hasSelf && length tcal.nodes <= 144 && length tcal.regions <= 16
                                        && not tinf.hasSingleUseBlock
                                       then go rest hasSelf True
                                       else if nFlds == 0 then go rest hasSelf useful else False
                               _ => if nFlds == 0 then go rest hasSelf useful else False
                           Nothing => if nFlds == 0 then go rest hasSelf useful else False
                       _ => if nFlds == 0 then go rest hasSelf useful else False
                   else if nFlds == 0 then go rest hasSelf useful else False

    trySiteSpec : ModState -> List (Nat, FnInlineInfo) -> Nat -> RegionId -> UOpId -> Maybe ModState
    trySiteSpec st infos callerIdx curR siteId =
      case nthList callerIdx st.mod.fns >>= (\c => map (\n => (c, n)) (lookupNode siteId c.nodes)) of
        Nothing => Nothing
        Just (caller, sNd) =>
          if not (isCallNode sNd) then Nothing
          else case sNd.arg of
                 ArgCall _ nm =>
                   case findByName 0 st.mod.fns st.dead nm of
                     Nothing => Nothing
                     Just calleeIdx =>
                       if calleeIdx == callerIdx then Nothing
                       else case (nthList calleeIdx st.mod.fns, lookupAssoc calleeIdx infos) of
                              (Just cal, Just cinf) =>
                                case lookupRegion cal.root cal.regions of
                                  Nothing => Nothing
                                  Just cRoot =>
                                    if cal.fnName == st.mod.entryName || length cal.nodes > 144
                                       || length cal.regions > 16 || cinf.hasSingleUseBlock
                                       || length cal.params /= length sNd.src
                                       || length cRoot.params /= length cal.params
                                      then Nothing
                                      else tryParamK caller sNd calleeIdx cal cinf cRoot 0 cal.params
                              _ => Nothing
                 _ => Nothing
      where
        tryParamK : FnGraph -> UOpNode -> Nat -> FnGraph -> FnInlineInfo -> RegionNode ->
                    Nat -> List (Ty, OwnershipMode) -> Maybe ModState
        tryParamK _ _ _ _ _ _ _ [] = Nothing
        tryParamK caller sNd calleeIdx cal cinf cRoot k ((pty, pmode) :: ps) =
          if cinf.switchParamIdx == Just k || pmode == Unique
            then tryParamK caller sNd calleeIdx cal cinf cRoot (S k) ps
            else case nthList k sNd.src >>= findKnownCon caller curR of
                   Nothing => tryParamK caller sNd calleeIdx cal cinf cRoot (S k) ps
                   Just (sid, cid, flds) =>
                     if pty /= TSum sid || length flds > 4 || length cal.params + length flds > 13
                       then tryParamK caller sNd calleeIdx cal cinf cRoot (S k) ps
                       else case findSumCtors sid st.mod.sums >>= nthList cid of
                              Nothing => tryParamK caller sNd calleeIdx cal cinf cRoot (S k) ps
                              Just ctorTys =>
                                if length ctorTys /= length flds
                                  then tryParamK caller sNd calleeIdx cal cinf cRoot (S k) ps
                                  else
                                    let key = (calleeIdx, k, sid, cid)
                                        existing = case lookupAssoc key st.specCache of
                                                     Just (si, snm) => if elem si st.dead then Nothing else Just (si, snm)
                                                     Nothing => Nothing
                                    in case existing of
                                         Just (spIdx, spNm) => Just (applySpec caller sNd k flds spIdx spNm st.mod.fns st.specCache st.totalSpecs 0)
                                         Nothing =>
                                           if st.totalSpecs >= 96 then tryParamK caller sNd calleeIdx cal cinf cRoot (S k) ps
                                           else case nthList k cRoot.params of
                                                  Nothing => tryParamK caller sNd calleeIdx cal cinf cRoot (S k) ps
                                                  Just pk =>
                                                    if not (checkSpecUseful st.mod st.dead infos cal k pk sid cid (length flds))
                                                      then tryParamK caller sNd calleeIdx cal cinf cRoot (S k) ps
                                                      else
                                                        let spIdx   = length st.mod.fns
                                                            spNm    = cal.fnName ++ "__sp" ++ show st.totalSpecs
                                                            clone   = buildSpecializedClone tenv st.mod cal k sid cid ctorTys spIdx spNm
                                                            fns'    = st.mod.fns ++ [clone]
                                                            cache'  = (key, (spIdx, spNm)) :: st.specCache
                                                        in Just (applySpec caller sNd k flds spIdx spNm fns' cache' (S st.totalSpecs) 1)
          where
            applySpec : FnGraph -> UOpNode -> Nat -> List UOpId -> Nat -> String ->
                        List FnGraph -> List ((Nat, Nat, Nat, Nat), (Nat, String)) -> Nat -> Nat -> ModState
            applySpec clr nd k' flds' spIdx spNm fnsBase cache' tot' deltaSpec =
              let nd'  = { src := spliceReplace k' flds' nd.src, arg := ArgCall spIdx spNm } nd
                  clr' = { nodes := replaceNode nd' clr.nodes } clr
                  fns2 = setNth callerIdx clr' fnsBase
              in { mod := { fns := fns2 } st.mod
                 , specCache := cache'
                 , totalSpecs := tot'
                 , stats := { specsCreated $= (+ deltaSpec) } st.stats } st

    specOneRound : ModState -> List (Nat, FnInlineInfo) -> Nat -> (ModState, Bool)
    specOneRound st infos fuel = go fuel st False
      where
        trySites : ModState -> Nat -> RegionId -> List UOpId -> Maybe ModState
        trySites _ _ _ [] = Nothing
        trySites cur cIdx rId (u :: us) =
          case trySiteSpec cur infos cIdx rId u of
            Just nxt => Just nxt
            Nothing  => trySites cur cIdx rId us

        tryRgns : ModState -> Nat -> List RegionNode -> Maybe ModState
        tryRgns _ _ [] = Nothing
        tryRgns cur cIdx (rn :: rs) =
          case trySites cur cIdx rn.rgnId (rn.stmts ++ [rn.term]) of
            Just nxt => Just nxt
            Nothing  => tryRgns cur cIdx rs

        tryFns : ModState -> Nat -> Nat -> Maybe ModState
        tryFns _ _ Z = Nothing
        tryFns cur i (S rem) =
          if elem i cur.dead then tryFns cur (S i) rem
          else case nthList i cur.mod.fns of
                 Nothing => tryFns cur (S i) rem
                 Just fg =>
                   case tryRgns cur i fg.regions of
                     Just nxt => Just nxt
                     Nothing  => tryFns cur (S i) rem

        go : Nat -> ModState -> Bool -> (ModState, Bool)
        go Z cur anyC = (cur, anyC)
        go (S k) cur anyC =
          case tryFns cur 0 (length cur.mod.fns) of
            Nothing  => (cur, anyC)
            Just nxt => go k nxt True

    dceLiveFns : ModState -> ModState
    dceLiveFns st =
      let fns' = map (\(i, f) => if elem i st.dead then f else conservativeDce tenv f)
                     (withIdx st.mod.fns)
      in { mod := { fns := fns' } st.mod } st

    rounds : Nat -> ModState -> ModState
    rounds Z st = st
    rounds (S r) st =
      if st.totalSpecs >= 128 then st
      else
        let infos = map (\(i, f) => (i, if elem i st.dead then emptyInlineInfo else classifyFn f))
                        (withIdx st.mod.fns)
            (st1, anyC) = specOneRound st infos 64
        in if not anyC then st1
           else
             let st2 = dceLiveFns st1
                 st3 = runInlinePeel tenv 64 st2
             in rounds r st3

-- Prune dead functions & reindex every ArgCall fnIdx to dense 0..M-1
compactLiveFunctions : List Nat -> UIRModule -> UIRModule
compactLiveFunctions dead mod =
  let liveFns = map Builtin.snd (filter (\(i, _) => not (elem i dead)) (withIdx mod.fns))
      nameIdx = map (\(i, f) => (f.fnName, i)) (withIdx liveFns)
      reidx   = map (\fg =>
                  { nodes := map (\nd =>
                      if isCallNode nd then
                        case nd.arg of
                          ArgCall _ nm =>
                            case lookupAssoc nm nameIdx of
                              Just ni => { arg := ArgCall ni nm } nd
                              Nothing => nd
                          _ => nd
                      else nd) fg.nodes } fg) liveFns
  in { fns := reidx } mod

||| Run the complete pre-rewrite inlining, peeling, dispatch fusion, invariant
||| constructor specialization, and non-escaping memo inlining pass.
public export
inlineModuleWithStats : TypeEnv -> UIRModule -> (UIRModule, InlineStats)
inlineModuleWithStats tenv mod0 =
  let -- Initial per-fn cleanup (dense IDs, local con/field folding, joins, bool switches, DCE)
      (initFns, j0) = cleanInit mod0.fns
      mod1 = { fns := initFns } mod0
      st0  = MkModState mod1 [] [] [] 0 ({ joinsSimplified := j0 } emptyInlineStats)
      st1  = if length mod1.fns < 2 then st0 else runInlinePeel tenv 128 st0
      st2  = if length mod1.fns < 2 then st1 else runFuseDispatches st1
      st3  = if length mod1.fns < 2 then st2 else runSpecializeCtors tenv st2
      mod2 = compactLiveFunctions st3.dead st3.mod
      -- Final non-escaping memo inlining across every surviving function
      (fnsFinal, mFinal) = inlineMemosAll mod2.fns
      modFinal = { fns := fnsFinal } mod2
      statsFinal = { memosInlined $= (+ mFinal) } st3.stats
  in (modFinal, statsFinal)
  where
    cleanInit : List FnGraph -> (List FnGraph, Nat)
    cleanInit [] = ([], 0)
    cleanInit (fg :: rest) =
      let g1      = normalizeDenseIds fg
          g2      = foldLocalConFields mod0 g1
          (g3, j) = simplifyJoins g2
          g3b     = Builtin.fst (ifConvertPureSwitches g3)
          g4      = Builtin.fst (collapseBoolSwitches g3b)
          g5      = conservativeDce tenv g4
          (rs, jr) = cleanInit rest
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
