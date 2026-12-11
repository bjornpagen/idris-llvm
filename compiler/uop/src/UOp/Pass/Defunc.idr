-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total closure defunctionalization lowering (`PhPreDefunc -> PhPostDefunc`).
|||
||| Lifts lambda bodies deepest-first into top-level `__idris_lam_<fn>_<node>`
||| functions, lowers 0-capture lambdas to pure `OpConst (CAtom ...)` and
||| capturing lambdas to `OpCon`, synthesizes `__idris_apply_clos_<cid>`
||| dispatchers (`OpTag` + `OpSwitch` + `OpField` unpacking), rewrites
||| `OpApply` -> `OpCall`, rewrites every `TClosure` -> `TSum`, and promotes
||| tail-position applies to `OpTailCall`.
module UOp.Pass.Defunc

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.DefuncCollect
import UOp.Pass.Layout
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- Step 3: Deepest-first lambda lifting + OpLambda -> OpCon / OpConst(CAtom)

siteBefore : LambdaSite -> LambdaSite -> Bool
siteBefore a b =
  if a.depth /= b.depth then a.depth > b.depth
  else if a.fnIdx /= b.fnIdx then a.fnIdx < b.fnIdx
  else a.lamNodeId < b.lamNodeId

mergeSites : List (Nat, LambdaSite) -> List (Nat, LambdaSite) -> List (Nat, LambdaSite)
mergeSites [] ys = ys
mergeSites xs [] = xs
mergeSites (x :: xs) (y :: ys) =
  if siteBefore (Builtin.snd x) (Builtin.snd y)
    then x :: mergeSites xs (y :: ys)
    else y :: mergeSites (x :: xs) ys

mergePairs : List (List (Nat, LambdaSite)) -> List (List (Nat, LambdaSite))
mergePairs (a :: b :: rest) = mergeSites a b :: mergePairs rest
mergePairs xs               = xs

sortLiftOrder : List LambdaSite -> List Nat
sortLiftOrder [] = []
sortLiftOrder lams =
  let runs = map (\x => [x]) (indexFrom 0 lams)
  in map Builtin.fst (go (S (length runs)) runs)
  where
    go : Nat -> List (List (Nat, LambdaSite)) -> List (Nat, LambdaSite)
    go _ []        = []
    go _ [only]    = only
    go Z (x :: _)  = x
    go (S k) xs    = go k (mergePairs xs)

record OrigFnState where
  constructor MkOrigFnState
  graph       : FnGraph
  nodeMap     : NatMap UOpNode
  rgnMap      : NatMap RegionNode
  childMap    : NatMap (List RegionId)
  nodesByRgn  : NatMap (List UOpId)
  rgnLimit    : Nat
  rmNodes     : NatSet
  rmRgns      : NatSet
  zeroCapLams : NatSet
  dirty       : Bool

buildChildMap : List RegionNode -> NatMap (List RegionId)
buildChildMap rgns = go (reverse rgns) nmEmpty
  where
    go : List RegionNode -> NatMap (List RegionId) -> NatMap (List RegionId)
    go [] acc = acc
    go (rn :: rest) acc =
      case rn.parent of
        Nothing => go rest acc
        Just p  => go rest (nmCons p rn.rgnId acc)

buildNodesByRgn : List UOpNode -> NatMap (List UOpId)
buildNodesByRgn nds = go (reverse nds) nmEmpty
  where
    go : List UOpNode -> NatMap (List UOpId) -> NatMap (List UOpId)
    go [] acc = acc
    go (nd :: rest) acc = go rest (nmCons nd.home nd.nodeId acc)

mkOrigFnState : FnGraph -> OrigFnState
mkOrigFnState fg =
  MkOrigFnState fg (nodeMapOf fg) (rgnMapOf fg)
                (buildChildMap fg.regions) (buildNodesByRgn fg.nodes)
                (S (length fg.regions)) nsEmpty nsEmpty nsEmpty False

collectLiveSubtree : Nat -> NatMap (List RegionId) -> NatSet -> RegionId -> List RegionId
collectLiveSubtree limit childMap rmRgns rootR = go limit [rootR] nsEmpty []
  where
    pushKids : List RegionId -> List RegionId -> List RegionId
    pushKids [] stk = stk
    pushKids (c :: cs) stk =
      if nsMember c rmRgns then pushKids cs stk else c :: pushKids cs stk

    go : Nat -> List RegionId -> NatSet -> List RegionId -> List RegionId
    go _ [] _ acc = reverse acc
    go Z _ _ acc = reverse acc
    go (S fuel) (r :: stk) vis acc =
      if nsMember r vis then go fuel stk vis acc
      else
        let kids = fromMaybe [] (nmLookup r childMap)
        in go fuel (pushKids kids stk) (nsInsert r vis) (r :: acc)

collectSubNodes : List RegionId -> NatMap (List UOpId) -> NatSet -> List UOpId
collectSubNodes rgns byRgn rmNodes = goR rgns []
  where
    addLive : List UOpId -> List UOpId -> List UOpId
    addLive [] acc = acc
    addLive (u :: us) acc =
      if nsMember u rmNodes then addLive us acc else addLive us (u :: acc)

    goR : List RegionId -> List UOpId -> List UOpId
    goR [] acc = reverse acc
    goR (r :: rs) acc =
      goR rs (addLive (fromMaybe [] (nmLookup r byRgn)) acc)

buildOldToNew : Nat -> List Nat -> NatMap Nat -> NatMap Nat
buildOldToNew _ [] acc = acc
buildOldToNew nextId (old :: rest) acc = buildOldToNew (S nextId) rest (nmInsert old nextId acc)

insertAllNats : List Nat -> NatSet -> NatSet
insertAllNats [] s = s
insertAllNats (x :: xs) s = insertAllNats xs (nsInsert x s)

liftOneLambda : Nat -> NatMap OrigFnState -> NatMap LambdaSite -> NatMap ClosFamily ->
                Nat -> (NatMap OrigFnState, NatMap LambdaSite, Maybe FnGraph)
liftOneLambda nextFnIdx origs lams fams siteIdx =
  case nmLookup siteIdx lams of
    Nothing => (origs, lams, Nothing)
    Just site =>
      case (nmLookup site.fnIdx origs, nmLookup site.closId fams) of
        (Just st, Just fam) =>
          let subRgns  = collectLiveSubtree st.rgnLimit st.childMap st.rmRgns site.bodyRgn
              subNodes = collectSubNodes subRgns st.nodesByRgn st.rmNodes
              rMap     = buildOldToNew 0 subRgns nmEmpty
              nMap     = buildOldToNew 0 subNodes nmEmpty
              liftedParams = case nmLookup site.bodyRgn st.rgnMap of
                               Nothing => []
                               Just br => map (\pid =>
                                 case nmLookup pid st.nodeMap of
                                   Nothing => (TUnit, Owned)
                                   Just pn =>
                                     let mode = case pn.arg of
                                                  ArgParamSlot _ m => m
                                                  _ => Owned
                                     in (pn.ty, mode)) br.params
              liftedRet = fromMaybe (fromMaybe TUnit fam.retTy) site.retTy
              liftedRgns = mapMaybe (\oldR =>
                             case nmLookup oldR st.rgnMap of
                               Nothing => Nothing
                               Just rn =>
                                 let newId = lookupIdMapM oldR rMap
                                     par'  = if oldR == site.bodyRgn then Nothing
                                             else map (\p => lookupIdMapM p rMap) rn.parent
                                     knd'  = if oldR == site.bodyRgn then RgnFnBody else rn.kind
                                     ps'   = map (\p => lookupIdMapM p nMap) rn.params
                                     liveSt = if nsIsEmpty st.zeroCapLams then rn.stmts
                                              else filter (\s => not (nsMember s st.zeroCapLams)) rn.stmts
                                     ss'   = map (\s => lookupIdMapM s nMap) liveSt
                                     tm'   = lookupIdMapM rn.term nMap
                                 in Just (MkRegionNode newId par' knd' ps' ss' tm')) subRgns
              liftedNodes = mapMaybe (\oldU =>
                              case nmLookup oldU st.nodeMap of
                                Nothing => Nothing
                                Just nd =>
                                  let newId = lookupIdMapM oldU nMap
                                      hm'   = lookupIdMapM nd.home rMap
                                      ss'   = map (\s => lookupIdMapM s nMap) nd.src
                                      ag'   = remapArgRegionsM rMap nd.arg
                                  in Just (MkUOpNode newId nd.op nd.flags nd.ty hm' ss' ag')) subNodes
              liftedFn = MkFnGraph site.liftedName liftedParams liftedRet 0 liftedNodes liftedRgns
              isZeroCap = isNil site.capTys
              -- Keep `nd.ty = TClosure cid` until Step 6 so Step 5 recognizes every OpApply.
              nodeMap' = case nmLookup site.lamNodeId st.nodeMap of
                           Nothing => st.nodeMap
                           Just lamNd =>
                             let rew = if isZeroCap
                                         then { op := OpConst, src := [], arg := ArgConst (CAtom fam.sumId site.ctorId) } lamNd
                                         else { op := OpCon, arg := ArgCon fam.sumId site.ctorId 0 } lamNd
                             in nmInsert site.lamNodeId rew st.nodeMap
              zeroCap' = if isZeroCap then nsInsert site.lamNodeId st.zeroCapLams else st.zeroCapLams
              st' = { nodeMap     := nodeMap'
                    , rmNodes     := insertAllNats subNodes st.rmNodes
                    , rmRgns      := insertAllNats subRgns st.rmRgns
                    , zeroCapLams := zeroCap'
                    , dirty       := True
                    } st
              origs' = nmInsert site.fnIdx st' origs
              lams'  = nmInsert siteIdx ({ liftedFnIdx := nextFnIdx } site) lams
          in (origs', lams', Just liftedFn)
        _ => (origs, lams, Nothing)

finalizeOrigState : OrigFnState -> FnGraph
finalizeOrigState st =
  if not st.dirty then st.graph
  else
    let nds' = map (\nd => fromMaybe nd (nmLookup nd.nodeId st.nodeMap)) st.graph.nodes
        rgs' = if nsIsEmpty st.zeroCapLams then st.graph.regions
               else map (\rn => { stmts := filter (\s => not (nsMember s st.zeroCapLams)) rn.stmts } rn) st.graph.regions
    in compactFnGraphSets ({ nodes := nds', regions := rgs' } st.graph) st.rmNodes st.rmRgns

liftAllLambdas : Nat -> List FnGraph -> List LambdaSite -> NatMap ClosFamily ->
                 (List FnGraph, NatMap LambdaSite, List FnGraph, Nat)
liftAllLambdas origCnt origFns lams famsMap =
  let initStates = nmFromIndexed 0 (map mkOrigFnState origFns)
      lamsMap0   = nmFromIndexed 0 lams
      order      = sortLiftOrder lams
      (finalStates, finalLams, liftedRev, liftedCnt) = go origCnt order initStates lamsMap0 [] 0
      compactedOrigs = map finalizeOrigState (nmValues finalStates)
  in (compactedOrigs, finalLams, reverse liftedRev, liftedCnt)
  where
    go : Nat -> List Nat -> NatMap OrigFnState -> NatMap LambdaSite -> List FnGraph -> Nat ->
         (NatMap OrigFnState, NatMap LambdaSite, List FnGraph, Nat)
    go _ [] sts ls acc cnt = (sts, ls, acc, cnt)
    go nextIdx (idx :: rest) sts ls acc cnt =
      case liftOneLambda nextIdx sts ls famsMap idx of
        (sts1, ls1, Just lfn) => go (S nextIdx) rest sts1 ls1 (lfn :: acc) (S cnt)
        (sts1, ls1, Nothing)  => go nextIdx rest sts1 ls1 acc cnt

-- Step 4: Synthesize `__idris_apply_clos_<cid>` dispatchers

record DispBuild where
  constructor MkDispBuild
  nextNode : UOpId
  nextRgn  : RegionId
  nodesRev : List UOpNode
  rgnsRev  : List RegionNode

dispAddNode : Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> DispBuild -> (UOpId, DispBuild)
dispAddNode o t h ss a b =
  (b.nextNode, { nextNode := S b.nextNode, nodesRev := MkUOpNode b.nextNode o 0 t h ss a :: b.nodesRev } b)

buildDispatcher : ClosFamily -> NatMap LambdaSite -> FnGraph
buildDispatcher fam allLams =
  let aTys   = fromMaybe [] fam.argTys
      retT   = fromMaybe TUnit fam.retTy
      fnPars = (TSum fam.sumId, Owned) :: map (\t => (t, Owned)) aTys
      b0     = MkDispBuild 0 1 [] []
      (closP, b1) = dispAddNode OpParam (TSum fam.sumId) 0 [] (ArgParamSlot 0 Owned) b0
      (argPs, b2) = emitArgParams 1 aTys b1
      rootPs = closP :: argPs
  in case fam.lambdaIndices of
       [] =>
         let (crId, b3) = dispAddNode OpCrash TUnit 0 [] (ArgCrash CrashNoClauseMatched (MkLoc "" 0 0)) b2
             r0 = MkRegionNode 0 Nothing RgnFnBody rootPs [] crId
         in MkFnGraph fam.dispatchName fnPars retT 0 (reverse b3.nodesRev) [r0]
       [onlyIdx] =>
         case nmLookup onlyIdx allLams of
           Nothing =>
             let (crId, b3) = dispAddNode OpCrash TUnit 0 [] (ArgCrash CrashNoClauseMatched (MkLoc "" 0 0)) b2
                 r0 = MkRegionNode 0 Nothing RgnFnBody rootPs [] crId
             in MkFnGraph fam.dispatchName fnPars retT 0 (reverse b3.nodesRev) [r0]
           Just site =>
             let (stmts, termId, b3) = emitArm 0 closP argPs site b2
                 r0 = MkRegionNode 0 Nothing RgnFnBody rootPs stmts termId
             in MkFnGraph fam.dispatchName fnPars retT 0 (reverse b3.nodesRev) [r0]
       idxs@(_ :: _ :: _) =>
         let (tagId, b3) = dispAddNode OpTag (TInt W32 Unsigned) 0 [closP] ArgNone b2
             (arms, b4)  = emitSwitchArms closP argPs idxs b3
             defId       = b4.nextRgn
             b5          = { nextRgn := S defId } b4
             (unrId, b6) = dispAddNode OpUnreachable TUnit defId [] (ArgUnreachable True) b5
             defRn       = MkRegionNode defId (Just 0) RgnSwitchArm [] [] unrId
             b7          = { rgnsRev := defRn :: b6.rgnsRev } b6
             (swId, b8)  = dispAddNode OpSwitch TUnit 0 [tagId] (ArgSwitch arms defId) b7
             r0          = MkRegionNode 0 Nothing RgnFnBody rootPs [tagId] swId
         in MkFnGraph fam.dispatchName fnPars retT 0 (reverse b8.nodesRev) (r0 :: reverse b8.rgnsRev)
  where
    emitArgParams : Nat -> List Ty -> DispBuild -> (List UOpId, DispBuild)
    emitArgParams _ [] b = ([], b)
    emitArgParams slot (t :: ts) b =
      let (p, b1) = dispAddNode OpParam t 0 [] (ArgParamSlot slot Owned) b
          (ps, b2) = emitArgParams (S slot) ts b1
      in (p :: ps, b2)

    emitCapFields : RegionId -> UOpId -> Nat -> Nat -> List Ty -> DispBuild -> (List UOpId, DispBuild)
    emitCapFields _ _ _ _ [] b = ([], b)
    emitCapFields rid closP ctorId fi (ct :: cts) b =
      let (fId, b1) = dispAddNode OpField ct rid [closP] (ArgField fam.sumId ctorId fi) b
          (fs, b2)  = emitCapFields rid closP ctorId (S fi) cts b1
      in (fId :: fs, b2)

    emitArm : RegionId -> UOpId -> List UOpId -> LambdaSite -> DispBuild -> (List UOpId, UOpId, DispBuild)
    emitArm rid closP argPs site b =
      let (fIds, b1) = emitCapFields rid closP site.ctorId 0 site.capTys b
          (tcId, b2) = dispAddNode OpTailCall TUnit rid (argPs ++ fIds) (ArgCall site.liftedFnIdx site.liftedName) b1
      in (fIds, tcId, b2)

    emitSwitchArms : UOpId -> List UOpId -> List Nat -> DispBuild -> (List (Integer, RegionId), DispBuild)
    emitSwitchArms _ _ [] b = ([], b)
    emitSwitchArms closP argPs (idx :: rest) b =
      case nmLookup idx allLams of
        Nothing => emitSwitchArms closP argPs rest b
        Just site =>
          let armId = b.nextRgn
              b1    = { nextRgn := S armId } b
              (stmts, termId, b2) = emitArm armId closP argPs site b1
              armRn = MkRegionNode armId (Just 0) RgnSwitchArm [] stmts termId
              b3    = { rgnsRev := armRn :: b2.rgnsRev } b2
              (more, b4) = emitSwitchArms closP argPs rest b3
          in ((cast site.ctorId, armId) :: more, b4)

buildAllDispatchers : Nat -> List Nat -> NatMap ClosFamily -> NatMap LambdaSite ->
                      (NatMap ClosFamily, List FnGraph, Nat)
buildAllDispatchers _ [] fams _ = (fams, [], 0)
buildAllDispatchers nextIdx (cid :: rest) fams lams =
  case nmLookup cid fams of
    Nothing => buildAllDispatchers nextIdx rest fams lams
    Just fam =>
      let disp  = buildDispatcher fam lams
          fams1 = nmInsert cid ({ dispatchFnIdx := nextIdx } fam) fams
          (fams2, more, cnt) = buildAllDispatchers (S nextIdx) rest fams1 lams
      in (fams2, disp :: more, S cnt)

-- Step 5: Rewrite OpApply -> OpCall

fnHasApply : FnGraph -> Bool
fnHasApply fg = go fg.nodes
  where
    go : List UOpNode -> Bool
    go [] = False
    go (nd :: rest) = nd.op == OpApply || go rest

rewriteAppliesInFn : NatMap ClosFamily -> FnGraph -> (FnGraph, List UOpId, Nat)
rewriteAppliesInFn fams fg =
  if not (fnHasApply fg) then (fg, [], 0)
  else
    let nm = nodeMapOf fg
        (nodesRev, dispIds, cnt) = go nm fg.nodes [] [] 0
    in ({ nodes := reverse nodesRev } fg, dispIds, cnt)
  where
    go : NatMap UOpNode -> List UOpNode -> List UOpNode -> List UOpId -> Nat ->
         (List UOpNode, List UOpId, Nat)
    go _ [] acc ids cnt = (acc, ids, cnt)
    go nm (nd :: rest) acc ids cnt =
      case (nd.op, nd.src) of
        (OpApply, closU :: _) =>
          case nmLookup closU nm of
            Just cn =>
              case cn.ty of
                TClosure cid =>
                  case nmLookup cid fams of
                    Just fam =>
                      let nd' = { op := OpCall, arg := ArgCall fam.dispatchFnIdx fam.dispatchName } nd
                      in go nm rest (nd' :: acc) (nd.nodeId :: ids) (S cnt)
                    Nothing => go nm rest (nd :: acc) ids cnt
                _ => go nm rest (nd :: acc) ids cnt
            Nothing => go nm rest (nd :: acc) ids cnt
        _ => go nm rest (nd :: acc) ids cnt

-- Step 6: Rewrite TClosure -> TSum globally

rewriteFnTypes : NatMap Nat -> FnGraph -> FnGraph
rewriteFnTypes c2s fg =
  { retTy  := rewriteClosureTyMap c2s fg.retTy
  , params := map (\(t, m) => (rewriteClosureTyMap c2s t, m)) fg.params
  , nodes  := map (\nd => { ty := rewriteClosureTyMap c2s nd.ty } nd) fg.nodes
  } fg

rewriteSumTypes : NatMap Nat -> List (Nat, List (List Ty)) -> List (Nat, List (List Ty))
rewriteSumTypes c2s = map (\(sid, cs) => (sid, map (rewriteClosureTyListMap c2s) cs))

-- Step 7: Tail-position dispatched Apply -> OpTailCall promotion

lastOpt : List a -> Maybe a
lastOpt []        = Nothing
lastOpt [x]       = Just x
lastOpt (_ :: xs) = lastOpt xs

initSafe : List a -> List a
initSafe []        = []
initSafe [_]       = []
initSafe (x :: xs) = x :: initSafe xs

buildUseCounts : List UOpNode -> NatMap Nat
buildUseCounts nds = goNodes nds nmEmpty
  where
    addSrcs : List UOpId -> NatMap Nat -> NatMap Nat
    addSrcs [] acc = acc
    addSrcs (u :: us) acc = addSrcs us (nmAdd u 1 acc)

    goNodes : List UOpNode -> NatMap Nat -> NatMap Nat
    goNodes [] acc = acc
    goNodes (nd :: rest) acc = goNodes rest (addSrcs nd.src acc)

promoteTailAppliesFn : NatMap FnGraph -> List UOpId -> FnGraph -> FnGraph
promoteTailAppliesFn allFns dispIds fg =
  if isNil dispIds then fg
  else
    let dispSet = nsFromList dispIds
        nm      = nodeMapOf fg
        rm      = rgnMapOf fg
        rLim    = S (length fg.regions)
        uses    = buildUseCounts fg.nodes
        (promoted, rgns', nodeUpdates, rmSet) = scanRgns dispSet nm rm rLim uses fg.regions False [] nmEmpty nsEmpty
    in if not promoted then fg
       else
         let nodes' = map (\nd => fromMaybe nd (nmLookup nd.nodeId nodeUpdates)) fg.nodes
         in compactFnGraphSets ({ nodes := nodes', regions := rgns' } fg) rmSet nsEmpty
  where
    scanRgns : NatSet -> NatMap UOpNode -> NatMap RegionNode -> Nat -> NatMap Nat ->
               List RegionNode -> Bool -> List RegionNode -> NatMap UOpNode -> NatSet ->
               (Bool, List RegionNode, NatMap UOpNode, NatSet)
    scanRgns _ _ _ _ _ [] prom rgnsRev upds rms = (prom, reverse rgnsRev, upds, rms)
    scanRgns dSet nm rm rLim uses (rn :: rest) prom rgnsRev upds rms =
      if not (isFnReturningRegionM rLim fg.root rm rn.rgnId)
        then scanRgns dSet nm rm rLim uses rest prom (rn :: rgnsRev) upds rms
        else case (lastOpt rn.stmts, nmLookup rn.term nm) of
          (Just cid, Just term) =>
            if term.op == OpReturn && term.src == [cid] && nsMember cid dSet
               && fromMaybe 0 (nmLookup cid uses) == 1
              then case nmLookup cid nm of
                Just cnd =>
                  case (cnd.op, cnd.arg) of
                    (OpCall, ArgCall dispIdx _) =>
                      case nmLookup dispIdx allFns of
                        Just disp =>
                          if disp.retTy == fg.retTy && length cnd.src == length disp.params
                            then
                              let term' = { op := OpTailCall, ty := TUnit, src := cnd.src, arg := cnd.arg } term
                                  rn'   = { stmts := initSafe rn.stmts } rn
                              in scanRgns dSet nm rm rLim uses rest True (rn' :: rgnsRev)
                                   (nmInsert term.nodeId term' upds) (nsInsert cid rms)
                            else scanRgns dSet nm rm rLim uses rest prom (rn :: rgnsRev) upds rms
                        Nothing => scanRgns dSet nm rm rLim uses rest prom (rn :: rgnsRev) upds rms
                    _ => scanRgns dSet nm rm rLim uses rest prom (rn :: rgnsRev) upds rms
                Nothing => scanRgns dSet nm rm rLim uses rest prom (rn :: rgnsRev) upds rms
              else scanRgns dSet nm rm rLim uses rest prom (rn :: rgnsRev) upds rms
          _ => scanRgns dSet nm rm rLim uses rest prom (rn :: rgnsRev) upds rms

-- Main entrypoints

indexFamilies : List ClosFamily -> NatMap ClosFamily
indexFamilies xs = go xs nmEmpty
  where
    go : List ClosFamily -> NatMap ClosFamily -> NatMap ClosFamily
    go [] acc = acc
    go (f :: fs) acc = go fs (nmInsert f.closId f acc)

||| Defunctionalize every closure (`OpLambda`, `OpApply`, `TClosure`) in `mod`,
||| returning the transformed `PhPostDefunc` module alongside exact pass metrics.
public export
defunctionalizeModuleWithStats : UIRModule -> (UIRModule, DefuncStats)
defunctionalizeModuleWithStats mod0 =
  let prunedFns = map pruneDeadCapturesFn mod0.fns
      mod1 = { fns := prunedFns } mod0
      (plan, newSums, sumsCreated) = collectPlan mod1
  in if isNil plan.allLambdas && not plan.hasAnyApply && isNil plan.families
       then (mod1, emptyDefuncStats)
       else
         let sumsWithClos = mod1.sums ++ newSums
             famsMap0     = indexFamilies plan.families
             (compactedOrigs, liftedLams, liftedFns, lambdasLowered) =
               liftAllLambdas plan.origFnCount mod1.fns plan.allLambdas famsMap0
             fnsAfterLift = compactedOrigs ++ liftedFns
             (famsWithDisp, dispFns, dispCreated) =
               buildAllDispatchers (length fnsAfterLift) plan.sortedClosIds famsMap0 liftedLams
             fnsWithDisp = fnsAfterLift ++ dispFns
             (fnsApplied, dispLists, appliesDispatched) = rewriteAllApplies famsWithDisp fnsWithDisp
             c2sMap      = nmFromList plan.closToSum
             fnsTyped    = map (rewriteFnTypes c2sMap) fnsApplied
             sumsTyped   = rewriteSumTypes c2sMap sumsWithClos
             allFnsMap   = nmFromIndexed 0 fnsTyped
             fnsPromoted = zipPromote allFnsMap fnsTyped dispLists
             outMod      = MkUIRModule mod1.entryName sumsTyped fnsPromoted
             stats       = MkDefuncStats lambdasLowered appliesDispatched sumsCreated dispCreated
         in (outMod, stats)
  where
    rewriteAllApplies : NatMap ClosFamily -> List FnGraph -> (List FnGraph, List (List UOpId), Nat)
    rewriteAllApplies _ [] = ([], [], 0)
    rewriteAllApplies fams (fg :: rest) =
      let (fg1, ids, c1) = rewriteAppliesInFn fams fg
          (fgs, idss, c2) = rewriteAllApplies fams rest
      in (fg1 :: fgs, ids :: idss, c1 + c2)

    zipPromote : NatMap FnGraph -> List FnGraph -> List (List UOpId) -> List FnGraph
    zipPromote _ [] _ = []
    zipPromote allFns (fg :: rest) [] = fg :: zipPromote allFns rest []
    zipPromote allFns (fg :: rest) (ds :: dss) =
      promoteTailAppliesFn allFns ds fg :: zipPromote allFns rest dss

||| Pure closure defunctionalization pass (`PhPreDefunc -> PhPostDefunc`).
public export
defunctionalizeModule : UIRModule -> UIRModule
defunctionalizeModule m = Builtin.fst (defunctionalizeModuleWithStats m)
