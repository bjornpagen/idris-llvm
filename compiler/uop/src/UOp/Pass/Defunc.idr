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

sortLiftOrder : List LambdaSite -> List Nat
sortLiftOrder lams = go (indexFrom 0 lams) []
  where
    ins : (Nat, LambdaSite) -> List (Nat, LambdaSite) -> List (Nat, LambdaSite)
    ins x [] = [x]
    ins x (y :: ys) = if siteBefore (Builtin.snd x) (Builtin.snd y) then x :: y :: ys else y :: ins x ys

    go : List (Nat, LambdaSite) -> List (Nat, LambdaSite) -> List Nat
    go [] acc        = map Builtin.fst acc
    go (x :: xs) acc = go xs (ins x acc)

record OrigFnState where
  constructor MkOrigFnState
  graph   : FnGraph
  rmNodes : List UOpId
  rmRgns  : List RegionId
  dirty   : Bool

updateListAt : Nat -> (a -> a) -> List a -> List a
updateListAt _ _ [] = []
updateListAt Z f (x :: xs) = f x :: xs
updateListAt (S k) f (x :: xs) = x :: updateListAt k f xs

liftOneLambda : Nat -> List OrigFnState -> List LambdaSite -> List ClosFamily ->
                Nat -> (List OrigFnState, List LambdaSite, Maybe FnGraph)
liftOneLambda nextFnIdx origs lams fams siteIdx =
  case listNth siteIdx lams of
    Nothing => (origs, lams, Nothing)
    Just site =>
      case (listNth site.fnIdx origs, lookupFamily site.closId fams) of
        (Just st, Just fam) =>
          let orig = st.graph
              subRgns = site.bodyRgn
                     :: map (.rgnId)
                          (filter (\rn => rn.rgnId /= site.bodyRgn
                                       && not (elem rn.rgnId st.rmRgns)
                                       && isInSubtree orig rn.rgnId site.bodyRgn) orig.regions)
              subNodes = map (.nodeId)
                           (filter (\nd => not (elem nd.nodeId st.rmNodes)
                                        && elem nd.home subRgns) orig.nodes)
              rMap = map (\(newId, oldId) => (oldId, newId)) (indexFrom 0 subRgns)
              nMap = map (\(newId, oldId) => (oldId, newId)) (indexFrom 0 subNodes)
              liftedParams = case lookupRegion site.bodyRgn orig.regions of
                               Nothing => []
                               Just br => map (\pid =>
                                 case lookupNode pid orig.nodes of
                                   Nothing => (TUnit, Owned)
                                   Just pn =>
                                     let mode = case pn.arg of
                                                  ArgParamSlot _ m => m
                                                  _ => Owned
                                     in (pn.ty, mode)) br.params
              liftedRet = fromMaybe (fromMaybe TUnit fam.retTy) site.retTy
              liftedRgns = mapMaybe (\oldR =>
                             case lookupRegion oldR orig.regions of
                               Nothing => Nothing
                               Just rn =>
                                 let newId = lookupIdMap oldR rMap
                                     par'  = if oldR == site.bodyRgn then Nothing
                                             else map (\p => lookupIdMap p rMap) rn.parent
                                     knd'  = if oldR == site.bodyRgn then RgnFnBody else rn.kind
                                     ps'   = map (\p => lookupIdMap p nMap) rn.params
                                     ss'   = map (\s => lookupIdMap s nMap) rn.stmts
                                     tm'   = lookupIdMap rn.term nMap
                                 in Just (MkRegionNode newId par' knd' ps' ss' tm')) subRgns
              liftedNodes = mapMaybe (\oldU =>
                              case lookupNode oldU orig.nodes of
                                Nothing => Nothing
                                Just nd =>
                                  let newId = lookupIdMap oldU nMap
                                      hm'   = lookupIdMap nd.home rMap
                                      ss'   = map (\s => lookupIdMap s nMap) nd.src
                                      ag'   = remapArgRegions rMap nd.arg
                                  in Just (MkUOpNode newId nd.op nd.flags nd.ty hm' ss' ag')) subNodes
              liftedFn = MkFnGraph site.liftedName liftedParams liftedRet 0 liftedNodes liftedRgns
              isZeroCap = isNil site.capTys
              -- Keep `nd.ty = TClosure cid` until Step 6 so Step 5 recognizes every OpApply.
              rewrittenNodes = map (\nd =>
                                 if nd.nodeId /= site.lamNodeId then nd
                                 else if isZeroCap
                                   then { op := OpConst, src := [], arg := ArgConst (CAtom fam.sumId site.ctorId) } nd
                                   else { op := OpCon, arg := ArgCon fam.sumId site.ctorId 0 } nd) orig.nodes
              rewrittenRgns = if isZeroCap
                                then map (\rn => { stmts := filter (/= site.lamNodeId) rn.stmts } rn) orig.regions
                                else orig.regions
              orig' = { nodes := rewrittenNodes, regions := rewrittenRgns } orig
              st' = MkOrigFnState orig' (subNodes ++ st.rmNodes) (subRgns ++ st.rmRgns) True
              origs' = updateListAt site.fnIdx (\_ => st') origs
              lams'  = updateListAt siteIdx (\s => { liftedFnIdx := nextFnIdx } s) lams
          in (origs', lams', Just liftedFn)
        _ => (origs, lams, Nothing)

liftAllLambdas : Nat -> List FnGraph -> List LambdaSite -> List ClosFamily ->
                 (List FnGraph, List LambdaSite, List FnGraph, Nat)
liftAllLambdas origCnt origFns lams fams =
  let initStates = map (\fg => MkOrigFnState fg [] [] False) origFns
      order = sortLiftOrder lams
      (finalStates, finalLams, liftedRev, liftedCnt) = go origCnt order initStates lams [] 0
      compactedOrigs = map (\st => if st.dirty then compactFnGraph st.graph st.rmNodes st.rmRgns else st.graph) finalStates
  in (compactedOrigs, finalLams, reverse liftedRev, liftedCnt)
  where
    go : Nat -> List Nat -> List OrigFnState -> List LambdaSite -> List FnGraph -> Nat ->
         (List OrigFnState, List LambdaSite, List FnGraph, Nat)
    go _ [] sts ls acc cnt = (sts, ls, acc, cnt)
    go nextIdx (idx :: rest) sts ls acc cnt =
      case liftOneLambda nextIdx sts ls fams idx of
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

buildDispatcher : ClosFamily -> List LambdaSite -> FnGraph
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
         case listNth onlyIdx allLams of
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
      case listNth idx allLams of
        Nothing => emitSwitchArms closP argPs rest b
        Just site =>
          let armId = b.nextRgn
              b1    = { nextRgn := S armId } b
              (stmts, termId, b2) = emitArm armId closP argPs site b1
              armRn = MkRegionNode armId (Just 0) RgnSwitchArm [] stmts termId
              b3    = { rgnsRev := armRn :: b2.rgnsRev } b2
              (more, b4) = emitSwitchArms closP argPs rest b3
          in ((cast site.ctorId, armId) :: more, b4)

buildAllDispatchers : Nat -> List Nat -> List ClosFamily -> List LambdaSite ->
                      (List ClosFamily, List FnGraph, Nat)
buildAllDispatchers _ [] fams _ = (fams, [], 0)
buildAllDispatchers nextIdx (cid :: rest) fams lams =
  case lookupFamily cid fams of
    Nothing => buildAllDispatchers nextIdx rest fams lams
    Just fam =>
      let disp  = buildDispatcher fam lams
          fams1 = upsertFamily cid (\f => { dispatchFnIdx := nextIdx } f) fams
          (fams2, more, cnt) = buildAllDispatchers (S nextIdx) rest fams1 lams
      in (fams2, disp :: more, S cnt)

-- Step 5: Rewrite OpApply -> OpCall

rewriteAppliesInFn : List ClosFamily -> FnGraph -> (FnGraph, List UOpId, Nat)
rewriteAppliesInFn fams fg =
  let (nodesRev, dispIds, cnt) = go fg.nodes [] [] 0
  in ({ nodes := reverse nodesRev } fg, dispIds, cnt)
  where
    go : List UOpNode -> List UOpNode -> List UOpId -> Nat -> (List UOpNode, List UOpId, Nat)
    go [] acc ids cnt = (acc, ids, cnt)
    go (nd :: rest) acc ids cnt =
      case (nd.op, nd.src) of
        (OpApply, closU :: _) =>
          case lookupNode closU fg.nodes of
            Just cn =>
              case cn.ty of
                TClosure cid =>
                  case lookupFamily cid fams of
                    Just fam =>
                      let nd' = { op := OpCall, arg := ArgCall fam.dispatchFnIdx fam.dispatchName } nd
                      in go rest (nd' :: acc) (nd.nodeId :: ids) (S cnt)
                    Nothing => go rest (nd :: acc) ids cnt
                _ => go rest (nd :: acc) ids cnt
            Nothing => go rest (nd :: acc) ids cnt
        _ => go rest (nd :: acc) ids cnt

-- Step 6: Rewrite TClosure -> TSum globally

rewriteFnTypes : List (Nat, Nat) -> FnGraph -> FnGraph
rewriteFnTypes c2s fg =
  { retTy  := rewriteClosureTy c2s fg.retTy
  , params := map (\(t, m) => (rewriteClosureTy c2s t, m)) fg.params
  , nodes  := map (\nd => { ty := rewriteClosureTy c2s nd.ty } nd) fg.nodes
  } fg

rewriteSumTypes : List (Nat, Nat) -> List (Nat, List (List Ty)) -> List (Nat, List (List Ty))
rewriteSumTypes c2s = map (\(sid, cs) => (sid, map (rewriteClosureTyList c2s) cs))

-- Step 7: Tail-position dispatched Apply -> OpTailCall promotion

lastOpt : List a -> Maybe a
lastOpt []        = Nothing
lastOpt [x]       = Just x
lastOpt (_ :: xs) = lastOpt xs

initSafe : List a -> List a
initSafe []        = []
initSafe [_]       = []
initSafe (x :: xs) = x :: initSafe xs

countUses : UOpId -> List UOpNode -> Nat
countUses target = go 0
  where
    countIn : List UOpId -> Nat -> Nat
    countIn [] acc = acc
    countIn (u :: us) acc = countIn us (if u == target then S acc else acc)

    go : Nat -> List UOpNode -> Nat
    go acc [] = acc
    go acc (nd :: rest) = go (countIn nd.src acc) rest

promoteTailAppliesFn : List FnGraph -> List UOpId -> FnGraph -> FnGraph
promoteTailAppliesFn allFns dispIds fg =
  if isNil dispIds then fg
  else
    let (promoted, rgns', nodeUpdates, rmNodes) = scanRgns fg.regions False [] [] []
    in if not promoted then fg
       else
         let nodes' = map (\nd => case lookup nd.nodeId nodeUpdates of
                                    Just rep => rep
                                    Nothing  => nd) fg.nodes
         in compactFnGraph ({ nodes := nodes', regions := rgns' } fg) rmNodes []
  where
    scanRgns : List RegionNode -> Bool -> List RegionNode -> List (UOpId, UOpNode) -> List UOpId ->
               (Bool, List RegionNode, List (UOpId, UOpNode), List UOpId)
    scanRgns [] prom rgnsRev upds rms = (prom, reverse rgnsRev, upds, rms)
    scanRgns (rn :: rest) prom rgnsRev upds rms =
      if not (isFnReturningRegion fg rn.rgnId)
        then scanRgns rest prom (rn :: rgnsRev) upds rms
        else case (lastOpt rn.stmts, lookupNode rn.term fg.nodes) of
          (Just cid, Just term) =>
            if term.op == OpReturn && term.src == [cid] && elem cid dispIds && countUses cid fg.nodes == 1
              then case lookupNode cid fg.nodes of
                Just cnd =>
                  case (cnd.op, cnd.arg) of
                    (OpCall, ArgCall dispIdx _) =>
                      case listNth dispIdx allFns of
                        Just disp =>
                          if disp.retTy == fg.retTy && length cnd.src == length disp.params
                            then
                              let term' = { op := OpTailCall, ty := TUnit, src := cnd.src, arg := cnd.arg } term
                                  rn'   = { stmts := initSafe rn.stmts } rn
                              in scanRgns rest True (rn' :: rgnsRev) ((term.nodeId, term') :: upds) (cid :: rms)
                            else scanRgns rest prom (rn :: rgnsRev) upds rms
                        Nothing => scanRgns rest prom (rn :: rgnsRev) upds rms
                    _ => scanRgns rest prom (rn :: rgnsRev) upds rms
                Nothing => scanRgns rest prom (rn :: rgnsRev) upds rms
              else scanRgns rest prom (rn :: rgnsRev) upds rms
          _ => scanRgns rest prom (rn :: rgnsRev) upds rms

-- Main entrypoints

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
             (compactedOrigs, liftedLams, liftedFns, lambdasLowered) =
               liftAllLambdas plan.origFnCount mod1.fns plan.allLambdas plan.families
             fnsAfterLift = compactedOrigs ++ liftedFns
             (famsWithDisp, dispFns, dispCreated) =
               buildAllDispatchers (length fnsAfterLift) plan.sortedClosIds plan.families liftedLams
             fnsWithDisp = fnsAfterLift ++ dispFns
             (fnsApplied, dispLists, appliesDispatched) = rewriteAllApplies famsWithDisp fnsWithDisp
             fnsTyped = map (rewriteFnTypes plan.closToSum) fnsApplied
             sumsTyped = rewriteSumTypes plan.closToSum sumsWithClos
             fnsPromoted = zipPromote fnsTyped fnsTyped dispLists
             outMod = MkUIRModule mod1.entryName sumsTyped fnsPromoted
             stats = MkDefuncStats lambdasLowered appliesDispatched sumsCreated dispCreated
         in (outMod, stats)
  where
    rewriteAllApplies : List ClosFamily -> List FnGraph -> (List FnGraph, List (List UOpId), Nat)
    rewriteAllApplies _ [] = ([], [], 0)
    rewriteAllApplies fams (fg :: rest) =
      let (fg1, ids, c1) = rewriteAppliesInFn fams fg
          (fgs, idss, c2) = rewriteAllApplies fams rest
      in (fg1 :: fgs, ids :: idss, c1 + c2)

    zipPromote : List FnGraph -> List FnGraph -> List (List UOpId) -> List FnGraph
    zipPromote _ [] _ = []
    zipPromote allFns (fg :: rest) [] = fg :: zipPromote allFns rest []
    zipPromote allFns (fg :: rest) (ds :: dss) =
      promoteTailAppliesFn allFns ds fg :: zipPromote allFns rest dss

||| Pure closure defunctionalization pass (`PhPreDefunc -> PhPostDefunc`).
public export
defunctionalizeModule : UIRModule -> UIRModule
defunctionalizeModule m = Builtin.fst (defunctionalizeModuleWithStats m)
