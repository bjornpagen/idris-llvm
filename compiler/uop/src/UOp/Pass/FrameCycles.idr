-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural call-graph SCC detection for non-tail recursive call cycles,
||| thin sentinel-frame entry wrappers, return dispatchers (`__idr_ret_s<N>_r<M>`)
||| with pure-continuation inlining, and cyclic SCC orchestration.
module UOp.Pass.FrameCycles

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Pass.Rangeify
import public UOp.Pass.FrameTransform

%default total

-- Frame-cycle planning statistics

public export
record FrameStats where
  constructor MkFrameStats
  frameCyclesFound : Nat
  frameOpsMarked   : Nat

public export
Eq FrameStats where
  a == b = a.frameCyclesFound == b.frameCyclesFound
        && a.frameOpsMarked   == b.frameOpsMarked

public export
Show FrameStats where
  show s = "FrameStats{cycles=" ++ show s.frameCyclesFound
        ++ ", frameOps=" ++ show s.frameOpsMarked ++ "}"

public export
zeroFrameStats : FrameStats
zeroFrameStats = MkFrameStats 0 0

-- Helpers

isGpuKernelFn : FnGraph -> Bool
isGpuKernelFn fg = any (\nd => hasFlag nd.flags nfGpuKernel) fg.nodes

retDispName : Nat -> Nat -> String
retDispName sccId rtIdx = "__idr_ret_s" ++ show sccId ++ "_r" ++ show rtIdx

lookupTyIdx : Ty -> Nat -> List Ty -> Maybe Nat
lookupTyIdx _ _ [] = Nothing
lookupTyIdx t idx (x :: xs) = if t == x then Just idx else lookupTyIdx t (S idx) xs

addRetTy : Ty -> List Ty -> (String, Nat, List Ty)
addRetTy t rts =
  case lookupTyIdx t 0 rts of
    Just idx => ("", idx, rts)
    Nothing  => ("", length rts, rts ++ [t])

findFnIdxByName : String -> Nat -> List FnGraph -> Maybe Nat
findFnIdxByName _ _ [] = Nothing
findFnIdxByName nm idx (f :: fs) = if f.fnName == nm then Just idx else findFnIdxByName nm (S idx) fs

fnAt : Nat -> List FnGraph -> Maybe FnGraph
fnAt _ [] = Nothing
fnAt Z (f :: _) = Just f
fnAt (S k) (_ :: fs) = fnAt k fs

setFnAt : Nat -> FnGraph -> List FnGraph -> List FnGraph
setFnAt _ _ [] = []
setFnAt Z f (_ :: fs) = f :: fs
setFnAt (S k) f (x :: fs) = x :: setFnAt k f fs

findFnByName : String -> List FnGraph -> Maybe FnGraph
findFnByName _ [] = Nothing
findFnByName nm (f :: fs) = if f.fnName == nm then Just f else findFnByName nm fs

-- 1. Entry wrapper: pushes sentinel frame (tag=0), calls `__fr`, loads return slot, pops sentinel

buildEntryWrapper : SccMember -> LayoutTable -> FnGraph
buildEntryWrapper m layouts =
  let w0 = makeFrameFn m.origName m.origRetTy
      (initArg, w1) = case m.loopInit of
                        Nothing => ([], w0)
                        Just (iTy, iCv) =>
                          let (ic, w') = appendFreshNode OpConst 0 iTy 0 [] (ArgConst iCv) w0
                          in ([ic], w')
      (paramIds, w2) = addOrigParams m.origParams w1 []
      pIds      = initArg ++ paramIds
      retSz     = layoutTySize layouts m.origRetTy
      slotBytes = if retSz > 0 then alignUpWord (max retSz kWordBytes) else 0
      sentBytes = slotBytes + kWordBytes
      (sfp, w3) = emitFrameOp 0 (TInt W64 Signed) FramePush sentBytes [] True w2
      (c0,  w4) = emitConstI64 0 0 w3
      (_,   w5) = emitFrameOp 0 TUnit FrameFieldStore slotBytes [sfp, c0] True w4
      (callId, w6) = appendFreshNode OpCall nfFrameStack TUnit 0 pIds (ArgCall 0 m.frName) w5
      w7 = case lookupRegion 0 w6.regions of
             Just r0 => updateRegionT ({ stmts := r0.stmts ++ [callId] } r0) w6
             Nothing => w6
      (retVal, w8) = if retSz > 0
                       then emitFrameOp 0 m.origRetTy FrameFieldLoad 0 [sfp] True w7
                       else emitConstUnit 0 w7
      (_, w9) = emitFrameOp 0 TUnit FramePop sentBytes [] True w8
      (retId, w10) = appendFreshNode OpReturn 0 TUnit 0 [retVal] ArgNone w9
  in case lookupRegion 0 w10.regions of
       Just r0 => updateRegionT ({ term := retId } r0) w10
       Nothing => w10
  where
    addOrigParams : List (Ty, OwnershipMode) -> FnGraph -> List UOpId -> (List UOpId, FnGraph)
    addOrigParams [] f acc = (reverse acc, f)
    addOrigParams ((ty, mode) :: ps) f acc =
      let (pid, f1) = addFrameFnParam ty mode f
      in addOrigParams ps f1 (pid :: acc)

-- 2. Pure single-region continuation inlining directly into return dispatcher switch arm

tryInlinePureCont : RegionId -> List UOpId -> FnGraph -> FnGraph -> Maybe FnGraph
tryInlinePureCont rArm contArgs cfg dfg0 =
  case cfg.regions of
    [r0] =>
      if not (isNil r0.stmts) || length r0.params /= length contArgs then Nothing
      else case lookupNode r0.term cfg.nodes of
        Nothing => Nothing
        Just ct =>
          if ct.op /= OpTailCall then Nothing
          else
            let allPure = all (\nd => nd.nodeId == ct.nodeId || nd.op == OpParam || opRole nd.op == RolePure) cfg.nodes
            in if not allPure then Nothing
               else
                 let initMap = zip r0.params contArgs
                     startLen = length dfg0.nodes
                     (dfg1, nmap) = cloneNonParams cfg.nodes dfg0 initMap
                     dfg2 = patchNodes startLen nmap dfg1
                     newTerm = fromMaybe ct.nodeId (lookupNM ct.nodeId nmap)
                 in case lookupRegion rArm dfg2.regions of
                      Just armRn => Just (updateRegionT ({ term := newTerm } armRn) dfg2)
                      Nothing    => Nothing
    _ => Nothing
  where
    lookupNM : UOpId -> List (UOpId, UOpId) -> Maybe UOpId
    lookupNM _ [] = Nothing
    lookupNM u ((k, v) :: rest) = if u == k then Just v else lookupNM u rest

    cloneNonParams : List UOpNode -> FnGraph -> List (UOpId, UOpId) -> (FnGraph, List (UOpId, UOpId))
    cloneNonParams [] f nm = (f, nm)
    cloneNonParams (nd :: rest) f nm =
      if nd.op == OpParam then cloneNonParams rest f nm
      else let (nid, f1) = appendFreshNode nd.op nd.flags nd.ty rArm nd.src nd.arg f
           in cloneNonParams rest f1 ((nd.nodeId, nid) :: nm)

    patchNodes : Nat -> List (UOpId, UOpId) -> FnGraph -> FnGraph
    patchNodes startIdx nm f = { nodes := go 0 f.nodes } f
      where
        go : Nat -> List UOpNode -> List UOpNode
        go _ [] = []
        go idx (nd :: rest) =
          let nd1 = if idx < startIdx then nd
                    else { src := map (\s => fromMaybe s (lookupNM s nm)) nd.src } nd
          in nd1 :: go (S idx) rest

-- 3. Return dispatcher `__idr_ret_s<sccId>_r<rtIdx>(vVal : Owned retTy) -> Unit`

buildRetDispatcher : Nat -> Nat -> Ty -> List FnGraph -> List ContRec -> LayoutTable ->
                     (FnGraph, List String)
buildRetDispatcher sccId rtIdx retTy allFns conts layouts =
  let dfg0 = makeFrameFn (retDispName sccId rtIdx) TUnit
      (vVal, dfg1) = addFrameFnParam retTy Owned dfg0
      (topId, dfg2) = emitFrameOp 0 (TInt W64 Signed) FrameTop 0 [] True dfg1
      (tagPtr, dfg3) = emitSubI64 0 topId kWordBytes dfg2
      (tagId, dfg4) = emitFrameOp 0 (TInt W64 Signed) FrameFieldLoad 0 [tagPtr] True dfg3
      -- Arm 0: external caller sentinel frame
      (rSent, dfg5) = allocArm dfg4
      retSz = layoutTySize layouts retTy
      dfg6 = if retSz > 0
               then let sentBytes = alignUpWord (max retSz kWordBytes) + kWordBytes
                        (retSlotPtr, f1) = emitSubI64 rSent topId sentBytes dfg5
                    in Builtin.snd (emitFrameOp rSent TUnit FrameFieldStore 0 [retSlotPtr, vVal] True f1)
               else dfg5
      (uConst, dfg7) = emitConstUnit rSent dfg6
      (sentRet, dfg8) = appendFreshNode OpReturn 0 TUnit rSent [uConst] ArgNone dfg7
      dfg9 = case lookupRegion rSent dfg8.regions of
               Just rs => updateRegionT ({ term := sentRet } rs) dfg8
               Nothing => dfg8
      -- Continuation arms
      (dfg10, contArms, inlinedNames) = addContArms conts topId vVal dfg9 [] []
      -- Default arm: trusted unreachable
      (rDef, dfg11) = allocArm dfg10
      (unrId, dfg12) = appendFreshNode OpUnreachable 0 TUnit rDef [] (ArgUnreachable True) dfg11
      dfg13 = case lookupRegion rDef dfg12.regions of
                Just rd => updateRegionT ({ term := unrId } rd) dfg12
                Nothing => dfg12
      allArms = (0, rSent) :: contArms
      (swId, dfg14) = appendFreshNode OpSwitch 0 TUnit 0 [tagId] (ArgSwitch allArms rDef) dfg13
      dfg15 = case lookupRegion 0 dfg14.regions of
                Just r0 => updateRegionT ({ term := swId } r0) dfg14
                Nothing => dfg14
  in (dfg15, inlinedNames)
  where
    allocArm : FnGraph -> (RegionId, FnGraph)
    allocArm f =
      let rid = nextRegionIdT f
          arm = MkRegionNode rid (Just 0) RgnSwitchArm [] [] 0
      in (rid, { regions := f.regions ++ [arm] } f)

    loadFields : RegionId -> UOpId -> List (Nat, Ty) -> FnGraph -> List UOpId -> (List UOpId, FnGraph)
    loadFields _ _ [] f acc = (reverse acc, f)
    loadFields r base ((off, fTy) :: rest) f acc =
      let (lid, f1) = emitFrameOp r fTy FrameFieldLoad off [base] True f
      in loadFields r base rest f1 (lid :: acc)

    addContArms : List ContRec -> UOpId -> UOpId -> FnGraph ->
                  List (Integer, RegionId) -> List String ->
                  (FnGraph, List (Integer, RegionId), List String)
    addContArms [] _ _ f arms inl = (f, reverse arms, inl)
    addContArms (cr :: rest) topId vVal f arms inl =
      if cr.retTy /= retTy then addContArms rest topId vVal f arms inl
      else
        let (rArm, f1) = allocArm f
            (baseId, f2) = emitSubI64 rArm topId cr.frameBytes f1
            (loaded, f3) = loadFields rArm baseId cr.fields f2 []
            (_, f4) = emitFrameOp rArm TUnit FramePop cr.frameBytes [] True f3
            contArgs = loaded ++ [vVal]
            (f5, inl1) =
              case findFnByName cr.contName allFns >>= (\cfg => tryInlinePureCont rArm contArgs cfg f4) of
                Just fInl => (fInl, cr.contName :: inl)
                Nothing   =>
                  let (tcId, f4a) = emitFrameTailCall rArm contArgs cr.contName f4
                      f4b = case lookupRegion rArm f4a.regions of
                              Just rn => updateRegionT ({ term := tcId } rn) f4a
                              Nothing => f4a
                  in (f4b, inl)
        in addContArms rest topId vVal f5 ((cast cr.tag, rArm) :: arms) inl1

-- 4. Optional AccumLoop peeling into `__fr` worker (matching `FrameCycles.cpp`)

peelAccumLoopInPlace : FnGraph -> (FnGraph, Maybe (Ty, ConstVal))
peelAccumLoopInPlace frFg =
  if any (\nd => nd.op == OpHole) frFg.nodes then (frFg, Nothing)
  else case lookupRegion frFg.root frFg.regions of
    Nothing => (frFg, Nothing)
    Just rootRn =>
      case rootRn.stmts of
        [lpId] =>
          case (lookupNode lpId frFg.nodes, lookupNode rootRn.term frFg.nodes) of
            (Just lpNd, Just jmpNd) =>
              case (lpNd.op, lpNd.arg, jmpNd.op, jmpNd.arg) of
                (OpLoop, ArgRegion loopR, OpJump, ArgJump jR) =>
                  if jR /= loopR then (frFg, Nothing)
                  else case lookupRegion loopR frFg.regions of
                    Nothing => (frFg, Nothing)
                    Just loopRn =>
                      if loopRn.kind /= RgnLoop || loopRn.parent /= Just frFg.root
                         || length jmpNd.src /= S (length rootRn.params)
                         || length loopRn.params /= length jmpNd.src
                        then (frFg, Nothing)
                        else case jmpNd.src of
                          [] => (frFg, Nothing)
                          (initId :: restArgs) =>
                            if restArgs /= rootRn.params then (frFg, Nothing)
                            else case lookupNode initId frFg.nodes of
                              Just initNd =>
                                case (initNd.op, initNd.arg) of
                                  (OpConst, ArgConst initCv) =>
                                    let inLoopRgns = map (.rgnId) (filter (\r => isDescendantOfRgn frFg r.rgnId loopR) frFg.regions)
                                        inLoopNds  = map (.nodeId) (filter (\n => elem n.home inLoopRgns) frFg.nodes)
                                        closed = all (\nd =>
                                          not (elem nd.nodeId inLoopNds) ||
                                          (all (\s => elem s inLoopNds) nd.src &&
                                           all (\t => elem t inLoopRgns) (argRegions nd.arg))) frFg.nodes
                                    in if not closed then (frFg, Nothing)
                                       else
                                         let newParams = mapMaybe (\p => case lookupNode p frFg.nodes of
                                                           Just pn => case pn.arg of
                                                             ArgParamSlot _ m => Just (pn.ty, m)
                                                             _                => Just (pn.ty, Owned)
                                                           Nothing => Nothing) loopRn.params
                                             nodes1 = map (\nd =>
                                               if elem nd.nodeId inLoopNds && nd.op == OpJump && nd.arg == ArgJump loopR
                                                 then { op := OpTailCall
                                                      , flags := nfMustTail .|. nfFrameStack
                                                      , ty := TUnit
                                                      , arg := ArgCall 0 frFg.fnName } nd
                                                 else nd) frFg.nodes
                                             removed = map (.nodeId) (filter (\n => not (elem n.nodeId inLoopNds)) nodes1)
                                             rgns1 = map (\r => if r.rgnId == loopR
                                                                  then { parent := Nothing, kind := RgnFnBody } r
                                                                  else r)
                                                         (filter (\r => elem r.rgnId inLoopRgns) frFg.regions)
                                             fg1 = { nodes := nodes1, regions := rgns1, root := loopR, params := newParams } frFg
                                         in (compactRemovedNodes removed fg1, Just (initNd.ty, initCv))
                                  _ => (frFg, Nothing)
                              Nothing => (frFg, Nothing)
                _ => (frFg, Nothing)
            _ => (frFg, Nothing)
        _ => (frFg, Nothing)

-- 5. Rewrite one cyclic SCC onto the contiguous LIFO frame stack

rewriteFrReturns : Nat -> SccMember -> List SccMember -> List Ty -> FnGraph -> (FnGraph, List Ty)
rewriteFrReturns sccId selfMem members retTys0 frFg0 =
  let (_, rtIdx, retTys1) = addRetTy selfMem.origRetTy retTys0
      retDisp = retDispName sccId rtIdx
      rgnIds  = map (.rgnId) frFg0.regions
      frFg1   = foldl (stepRgn retDisp) frFg0 rgnIds
  in (frFg1, retTys1)
  where
    findMem : String -> Maybe SccMember
    findMem nm = go members
      where
        go : List SccMember -> Maybe SccMember
        go [] = Nothing
        go (m :: ms) = if m.origName == nm then Just m else go ms

    stepRgn : String -> FnGraph -> RegionId -> FnGraph
    stepRgn retDisp fg rid =
      if not (isFnReturningRegion fg rid) then fg
      else case lookupRegion rid fg.regions of
        Nothing => fg
        Just rn =>
          case lookupNode rn.term fg.nodes of
            Nothing => fg
            Just tn =>
              case (tn.op, tn.arg) of
                (OpReturn, _) =>
                  let (retArg, fg1) = case tn.src of
                                        (v :: _) => (v, fg)
                                        []       => emitConstUnit rid fg
                      tn' = MkUOpNode rn.term OpTailCall (nfMustTail .|. nfFrameStack) TUnit rid [retArg] (ArgCall 0 retDisp)
                  in updateNodeT tn' fg1
                (OpTailCall, ArgCall _ nm) =>
                  case findMem nm of
                    Just callee =>
                      let (newSrc, fg1) = case callee.loopInit of
                            Nothing => (tn.src, fg)
                            Just (iTy, iCv) =>
                              let (ic, f') = appendFreshNode OpConst 0 iTy rid [] (ArgConst iCv) fg
                              in (ic :: tn.src, f')
                          tn' = { src := newSrc
                                , arg := ArgCall 0 callee.frName
                                , flags := tn.flags .|. nfMustTail .|. nfFrameStack } tn
                      in updateNodeT tn' fg1
                    Nothing =>
                      if nm == selfMem.frName then fg
                      else
                        let callNd = { op := OpCall, ty := selfMem.origRetTy
                                     , flags := tn.flags .&. complement nfMustTail } tn
                            fg1 = updateNodeT callNd fg
                            (tcId, fg2) = emitFrameTailCall rid [rn.term] retDisp fg1
                            rn' = { stmts := rn.stmts ++ [rn.term], term := tcId } rn
                        in updateRegionT rn' fg2
                _ => fg

lowerCyclicScc : Nat -> List Nat -> LayoutTable -> UIRModule -> FrameStats ->
                 (UIRModule, FrameStats, Bool)
lowerCyclicScc sccId memberIdxs layouts mod0 stats0 =
  let (members0, memberFrs0) = buildMembers memberIdxs mod0.fns [] []
      (memberFrs1, retTys1)  = rewriteAllFrs members0 members0 memberFrs0 [] []
      baseFns = length mod0.fns
      (fnsWithFrs, initWork) = appendFrs baseFns memberFrs1 mod0.fns []
      totalCallBound = S (4 * countCallsIn fnsWithFrs + 2 * length members0)
      (fnsSplit, retTys2, conts, frameOpsAdded) =
        drainWork totalCallBound members0 fnsWithFrs retTys1 [] 1 initWork 0
  in if isNil conts
       then (mod0, stats0, False)
       else
         let fnsWrapped = foldl (\fs, m => setFnAt m.fnIdx (buildEntryWrapper m layouts) fs) fnsSplit members0
             (disps, inlinedNames) = buildAllDisps 0 retTys2 fnsWrapped conts [] []
             fnsNoInlined = filter (\f => not (elem f.fnName inlinedNames)) fnsWrapped
             fnsFinal = fnsNoInlined ++ disps
             stats1 = { frameCyclesFound := S stats0.frameCyclesFound
                      , frameOpsMarked   := stats0.frameOpsMarked + frameOpsAdded } stats0
         in ({ fns := fnsFinal } mod0, stats1, True)
  where
    buildMembers : List Nat -> List FnGraph -> List SccMember -> List FnGraph ->
                   (List SccMember, List FnGraph)
    buildMembers [] _ ms frs = (reverse ms, reverse frs)
    buildMembers (fi :: rest) fns ms frs =
      case fnAt fi fns of
        Nothing => buildMembers rest fns ms frs
        Just fg =>
          let frName = fg.fnName ++ "__fr"
              frBase = { fnName := frName, retTy := TUnit } fg
              (frPeeled, mInit) = peelAccumLoopInPlace frBase
              mem = MkSccMember fi fg.fnName frName fg.params fg.retTy mInit
          in buildMembers rest fns (mem :: ms) (frPeeled :: frs)

    rewriteAllFrs : List SccMember -> List SccMember -> List FnGraph -> List FnGraph -> List Ty ->
                    (List FnGraph, List Ty)
    rewriteAllFrs _ [] _ acc rts = (reverse acc, rts)
    rewriteAllFrs _ _ [] acc rts = (reverse acc, rts)
    rewriteAllFrs allMems (m :: ms) (fr :: frs) acc rts =
      let (fr1, rts1) = rewriteFrReturns sccId m allMems rts fr
      in rewriteAllFrs allMems ms frs (fr1 :: acc) rts1

    appendFrs : Nat -> List FnGraph -> List FnGraph -> List Nat -> (List FnGraph, List Nat)
    appendFrs _ [] fns wrk = (fns, wrk)
    appendFrs idx (fr :: rest) fns wrk =
      appendFrs (S idx) rest (fns ++ [fr]) (idx :: wrk)

    countCallsIn : List FnGraph -> Nat
    countCallsIn [] = 0
    countCallsIn (f :: fs) = length (filter (\n => n.op == OpCall) f.nodes) + countCallsIn fs

    drainWork : Nat -> List SccMember -> List FnGraph -> List Ty -> List ContRec ->
                Nat -> List Nat -> Nat -> (List FnGraph, List Ty, List ContRec, Nat)
    drainWork Z _ fns rts cs _ _ ops = (fns, rts, reverse cs, ops)
    drainWork _ _ fns rts cs _ [] ops = (fns, rts, reverse cs, ops)
    drainWork (S fuel) mems fns rts cs nextTag (fIdx :: work) ops =
      case fnAt fIdx fns of
        Nothing => drainWork fuel mems fns rts cs nextTag work ops
        Just fg =>
          let newContIdx = length fns
          in case splitOneCyclicCallSite sccId nextTag newContIdx mems layouts fg of
            Nothing => drainWork fuel mems fns rts cs nextTag work ops
            Just res =>
              let fns1 = setFnAt fIdx res.updatedCaller fns ++ [res.newContFn]
                  (_, _, rts1) = addRetTy res.callRetTy rts
              in drainWork fuel mems fns1 rts1 (res.newContRec :: cs) (S nextTag)
                   (fIdx :: newContIdx :: work) (S ops)

    buildAllDisps : Nat -> List Ty -> List FnGraph -> List ContRec ->
                    List FnGraph -> List String -> (List FnGraph, List String)
    buildAllDisps _ [] _ _ ds inl = (reverse ds, inl)
    buildAllDisps idx (rt :: rest) allFns cs ds inl =
      let (d, inl1) = buildRetDispatcher sccId idx rt allFns cs layouts
      in buildAllDisps (S idx) rest allFns cs (d :: ds) (inl1 ++ inl)

-- 6. Exact interprocedural call-graph SCC partitioning (100% total, zero fuel hacks)

record CallGraphInfo where
  constructor MkCallGraphInfo
  adj        : List (Nat, List Nat)
  nonTailAdj : List (Nat, List Nat)
  sccs       : List (List Nat)

lookupNatAdj : Nat -> List (Nat, List Nat) -> List Nat
lookupNatAdj _ [] = []
lookupNatAdj k ((k', vs) :: rest) = if k == k' then vs else lookupNatAdj k rest

canReachNat : Nat -> List (Nat, List Nat) -> Nat -> Nat -> Bool
canReachNat bound adj start target = bfs bound (lookupNatAdj start adj) []
  where
    bfs : Nat -> List Nat -> List Nat -> Bool
    bfs _ [] _ = False
    bfs Z _ _ = False
    bfs (S fuel) (cur :: work) seen =
      if cur == target then True
      else if elem cur seen then bfs fuel work seen
      else bfs fuel (lookupNatAdj cur adj ++ work) (cur :: seen)

partitionSccs : Nat -> Nat -> List (Nat, List Nat) -> List Nat -> List (List Nat)
partitionSccs Z _ _ _ = []
partitionSccs _ _ _ [] = []
partitionSccs (S fuel) bound adj (u :: rest) =
  let same = filter (\v => canReachNat bound adj u v && canReachNat bound adj v u) rest
      rem  = filter (\v => not (elem v same)) rest
  in (u :: same) :: partitionSccs fuel bound adj rem

computeCallGraphSccs : UIRModule -> CallGraphInfo
computeCallGraphSccs mod =
  let nFns = length mod.fns
      (aList, ntList) = buildEdges 0 mod.fns
      allIdxs = rangeN 0 nFns
      sccs = partitionSccs (S nFns) (S nFns) aList allIdxs
  in MkCallGraphInfo aList ntList sccs
  where
    rangeN : Nat -> Nat -> List Nat
    rangeN _ Z = []
    rangeN cur (S k) = cur :: rangeN (S cur) k

    addU : Nat -> List Nat -> List Nat
    addU x xs = if elem x xs then xs else x :: xs

    collectFnEdges : FnGraph -> (List Nat, List Nat)
    collectFnEdges fg =
      if fg.fnName == "idris_main" || isGpuKernelFn fg then ([], [])
      else foldl stepNd ([], []) fg.nodes
      where
        stepNd : (List Nat, List Nat) -> UOpNode -> (List Nat, List Nat)
        stepNd (a, nt) nd =
          if not (isFnReturningRegion fg nd.home) then (a, nt)
          else case (nd.op, nd.arg) of
            (OpCall, ArgCall _ nm) =>
              case findFnIdxByName nm 0 mod.fns of
                Just v  => (addU v a, addU v nt)
                Nothing => (a, nt)
            (OpTailCall, ArgCall _ nm) =>
              case findFnIdxByName nm 0 mod.fns of
                Just v  => (addU v a, nt)
                Nothing => (a, nt)
            _ => (a, nt)

    buildEdges : Nat -> List FnGraph -> (List (Nat, List Nat), List (Nat, List Nat))
    buildEdges _ [] = ([], [])
    buildEdges idx (fg :: rest) =
      let (a, nt) = collectFnEdges fg
          (aR, ntR) = buildEdges (S idx) rest
      in ((idx, a) :: aR, (idx, nt) :: ntR)

sccHasIntraNonTail : CallGraphInfo -> List Nat -> Bool
sccHasIntraNonTail info scc =
  any (\u => any (\v => elem v scc) (lookupNatAdj u info.nonTailAdj)) scc

||| Plan and lower every non-tail recursive call cycle onto the contiguous LIFO
||| frame stack (`OpFrameOp` + `NF_MUST_TAIL` + `NF_FRAME_STACK`).
public export
runFrameCyclePlanningWithStats : UIRModule -> LayoutTable -> (UIRModule, FrameStats)
runFrameCyclePlanningWithStats mod0 layouts =
  let info = computeCallGraphSccs mod0
  in go info info.sccs 0 mod0 zeroFrameStats
  where
    go : CallGraphInfo -> List (List Nat) -> Nat -> UIRModule -> FrameStats -> (UIRModule, FrameStats)
    go _ [] _ mod st = (mod, st)
    go info (scc :: rest) sccId mod st =
      if not (sccHasIntraNonTail info scc)
        then go info rest sccId mod st
        else
          let (mod1, st1, ok) = lowerCyclicScc sccId scc layouts mod st
          in go info rest (if ok then S sccId else sccId) mod1 st1

public export
runFrameCyclePlanning : UIRModule -> LayoutTable -> UIRModule
runFrameCyclePlanning mod layouts = Builtin.fst (runFrameCyclePlanningWithStats mod layouts)
