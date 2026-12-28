-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Test.Sweep.Clients.Occurrences

import Control.WellFounded
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.List.Quantifiers
import Data.Nat
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Inline.Graph
import UOp.Pass.Layout
import UOp.Proofs.Eval
import UOp.Proofs.Pass.Sweep
import UOp.Typed
import UOp.Types
import UOp.Value
import UOp.Pass.Test.Sweep.Clients.Contracts

%hide UOp.Arena.before
%hide UOp.Eval.place
%hide UOp.Eval.plain
%hide Data.Vect.length
%default total

rtNode, roNode : RegionNode
rtNode = MkRegionNode rTargetId Nothing RgnFnBody [MkBlockArg u11Id clientI64 Borrow] [] [] u21Id
roNode = MkRegionNode rOtherId (Just rTargetId) RgnSwitchArm [] [] [] u21Id

sf1, sf2, sf3 : FnGraph
sf1 = MkFnGraph splitFnId "split" clientI64 rTargetId [clientConst64 u7Id rTargetId 7] [rtNode, roNode]
sf2 = MkFnGraph splitFnId "split" clientI64 rTargetId [clientConst64 u9Id rTargetId 9, clientConst64 u10Id rTargetId 10, clientConst64 u20Id rTargetId 20] [rtNode, roNode]
sf3 = MkFnGraph splitFnId "split" clientI64 rTargetId [clientConst64 u21Id rTargetId 21] [rtNode, roNode]

0 formalMembership : {0 fg : FnGraph} -> {0 r : RegionNode} -> {0 a : BlockArg} ->
                     Elem r fg.regions -> Elem a r.args -> DefIn fg a.argId
formalMembership rIn aIn = InFormal r rIn a aIn Refl

0 ninth : SiteOutcome Occurrences.sf2
ninth = Survives (MkDefSite u9Id (InNode (clientConst64 u9Id rTargetId 9) Here Refl))

0 tenth : SiteOutcome Occurrences.sf2
tenth = Survives (MkDefSite u10Id (InNode (clientConst64 u10Id rTargetId 10) (There Here) Refl))

0 formal : SiteOutcome Occurrences.sf3
formal = Survives (MkDefSite u11Id (InFormal rtNode Here (MkBlockArg u11Id clientI64 Borrow) Here Refl))

0 introducedSite : DefSite Occurrences.sf2
introducedSite = MkDefSite u20Id (InNode (clientConst64 u20Id rTargetId 20) (There (There Here)) Refl)

0 finalSite : DefSite Occurrences.sf3
finalSite = MkDefSite u21Id (InNode (clientConst64 u21Id rTargetId 21) Here Refl)

parameters {0 plain : List Nat}
           (0 law1 : ReplacementLaw PhPostArrays plain Occurrences.sf1 Occurrences.sf2)
           (0 law2 : ReplacementLaw PhPostArrays plain Occurrences.sf2 Occurrences.sf3)
  0 traceSites : (UOpId -> FateOut Occurrences.sf2) ->
                 List (DefSite Occurrences.sf2, IntroReason) ->
                 (UOpId -> FateOut Occurrences.sf3) -> Group Occurrences.sf1 Occurrences.sf3
  traceSites first introduced second =
    let r1 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = sf1} {after = sf2}
               PreLogical Refl Refl (\u, _ => first u) introduced law1
        r2 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = sf2} {after = sf3}
               PreLogical Refl Refl (\u, _ => second u) [] law2
    in ruleGroup (chainRule r1 r2)

  0 splitSites : SiteOutcome Occurrences.sf2 -> SiteOutcome Occurrences.sf2 ->
                 SiteOutcome Occurrences.sf3 -> SiteOutcome Occurrences.sf3 -> List1 Endpoint
  splitSites left right nine ten =
    let chain = traceSites (\u => if u == u7Id then left ::: [right] else singleton (Erased EraseDeadPure)) []
                           (\u => singleton (if u == u9Id then nine else ten))
    in resolveEndpoints chain u7Id (InNode (clientConst64 u7Id rTargetId 7) Here Refl)

  0 split7ToErasedAndFormal :
    splitSites Occurrences.ninth Occurrences.tenth (Erased EraseDeadPure) Occurrences.formal =
      Lost EraseDeadPure ::: [KeptFormal Contracts.rTargetId Contracts.u11Id]
  split7ToErasedAndFormal = Refl

  0 split7ReversedOrder :
    splitSites Occurrences.tenth Occurrences.ninth (Erased EraseDeadPure) Occurrences.formal =
      KeptFormal Contracts.rTargetId Contracts.u11Id ::: [Lost EraseDeadPure]
  split7ReversedOrder = Refl

  0 split7BothErasedDistinct :
    splitSites Occurrences.ninth Occurrences.tenth (Erased EraseProjectedCon) (Erased EraseFoldedProj) =
      Lost EraseProjectedCon ::: [Lost EraseFoldedProj]
  split7BothErasedDistinct = Refl

  0 introSplitLater :
    resolveIntroEndpoints
      (traceSites (const (singleton (Erased EraseDeadPure))) [(Occurrences.introducedSite, IntroWorker)]
        (\w => if w == Contracts.u20Id then Survives Occurrences.finalSite ::: [Erased EraseLoweredOp]
                                      else singleton (Erased EraseDeadPure))) =
      [(KeptNode Contracts.u21Id ::: [Lost EraseLoweredOp], IntroWorker)]
  introSplitLater = Refl

0 wrongRegionFormalRejected :
  Elem (MkBlockArg Contracts.u11Id Contracts.clientI64 Borrow) Occurrences.roNode.args -> Void
wrongRegionFormalRejected el = case el of {}

0 headProductionFate :
  {0 x, y, u, v, t : UOpId} -> {0 r : RegionId} -> {0 a, b : OwnershipMode} ->
  {0 fn : FnId} -> {0 nm : String} -> {0 sid, cid : Nat} ->
  ( map Definitions.siteEndpoint (headFate {fn} {fnm = nm} {args = [MkBlockArg x TBool a, MkBlockArg y TBool b]}
                                     {con = allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)}
                                     {field = allocatedNode v TBool r [u] (InstField sid cid 0)}
                                     {ret = allocatedNode t TUnit r [v] InstReturn}
                                     {x} {u} {v} {t} {r}
                                     x (InFormal (MkRegionNode r Nothing RgnFnBody [MkBlockArg x TBool a, MkBlockArg y TBool b] [] [u, v] t) Here (MkBlockArg x TBool a) Here Refl)) = singleton (KeptFormal r x)
  , map Definitions.siteEndpoint (headFate {fn} {fnm = nm} {args = [MkBlockArg x TBool a, MkBlockArg y TBool b]}
                                     {con = allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)}
                                     {field = allocatedNode v TBool r [u] (InstField sid cid 0)}
                                     {ret = allocatedNode t TUnit r [v] InstReturn}
                                     {x} {u} {v} {t} {r}
                                     u (InNode (allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)) Here Refl)) = singleton (Lost EraseProjectedCon)
  , map Definitions.siteEndpoint (headFate {fn} {fnm = nm} {args = [MkBlockArg x TBool a, MkBlockArg y TBool b]}
                                     {con = allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)}
                                     {field = allocatedNode v TBool r [u] (InstField sid cid 0)}
                                     {ret = allocatedNode t TUnit r [v] InstReturn}
                                     {x} {u} {v} {t} {r}
                                     v (InNode (allocatedNode v TBool r [u] (InstField sid cid 0)) (There Here) Refl)) = singleton (Lost EraseFoldedProj)
  , map Definitions.siteEndpoint (headFate {fn} {fnm = nm} {args = [MkBlockArg x TBool a, MkBlockArg y TBool b]}
                                     {con = allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)}
                                     {field = allocatedNode v TBool r [u] (InstField sid cid 0)}
                                     {ret = allocatedNode t TUnit r [v] InstReturn}
                                     {x} {u} {v} {t} {r}
                                     t (InNode (allocatedNode t TUnit r [v] InstReturn) (There (There Here)) Refl)) = singleton (KeptNode t) )
headProductionFate = (Refl, Refl, Refl, Refl)

missingBodyGraph : FnGraph
missingBodyGraph =
  let ([pExt, pIdx, pBuild, _, pAcc, _, _, _], [rRoot, rMissing, _, _], fn) = clientIds8
      extNd = clientConst64 pExt rRoot 4
      idxNd = clientConst64 pIdx rRoot 2
      bldNd = allocatedNode pBuild (TArray 1 clientI64) rRoot [pExt] (InstArrayBuild 1 rMissing)
      accNd = allocatedNode pAcc clientI64 rRoot [pBuild, pIdx] InstArrayIndex
      rootR = MkRegionNode rRoot Nothing RgnFnBody [] [] [pExt, pIdx, pBuild, pAcc] pAcc
  in MkFnGraph fn "missing_body" clientI64 rRoot [extNd, idxNd, bldNd, accNd] [rootR]

0 missingBodyIsMalformed :
  let ([_, _, pBuild, _, _, _, _, _], [_, rMissing, _, _], _) = clientIds8
      [_, _, bldNd, _] = Occurrences.missingBodyGraph.nodes
  in classifyPull Occurrences.missingBodyGraph bldNd = PullMalformed (ErrMissingBuildBody pBuild rMissing)
missingBodyIsMalformed = Refl

0 missingBodyNotResidual :
  let [_, _, bldNd, _] = Occurrences.missingBodyGraph.nodes
  in (why : ArrayResidualReason ** classifyPull Occurrences.missingBodyGraph bldNd = MustKeepPull why) -> Void
missingBodyNotResidual (_ ** eq) = case eq of {}

nonEmptyBodyGraph : FnGraph
nonEmptyBodyGraph =
  let ([pExt, pIdx, pBuild, pRet, pAcc, pBodyIdx, _, _], [rRoot, rBody, _, _], fn) = clientIds8
      extNd = clientConst64 pExt rRoot 4
      idxNd = clientConst64 pIdx rRoot 2
      retNd = allocatedNode pRet clientI64 rBody [pBodyIdx] InstReturn
      bldNd = allocatedNode pBuild (TArray 1 clientI64) rRoot [pExt] (InstArrayBuild 1 rBody)
      accNd = allocatedNode pAcc clientI64 rRoot [pBuild, pIdx] InstArrayIndex
      rootR = MkRegionNode rRoot Nothing RgnFnBody [] [] [pExt, pIdx, pBuild, pAcc] pAcc
      bodyR = MkRegionNode rBody (Just rRoot) RgnArrayBody [MkBlockArg pBodyIdx clientI64 Borrow] [] [pBodyIdx] pRet
  in MkFnGraph fn "nonempty_body" clientI64 rRoot [extNd, idxNd, retNd, bldNd, accNd] [rootR, bodyR]

0 nonEmptyBodyResidual :
  let [_, _, _, bldNd, _] = Occurrences.nonEmptyBodyGraph.nodes
  in classifyPull Occurrences.nonEmptyBodyGraph bldNd = MustKeepPull ResidualNonEmptyBody
nonEmptyBodyResidual = Refl

managedFreshGraph : FnGraph
managedFreshGraph =
  let ([pExt, pIdx, pBuild, pRet, pAcc, pCell, pBodyIdx, _], [rRoot, rBody, _, _], fn) = clientIds8
      extNd = clientConst64 pExt rRoot 4
      idxNd = clientConst64 pIdx rRoot 2
      cellNd = allocatedNode pCell (TSum 0) rBody [] (InstCon 0 0 FreshCell)
      retNd = allocatedNode pRet (TSum 0) rBody [pCell] InstReturn
      bldNd = allocatedNode pBuild (TArray 1 (TSum 0)) rRoot [pExt] (InstArrayBuild 1 rBody)
      accNd = allocatedNode pAcc (TSum 0) rRoot [pBuild, pIdx] InstArrayIndex
      rootR = MkRegionNode rRoot Nothing RgnFnBody [] [] [pExt, pIdx, pBuild, pAcc] pAcc
      bodyR = MkRegionNode rBody (Just rRoot) RgnArrayBody [MkBlockArg pBodyIdx clientI64 Borrow] [] [] pRet
  in MkFnGraph fn "managed_fresh" (TSum 0) rRoot [extNd, idxNd, cellNd, retNd, bldNd, accNd] [rootR, bodyR]

0 managedFreshResidual :
  let [_, _, _, _, bldNd, _] = Occurrences.managedFreshGraph.nodes
  in classifyPull Occurrences.managedFreshGraph bldNd = MustKeepPull ResidualManagedNonImmortal
managedFreshResidual = Refl

exGraph : FnGraph
exGraph =
  let ([pArr, pIdx, pVal, pEx, _, _, _, _], [rRoot, _, _, _], fn) = clientIds8
      exNd = allocatedNode pEx clientI64 rRoot [pArr, pIdx, pVal] (InstExchange ScopeDevice CacheDefault)
      rootR = MkRegionNode rRoot Nothing RgnFnBody [] [] [pEx] pEx
  in MkFnGraph fn "exchange" clientI64 rRoot [exNd] [rootR]

exNodeId : UOpId
exNodeId = let ([_, _, _, pEx, _, _, _, _], _, _) = clientIds8 in pEx

0 exchangeOmittedRejected : FnArrayComplete Occurrences.exGraph [] -> Void
exchangeOmittedRejected (_, (here :: _)) = absurd (here Refl)

0 exchangeAccountedOk : FnArrayComplete Occurrences.exGraph [Occurrences.exNodeId]
exchangeAccountedOk = ([(\eq => case eq of {})], [(\_ => Here)])

0 pull2DControl :
  (body : Vect 2 Nat -> Value (TInt W64 Signed)) -> (a : Addr (Arrays (TInt W64 Signed))) -> (h1 : Heap) ->
  (0 stored : stateAt a h1 = Right (Live 0 (Slots (map SlotVal (buildRowMajor [2, 3] body))))) ->
  (0 slotAgree : slotOf 5 (map SlotVal (buildRowMajor [2, 3] body)) =
                 listGetAt (flatOffset [2, 3] [1, 2]) (map SlotVal (buildRowMajor [2, 3] body))) ->
  map Builtin.fst (heldSlot a 5 h1) = Right (body [1, 2])
pull2DControl body a h1 stored slotAgree =
  pullDenseSound [2, 3] [1, 2]
    (AllLTCons (LTESucc (LTESucc LTEZero)) (AllLTCons (LTESucc (LTESucc (LTESucc LTEZero))) AllLTNil))
    body a h1 stored 5 Refl Refl slotAgree

chainEditSameOk :
  {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 plain : List Nat} ->
  {0 f, g : FnGraph} -> {0 d1 : Group f g} ->
  (gLive : FnGraph) -> {0 eqG : gLive = g} -> Rule pl p plain f g d1 -> Edit pl p plain f
chainEditSameOk gLive {eqG} r1 = chainEdit gLive {eqG} r1 keep

failing "Mismatch between"
  0 wrongMiddleGroup : Group f g1 -> Group g2 h -> Group f h
  wrongMiddleGroup g h = composeGroup g h

failing "Mismatch between"
  0 wrongMiddleChain : {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 plain : List Nat} ->
                       {0 f, g1, g2, h : FnGraph} -> {0 d1 : Group f g1} -> {0 d2 : Group g2 h} ->
                       Rule pl p plain f g1 d1 -> Rule pl p plain g2 h d2 ->
                       (grp : Group f h ** Rule pl p plain f h grp)
  wrongMiddleChain r1 r2 = let rule = chainRule r1 r2 in (ruleGroup rule ** rule)

failing "Mismatch between"
  wrongMiddleChainEdit :
    {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 plain : List Nat} ->
    {0 f, g1, g2 : FnGraph} -> {0 d1 : Group f g1} ->
    (gLive : FnGraph) -> {0 eqG : gLive = g1} ->
    Rule pl p plain f g1 d1 -> Edit pl p plain g2 -> Edit pl p plain f
  wrongMiddleChainEdit gLive {eqG} r1 e2 = chainEdit gLive {eqG} r1 e2

failing "Mismatch between"
  forgedPhysicalWithLogicalPre :
    {0 lay : LayoutTable} -> {0 p : Phase} -> {0 plain : List Nat} ->
    {0 b : FnGraph} -> (a : FnGraph) ->
    (0 sig : graphSignature a = graphSignature b) ->
    (0 sameName : a.fnName = b.fnName) ->
    (0 fate : (u : UOpId) -> DefIn b u -> FateOut a) ->
    (0 law : ReplacementLaw p plain b a) ->
    Edit (Just lay) p plain b
  forgedPhysicalWithLogicalPre a sig sameName fate law =
    applyLocal a PreLogical sig sameName fate [] law

-- live runsDelay/runsRefl, addrAlive, mixed module

0 admitSilentJumpRuns :
  let fast : Nat -> EvalOutcome
      fast Z = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
      fast (S _) = OutReturned (TBool ** VBool True) UOp.Eval.emptyHeap
      jumped : Nat -> EvalOutcome
      jumped Z = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
      jumped (S Z) = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
      jumped (S (S _)) = OutReturned (TBool ** VBool True) UOp.Eval.emptyHeap
  in RunsEquiv fast jumped
admitSilentJumpRuns =
  runsDelay
    (runsRefl (\k => case k of
      Z => ((), (Refl, Refl))
      S _ => ((), (Refl, Refl, Refl))))
    (UOp.Eval.emptyHeap ** (Refl, obsTracePrefixRefl UOp.Eval.emptyHeap Refl Refl))
    (\k => case k of
      Z => Refl
      S _ => Refl)

0 absentViewNotAlive : addrAlive {k = Arrays Contracts.clientI64} (At 99) UOp.Eval.emptyHeap = True -> Void
absentViewNotAlive eq = case eq of {}

0 absentViewInvalid :
  validVal False [] [] UOp.Eval.emptyHeap (TArray 1 Contracts.clientI64 ** VView (At 99) 0 [(4, 1)]) = True -> Void
absentViewInvalid eq = case eq of {}

0 danglingReturnRejected : OutcomeClosed (OutReturned (TSum 0 ** VCell (At 99)) UOp.Eval.emptyHeap) -> Void
danglingReturnRejected (_, _, live) = case live of {}

mixedPureFn : FnGraph
mixedPureFn =
  let ([r0], _) = allotAll 1 emptyBound
      ([uT, uRet], _) = allotAll 2 emptyBound
      (fn, _) = allot emptyBound
  in MkFnGraph fn "pure_fn" TBool r0
       [allocatedNode uT TBool r0 [] (InstConst (CBool True)), allocatedNode uRet TBool r0 [uT] InstReturn]
       [MkRegionNode r0 Nothing RgnFnBody [] [] [] uRet]

mixedPureJumped : FnGraph
mixedPureJumped =
  let ([r0, rJ], _) = allotAll 2 emptyBound
      ([uJ, uT, uRet], _) = allotAll 3 emptyBound
      (fn, _) = allot emptyBound
  in MkFnGraph fn "pure_fn" TBool r0
       [ allocatedNode uJ TUnit r0 [] (InstJump rJ)
       , allocatedNode uT TBool rJ [] (InstConst (CBool True))
       , allocatedNode uRet TBool rJ [uT] InstReturn ]
       [ MkRegionNode r0 Nothing RgnFnBody [] [(0, rJ)] [] uJ
       , MkRegionNode rJ (Just r0) RgnJoin [] [] [] uRet ]

mixedExtFn : FnGraph
mixedExtFn =
  let ([r0], _) = allotAll 1 emptyBound
      ([uX, uCall, uRet], _) = allotAll 3 emptyBound
      ([_, fnExt], _) = allotAll 2 emptyBound
  in MkFnGraph fnExt "ext_fn" TBool r0
       [ allocatedNode uCall TBool r0 [uX] (InstExtCall (RustCall "demo::echo"))
       , allocatedNode uRet TBool r0 [uCall] InstReturn ]
       [MkRegionNode r0 Nothing RgnFnBody [MkBlockArg uX TBool Borrow] [] [uCall] uRet]

0 mixedModulePureVsJumped :
  (oracle : HostOracle) ->
  (0 acc : Accessible LT 3) ->
  map Builtin.fst (evalRegionWith oracle 3 acc [Occurrences.mixedPureFn, Occurrences.mixedExtFn] Occurrences.mixedPureFn Occurrences.mixedPureFn.root [] (MkScope [] []) UOp.Eval.emptyHeap) =
    map Builtin.fst (evalRegionWith oracle 3 acc [Occurrences.mixedPureJumped, Occurrences.mixedExtFn] Occurrences.mixedPureJumped Occurrences.mixedPureJumped.root [] (MkScope [] []) UOp.Eval.emptyHeap)
mixedModulePureVsJumped _ (Access rec) with (rec 2 (LTESucc (LTESucc (LTESucc LTEZero))))
  _ | Access rec2 with (rec2 1 (LTESucc (LTESucc LTEZero)))
    _ | Access _ = Refl

0 releaseCycleIsFault : NoMachineFault (OutFault FaultReleaseCycle emptyHeap) -> Void
releaseCycleIsFault bad = bad

0 demandCycleIsFault : {0 u : UOpId} -> NoMachineFault (OutFault (FaultDemandCycle u) emptyHeap) -> Void
demandCycleIsFault bad = bad

failing "Mismatch between"
  0 forgedCompleteArraysMissingProof :
    {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (src : Subject hw imports) ->
    {0 b, a : UIRModule} -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc b a ->
    Revision src Nothing Nothing PhPostDefunc PhPostArrays b a
  forgedCompleteArraysMissingProof src prev = completeArrays prev

failing "Mismatch between"
  0 forgedLocalNoLaw :
    {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 plain : List Nat} -> {0 b, a : FnGraph} ->
    (0 pre : LocalPre pl) -> (0 sig : graphSignature a = graphSignature b) ->
    (0 sameName : a.fnName = b.fnName) ->
    (0 fate : (u : UOpId) -> DefIn b u -> FateOut a) ->
    Edit pl p plain b
  forgedLocalNoLaw pre sig sameName fate = applyLocal a pre sig sameName fate []
