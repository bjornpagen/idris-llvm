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

roNode : RegionNode
roNode = MkRegionNode rOtherId (Just rTargetId) RgnSwitchArm [] [] [] u21Id

0 wrongRegionFormalRejected :
  Elem (MkBlockArg Contracts.u11Id Contracts.clientI64 Borrow) Occurrences.roNode.args -> Void
wrongRegionFormalRejected el = case el of {}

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
