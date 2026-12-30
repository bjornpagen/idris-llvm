-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Test.Sweep.Clients.Occurrences

import Control.WellFounded
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.Pass
import UOp.Pass.Body
import UOp.Pass.Inline.Util
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite
import UOp.Pass.Rewrite.Pure
import UOp.Pass.Sweep.Edits
import UOp.Pass.Sweep.Index
import UOp.Proofs.Eval
import UOp.Proofs.Pass.Sweep
import UOp.Props
import UOp.SumIndex
import UOp.TargetProofs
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

-- Exercise the production index builder, including the distinction between
-- a rejected graph and a well-formed graph whose producer must remain.
pullReason : FnGraph -> Tested (Either PullLookupError ArrayResidualReason)
pullReason fg = do
  Just producer <- Right (find (\nd => nd.op == OpArrayBuild) fg.nodes)
    | Nothing => Left (Broken "missing array producer")
  case classifyPull fg producer of
    PullMalformed err => Right (Left err)
    MustKeepPull why => Right (Right why)
    CanFusePull _ _ => Left (Broken ("unexpected fusion in " ++ fg.fnName))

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

0 releaseCycleIsFault : NoMachineFault (OutFault FaultReleaseCycle UOp.Eval.emptyHeap) -> Void
releaseCycleIsFault bad = bad

0 demandCycleIsFault : {0 u : UOpId} -> NoMachineFault (OutFault (FaultDemandCycle u) UOp.Eval.emptyHeap) -> Void
demandCycleIsFault bad = bad

failing "Mismatch between"
  0 forgedCompleteArraysMissingProof :
    {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (src : PassInput hw imports) ->
    {0 b, a : UIRModule} -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc b a ->
    Revision src Nothing Nothing PhPostDefunc PhPostArrays b a
  forgedCompleteArraysMissingProof src prev = completeArrays prev

-- ---------------------------------------------------------------------------
-- HB2 05 Cut 1.1 + Cut 2 controls:
-- - Width/signedness/scope integer `x + 0`, float signed zero, `x + 1`
-- - HQ 14:46 stale-pair (`u=x+0, v=x+0, [(u,x),(v,u)]`) & chain controls
-- - Interacting `snd (2, x + 0) -> x` in both orders
-- - Strict discarded siblings (2-step floating `1 + (10 udiv z)` vs scheduled IO)
-- - transitive impure-callee CAF refusal
-- - `HoleTake` heap-read invalidation & `fitsExtents` trailing negative axis
-- ---------------------------------------------------------------------------

-- Helper building single-function or small test modules with valid ids
occFn0, occFn1 : FnId
occFn0 = idAt 0
occFn1 = idAt 1

occRgn0, occRgn1, occRgn2 : RegionId
occRgn0 = idAt 0
occRgn1 = idAt 1
occRgn2 = idAt 2

occMod : List (Nat, List (List Ty)) -> List FnGraph -> UIRModule
occMod sums fns = MkUIRModule (occFn0 ::: []) (spanning (.fnId) emptyBound fns) sums [] fns

occLinked : String -> (m : UIRModule) -> Tested (LinkedProof PhPostArrays UOp.ExtSym.noImports m)
occLinked label m = assertOk label (checkLinked PhPostArrays noImports m)

occBody : (label : String) -> {0 m : UIRModule} -> (lp : LinkedProof PhPostArrays UOp.ExtSym.noImports m) ->
          FnId -> Tested (CheckedBody PhPostArrays (linkedDeclarations lp))
occBody label lp fid = case linkedBody lp fid of
  Nothing => Left (Broken (label ++ ": missing CheckedBody for f" ++ show fid))
  Just cb => Right cb

countAddNodes : FnGraph -> Nat
countAddNodes fg = count (\nd => case nd.instr of InstAlu AluAdd => True; _ => False) fg.nodes

countFieldNodes : FnGraph -> Nat
countFieldNodes fg = count (\nd => case nd.instr of InstField _ _ _ => True; _ => False) fg.nodes

lawfulMeasure : FnGraph -> Nat
lawfulMeasure fg = countAddNodes fg + countFieldNodes fg

failing "MkSplitExecution is private"
  forgedSplitExecution : ()
  forgedSplitExecution = let _ = MkSplitExecution in ()

zeroLaw : Width -> Signedness -> Integer -> Bool
zeroLaw w s n =
  let x = word w s n
      z = word w s 0
      same : Result (TInt w s) -> Bool
      same = \case
        Exact (VBits _ _ b) => rawBits b == maskBits w n
        _ => False
  in same (alu2 (ABTInt AluAdd) x z) && same (alu2 (ABTInt AluAdd) z x)

rejectsMismatch : Width -> Ty -> Bool
rejectsMismatch w lhs =
  case matchIntAddZeroOperand w Signed (const (Just lhs))
           (idAt 0) (idAt 1) Nothing (Just (CBits w Signed 0)) of
    SimpNone => True
    _ => False

0 holeTakeInvalidatesHeapReads : instrInvalidatesHeapReads (InstHole HoleTake) = True
holeTakeInvalidatesHeapReads = Refl

0 fitsExtentsTrailingNegRejected :
  fitsExtents (\u => if u == idAt 0 then Just 0 else if u == idAt 1 then Just (-1) else Nothing)
              1024 [idAt 0, idAt 1] = False
fitsExtentsTrailingNegRejected = Refl

-- 3. Transitive impure-callee CAF refusal (compile-time Void proofs)
impureCafFn : FnGraph
impureCafFn =
  let pMsg = idAt 0; pPrt = idAt 1; pRet = idAt 2; pVal = idAt 3
      msgNd = allocatedNode pMsg TStr occRgn0 [] (InstConst (CStr "boom"))
      prtNd = allocatedNode pPrt TUnit occRgn0 [pMsg] (InstExtCall (BuiltinCall SymIoPutStr))
      valNd = clientConst64 pVal occRgn0 9
      rNd = (mkTermNode pRet occRgn0 [pVal] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [] [] [pPrt] pRet
  in MkFnGraph occFn0 "impure_caf" clientI64 occRgn0 [msgNd, prtNd, valNd, rNd] [rootR]

impureCafMod : UIRModule
impureCafMod = occMod [] [impureCafFn]

0 impureDirectCafRejected : CafAdmissible Occurrences.impureCafMod Occurrences.impureCafFn -> Void
impureDirectCafRejected wit = case wit.nodesPure of
  _ :: prtOk :: _ => absurd prtOk

impureCalleeFn : FnGraph
impureCalleeFn =
  let pMsg = idAt 0; pPrt = idAt 1; pVal = idAt 2; pRet = idAt 3
      msgNd = allocatedNode pMsg TStr occRgn0 [] (InstConst (CStr "boom"))
      prtNd = allocatedNode pPrt TUnit occRgn0 [pMsg] (InstExtCall (BuiltinCall SymIoPutStr))
      valNd = clientConst64 pVal occRgn0 7
      rNd = (mkTermNode pRet occRgn0 [pVal] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [] [] [pPrt] pRet
  in MkFnGraph occFn1 "impure_callee" clientI64 occRgn0 [msgNd, prtNd, valNd, rNd] [rootR]

impureCallerFn : FnGraph
impureCallerFn =
  let pCall = idAt 0; pRet = idAt 1
      cNd = (mkStmtNode pCall clientI64 occRgn0 [] (InstCall occFn1) {result = Refl}).node
      rNd = (mkTermNode pRet occRgn0 [pCall] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [] [] [pCall] pRet
  in MkFnGraph occFn0 "impure_caller" clientI64 occRgn0 [cNd, rNd] [rootR]

impureCalleeMod : UIRModule
impureCalleeMod = occMod [] [impureCallerFn, impureCalleeFn]

0 impureTransitiveCafRejected :
  CafAdmissible Occurrences.impureCalleeMod Occurrences.impureCallerFn -> Void
impureTransitiveCafRejected wit = case wit.nodesPure of
  callOk :: _ =>
    case nmAt 1 () wit.pureFns wit.envClosed (isJustUnit (stLookup 1 wit.pureFns) callOk) of
      (g ** (gIn, gOrdEq, gNodesOk)) => case gIn of
        Here => absurd gOrdEq
        There Here => case gNodesOk of
          _ :: prtOk :: _ => absurd prtOk
        There (There p) => absurd p

uniqueOpCafFn : FnGraph
uniqueOpCafFn =
  let pCon = idAt 0; pU = idAt 1; pVal = idAt 2; pRet = idAt 3
      conNd = allocatedNode pCon (TSum 0) occRgn0 [] (InstCon 0 0 FreshCell)
      uNd = allocatedNode pU TBool occRgn0 [pCon] InstIsUnique
      valNd = clientConst64 pVal occRgn0 1
      rNd = (mkTermNode pRet occRgn0 [pVal] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [] [] [pCon, pU] pRet
  in MkFnGraph occFn0 "unique_caf" clientI64 occRgn0 [conNd, uNd, valNd, rNd] [rootR]

uniqueOpCafMod : UIRModule
uniqueOpCafMod = occMod [(0, [[]])] [uniqueOpCafFn]

0 uniqueOpCafRejected : CafAdmissible Occurrences.uniqueOpCafMod Occurrences.uniqueOpCafFn -> Void
uniqueOpCafRejected wit = case wit.nodesPure of
  _ :: uOk :: _ => absurd uOk

pureCafFn : FnGraph
pureCafFn =
  let pVal = idAt 0; pRet = idAt 1
      valNd = clientConst64 pVal occRgn0 42
      rNd = (mkTermNode pRet occRgn0 [pVal] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [] [] [] pRet
  in MkFnGraph occFn0 "pure_caf" clientI64 occRgn0 [valNd, rNd] [rootR]

pureCafMod : UIRModule
pureCafMod = occMod [] [pureCafFn]

-- 4. Test graphs for runtime `strictRewriteControls`
-- HQ stale-pair control: u = x + 0, v = x + 0, s = u + v
parallelAddZeroFn : FnGraph
parallelAddZeroFn =
  let pX = idAt 0; pZ = idAt 1; pU = idAt 2; pV = idAt 3; pS = idAt 4; pRet = idAt 5
      zNd = clientConst64 pZ occRgn0 0
      uNd = allocatedNode pU clientI64 occRgn0 [pX, pZ] (InstAlu AluAdd)
      vNd = allocatedNode pV clientI64 occRgn0 [pX, pZ] (InstAlu AluAdd)
      sNd = allocatedNode pS clientI64 occRgn0 [pU, pV] (InstAlu AluAdd)
      rNd = (mkTermNode pRet occRgn0 [pS] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [MkBlockArg pX clientI64 Borrow] [] [] pRet
  in MkFnGraph occFn0 "parallel_add_zero" clientI64 occRgn0 [zNd, uNd, vNd, sNd, rNd] [rootR]

-- HQ chain control: u = x + 0, v = u + 0, ret v
chain2AddZeroFn : FnGraph
chain2AddZeroFn =
  let pX = idAt 0; pZ = idAt 1; pU = idAt 2; pV = idAt 3; pRet = idAt 4
      zNd = clientConst64 pZ occRgn0 0
      uNd = allocatedNode pU clientI64 occRgn0 [pX, pZ] (InstAlu AluAdd)
      vNd = allocatedNode pV clientI64 occRgn0 [pU, pZ] (InstAlu AluAdd)
      rNd = (mkTermNode pRet occRgn0 [pV] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [MkBlockArg pX clientI64 Borrow] [] [] pRet
  in MkFnGraph occFn0 "chain2_add_zero" clientI64 occRgn0 [zNd, uNd, vNd, rNd] [rootR]

addZeroLeft32Fn : FnGraph
addZeroLeft32Fn =
  let pX = idAt 0; pZ = idAt 1; pAdd = idAt 2; pRet = idAt 3
      u32 = TInt W32 Unsigned
      zNd = allocatedNode pZ u32 occRgn0 [] (InstConst (CBits W32 Unsigned 0))
      aNd = allocatedNode pAdd u32 occRgn0 [pZ, pX] (InstAlu AluAdd)
      rNd = (mkTermNode pRet occRgn0 [pAdd] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [MkBlockArg pX u32 Borrow] [] [] pRet
  in MkFnGraph occFn0 "add_zero_l32" u32 occRgn0 [zNd, aNd, rNd] [rootR]

floatAddZeroFn : FnGraph
floatAddZeroFn =
  let pX = idAt 0; pZ = idAt 1; pAdd = idAt 2; pRet = idAt 3
      zNd = allocatedNode pZ TF64 occRgn0 [] (InstConst (CF64 f64PosZeroBits))
      aNd = allocatedNode pAdd TF64 occRgn0 [pX, pZ] (InstAlu AluFAdd)
      rNd = (mkTermNode pRet occRgn0 [pAdd] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [MkBlockArg pX TF64 Borrow] [] [] pRet
  in MkFnGraph occFn0 "fadd_pos_zero" TF64 occRgn0 [zNd, aNd, rNd] [rootR]

addOne64Fn : FnGraph
addOne64Fn =
  let pX = idAt 0; pOne = idAt 1; pAdd = idAt 2; pRet = idAt 3
      oNd = clientConst64 pOne occRgn0 1
      aNd = allocatedNode pAdd clientI64 occRgn0 [pX, pOne] (InstAlu AluAdd)
      rNd = (mkTermNode pRet occRgn0 [pAdd] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [MkBlockArg pX clientI64 Borrow] [] [] pRet
  in MkFnGraph occFn0 "add_one_64" clientI64 occRgn0 [oNd, aNd, rNd] [rootR]

pairAddZeroFn : FnGraph
pairAddZeroFn =
  let pX = idAt 0; pTwo = idAt 1; pZero = idAt 2; pAdd = idAt 3; pCon = idAt 4; pFld = idAt 5; pRet = idAt 6
      twoNd = clientConst64 pTwo occRgn0 2
      zNd = clientConst64 pZero occRgn0 0
      aNd = allocatedNode pAdd clientI64 occRgn0 [pX, pZero] (InstAlu AluAdd)
      cNd = allocatedNode pCon (TSum 0) occRgn0 [pTwo, pAdd] (InstCon 0 0 FreshCell)
      fNd = allocatedNode pFld clientI64 occRgn0 [pCon] (InstField 0 0 1)
      rNd = (mkTermNode pRet occRgn0 [pFld] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [MkBlockArg pX clientI64 Borrow] [] [pCon, pFld] pRet
  in MkFnGraph occFn0 "pair_add_zero" clientI64 occRgn0 [twoNd, zNd, aNd, cNd, fNd, rNd] [rootR]

-- Two-step floating crashing sibling: `snd (1 + (10 udiv z), x)` (guarded divisor, unscheduled div/add)
unschedNestedDivSiblingFn : FnGraph
unschedNestedDivSiblingFn =
  let u64 = TInt W64 Unsigned
      pX = idAt 0; pZ = idAt 1; pG = idAt 2; pTen = idAt 3; pOne = idAt 4
      pDiv = idAt 5; pAdd = idAt 6; pCon = idAt 7; pFld = idAt 8; pRet = idAt 9
      gNd = allocatedNode pG u64 occRgn0 [pZ] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "d" 1 1))
      tenNd = allocatedNode pTen u64 occRgn0 [] (InstConst (CBits W64 Unsigned 10))
      oneNd = allocatedNode pOne u64 occRgn0 [] (InstConst (CBits W64 Unsigned 1))
      divNd = allocatedNode pDiv u64 occRgn0 [pTen, pG] (InstAlu AluUDiv)
      addNd = allocatedNode pAdd u64 occRgn0 [pDiv, pOne] (InstAlu AluAdd)
      cNd = allocatedNode pCon (TSum 0) occRgn0 [pAdd, pX] (InstCon 0 0 FreshCell)
      fNd = allocatedNode pFld u64 occRgn0 [pCon] (InstField 0 0 1)
      rNd = (mkTermNode pRet occRgn0 [pFld] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [MkBlockArg pX u64 Borrow, MkBlockArg pZ u64 Borrow] [] [pG, pCon, pFld] pRet
  in MkFnGraph occFn0 "unsched_nested_div_sibling" u64 occRgn0 [gNd, tenNd, oneNd, divNd, addNd, cNd, fNd, rNd] [rootR]

schedCrashSiblingFn : FnGraph
schedCrashSiblingFn =
  let pX = idAt 0; pMsg = idAt 1; pPrt = idAt 2; pCon = idAt 3; pFld = idAt 4; pRet = idAt 5
      msgNd = allocatedNode pMsg TStr occRgn0 [] (InstConst (CStr "boom"))
      prtNd = allocatedNode pPrt TUnit occRgn0 [pMsg] (InstExtCall (BuiltinCall SymIoPutStr))
      cNd = allocatedNode pCon (TSum 0) occRgn0 [pPrt, pX] (InstCon 0 0 FreshCell)
      fNd = allocatedNode pFld clientI64 occRgn0 [pCon] (InstField 0 0 1)
      rNd = (mkTermNode pRet occRgn0 [pFld] InstReturn).node
      rootR = MkRegionNode occRgn0 Nothing RgnFnBody [MkBlockArg pX clientI64 Borrow] [] [pPrt, pCon, pFld] pRet
  in MkFnGraph occFn0 "sched_crash_sibling" clientI64 occRgn0 [msgNd, prtNd, cNd, fNd, rNd] [rootR]

expectLeft : Show e => String -> Either e a -> Tested ()
expectLeft _ (Left _)  = Right ()
expectLeft msg (Right _) = Left (Broken ("expected failure: " ++ msg))

integerControls : Tested ()
integerControls = do
  let ([_, _, build, _, _, _, _, _], [_, missing, _, _], _) = clientIds8
  expect "missing array body" True (!(pullReason missingBodyGraph) == (Left (ErrMissingBuildBody build missing)))
  expect "non-empty array body" True (!(pullReason nonEmptyBodyGraph) == (Right ResidualNonEmptyBody))
  expect "fresh managed array" True (!(pullReason managedFreshGraph) == (Right ResidualManagedNonImmortal))
  expect "add-zero sign and width" True
    (rejectsMismatch W64 (TInt W32 Signed) && rejectsMismatch W32 (TInt W32 Unsigned))
  traverse_ (\w => traverse_ (\s => traverse_ (\n => expect "add-zero" True (zeroLaw w s n))
     (the (List Integer) [0, -1, 42, 127, 255, -32768, 65535, -2147483648, 4294967295, 18446744073709551615]))
     (the (List Signedness) [Signed, Unsigned])) (the (List Width) [W8,W16,W32,W64])

parallelControls : Tested ()
parallelControls = do
  let pX = idAt 0; pU = idAt 2; pV = idAt 3; pS = idAt 4
  let parMod = occMod [] [parallelAddZeroFn]
  lpPar <- occLinked "parallel" parMod
  cbPar <- occBody "parallel" lpPar occFn0
  expectLeft "parallel [(u,x),(v,u)] admit" (admitAddZeroBatch cbPar [MkAddZeroRequest pU pX, MkAddZeroRequest pV pU])
  expectLeft "parallel [(v,u),(u,x)] admit" (admitAddZeroBatch cbPar [MkAddZeroRequest pV pU, MkAddZeroRequest pU pX])
  expectLeft "parallel [(u,x),(v,u)] edit"  (editAddZeroBatch PhPostArrays parMod lpPar (const [MkAddZeroRequest pU pX, MkAddZeroRequest pV pU]))
  expectLeft "parallel [(v,u),(u,x)] edit"  (editAddZeroBatch PhPostArrays parMod lpPar (const [MkAddZeroRequest pV pU, MkAddZeroRequest pU pX]))
  (revPar ** _) <- assertOk "parallel [(u,x),(v,x)]" (editAddZeroBatch PhPostArrays parMod lpPar (const [MkAddZeroRequest pU pX, MkAddZeroRequest pV pX]))
  let [gPar] = revPar.bodies | _ => Left (Broken "parallel body count")
  _ <- expect "parallel add count" 1 (countAddNodes gPar)
  _ <- expect "parallel s operands" (Just [pX, pX]) (map (.src) (lookupNode pS gPar.nodes))
  pure ()

chainControls : Tested ()
chainControls = do
  let pX = idAt 0; pU = idAt 2; pV = idAt 3; pRet2 = idAt 4
  let chMod = occMod [] [chain2AddZeroFn]
  lpCh <- occLinked "chain2" chMod
  cbCh <- occBody "chain2" lpCh occFn0
  let disc = discoverAddZeroRequests cbCh
  _ <- expect "chain2 discovery raw pairs" [(pU, pX), (pV, pU)] (map (\r => (r.reqAddId, r.reqKeepId)) disc)
  expectLeft "chain2 premature [(v,x)] admit" (admitAddZeroBatch cbCh [MkAddZeroRequest pV pX])
  expectLeft "chain2 premature [(u,x),(v,x)] admit" (admitAddZeroBatch cbCh [MkAddZeroRequest pU pX, MkAddZeroRequest pV pX])
  expectLeft "chain2 premature [(v,x),(u,x)] admit" (admitAddZeroBatch cbCh [MkAddZeroRequest pV pX, MkAddZeroRequest pU pX])
  expectLeft "chain2 premature [(u,x),(v,x)] edit" (editAddZeroBatch PhPostArrays chMod lpCh (const [MkAddZeroRequest pU pX, MkAddZeroRequest pV pX]))
  expectLeft "chain2 duplicate [(u,x),(u,x)] admit" (admitAddZeroBatch cbCh [MkAddZeroRequest pU pX, MkAddZeroRequest pU pX])
  (revChFwd ** _) <- assertOk "chain2 [(u,x),(v,u)]" (editAddZeroBatch PhPostArrays chMod lpCh (const [MkAddZeroRequest pU pX, MkAddZeroRequest pV pU]))
  (revChRev ** _) <- assertOk "chain2 [(v,u),(u,x)]" (editAddZeroBatch PhPostArrays chMod lpCh (const [MkAddZeroRequest pV pU, MkAddZeroRequest pU pX]))
  let [gChFwd] = revChFwd.bodies | _ => Left (Broken "chain2 fwd body count")
  let [gChRev] = revChRev.bodies | _ => Left (Broken "chain2 rev body count")
  _ <- expect "chain2 fwd add count" 0 (countAddNodes gChFwd)
  _ <- expect "chain2 fwd ret src" (Just [pX]) (map (.src) (lookupNode pRet2 gChFwd.nodes))
  _ <- expect "chain2 order independent" True (gChFwd.nodes == gChRev.nodes)
  pure ()

evalVal : UIRModule -> FnGraph -> List Val -> Tested Val
evalVal m fg args = case runFn 2000 m.fns fg args emptyHeap of
  OutReturned v _  => Right v
  OutFault f _     => Left (Refused ("eval fault in " ++ fg.fnName) f)
  OutExited c _    => Left (Refused ("eval exit in " ++ fg.fnName) c)
  OutCrashed c _ _ => Left (Refused ("eval crash in " ++ fg.fnName) c)

scalarControls : Tested ()
scalarControls = do
  let pX = idAt 0
  let fltMod = occMod [] [floatAddZeroFn]
  lpFlt <- occLinked "float" fltMod
  cbFlt <- occBody "float" lpFlt occFn0
  expectLeft "float fadd +0.0 refused" (admitAddZeroBatch cbFlt [MkAddZeroRequest (idAt 2) pX])
  _ <- expect "f64 -0.0 + +0.0 is +0.0" True
         (case alu2 (ABTFloat AluFAdd) (VF64 f64NegZeroBits) (VF64 f64PosZeroBits) of
            Modelled (VF64 bits) => eqF64Bits bits f64PosZeroBits && not (eqF64Bits bits f64NegZeroBits)
            _ => False)
  let oneMod = occMod [] [addOne64Fn]
  lpOne <- occLinked "add_one" oneMod
  cbOne <- occBody "add_one" lpOne occFn0
  expectLeft "x + 1 refused" (admitAddZeroBatch cbOne [MkAddZeroRequest (idAt 2) pX])
  let u32Mod = occMod [] [addZeroLeft32Fn]
  lp32 <- occLinked "add_zero_l32" u32Mod
  (rev32 ** _) <- assertOk "add_zero_l32 batch" (editAddZeroBatch PhPostArrays u32Mod lp32 discoverAddZeroRequests)
  let [g32] = rev32.bodies | _ => Left (Broken "u32 batch body count")
  _ <- expect "u32 batch add count" 0 (countAddNodes g32)
  done32 <- assertOk "add_zero_l32 simplify" (simplifyAfterArrays targetAppleM6 OptNotesOff u32Mod lp32)
  let [g32Prod] = done32.simplified.fns | _ => Left (Broken "u32 prod body count")
  _ <- expect "u32 prod add count" 0 (countAddNodes g32Prod)
  res32 <- evalVal done32.simplified g32Prod [mkVBits W32 Unsigned 17]
  _ <- expect "u32 prod value" (mkVBits W32 Unsigned 17) res32
  pure ()

fieldOrderControls : Tested ()
fieldOrderControls = do
  let pairMod = occMod [(0, [[clientI64, clientI64]])] [pairAddZeroFn]
  lpPair <- occLinked "pair" pairMod
  donePair <- assertOk "pair simplifyAfterArrays" (simplifyAfterArrays targetAppleM6 OptNotesOff pairMod lpPair)
  let [gProd] = donePair.simplified.fns | _ => Left (Broken "pair prod body count")
  _ <- expect "pair prod measure" (0, 0) (lawfulMeasure gProd, count (\n => n.op == OpCon) gProd.nodes)
  resPair <- evalVal donePair.simplified gProd [mkVBits W64 Signed 42]
  _ <- expect "pair prod value" (mkVBits W64 Signed 42) resPair
  pure ()

strictSiblingControls : Tested ()
strictSiblingControls = do
  let divMod = occMod [(0, [[TInt W64 Unsigned, TInt W64 Unsigned]])] [unschedNestedDivSiblingFn]
  lpDiv <- occLinked "nested_div" divMod
  doneDiv <- assertOk "nested_div simplifyAfterArrays" (simplifyAfterArrays targetAppleM6 OptNotesOff divMod lpDiv)
  let [outDiv] = doneDiv.simplified.fns | _ => Left (Broken "nested_div prod body count")
  _ <- expect "nested_div keeps projection & div" (1, 1, 1)
         (countFieldNodes outDiv, count (\n => n.op == OpCon) outDiv.nodes,
          count (\n => n.instr == InstAlu AluUDiv) outDiv.nodes)
  case runFn 128 doneDiv.simplified.fns outDiv [mkVBits W64 Unsigned 42, mkVBits W64 Unsigned 0] emptyHeap of
    OutCrashed CrashDivisionByZero (MkLoc "d" 1 1) _ => pure ()
    _ => Left (Broken "nested_div lost division-by-zero crash")
  let prtMod = occMod [(0, [[TUnit, clientI64]])] [schedCrashSiblingFn]
  lpPrt <- occLinked "sched_print" prtMod
  donePrt <- assertOk "sched_print simplifyAfterArrays" (simplifyAfterArrays targetAppleM6 OptNotesOff prtMod lpPrt)
  let [outPrt] = donePrt.simplified.fns | _ => Left (Broken "sched_print prod body count")
  _ <- expect "sched_print field removed & IO kept" (0, 0, 1)
         (countFieldNodes outPrt, count (\n => n.op == OpCon) outPrt.nodes,
          count (\n => n.instr == InstExtCall (BuiltinCall SymIoPutStr)) outPrt.nodes)
  case runFn 128 donePrt.simplified.fns outPrt [mkVBits W64 Signed 42] emptyHeap of
    OutReturned val h => do
      _ <- expect "sched_print return value" (mkVBits W64 Signed 42) val
      expect "sched_print stdout" ["boom"] (heapStdout h)
    _ => Left (Broken "sched_print did not return")

cafControls : Tested ()
cafControls = do
  _ <- expect "impure callee env rejected" True
         (isNothing (checkClosedCafPureEnv impureCalleeMod (stInsert 0 () (stInsert 1 () STLeaf))))
  let pureSet = stInsert 0 () STLeaf
  _ <- case checkClosedCafPureEnv pureCafMod pureSet of
    Nothing => Left (Broken "pure CAF env unexpectedly rejected")
    Just (Element () closed) =>
      case checkCafAdmissible pureCafMod pureSet closed pureCafFn of
        Nothing => Left (Broken "pure CAF unexpectedly rejected")
        Just _ => Right ()
  pure ()

arrayControls : Tested ()
arrayControls = do
  let rRoot = idAt 0; rBody = idAt 1
      keepWhy : {0 nd : UOpNode} -> ArrayResidualReason -> PullDecision nd -> Bool
      keepWhy want (MustKeepPull got) = got == want
      keepWhy _ _ = False
      emptyNegProd = allocatedNode (idAt 4) (TArray 2 clientI64) rRoot [idAt 2, idAt 3] (InstArrayBuild 2 rBody)
      emptyNegGraph =
        let e0 = mkConstNode (idAt 2) rRoot (CBits W64 Signed 0)
            e1 = mkConstNode (idAt 3) rRoot (CBits W64 Signed (maskBits W64 (-1)))
            bv = mkConstNode (idAt 5) rBody (CBits W64 Signed 42)
            bt = (mkTermNode (idAt 6) rBody [idAt 5] InstReturn).node
            acc = allocatedNode (idAt 7) clientI64 rRoot [idAt 4, idAt 2, idAt 2] InstArrayIndex
            rt = (mkTermNode (idAt 8) rRoot [idAt 7] InstReturn).node
            rootR = MkRegionNode rRoot Nothing RgnFnBody [] [(0, rBody)] [idAt 4, idAt 7] (idAt 8)
            bodyR = MkRegionNode rBody (Just rRoot) RgnArrayBody
                      [MkBlockArg (idAt 9) clientI64 Borrow, MkBlockArg (idAt 10) clientI64 Borrow] [] [] (idAt 6)
        in MkFnGraph occFn0 "pull_empty_neg" clientI64 rRoot [e0, e1, emptyNegProd, bv, bt, acc, rt] [rootR, bodyR]
      multiProd = allocatedNode (idAt 3) (TArray 1 clientI64) rRoot [idAt 2] (InstArrayBuild 1 rBody)
      multiGraph =
        let e4 = mkConstNode (idAt 2) rRoot (CBits W64 Signed 4)
            z0 = mkConstNode (idAt 4) rRoot (CBits W64 Signed 0)
            a1 = allocatedNode (idAt 5) clientI64 rRoot [idAt 3, idAt 4] InstArrayIndex
            a2 = allocatedNode (idAt 6) clientI64 rRoot [idAt 3, idAt 4] InstArrayIndex
            sumN = (mkPureNode (idAt 7) clientI64 rRoot [idAt 5, idAt 6] (InstAlu AluAdd)).node
            rt = (mkTermNode (idAt 8) rRoot [idAt 7] InstReturn).node
            rootR = MkRegionNode rRoot Nothing RgnFnBody [] [] [idAt 3, idAt 5, idAt 6] (idAt 8)
            bodyR = MkRegionNode rBody (Just rRoot) RgnArrayBody [MkBlockArg (idAt 9) clientI64 Borrow] [] [] (idAt 10)
            bv = mkConstNode (idAt 11) rBody (CBits W64 Signed 1)
            bt = (mkTermNode (idAt 10) rBody [idAt 11] InstReturn).node
        in MkFnGraph occFn0 "pull_multi_use" clientI64 rRoot [e4, multiProd, z0, a1, a2, sumN, rt, bv, bt] [rootR, bodyR]
      barProd = allocatedNode (idAt 3) (TArray 1 clientI64) rRoot [idAt 2] (InstArrayBuild 1 rBody)
      barGraph =
        let e4 = mkConstNode (idAt 2) rRoot (CBits W64 Signed 4)
            z0 = mkConstNode (idAt 4) rRoot (CBits W64 Signed 0)
            refN = (mkStmtNode (idAt 5) (TIORef clientI64) rRoot [idAt 4] (InstAlloc AllocIORef)).node
            stN = (mkStmtNode (idAt 6) TUnit rRoot [idAt 5, idAt 4] InstStore).node
            acc = allocatedNode (idAt 7) clientI64 rRoot [idAt 3, idAt 4] InstArrayIndex
            rt = (mkTermNode (idAt 8) rRoot [idAt 7] InstReturn).node
            rootR = MkRegionNode rRoot Nothing RgnFnBody [] [] [idAt 3, idAt 5, idAt 6, idAt 7] (idAt 8)
            bodyR = MkRegionNode rBody (Just rRoot) RgnArrayBody [MkBlockArg (idAt 9) clientI64 Borrow] [] [] (idAt 10)
            bv = mkConstNode (idAt 11) rBody (CBits W64 Signed 1)
            bt = (mkTermNode (idAt 10) rBody [idAt 11] InstReturn).node
        in MkFnGraph occFn0 "pull_store_barrier" clientI64 rRoot [e4, barProd, z0, refN, stN, acc, rt, bv, bt] [rootR, bodyR]
  _ <- expect "pull empty [0,-1] rejected" True (keepWhy ResidualExtentUnproven (classifyPull emptyNegGraph emptyNegProd))
  _ <- expect "pull multi-use rejected" True (keepWhy (ResidualMultiUse 2) (classifyPull multiGraph multiProd))
  expect "pull store barrier rejected" True (keepWhy ResidualRepeatingOrUnrelatedHome (classifyPull barGraph barProd))

export
strictRewriteControls : Tested ()
strictRewriteControls = do
  integerControls
  parallelControls
  chainControls
  scalarControls
  fieldOrderControls
  strictSiblingControls
  cafControls
  arrayControls
