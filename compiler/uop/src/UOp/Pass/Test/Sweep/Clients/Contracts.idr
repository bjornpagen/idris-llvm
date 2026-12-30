-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Test.Sweep.Clients.Contracts

import Control.WellFounded
import Data.DPair
import Data.Either
import Data.List
import Data.List.Quantifiers
import Data.List1
import Data.Nat
import Data.Maybe
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Module
import UOp.Op
import UOp.Pass
import UOp.Pass.Carrier
import UOp.Pass.DirectResult
import UOp.Pass.Inline.Graph
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite.Body
import UOp.Pass.Rewrite.Split
import UOp.Pass.Sweep
import UOp.Proofs.Eval
import UOp.Request
import UOp.Target
import UOp.Typed
import UOp.Types

%default total

0 boolDisjoint : {0 bij : AddrRel} -> ObsVal bij (TBool ** VBool True) (TBool ** VBool False) -> Void
boolDisjoint (ObsScalar _ eq) = absurd eq

-- Equal object counts and traces cannot hide a different payload.
0 sameCountDiffContent :
  let heap : Bool -> Heap
      heap b = MkHeap 2 [(1, (Cells ** Live 0 (Cell (MkCtorTag 0 0) [Whole (TBool ** VBool b)])))] [] [] [] 1 0 []
      v = the Val (TSum 0 ** VCell (At 1))
  in (bij : AddrRel ** (HeapEquiv bij (heap True) (heap False), ObsVal bij v v)) -> Void
sameCountDiffContent (bij ** (heq, ObsCell r)) with (heq.objsOk r)
  _ | (Live 0 (Cell _ [Whole (TBool ** VBool True)]) ** Live 0 (Cell _ [Whole (TBool ** VBool False)]) **
       (Refl, Refl, OStLive (OCCell (Cons2 (OFWhole obs) Nil2)))) = boolDisjoint obs

-- Exhaustion at step zero cannot hide a later machine fault.
0 faultHiddenByExhaustion :
  let silentDiv : Nat -> EvalOutcome; silentDiv _ = OutFault FaultOutOfFuel emptyHeap
      faultAt2 : Nat -> EvalOutcome
      faultAt2 (S (S _)) = OutFault FaultLinearDup emptyHeap
      faultAt2 _ = OutFault FaultOutOfFuel emptyHeap
  in RunsEquiv silentDiv faultAt2 -> Void
faultHiddenByExhaustion (safe, _, _, _, _) = snd (safe 2)

-- Stuttering is permitted when the only extra step is silent.
0 admitSilentJump :
  let fast : Nat -> EvalOutcome
      fast Z = OutFault FaultOutOfFuel emptyHeap; fast (S _) = OutReturned (TBool ** VBool True) emptyHeap
      jumped : Nat -> EvalOutcome
      jumped Z = OutFault FaultOutOfFuel emptyHeap
      jumped (S k) = fast k
  in RunsEquiv fast jumped
admitSilentJump =
  let seen = matchObsRefl {o = OutReturned (TBool ** VBool True) emptyHeap} FinRet (Refl, Refl, Refl)
      silent = obsTracePrefixRefl UOp.Eval.emptyHeap Refl Refl
  in ( \k => case k of Z => ((), ()); S Z => ((), ()); S (S _) => ((), ())
     , \k, f => case k of Z => case f of {}; S _ => case f of FinRet => (2 ** FinRet ** seen)
     , \k, f => case k of Z => case f of {}; S Z => case f of {}; S (S _) => case f of FinRet => (1 ** FinRet ** seen)
     , \k => case k of Z => (0 ** silent); S _ => (1 ** silent)
     , \k => case k of Z => (0 ** silent); S Z => (0 ** silent); S (S _) => (1 ** silent) )

parameters {0 hw : HwTarget} {0 imports : RustRegistry} (src : PassInput hw imports)
  0 lawfulChain : (cfg : OptNotesConfig) -> (m : UIRModule) -> (lay : LayoutTable) -> (notes : List OptNote) ->
                  (0 linked : LinkedProof PhPostArrays imports m) ->
                  (0 exact : computeLayoutsWithNotesForImage src.product cfg m hw = Right (lay, notes)) ->
                  Revision src Nothing (Just lay) PhPostArrays PhPostArrays m m
  lawfulChain cfg m lay notes linked exact = compose (unchanged linked) (crossLayout cfg lay notes linked exact)
  0 lawfulRoots : (m : UIRModule) -> (0 r : Revision src Nothing (Just lay) PhPostArrays PhPostArrays m m) -> m.roots = m.roots
  lawfulRoots _ r = revisionRoots r

  failing "Mismatch between"
    0 wrongMiddle : {0 mA, mB, mC : UIRModule} ->
                    Revision src Nothing Nothing PhPostArrays PhPostArrays mA mB ->
                    Revision src Nothing Nothing PhPostArrays PhPostArrays mC mA ->
                    Revision src Nothing Nothing PhPostArrays PhPostArrays mA mA
    wrongMiddle r1 r2 = compose r1 r2
  failing "Mismatch between"
    0 inventedStill : {0 mFake : UIRModule} -> Revision src Nothing Nothing PhPostArrays PhPostArrays mFake mFake
    inventedStill = unchanged
  failing "Mismatch between"
    0 inventedNoPulls : {0 mFake : UIRModule} -> Sweep.arraysIdle mFake = True ->
                      Revision src Nothing Nothing PhPostDefunc PhPostArrays mFake mFake
    inventedNoPulls idle = noArrayWork mFake idle
  failing "Can't solve constraint"
    0 swappedRoots : {0 m : UIRModule} -> {0 swapped : List1 FnId} ->
                     Revision src Nothing Nothing PhPostArrays PhPostArrays m m -> m.roots = swapped
    swappedRoots r = revisionRoots r
  failing "Mismatch between"
    0 crossedLayouts : {0 layA, layB : LayoutTable} -> {0 mA, mB, mC : UIRModule} ->
                       Revision src (Just layA) (Just layA) PhPostMemory PhPostMemory mA mB ->
                       Revision src (Just layB) (Just layB) PhPostMemory PhPostMemory mB mC ->
                       Revision src (Just layA) (Just layB) PhPostMemory PhPostMemory mA mC
    crossedLayouts r1 r2 = compose r1 r2
  failing "Mismatch between"
    0 crossLayoutWrongSource : {0 srcOther : PassInput hw imports} ->
                               (cfg : OptNotesConfig) -> (m : UIRModule) -> (lay : LayoutTable) -> (notes : List OptNote) ->
                               (0 linked : LinkedProof PhPostArrays imports m) ->
                               (0 exactOther : computeLayoutsWithNotesForImage srcOther.product cfg m hw = Right (lay, notes)) ->
                               Revision src Nothing (Just lay) PhPostArrays PhPostArrays m m
    crossLayoutWrongSource cfg _ lay notes linked exactOther = crossLayout cfg lay notes linked exactOther
  failing "Mismatch between"
    0 crossLayoutRejectionBlocked : (cfg : OptNotesConfig) -> (m : UIRModule) -> (lay : LayoutTable) -> (notes : List OptNote) ->
                                    (err : WasmRootClosureError) ->
                                    (0 linked : LinkedProof PhPostArrays imports m) ->
                                    (0 bad : computeLayoutsWithNotesForImage src.product cfg m hw = Left err) ->
                                    Revision src Nothing (Just lay) PhPostArrays PhPostArrays m m
    crossLayoutRejectionBlocked cfg _ lay notes _ linked bad = crossLayout cfg lay notes linked bad

failing "Mismatch between"
  movedEdit : {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 plain : List Nat} -> {0 f, g : FnGraph} ->
              Edit pl p plain g -> Edit pl p plain f
  movedEdit edit = edit

parameters {hw : HwTarget} {0 imports : RustRegistry} (0 src : PassInput hw imports)
           (cfg : OptNotesConfig) (m : UIRModule) (linked : LinkedProof PhPostArrays imports m)
  sameWorldStartOk : (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
                     UIRModule
  sameWorldStartOk prev = takeInput (const UIRModule) (enterStage {licence = ()} (AtSimplify hw cfg) m prev linked) (\_, x, _, _ => x)

  failing "Pipeline.Begin is private"
    forgedBegin : (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
                  Start src SimplifyAt (hw, cfg) m
    forgedBegin prev = Pipeline.Begin (AtSimplify hw cfg) m prev linked
  failing "Mismatch between"
    startWrongSourceRejected : (0 other : PassInput hw imports) -> Start src SimplifyAt (hw, cfg) m ->
                               Start other SimplifyAt (hw, cfg) m
    startWrongSourceRejected _ job = job
  failing "Mismatch between"
    startWrongBeforeRejected : (other : UIRModule) ->
                               (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
                               Start src SimplifyAt (hw, cfg) other
    startWrongBeforeRejected other prev = enterStage {licence = ()} (AtSimplify hw cfg) other prev linked
  failing "Mismatch between"
    startWrongChipRejected : {chip : HwTarget} ->
                             (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
                             Start src SimplifyAt (chip, cfg) m
    startWrongChipRejected prev = enterStage {licence = ()} (AtSimplify chip cfg) m prev linked
  failing "Mismatch between"
    startWrongPhaseRejected : (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod m) ->
                              Start src SimplifyAt (hw, cfg) m
    startWrongPhaseRejected prev = enterStage {licence = ()} (AtSimplify hw cfg) m prev linked
  failing "Mismatch between"
    startWrongSubjectRejected : (other : UIRModule) ->
                                (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
                                Start src SimplifyAt (hw, cfg) m
    startWrongSubjectRejected other prev = enterStage {licence = ()} (AtSimplify hw cfg) other prev linked
  failing "linear name job"
    startDoubleConsumeRejected : (1 job : Start src SimplifyAt (hw, cfg) m) ->
                                 (UIRModule, UIRModule)
    startDoubleConsumeRejected job = (takeInput (const UIRModule) job (\_, x, _, _ => x), takeInput (const UIRModule) job (\_, x, _, _ => x))

parameters {0 hw : HwTarget} {0 imports : RustRegistry} (0 src : PassInput hw imports)
           (cfg : OptNotesConfig) (lay : LayoutTable) (plan : LayoutPlan lay)
           (0 exact : buildLayoutPlan lay = Right plan) (d : Demands) {0 calls : PromotedCalls imports} (returns : DirectReturns src calls d)
           (linked : LinkedProof PhPostArrays imports (demandProgram d))
  memoryPlanStartOk : (0 prev : Revision src Nothing (Just lay) PhPreDefunc PhPostArrays src.input.mod (demandProgram d)) ->
                      Start src MemoryAt (cfg, isDirectTransfer returns, lay) d
  memoryPlanStartOk prev = enterStage {licence = RoutedBy returns} (AtMemory cfg (isDirectTransfer returns) lay plan exact) d prev linked

  failing "Mismatch between"
    startStaleLayoutRejected : (prior : LayoutTable) ->
                               (0 prev : Revision src Nothing (Just prior) PhPreDefunc PhPostArrays src.input.mod (demandProgram d)) ->
                               Start src MemoryAt (cfg, isDirectTransfer returns, lay) d
    startStaleLayoutRejected _ prev = enterStage {licence = RoutedBy returns} (AtMemory cfg (isDirectTransfer returns) lay plan exact) d prev linked

failing "Mismatch between"
  startWrongRegistryRejected : {0 hw : HwTarget} -> {0 reg1 : RustRegistry} -> {reg2 : RustRegistry} ->
                               (0 src : PassInput hw reg1) ->
                               (m : UIRModule) ->
                               (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
                               (linked : LinkedProof PhPostArrays reg1 m) ->
                               Start src PromoteAt reg2 m
  startWrongRegistryRejected _ m prev linked =
    enterStage {licence = ()} (AtPromote reg2) m prev linked

failing "Undefined name Given"
  forgedGiven : let _ = Given in ()
failing "PullStep is private"
  forgedPullStep : let _ = PullStep in ()
failing "RSeq is private"
  forgedRSeq : let _ = RSeq in ()
failing "Still is private"
  forgedStill : let _ = Still in ()
failing "Chain is private"
  forgedChain : let _ = Chain in ()
failing "CrossLayout is private"
  forgedCrossLayout : let _ = CrossLayout in ()
failing "GStep is private"
  forgedGStep : let _ = GStep in ()
failing "GChain is private"
  forgedGChain : let _ = GChain in ()
failing "CompleteArrays is private"
  forgedCompleteArrays : let _ = CompleteArrays in ()

public export
clientIds8 : (Vect 8 UOpId, Vect 4 RegionId, FnId)
clientIds8 =
  let (us, _) = allotAll 8 emptyBound
      (rs, _) = allotAll 4 emptyBound
      (fn, _) = allot emptyBound
  in (us, rs, fn)

public export
clientI64 : Ty
clientI64 = TInt W64 Signed

public export
clientConst64 : UOpId -> RegionId -> Integer -> UOpNode
clientConst64 u r v = allocatedNode u clientI64 r [] (InstConst (CBits W64 Signed v))

public export
u7Id, u9Id, u10Id, u11Id, u20Id, u21Id : UOpId
u7Id  = let ([a,_,_,_,_,_,_,_], _, _) = clientIds8 in a
u9Id  = let ([_,a,_,_,_,_,_,_], _, _) = clientIds8 in a
u10Id = let ([_,_,a,_,_,_,_,_], _, _) = clientIds8 in a
u11Id = let ([_,_,_,a,_,_,_,_], _, _) = clientIds8 in a
u20Id = let ([_,_,_,_,a,_,_,_], _, _) = clientIds8 in a
u21Id = let ([_,_,_,_,_,a,_,_], _, _) = clientIds8 in a

public export
rTargetId, rOtherId : RegionId
rTargetId = let (_, [a,_,_,_], _) = clientIds8 in a
rOtherId  = let (_, [_,a,_,_], _) = clientIds8 in a

public export
splitFnId : FnId
splitFnId = let (_, _, f) = clientIds8 in f

-- Wrong-constant negative control migrated from deleted Sweep/Clients/Transfer:
-- returning True (boxed) vs False (unboxed) cannot satisfy RunsEquiv.
wcCallerId, wcWorkerId : FnId
wcCallerId = Builtin.fst (allot emptyBound)
wcWorkerId = Builtin.fst (allot (widen emptyBound wcCallerId))

wcRgnC, wcRgnW : RegionId
wcRgnC = Builtin.fst (allot emptyBound)
wcRgnW = Builtin.fst (allot (widen emptyBound wcRgnC))

wcSumDefs : List (Nat, List (List Ty))
wcSumDefs = [(0, [[TBool]])]

wcSiteB, wcSiteA, wcFld, wcRetC, wcLitTId, wcLitFId, wcConId, wcRetW : UOpId
wcSiteB  = idAt 10
wcSiteA  = idAt 2
wcFld    = idAt 11
wcRetC   = idAt 12
wcLitTId = idAt 1
wcLitFId = idAt 2
wcConId  = idAt 3
wcRetW   = idAt 4

wcCallerB, wcCallerA, wcWorkerB, wcWorkerA : FnGraph
wcCallerB = MkFnGraph wcCallerId "wc_caller" TBool wcRgnC
              [ (mkStmtNode wcSiteB (TSum 0) wcRgnC [] (InstCall wcWorkerId) {result = Refl}).node
              , (mkStmtNode wcFld TBool wcRgnC [wcSiteB] (InstField 0 0 0)).node
              , (mkTermNode wcRetC wcRgnC [wcFld] InstReturn).node ]
              [ MkRegionNode wcRgnC Nothing RgnFnBody [] [] [wcSiteB, wcFld] wcRetC ]
wcCallerA = MkFnGraph wcCallerId "wc_caller" TBool wcRgnC
              [ (mkTermNode wcSiteA wcRgnC [] (InstTailCall wcWorkerId)).node ]
              [ MkRegionNode wcRgnC Nothing RgnFnBody [] [] [] wcSiteA ]
wcWorkerB = MkFnGraph wcWorkerId "wc_worker" (TSum 0) wcRgnW
              [ (mkPureNode wcLitTId TBool wcRgnW [] (InstConst (CBool True))).node
              , (mkStmtNode wcConId (TSum 0) wcRgnW [wcLitTId] (InstCon 0 0 FreshCell)).node
              , (mkTermNode wcRetW wcRgnW [wcConId] InstReturn).node ]
              [ MkRegionNode wcRgnW Nothing RgnFnBody [] [] [wcLitTId, wcConId] wcRetW ]
wcWorkerA = MkFnGraph wcWorkerId "wc_worker" TBool wcRgnW
              [ (mkPureNode wcLitFId TBool wcRgnW [] (InstConst (CBool False))).node
              , (mkTermNode wcRetW wcRgnW [wcLitFId] InstReturn).node ]
              [ MkRegionNode wcRgnW Nothing RgnFnBody [] [] [wcLitFId] wcRetW ]

wcBeforeMod, wcAfterMod : UIRModule
wcBeforeMod = MkUIRModule (wcCallerId ::: []) (widen emptyBound wcWorkerId) wcSumDefs [] [wcWorkerB, wcCallerB]
wcAfterMod  = MkUIRModule (wcCallerId ::: []) (widen emptyBound wcWorkerId) wcSumDefs [] [wcWorkerA, wcCallerA]

0 wcCellHeap : Heap
wcCellHeap = snd (construct FreshCell (MkCtorTag 0 0) [Whole (TBool ** VBool True)] UOp.Eval.emptyHeap)

0 wcDecEqSum0 : decEqTy (TSum 0) (TSum 0) = Yes Refl
wcDecEqSum0 with (irrelevantEq (equalNatSound 0 0 Refl))
  _ | Refl = Refl

0 wcNoFinFuel : {0 o : EvalOutcome} -> {0 h : Heap} -> o = OutFault FaultOutOfFuel h -> Finished o -> Void
wcNoFinFuel Refl f = case f of {}

0 wcEvalBeforeTrue : (oracle : HostOracle) ->
                     runFnWith oracle 2 Contracts.wcBeforeMod.fns Contracts.wcCallerB [] UOp.Eval.emptyHeap
                       = OutReturned (TBool ** VBool True) Contracts.wcCellHeap
wcEvalBeforeTrue oracle =
  let 0 (_ ** eq) = step (sizeAccessible (the Nat 2))
  in rewrite eq in Refl
  where
    0 worker : (0 acc : Accessible LT 1) ->
               (le : LTE 0 1 **
                 evalRegionWith oracle 1 acc Contracts.wcBeforeMod.fns Contracts.wcWorkerB
                   Contracts.wcWorkerB.root [] (MkScope [] []) UOp.Eval.emptyHeap
                   = Right ((TSum 0 ** VCell (At 1)), Contracts.wcCellHeap, MkFuelRem 0 le))
    worker (Access _) with (irrelevantEq (equalNatSound 0 0 Refl))
      _ | Refl = (_ ** Refl)
    0 step : (0 acc : Accessible LT 2) ->
             (le : LTE 0 2 **
               evalRegionWith oracle 2 acc Contracts.wcBeforeMod.fns Contracts.wcCallerB
                 Contracts.wcCallerB.root [] (MkScope [] []) UOp.Eval.emptyHeap
                 = Right ((TBool ** VBool True), Contracts.wcCellHeap, MkFuelRem 0 le))
    step (Access rec) with (irrelevantEq (equalNatSound 0 0 Refl))
      _ | Refl with (worker (rec 1 (LTESucc reflexive)))
        _ | (_ ** eqW) = rewrite eqW in rewrite wcDecEqSum0 in (_ ** Refl)

0 wcEvalAfterFalse : (oracle : HostOracle) -> (j : Nat) ->
                     runFnWith oracle (S (S j)) Contracts.wcAfterMod.fns Contracts.wcCallerA [] UOp.Eval.emptyHeap
                       = OutReturned (TBool ** VBool False) UOp.Eval.emptyHeap
wcEvalAfterFalse oracle j with (sizeAccessible (S (S j)))
  _ | Access rec with (rec (S j) (LTESucc reflexive))
    _ | Access _ = Refl

-- A returned value cannot match either initial exhaustion or a different observable value.
0 differentReturns : {0 left, right : Nat -> EvalOutcome} ->
    {0 a,b : Val} -> {0 ha,hb : Heap} ->
    left 2 = OutReturned a ha ->
    right 0 = OutFault FaultOutOfFuel UOp.Eval.emptyHeap ->
    right 1 = OutFault FaultOutOfFuel UOp.Eval.emptyHeap ->
    ((k : Nat) -> right (S (S k)) = OutReturned b hb) ->
    ({0 rel : AddrRel} -> ObsVal rel a b -> Void) ->
    RunsEquiv left right -> Void
differentReturns first zero one late apart (_, fwd, _, _, _) =
  consume (replace {p=Forward} first (fwd 2) FinRet)
  where
    0 Forward : EvalOutcome -> Type
    Forward o = (fin : Finished o) -> (k : Nat ** done : Finished (right k) **
                MatchObs o (right k) fin done)
    0 reject : (o : EvalOutcome) -> o = OutReturned b hb ->
               (done : Finished o) -> MatchObs (OutReturned a ha) o FinRet done -> Void
    reject _ Refl FinRet (_ ** (_, v, _, _)) = apart v
    0 consume : (k : Nat ** done : Finished (right k) **
                MatchObs (OutReturned a ha) (right k) FinRet done) -> Void
    consume (Z ** done ** _) = wcNoFinFuel zero done
    consume (S Z ** done ** _) = wcNoFinFuel one done
    consume (S (S j) ** done ** obs) = reject _ (late j) done obs

0 wcWrongConstNoRunsEquiv :
  (oracle : HostOracle) ->
  RunsEquiv (\k => runFnWith oracle k Contracts.wcBeforeMod.fns Contracts.wcCallerB [] UOp.Eval.emptyHeap)
            (\k => runFnWith oracle k Contracts.wcAfterMod.fns Contracts.wcCallerA [] UOp.Eval.emptyHeap) ->
  Void
wcWrongConstNoRunsEquiv oracle =
  differentReturns (wcEvalBeforeTrue oracle) Refl one (wcEvalAfterFalse oracle) boolDisjoint
  where
    0 one : runFnWith oracle 1 Contracts.wcAfterMod.fns Contracts.wcCallerA [] UOp.Eval.emptyHeap
              = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
    one with (sizeAccessible (the Nat 1))
      _ | Access _ = Refl

-- Positive progress-sensitive speedup witness: slow takes 2 extra silent fuel steps.
0 fastSideTwoStepsEarlier :
  let fast : Nat -> EvalOutcome
      fast Z = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
      fast (S _) = OutReturned (TBool ** VBool True) UOp.Eval.emptyHeap
      slow : Nat -> EvalOutcome
      slow Z = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
      slow (S Z) = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
      slow (S (S k)) = fast k
  in RunsEquiv slow fast
fastSideTwoStepsEarlier =
  runsSpeedup 2
    (\k => case k of Z => ((), (Refl, Refl)); S _ => ((), (Refl, Refl, Refl)))
    (\j, lt => case j of
      Z => (UOp.Eval.emptyHeap ** (Refl, obsTracePrefixRefl UOp.Eval.emptyHeap Refl Refl))
      S Z => (UOp.Eval.emptyHeap ** (Refl, obsTracePrefixRefl UOp.Eval.emptyHeap Refl Refl))
      S (S _) => absurd (succNotLTEzero (fromLteSucc (fromLteSucc lt))))
    (\k => case k of Z => Refl; S _ => Refl)

-- Negative changed-callee control: same caller shape, worker returns 1 vs 2.
ccCallerId, ccWorkerId : FnId
ccCallerId = Builtin.fst (allot emptyBound)
ccWorkerId = Builtin.fst (allot (widen emptyBound ccCallerId))

ccRgnC, ccRgnW : RegionId
ccRgnC = Builtin.fst (allot emptyBound)
ccRgnW = Builtin.fst (allot (widen emptyBound ccRgnC))

ccCaller, ccWorker1, ccWorker2 : FnGraph
ccCaller = MkFnGraph ccCallerId "cc_caller" clientI64 ccRgnC
             [ (mkTermNode (idAt 0) ccRgnC [] (InstTailCall ccWorkerId)).node ]
             [ MkRegionNode ccRgnC Nothing RgnFnBody [] [] [] (idAt 0) ]
ccWorker1 = MkFnGraph ccWorkerId "cc_worker" clientI64 ccRgnW
              [ clientConst64 (idAt 1) ccRgnW 1
              , (mkTermNode (idAt 2) ccRgnW [idAt 1] InstReturn).node ]
              [ MkRegionNode ccRgnW Nothing RgnFnBody [] [] [idAt 1] (idAt 2) ]
ccWorker2 = MkFnGraph ccWorkerId "cc_worker" clientI64 ccRgnW
              [ clientConst64 (idAt 1) ccRgnW 2
              , (mkTermNode (idAt 2) ccRgnW [idAt 1] InstReturn).node ]
              [ MkRegionNode ccRgnW Nothing RgnFnBody [] [] [idAt 1] (idAt 2) ]

0 ccEvalAt : (oracle : HostOracle) -> (w : FnGraph) -> (n : Integer) ->
             (0 eqW : w = MkFnGraph Contracts.ccWorkerId "cc_worker" Contracts.clientI64 Contracts.ccRgnW
                           [ clientConst64 (idAt 1) Contracts.ccRgnW n
                           , (mkTermNode (idAt 2) Contracts.ccRgnW [idAt 1] InstReturn).node ]
                           [ MkRegionNode Contracts.ccRgnW Nothing RgnFnBody [] [] [idAt 1] (idAt 2) ]) ->
             (j : Nat) ->
             runFnWith oracle (S (S j)) [w, Contracts.ccCaller] Contracts.ccCaller [] UOp.Eval.emptyHeap
               = OutReturned (mkVBits W64 Signed n) UOp.Eval.emptyHeap
ccEvalAt oracle _ n Refl j with (sizeAccessible (S (S j)))
  _ | Access rec with (rec (S j) (LTESucc reflexive))
    _ | Access _ = Refl

0 changedCalleeNoRunsEquiv :
  (oracle : HostOracle) ->
  RunsEquiv (\k => runFnWith oracle k [Contracts.ccWorker1, Contracts.ccCaller] Contracts.ccCaller [] UOp.Eval.emptyHeap)
            (\k => runFnWith oracle k [Contracts.ccWorker2, Contracts.ccCaller] Contracts.ccCaller [] UOp.Eval.emptyHeap) ->
  Void
changedCalleeNoRunsEquiv oracle =
  differentReturns (ccEvalAt oracle ccWorker1 1 Refl 0) Refl one
                   (ccEvalAt oracle ccWorker2 2 Refl) apart
  where
    0 one : runFnWith oracle 1 [Contracts.ccWorker2, Contracts.ccCaller] Contracts.ccCaller [] UOp.Eval.emptyHeap
              = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
    one with (sizeAccessible (the Nat 1))
      _ | Access _ = Refl
    0 apart : {0 rel : AddrRel} -> ObsVal rel (mkVBits W64 Signed 1) (mkVBits W64 Signed 2) -> Void
    apart (ObsScalar _ Refl) impossible

-- ---------------------------------------------------------------------------
-- Same-signature wrong-body controls for HB2 04 (`BodyLaw`, sealed installers)
-- ---------------------------------------------------------------------------

-- Two standalone-valid functions sharing the exact same `FnId`, `fnName`,
-- `params`, and `retTy`, differing only in their body:
--   `fnReturnArg(x : Int64) -> Int64 = return x`
--   `fnReturnTwo(x : Int64) -> Int64 = return 2`
public export
argFnId : FnId
argFnId = Builtin.fst (allot emptyBound)

public export
argRgn : RegionId
argRgn = Builtin.fst (allot emptyBound)

public export
argParamId, argRetId, twoConstId : UOpId
argParamId = idAt 0
argRetId   = idAt 1
twoConstId = idAt 2

fnReturnArg, fnReturnTwo : FnGraph
fnReturnArg = MkFnGraph argFnId "id_or_two" clientI64 argRgn
                [ (mkTermNode argRetId argRgn [argParamId] InstReturn).node ]
                [ MkRegionNode argRgn Nothing RgnFnBody [MkBlockArg argParamId clientI64 Borrow] [] [] argRetId ]
fnReturnTwo = MkFnGraph argFnId "id_or_two" clientI64 argRgn
                [ clientConst64 twoConstId argRgn 2
                , (mkTermNode argRetId argRgn [twoConstId] InstReturn).node ]
                [ MkRegionNode argRgn Nothing RgnFnBody [MkBlockArg argParamId clientI64 Borrow] [] [twoConstId] argRetId ]

export
0 sameSigArgVsTwo : graphSignature Contracts.fnReturnTwo = graphSignature Contracts.fnReturnArg
sameSigArgVsTwo = Refl

0 argEvalAt : (oracle : HostOracle) -> (j : Nat) ->
              runFnWith oracle (S j) [Contracts.fnReturnArg] Contracts.fnReturnArg
                        [mkVBits W64 Signed 42] UOp.Eval.emptyHeap
                = OutReturned (mkVBits W64 Signed 42) UOp.Eval.emptyHeap
argEvalAt oracle j with (sizeAccessible (S j))
  _ | Access _ = Refl

0 twoEvalAt : (oracle : HostOracle) -> (j : Nat) ->
              runFnWith oracle (S j) [Contracts.fnReturnTwo] Contracts.fnReturnTwo
                        [mkVBits W64 Signed 42] UOp.Eval.emptyHeap
                = OutReturned (mkVBits W64 Signed 2) UOp.Eval.emptyHeap
twoEvalAt oracle j with (sizeAccessible (S j))
  _ | Access _ = Refl

0 noMatchAt :
  {0 left, right : Nat -> EvalOutcome} -> {0 b : Val} -> {0 hb : Heap} ->
  {0 oA : EvalOutcome} -> {0 finA : Finished oA} ->
  (kA : Nat) -> (0 eqA : left kA = oA) ->
  ((j : Nat) -> right (S j) = OutReturned b hb) ->
  (0 zeroR : right 0 = OutFault FaultOutOfFuel UOp.Eval.emptyHeap) ->
  ((0 r : EvalOutcome) -> r = OutReturned b hb -> (finB : Finished r) -> MatchObs oA r finA finB -> Void) ->
  RunsEquiv left right -> Void
noMatchAt {oA} {finA} {right} kA eqA lateR zeroR reject (_, fwd, _, _, _) =
  consume (replace {p = Forward} eqA (fwd kA) finA)
  where
    0 Forward : EvalOutcome -> Type
    Forward o = (fin : Finished o) -> (k : Nat ** done : Finished (right k) ** MatchObs o (right k) fin done)
    0 consume : (k : Nat ** done : Finished (right k) ** MatchObs oA (right k) finA done) -> Void
    consume (Z ** done ** _) = wcNoFinFuel zeroR done
    consume (S j ** done ** obs) = reject _ (lateR j) done obs

export
0 argVsTwoNotRunsEquiv :
  (oracle : HostOracle) ->
  RunsEquiv (\k => runFnWith oracle k [Contracts.fnReturnArg] Contracts.fnReturnArg
                             [mkVBits W64 Signed 42] UOp.Eval.emptyHeap)
            (\k => runFnWith oracle k [Contracts.fnReturnTwo] Contracts.fnReturnTwo
                             [mkVBits W64 Signed 42] UOp.Eval.emptyHeap) ->
  Void
argVsTwoNotRunsEquiv oracle =
  noMatchAt {b = mkVBits W64 Signed 2} {hb = UOp.Eval.emptyHeap}
    {oA = OutReturned (mkVBits W64 Signed 42) UOp.Eval.emptyHeap} {finA = FinRet}
    1 (argEvalAt oracle 0) (twoEvalAt oracle) Refl
    (\_, Refl, FinRet, (_ ** (_, v, _, _)) => case v of ObsScalar _ Refl impossible)

-- Private constructors remain strictly sealed across the rewrite/split/stage API.
failing "MkSplitExecution is private"
  forgedMkSplitExecution : let _ = MkSplitExecution in ()
failing "RewritePass is private"
  forgedRewritePass : let _ = RewritePass in ()
failing "SplitPass is private"
  forgedSplitPass : let _ = SplitPass in ()
failing "EditedOps is private"
  forgedSpineEdit : let _ = EditedOps in ()
failing "Chosen is private"
  forgedSplitPlan : let _ = Chosen in ()
failing "RwKeep is private"
  forgedRwKeep : let _ = RwKeep in ()
failing "RwSpine is private"
  forgedRwSpine : let _ = RwSpine in ()
failing "LawAddZeroBatch is private"
  forgedLawAddZeroBatch : let _ = LawAddZeroBatch in ()
failing "MkAddZeroBatchSite is private"
  forgedMkAddZeroBatchSite : let _ = MkAddZeroBatchSite in ()
failing "RevLiftedFunctions is private"
  forgedRevLiftedFunctions : let _ = RevLiftedFunctions in ()
failing "RevAllocated is private"
  forgedRevAllocated : let _ = RevAllocated in ()
failing "RevFramed is private"
  forgedRevFramed : let _ = RevFramed in ()

-- Passing (splitPlan exec) in place of sealed SplitExecution must be rejected
-- even with exact arity and a linked exact after graph.
failing "Mismatch between"
  0 splitPlanWithDeltaRejected :
    {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
    {0 src : PassInput hw imports} -> {0 before, after : UIRModule} ->
    (0 exec : SplitExecution before after) ->
    (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
    (0 linkedAfter : LinkedProof PhPostArrays imports after) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays before after
  splitPlanWithDeltaRejected exec lb la = admitSplitPass (splitPlan exec) lb la

-- A real SplitExecution cannot install an unrelated after module (or tampered helper).
failing "Mismatch between"
  0 splitWrongAfterGraphRejected :
    {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
    {0 src : PassInput hw imports} -> {0 before, actual, after : UIRModule} ->
    (0 exec : SplitExecution before actual) ->
    (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
    (0 linkedAfter : LinkedProof PhPostArrays imports after) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays before after
  splitWrongAfterGraphRejected exec lb la = admitSplitPass exec lb la

-- Identical-signature stale-permission counterexample:
--   permPureMod : callee(x) = return 1;      caller(x) = let _ = callee(x) in return 7
--   permCrashMod: callee(x) = crash Premise; caller(x) = let _ = callee(x) in return 7
--   permDeadMod : callee(x) = crash Premise; caller(x) = return 7
permCallerId, permCalleeId : FnId
permCallerId = Builtin.fst (allot emptyBound)
permCalleeId = Builtin.fst (allot (widen emptyBound permCallerId))

permRgnC, permRgnW : RegionId
permRgnC = Builtin.fst (allot emptyBound)
permRgnW = Builtin.fst (allot (widen emptyBound permRgnC))

permCallNode : UOpNode
permCallNode = (mkStmtNode (idAt 1) clientI64 permRgnC [idAt 0] (InstCall permCalleeId) {result = Refl}).node

permCaller, permCallerDead, permCalleePure, permCalleeCrash : FnGraph
permCaller = MkFnGraph permCallerId "perm_caller" clientI64 permRgnC
               [ permCallNode
               , clientConst64 (idAt 2) permRgnC 7
               , (mkTermNode (idAt 3) permRgnC [idAt 2] InstReturn).node ]
               [ MkRegionNode permRgnC Nothing RgnFnBody [MkBlockArg (idAt 0) clientI64 Borrow] [] [idAt 1, idAt 2] (idAt 3) ]
permCallerDead = MkFnGraph permCallerId "perm_caller" clientI64 permRgnC
                   [ clientConst64 (idAt 2) permRgnC 7
                   , (mkTermNode (idAt 3) permRgnC [idAt 2] InstReturn).node ]
                   [ MkRegionNode permRgnC Nothing RgnFnBody [MkBlockArg (idAt 0) clientI64 Borrow] [] [idAt 2] (idAt 3) ]
permCalleePure = MkFnGraph permCalleeId "perm_callee" clientI64 permRgnW
                   [ clientConst64 (idAt 1) permRgnW 1
                   , (mkTermNode (idAt 2) permRgnW [idAt 1] InstReturn).node ]
                   [ MkRegionNode permRgnW Nothing RgnFnBody [MkBlockArg (idAt 0) clientI64 Borrow] [] [idAt 1] (idAt 2) ]
permCalleeCrash = MkFnGraph permCalleeId "perm_callee" clientI64 permRgnW
                    [ (mkTermNode (idAt 1) permRgnW [] (InstCrash CrashPremiseFalse (MkLoc "perm" 1 1))).node ]
                    [ MkRegionNode permRgnW Nothing RgnFnBody [MkBlockArg (idAt 0) clientI64 Borrow] [] [] (idAt 1) ]

permPureMod, permCrashMod, permCrashDeadMod : UIRModule
permPureMod      = MkUIRModule (permCallerId ::: []) (widen emptyBound permCalleeId) [] [] [permCalleePure, permCaller]
permCrashMod     = MkUIRModule (permCallerId ::: []) (widen emptyBound permCalleeId) [] [] [permCalleeCrash, permCaller]
permCrashDeadMod = MkUIRModule (permCallerId ::: []) (widen emptyBound permCalleeId) [] [] [permCalleeCrash, permCallerDead]

export
0 sameSigsPureVsCrash :
  map UOp.Arena.graphSignature Contracts.permPureMod.fns =
  map UOp.Arena.graphSignature Contracts.permCrashMod.fns
sameSigsPureVsCrash = Refl

-- Reusing permissions from permPureMod cannot admit rewriting permCrashMod.
failing "Mismatch between"
  0 stalePermRowsRejected :
    {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
    (0 lb : LinkedProof PhPostArrays imports Contracts.permCrashMod) ->
    (0 la : LinkedProof PhPostArrays imports Contracts.permCrashDeadMod) ->
    (0 rows : RewriteRows hw Contracts.permPureMod Contracts.permCrashMod.fns Contracts.permCrashDeadMod.fns) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays Contracts.permCrashMod Contracts.permCrashDeadMod
  stalePermRowsRejected lb la rows = admitRewriteRound lb la rows

failing "Mismatch between"
  0 wrongTargetRewriteRejected :
    {0 hw1, hw2 : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw1 imports} ->
    {0 before : UIRModule} -> {0 outFns : List FnGraph} ->
    (0 lb : LinkedProof PhPostArrays imports before) ->
    (0 la : LinkedProof PhPostArrays imports (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)) ->
    (0 rows : RewriteRows hw2 before before.fns outFns) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays before
      (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)
  wrongTargetRewriteRejected lb la rows = admitRewriteRound lb la rows

failing "Mismatch between"
  0 rwSpineStaleFactsRejected :
    {0 hw : HwTarget} -> {0 f, g : FnGraph} ->
    (0 edit : Maybe (SpineEdit (SpineOptimize (plainAt Nothing hw Contracts.permCrashMod) (rewritePermissions Contracts.permPureMod) (constructorRows Contracts.permCrashMod.sums)) f)) ->
    (0 exact : g = Builtin.fst (dceAndCompact (rewritePermissions Contracts.permPureMod) (installOps f edit).graph)) ->
    RewriteRow hw Contracts.permCrashMod f g
  rwSpineStaleFactsRejected edit exact = rwSpine Refl Refl Refl edit exact

-- SpineMode closure controls (Q2/Q3): Projections, Switches, and stale-share edits cannot enter rwSpine.
failing "Mismatch between"
  0 projectionsEditRejectedByRwSpine :
    {0 hw : HwTarget} -> {0 source : UIRModule} -> {0 f, g : FnGraph} ->
    (0 edit : Maybe (SpineEdit (SpineProjections (constructorRows source.sums)) f)) ->
    (0 exact : g = Builtin.fst (dceAndCompact (rewritePermissions source) (installOps f edit).graph)) ->
    RewriteRow hw source f g
  projectionsEditRejectedByRwSpine edit exact = rwSpine Refl Refl Refl edit exact

failing "Mismatch between"
  0 switchesEditRejectedByRwSpine :
    {0 hw : HwTarget} -> {0 source : UIRModule} -> {0 f, g : FnGraph} ->
    (0 edit : Maybe (SpineEdit SpineSwitches f)) ->
    (0 exact : g = Builtin.fst (dceAndCompact (rewritePermissions source) (installOps f edit).graph)) ->
    RewriteRow hw source f g
  switchesEditRejectedByRwSpine edit exact = rwSpine Refl Refl Refl edit exact

failing "Mismatch between"
  0 staleShareSpineEditRejected :
    {0 hw : HwTarget} -> {0 f, g : FnGraph} ->
    (0 edit : Maybe (SpineEdit (SpineOptimize (plainAt Nothing hw Contracts.permCrashMod) (rewritePermissions Contracts.permPureMod) (constructorRows Contracts.permCrashMod.sums)) f)) ->
    (0 exact : g = Builtin.fst (dceAndCompact (rewritePermissions Contracts.permCrashMod) (installOps f edit).graph)) ->
    RewriteRow hw Contracts.permCrashMod f g
  staleShareSpineEditRejected edit exact = rwSpine Refl Refl Refl edit exact

-- Erasing the eager crash call turns OutCrashed into OutReturned 7.
0 permCrashEvalAt : (oracle : HostOracle) ->
                    runFnWith oracle 2 Contracts.permCrashMod.fns Contracts.permCaller
                              [mkVBits W64 Signed 9] UOp.Eval.emptyHeap
                      = OutCrashed CrashPremiseFalse (MkLoc "perm" 1 1)
                                   ({ traceRev := [EvCrash CrashPremiseFalse (MkLoc "perm" 1 1)] } UOp.Eval.emptyHeap)
permCrashEvalAt oracle with (sizeAccessible (the Nat 2))
  _ | Access rec with (rec 1 (LTESucc reflexive))
    _ | Access _ = Refl

0 permDeadEvalAt : (oracle : HostOracle) -> (j : Nat) ->
                   runFnWith oracle (S j) Contracts.permCrashDeadMod.fns Contracts.permCallerDead
                             [mkVBits W64 Signed 9] UOp.Eval.emptyHeap
                     = OutReturned (mkVBits W64 Signed 7) UOp.Eval.emptyHeap
permDeadEvalAt oracle j with (sizeAccessible (S j))
  _ | Access _ = Refl

export
0 permCrashVsDeadNotRunsEquiv :
  (oracle : HostOracle) ->
  RunsEquiv (\k => runFnWith oracle k Contracts.permCrashMod.fns Contracts.permCaller
                             [mkVBits W64 Signed 9] UOp.Eval.emptyHeap)
            (\k => runFnWith oracle k Contracts.permCrashDeadMod.fns Contracts.permCallerDead
                             [mkVBits W64 Signed 9] UOp.Eval.emptyHeap) ->
  Void
permCrashVsDeadNotRunsEquiv oracle =
  noMatchAt {b = mkVBits W64 Signed 7} {hb = UOp.Eval.emptyHeap}
    {oA = OutCrashed CrashPremiseFalse (MkLoc "perm" 1 1)
            ({ traceRev := [EvCrash CrashPremiseFalse (MkLoc "perm" 1 1)] } UOp.Eval.emptyHeap)}
    {finA = FinCrash}
    2 (permCrashEvalAt oracle) (permDeadEvalAt oracle) Refl
    (\_, Refl, FinRet, obs => absurd obs)

-- Runtime oracle confirming stale permissions from permPureMod would erase the
-- eager crash call, while fresh permissions from permCrashMod preserve it.
export
stalePermissionCheck : Bool
stalePermissionCheck =
  let pPure  = rewritePermissions permPureMod
      pCrash = rewritePermissions permCrashMod
      hasCall = any (\n => n.op == OpCall)
  in not (isMustKeepNode pPure permCallNode)
     && isMustKeepNode pCrash permCallNode
     && not (hasCall (Builtin.fst (dceAndCompact pPure permCaller)).nodes)
     && hasCall (Builtin.fst (dceAndCompact pCrash permCaller)).nodes

-- No bogus PhaseUpgrade constructor bridges PhPostArrays -> PhPostMemory.
failing "Mismatch between"
  noPhaseUpgradeToMemory : PhaseUpgrade PhPostArrays PhPostMemory
  noPhaseUpgradeToMemory = UpgradeRefl PhPostArrays

-- Runtime oracle for UIRQ 22 Section 4 semantic validation (no wire-format change).
export
section4Controls : Bool
section4Controls =
  let isMalformed4 : Either RequestError CheckedLayoutSection -> Bool
      isMalformed4 (Left (ErrMalformedRequestSection 4)) = True
      isMalformed4 _ = False
      cpu = concreteTargetCode (TgtMac MacM6)
      gpu = concreteTargetCode (TgtGpu (ProfMetal MetalM2))
      ptx = concreteTargetCode (TgtGpu (ProfPtx PtxSm86))
      wasm = concreteTargetCode TgtWasm64
      metalProfile = gpuProfileCode (ProfMetal MetalM2)
      ptxProfile = gpuProfileCode (ProfPtx PtxSm86)
  in isRight (parseLayoutSection [cpu, 1, 0, 0, 0])
     && all (isMalformed4 . parseLayoutSection) (the (List (List Bits8))
       [ [250, 1, 0, 0, 0]
       , [gpu, 1, 0, 0, 0]
       , [gpu, 99, 1, 0, 0, 0]
       , [cpu, 1, 0, 0, 99]
       , [cpu, 1, 0, 0, 0, 0xAB]
       , [cpu, 1, 0, 0, 7, cpu, 0, 99]
       , [gpu, metalProfile, 1, 0, 0, 7, gpu, 0, 2, metalProfile, 0, 3, 99]
       , [ptx, ptxProfile, 1, 0, 0, 7, ptx, 0, 2, ptxProfile, 0, 2]
       , [wasm, 1, 0, 0, 7, wasm, 0, 0] ])

-- Signature equality alone cannot install `fnReturnTwo` for `fnReturnArg`
failing "Mismatch between"
  sigOnlyReplaceRejected : BodyAction PhPostArrays (\_ => ()) Contracts.fnReturnArg
  sigOnlyReplaceRejected = replaceBody Contracts.fnReturnTwo Contracts.sameSigArgVsTwo

failing "Mismatch between"
  retainCannotSwapBody : BodyEdits PhPostArrays (\_ => ()) [Contracts.fnReturnArg] [Contracts.fnReturnTwo] []
  retainCannotSwapBody = retainEdit () emptyEdits

failing "Mismatch between"
  preserveCannotSwapBody : BodyAction PhPostArrays (\_ => ()) Contracts.fnReturnArg
  preserveCannotSwapBody = the (BodyAction PhPostArrays (\_ => ()) Contracts.fnReturnTwo) (preserveBody ())

-- Even bit-identical inputs differ in their erased authorization.
0 inspectionIsNotIssuance : (0 src : SourceGraph hw imports) ->
  PlanInput src.input src.product True src.origin Inspection =
  PlanInput src.input src.product src.intent.improve src.origin (FromSource src) -> Void
inspectionIsNotIssuance _ Refl impossible

-- Mismatched middle endpoints in `lawSeq` rejected
failing "Mismatch between"
  0 mismatchedLawSeqRejected :
    {0 ph : Phase} -> {0 fA, fB, fC : FnGraph} ->
    (0 l1 : BodyLaw ph fA fB) -> (0 l2 : BodyLaw ph fC fA) ->
    BodyLaw ph fA fA
  mismatchedLawSeqRejected l1 l2 = lawSeq l1 l2

-- Residual `OpMemoDelay` and `OpMemoForce` cannot pass `isMemoFreeOp`
failing "Mismatch between"
  memoDelayNotMemoFree : isMemoFreeOp OpMemoDelay = True
  memoDelayNotMemoFree = Refl

failing "Mismatch between"
  memoForceNotMemoFree : isMemoFreeOp OpMemoForce = True
  memoForceNotMemoFree = Refl
