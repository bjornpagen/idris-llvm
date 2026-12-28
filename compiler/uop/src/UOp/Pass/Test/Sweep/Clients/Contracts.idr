-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Test.Sweep.Clients.Contracts

import Data.DPair
import Data.List
import Data.Maybe
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Inline.Graph
import UOp.Pass.OptNotes
import UOp.Proofs.Eval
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

parameters {0 hw : HwTarget} {0 imports : RustRegistry} (src : Subject hw imports)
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
    0 inventedNoPulls : {0 mFake : UIRModule} -> allList (Data.Maybe.isNothing . Sweep.arrayWork) mFake.fns = True ->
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
    0 crossLayoutWrongSource : {0 srcOther : Subject hw imports} ->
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
  preLayoutToMemory : {0 m1, m2 : UIRModule} -> PhaseStep Nothing PhPostArrays PhPostMemory m1 m2
  preLayoutToMemory = Refl
failing "Mismatch between"
  backwardsPhase : {0 m1, m2 : UIRModule} -> PhaseStep Nothing PhPostArrays PhPostDefunc m1 m2
  backwardsPhase = Refl
failing "Can't solve constraint"
  wrongOwnershipSplit : (a : BlockArg) -> (0 isOwned : a.argMode = Owned) -> ParamEdit a [{ argMode := Unique } a]
  wrongOwnershipSplit a isOwned = BorrowArg a isOwned
failing "Mismatch between"
  swappedSubArgs : {0 b, af : FnGraph} -> {0 bs : List (UOpId, Ty)} -> {0 x, y : BlockArg} -> {0 u, v : UOpId} ->
                   ActualsMap b af bs [x, y] [x, y] (PlanCons (KeepArg x) (PlanCons (KeepArg y) PlanNil)) [u, v] [v, u]
  swappedSubArgs = MapKeep (MapKeep MapNil)
failing "Mismatch between"
  reusedCallNode : {0 ps : CalleePlans} -> {0 b, af : FnGraph} -> {0 n1, n2, m1 : UOpNode} -> {0 ct : CallTarget} ->
                   CallsAligned ps b af [(n1, ct), (n2, ct)] [(m1, ct)]
  reusedCallNode = CallsKept Refl Refl CallsNil
failing "Mismatch between"
  uncheckedDrop : {0 b, af : FnGraph} -> {0 bs : List (UOpId, Ty)} -> {0 a : BlockArg} -> {0 u : UOpId} ->
                  (0 sd : Either (a.argMode = Borrow) (isManagedTy a.argTy = False)) ->
                  ActualsMap b af bs [a] [] (PlanCons (DropArg a sd) PlanNil) [u] []
  uncheckedDrop _ = MapDrop () MapNil
failing "Mismatch between"
  movedEdit : {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 plain : List Nat} -> {0 f, g : FnGraph} ->
              Edit pl p plain g -> Edit pl p plain f
  movedEdit edit = edit

parameters {0 hw : HwTarget} {0 imports : RustRegistry} (0 src : Subject hw imports)
           (cfg : OptNotesConfig) (m : VerifiedModule PhPostArrays imports)
  sameWorldStartOk : (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m.mod) -> Taken m
  sameWorldStartOk prev = takeInput (enterStage (AtSimplify hw cfg) m prev m.linked) id

  failing "Pipeline.Begin is private"
    forgedBegin : (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m.mod) ->
                  Start src SimplifyAt (hw, cfg) m m.mod
    forgedBegin prev = Pipeline.Begin m prev m.linked
  failing "Mismatch between"
    startWrongSourceRejected : (0 other : Subject hw imports) -> Start src SimplifyAt (hw, cfg) m m.mod ->
                               Start other SimplifyAt (hw, cfg) m m.mod
    startWrongSourceRejected _ job = job
  failing "Mismatch between"
    startWrongBeforeRejected : (other : VerifiedModule PhPostArrays imports) ->
                               (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m.mod) ->
                               Start src SimplifyAt (hw, cfg) other other.mod
    startWrongBeforeRejected other prev = enterStage (AtSimplify hw cfg) other prev m.linked
  failing "Mismatch between"
    startWrongChipRejected : {0 chip : HwTarget} ->
                             (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m.mod) ->
                             Start src SimplifyAt (chip, cfg) m m.mod
    startWrongChipRejected prev = enterStage (AtSimplify chip cfg) m prev m.linked
  failing "Mismatch between"
    startWrongPhaseRejected : (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod m.mod) ->
                              Start src SimplifyAt (hw, cfg) m m.mod
    startWrongPhaseRejected prev = enterStage (AtSimplify hw cfg) m prev m.linked
  failing "linear name job"
    startDoubleConsumeRejected : (1 job : Start src SimplifyAt (hw, cfg) m m.mod) -> (Taken m, Taken m)
    startDoubleConsumeRejected job = (takeInput job id, takeInput job id)

parameters {0 hw : HwTarget} {0 imports : RustRegistry} (0 src : Subject hw imports)
           (cfg : OptNotesConfig) (protect : FnId -> Bool) (lay : LayoutTable) (plan : LayoutPlan lay)
           (0 exact : buildLayoutPlan lay = Right plan) {0 a : Type} (x : a)
           {0 input : UIRModule} (0 linked : LinkedProof PhPostArrays imports input)
  memoryPlanStartOk : (0 prev : Revision src Nothing (Just lay) PhPreDefunc PhPostArrays src.input.mod input) ->
                      Start src MemoryAt (cfg, protect, lay) x input
  memoryPlanStartOk prev = enterStage (AtMemory cfg protect lay plan exact) x prev linked

  failing "Mismatch between"
    startStaleLayoutRejected : (prior : LayoutTable) ->
                               (0 prev : Revision src Nothing (Just prior) PhPreDefunc PhPostArrays src.input.mod input) ->
                               Start src MemoryAt (cfg, protect, lay) x input
    startStaleLayoutRejected _ prev = enterStage (AtMemory cfg protect lay plan exact) x prev linked

failing "Mismatch between"
  startWrongRegistryRejected : {0 hw : HwTarget} -> {0 reg1, reg2 : RustRegistry} ->
                               (0 src : Subject hw reg1) ->
                               (m : UIRModule) ->
                               (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
                               (0 linked : LinkedProof PhPostArrays reg1 m) ->
                               Start src PromoteAt reg2 m m
  startWrongRegistryRejected _ m prev linked =
    enterStage (AtPromote reg2) m prev linked

failing "Closed is private"
  forgedClosed : let _ = Closed in ()
failing "Head is private"
  forgedHead : let _ = Head in ()
failing "PullStep is private"
  forgedPullStep : let _ = PullStep in ()
failing "RSeq is private"
  forgedRSeq : let _ = RSeq in ()
failing "RSemStep is private"
  forgedRSemStep : let _ = RSemStep in ()
failing "Still is private"
  forgedStill : let _ = Still in ()
failing "Chain is private"
  forgedChain : let _ = Chain in ()
failing "CrossLayout is private"
  forgedCrossLayout : let _ = CrossLayout in ()
failing "ModuleStep is private"
  forgedModuleStep : let _ = ModuleStep in ()
failing "GStep is private"
  forgedGStep : let _ = GStep in ()
failing "GChain is private"
  forgedGChain : let _ = GChain in ()
failing "CompleteArrays is private"
  forgedCompleteArrays : let _ = CompleteArrays in ()
failing "ClosedArrays is private"
  forgedClosedArrays : let _ = ClosedArrays in ()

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
