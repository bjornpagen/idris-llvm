-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compile-time adversarial controls for the sole Revision engine,
||| non-lossy formal-aware Group composition, and unified pull decision.
module UOp.Pass.SweepClients

import Control.WellFounded
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.Pass
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Proofs.Eval
import UOp.Proofs.Pass.Sweep
import UOp.Typed
import UOp.Types
import UOp.Value

%hide UOp.Arena.before
%hide UOp.Eval.place
%hide UOp.Eval.plain
%hide Data.List1.length
%hide Data.Vect.length
%default total

0 emptyRel : AddrRel
emptyRel = MkAddrRel (\_, _ => Void)

0 noEmptyObj : {0 k : Kind} -> {0 a : Addr k} -> {0 s : State k} -> stateAt a UOp.Eval.emptyHeap = Right s -> Void
noEmptyObj eq = case eq of {}

0 emptyEq : HeapEquiv SweepClients.emptyRel UOp.Eval.emptyHeap UOp.Eval.emptyHeap
emptyEq = MkHeapEquiv (\v, _ => void v) (\v, _ => void v) Nil2 Refl Refl
                      (\v => void v) (\eq, _ => void (noEmptyObj eq)) (\eq, _ => void (noEmptyObj eq))

-- HQ 06:12 falsifier 1: constant True cannot be equated to False under any AddrRel.
0 boolDisjoint : {0 bij : AddrRel} -> ObsVal bij (TBool ** VBool True) (TBool ** VBool False) -> Void
boolDisjoint (ObsScalar _ eq) = absurd eq

-- HQ 06:12 falsifier 2: equal live/frame counts & traces with different cell payloads.
0 sameCountDiffContent :
  let hT = MkHeap 2 [(1, (Cells ** Live 0 (Cell (MkCtorTag 0 0) [Whole (TBool ** VBool True)])))] [] [] [] 1 0 []
      hF = MkHeap 2 [(1, (Cells ** Live 0 (Cell (MkCtorTag 0 0) [Whole (TBool ** VBool False)])))] [] [] [] 1 0 []
      v = (TSum 0 ** VCell (At 1))
  in (bij : AddrRel ** (HeapEquiv bij hT hF, ObsVal bij v v)) -> Void
sameCountDiffContent (bij ** (heq, ObsCell r)) with (heq.objsOk r)
  _ | (Live 0 (Cell _ [Whole (TBool ** VBool True)]) ** Live 0 (Cell _ [Whole (TBool ** VBool False)]) **
       (Refl, Refl, OStLive (OCCell (Cons2 (OFWhole (ObsScalar _ eq)) Nil2)))) = absurd eq

-- HQ 06:12 falsifier 3: a machine fault cannot be hidden by exhaustion at step 0.
0 faultHiddenByExhaustion :
  let silentDiv : Nat -> EvalOutcome; silentDiv _ = OutFault FaultOutOfFuel emptyHeap
      faultAt2 : Nat -> EvalOutcome
      faultAt2 (S (S _)) = OutFault FaultLinearDup emptyHeap
      faultAt2 _ = OutFault FaultOutOfFuel emptyHeap
  in RunsEquiv silentDiv faultAt2 -> Void
faultHiddenByExhaustion (safe, _, _, _, _) = snd (safe 2)

-- HQ 06:12 positive control: extra silent jump is admitted across different step counts.
0 admitSilentJump :
  let fast : Nat -> EvalOutcome
      fast Z = OutFault FaultOutOfFuel emptyHeap; fast (S _) = OutReturned (TBool ** VBool True) emptyHeap
      jumped : Nat -> EvalOutcome
      jumped Z = OutFault FaultOutOfFuel emptyHeap; jumped (S Z) = OutFault FaultOutOfFuel emptyHeap
      jumped (S (S _)) = OutReturned (TBool ** VBool True) emptyHeap
  in RunsEquiv fast jumped
admitSilentJump =
  ( \k => case k of Z => ((), ()); S Z => ((), ()); S (S _) => ((), ())
  , \k1, f1 => case k1 of Z => case f1 of {}; S _ => case f1 of FinRet => (2 ** FinRet ** (emptyRel ** (emptyEq, ObsScalar Refl Refl, Refl, Refl)))
  , \k2, f2 => case k2 of Z => case f2 of {}; S Z => case f2 of {}; S (S _) => case f2 of FinRet => (1 ** FinRet ** (emptyRel ** (emptyEq, ObsScalar Refl Refl, Refl, Refl)))
  , \k1 => case k1 of Z => (0 ** obsTracePrefixRefl UOp.Eval.emptyHeap Refl Refl); S _ => (1 ** obsTracePrefixRefl UOp.Eval.emptyHeap Refl Refl)
  , \k2 => case k2 of Z => (0 ** obsTracePrefixRefl UOp.Eval.emptyHeap Refl Refl); S Z => (0 ** obsTracePrefixRefl UOp.Eval.emptyHeap Refl Refl); S (S _) => (1 ** obsTracePrefixRefl UOp.Eval.emptyHeap Refl Refl) )

parameters {0 hw : HwTarget} {0 imports : RustRegistry} (src : SourceGraph hw imports)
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
  failing
    inventedStill : {0 mFake : UIRModule} -> Revision src Nothing Nothing PhPostArrays PhPostArrays mFake mFake
    inventedStill = unchanged
  failing
    inventedNoPulls : {0 mFake : UIRModule} -> allList (Data.Maybe.isNothing . Sweep.arrayWork) mFake.fns = True ->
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
    0 crossLayoutWrongSource : {0 srcOther : SourceGraph hw imports} ->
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

failing "Pipeline.Begin is private"
  forgedBegin : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : SourceGraph hw imports) ->
                (cfg : OptNotesConfig) -> (m : VerifiedModule PhPostArrays imports) ->
                (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m.mod) ->
                (0 linked : LinkedProof PhPostArrays imports m.mod) ->
                Start src SimplifyAt (hw, cfg) m m.mod
  forgedBegin src cfg m prev linked = Pipeline.Begin m prev linked

-- HQ 16:02 UTC Stage-entry `Start` positive & negative controls
sameWorldStartOk : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : SourceGraph hw imports) ->
                   (cfg : OptNotesConfig) -> (m : VerifiedModule PhPostArrays imports) ->
                   (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m.mod) ->
                   (0 linked : LinkedProof PhPostArrays imports m.mod) ->
                   Taken m
sameWorldStartOk src cfg m prev linked =
  takeInput (enterStage (AtSimplify hw cfg) m prev linked) id

memoryPlanStartOk : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : SourceGraph hw imports) ->
                    (cfg : OptNotesConfig) -> (protect : FnId -> Bool) ->
                    (lay : LayoutTable) -> (plan : LayoutPlan lay) ->
                    (0 exact : buildLayoutPlan lay = Right plan) ->
                    (x : a) -> {0 before : UIRModule} ->
                    (0 prev : Revision src Nothing (Just lay) PhPreDefunc PhPostArrays src.input.mod before) ->
                    (0 linked : LinkedProof PhPostArrays imports before) ->
                    Start src MemoryAt (cfg, protect, lay) x before
memoryPlanStartOk src cfg protect lay plan exact x prev linked =
  enterStage (AtMemory cfg protect lay plan exact) x prev linked

failing "Mismatch between"
  startWrongSourceRejected : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                             (0 srcA, srcB : SourceGraph hw imports) ->
                             (cfg : OptNotesConfig) -> (m : VerifiedModule PhPostArrays imports) ->
                             Start srcA SimplifyAt (hw, cfg) m m.mod ->
                             Start srcB SimplifyAt (hw, cfg) m m.mod
  startWrongSourceRejected _ _ _ _ job = job

failing "Mismatch between"
  startWrongBeforeRejected : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                             (0 src : SourceGraph hw imports) ->
                             (cfg : OptNotesConfig) -> (m1, m2 : VerifiedModule PhPostArrays imports) ->
                             (0 prev1 : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m1.mod) ->
                             (0 linked1 : LinkedProof PhPostArrays imports m1.mod) ->
                             Start src SimplifyAt (hw, cfg) m2 m2.mod
  startWrongBeforeRejected _ cfg _ m2 prev1 linked1 =
    enterStage (AtSimplify hw cfg) m2 prev1 linked1

failing "Mismatch between"
  startWrongChipRejected : {0 hw1, hw2 : HwTarget} -> {0 imports : RustRegistry} ->
                           (0 src : SourceGraph hw1 imports) ->
                           (cfg : OptNotesConfig) -> (m : VerifiedModule PhPostArrays imports) ->
                           (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m.mod) ->
                           (0 linked : LinkedProof PhPostArrays imports m.mod) ->
                           Start src SimplifyAt (hw2, cfg) m m.mod
  startWrongChipRejected _ cfg m prev linked =
    enterStage (AtSimplify hw2 cfg) m prev linked

failing "Mismatch between"
  startStaleLayoutRejected : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                             (0 src : SourceGraph hw imports) ->
                             (cfg : OptNotesConfig) -> (protect : FnId -> Bool) ->
                             (layA, layB : LayoutTable) -> (planB : LayoutPlan layB) ->
                             (0 exactB : buildLayoutPlan layB = Right planB) ->
                             (x : a) -> {0 before : UIRModule} ->
                             (0 prevA : Revision src Nothing (Just layA) PhPreDefunc PhPostArrays src.input.mod before) ->
                             (0 linked : LinkedProof PhPostArrays imports before) ->
                             Start src MemoryAt (cfg, protect, layB) x before
  startStaleLayoutRejected _ cfg protect _ layB planB exactB x prevA linked =
    enterStage (AtMemory cfg protect layB planB exactB) x prevA linked

failing "Mismatch between"
  startWrongPhaseRejected : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                            (0 src : SourceGraph hw imports) ->
                            (cfg : OptNotesConfig) -> (m : VerifiedModule PhPostArrays imports) ->
                            (0 prevDefunc : Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod m.mod) ->
                            (0 linked : LinkedProof PhPostArrays imports m.mod) ->
                            Start src SimplifyAt (hw, cfg) m m.mod
  startWrongPhaseRejected _ cfg m prevDefunc linked =
    enterStage (AtSimplify hw cfg) m prevDefunc linked

failing "Mismatch between"
  startWrongRegistryRejected : {0 hw : HwTarget} -> {0 reg1, reg2 : RustRegistry} ->
                               (0 src : SourceGraph hw reg1) ->
                               (m : UIRModule) ->
                               (0 prev : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
                               (0 linked : LinkedProof PhPostArrays reg1 m) ->
                               Start src PromoteAt reg2 m m
  startWrongRegistryRejected _ m prev linked =
    enterStage (AtPromote reg2) m prev linked

failing
  startDoubleConsumeRejected : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                               (0 src : SourceGraph hw imports) ->
                               (cfg : OptNotesConfig) -> (m : VerifiedModule PhPostArrays imports) ->
                               (1 job : Start src SimplifyAt (hw, cfg) m m.mod) ->
                               (Taken m, Taken m)
  startDoubleConsumeRejected _ _ _ job = (takeInput job id, takeInput job id)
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

-- ---------------------------------------------------------------------------
-- HQ 07:02 UTC: REAL non-lossy Group composition controls via localRule / chainRule / ruleGroup
-- (ZERO hypotheses about the resulting survivor or erased list!)
-- ---------------------------------------------------------------------------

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

public export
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

0 split7ToErasedAndFormal :
  {0 plain : List Nat} ->
  (0 law1 : {0 imports : RustRegistry} -> (0 m : LinkedMod PhPostArrays imports plain) ->
            (0 lAfter : LinkedProof PhPostArrays imports (replaceInMod SweepClients.sf2 m.mod)) ->
            FnModLaw m (MkLinkedMod {plain} (replaceInMod SweepClients.sf2 m.mod) lAfter) SweepClients.sf1 SweepClients.sf2) ->
  (0 law2 : {0 imports : RustRegistry} -> (0 m : LinkedMod PhPostArrays imports plain) ->
            (0 lAfter : LinkedProof PhPostArrays imports (replaceInMod SweepClients.sf3 m.mod)) ->
            FnModLaw m (MkLinkedMod {plain} (replaceInMod SweepClients.sf3 m.mod) lAfter) SweepClients.sf2 SweepClients.sf3) ->
  let r1 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = SweepClients.sf1} {after = SweepClients.sf2}
             PreLogical (the (graphSignature SweepClients.sf2 = graphSignature SweepClients.sf1) Refl) Refl
             (\w, _ => if w == SweepClients.u7Id
                         then Survives (MkDefSite SweepClients.u9Id (InNode (clientConst64 SweepClients.u9Id SweepClients.rTargetId 9) Here Refl))
                              ::: [Survives (MkDefSite SweepClients.u10Id (InNode (clientConst64 SweepClients.u10Id SweepClients.rTargetId 10) (There Here) Refl))]
                         else singleton (Erased EraseDeadPure))
             [] law1
      r2 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = SweepClients.sf2} {after = SweepClients.sf3}
             PreLogical (the (graphSignature SweepClients.sf3 = graphSignature SweepClients.sf2) Refl) Refl
             (\w, _ => if w == SweepClients.u9Id
                         then singleton (Erased EraseDeadPure)
                         else singleton (Survives (MkDefSite SweepClients.u11Id (InFormal SweepClients.rtNode Here (MkBlockArg SweepClients.u11Id SweepClients.clientI64 Borrow) Here Refl))))
             [] law2
  in resolveEndpoints (ruleGroup (chainRule r1 r2)) SweepClients.u7Id (InNode (clientConst64 SweepClients.u7Id SweepClients.rTargetId 7) Here Refl) =
       Lost EraseDeadPure ::: [KeptFormal SweepClients.rTargetId SweepClients.u11Id]
split7ToErasedAndFormal _ _ = Refl

0 split7ReversedOrder :
  {0 plain : List Nat} ->
  (0 law1 : {0 imports : RustRegistry} -> (0 m : LinkedMod PhPostArrays imports plain) ->
            (0 lAfter : LinkedProof PhPostArrays imports (replaceInMod SweepClients.sf2 m.mod)) ->
            FnModLaw m (MkLinkedMod {plain} (replaceInMod SweepClients.sf2 m.mod) lAfter) SweepClients.sf1 SweepClients.sf2) ->
  (0 law2 : {0 imports : RustRegistry} -> (0 m : LinkedMod PhPostArrays imports plain) ->
            (0 lAfter : LinkedProof PhPostArrays imports (replaceInMod SweepClients.sf3 m.mod)) ->
            FnModLaw m (MkLinkedMod {plain} (replaceInMod SweepClients.sf3 m.mod) lAfter) SweepClients.sf2 SweepClients.sf3) ->
  let r1 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = SweepClients.sf1} {after = SweepClients.sf2}
             PreLogical (the (graphSignature SweepClients.sf2 = graphSignature SweepClients.sf1) Refl) Refl
             (\w, _ => if w == SweepClients.u7Id
                         then Survives (MkDefSite SweepClients.u10Id (InNode (clientConst64 SweepClients.u10Id SweepClients.rTargetId 10) (There Here) Refl))
                              ::: [Survives (MkDefSite SweepClients.u9Id (InNode (clientConst64 SweepClients.u9Id SweepClients.rTargetId 9) Here Refl))]
                         else singleton (Erased EraseDeadPure))
             [] law1
      r2 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = SweepClients.sf2} {after = SweepClients.sf3}
             PreLogical (the (graphSignature SweepClients.sf3 = graphSignature SweepClients.sf2) Refl) Refl
             (\w, _ => if w == SweepClients.u9Id
                         then singleton (Erased EraseDeadPure)
                         else singleton (Survives (MkDefSite SweepClients.u11Id (InFormal SweepClients.rtNode Here (MkBlockArg SweepClients.u11Id SweepClients.clientI64 Borrow) Here Refl))))
             [] law2
  in resolveEndpoints (ruleGroup (chainRule r1 r2)) SweepClients.u7Id (InNode (clientConst64 SweepClients.u7Id SweepClients.rTargetId 7) Here Refl) =
       KeptFormal SweepClients.rTargetId SweepClients.u11Id ::: [Lost EraseDeadPure]
split7ReversedOrder _ _ = Refl

0 split7BothErasedDistinct :
  {0 plain : List Nat} ->
  (0 law1 : {0 imports : RustRegistry} -> (0 m : LinkedMod PhPostArrays imports plain) ->
            (0 lAfter : LinkedProof PhPostArrays imports (replaceInMod SweepClients.sf2 m.mod)) ->
            FnModLaw m (MkLinkedMod {plain} (replaceInMod SweepClients.sf2 m.mod) lAfter) SweepClients.sf1 SweepClients.sf2) ->
  (0 law2 : {0 imports : RustRegistry} -> (0 m : LinkedMod PhPostArrays imports plain) ->
            (0 lAfter : LinkedProof PhPostArrays imports (replaceInMod SweepClients.sf3 m.mod)) ->
            FnModLaw m (MkLinkedMod {plain} (replaceInMod SweepClients.sf3 m.mod) lAfter) SweepClients.sf2 SweepClients.sf3) ->
  let r1 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = SweepClients.sf1} {after = SweepClients.sf2}
             PreLogical (the (graphSignature SweepClients.sf2 = graphSignature SweepClients.sf1) Refl) Refl
             (\w, _ => if w == SweepClients.u7Id
                         then Survives (MkDefSite SweepClients.u9Id (InNode (clientConst64 SweepClients.u9Id SweepClients.rTargetId 9) Here Refl))
                              ::: [Survives (MkDefSite SweepClients.u10Id (InNode (clientConst64 SweepClients.u10Id SweepClients.rTargetId 10) (There Here) Refl))]
                         else singleton (Erased EraseDeadPure))
             [] law1
      r2 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = SweepClients.sf2} {after = SweepClients.sf3}
             PreLogical (the (graphSignature SweepClients.sf3 = graphSignature SweepClients.sf2) Refl) Refl
             (\w, _ => if w == SweepClients.u9Id
                         then singleton (Erased EraseProjectedCon)
                         else singleton (Erased EraseFoldedProj))
             [] law2
  in resolveEndpoints (ruleGroup (chainRule r1 r2)) SweepClients.u7Id (InNode (clientConst64 SweepClients.u7Id SweepClients.rTargetId 7) Here Refl) =
       Lost EraseProjectedCon ::: [Lost EraseFoldedProj]
split7BothErasedDistinct _ _ = Refl

0 introSplitLater :
  {0 plain : List Nat} ->
  (0 law1 : {0 imports : RustRegistry} -> (0 m : LinkedMod PhPostArrays imports plain) ->
            (0 lAfter : LinkedProof PhPostArrays imports (replaceInMod SweepClients.sf2 m.mod)) ->
            FnModLaw m (MkLinkedMod {plain} (replaceInMod SweepClients.sf2 m.mod) lAfter) SweepClients.sf1 SweepClients.sf2) ->
  (0 law2 : {0 imports : RustRegistry} -> (0 m : LinkedMod PhPostArrays imports plain) ->
            (0 lAfter : LinkedProof PhPostArrays imports (replaceInMod SweepClients.sf3 m.mod)) ->
            FnModLaw m (MkLinkedMod {plain} (replaceInMod SweepClients.sf3 m.mod) lAfter) SweepClients.sf2 SweepClients.sf3) ->
  let r1 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = SweepClients.sf1} {after = SweepClients.sf2}
             PreLogical (the (graphSignature SweepClients.sf2 = graphSignature SweepClients.sf1) Refl) Refl
             (\_, _ => singleton (Erased EraseDeadPure))
             [(MkDefSite SweepClients.u20Id (InNode (clientConst64 SweepClients.u20Id SweepClients.rTargetId 20) (There (There Here)) Refl), IntroWorker)] law1
      r2 = localRule {place = Nothing} {p = PhPostArrays} {plain} {before = SweepClients.sf2} {after = SweepClients.sf3}
             PreLogical (the (graphSignature SweepClients.sf3 = graphSignature SweepClients.sf2) Refl) Refl
             (\w, _ => if w == SweepClients.u20Id
                         then Survives (MkDefSite SweepClients.u21Id (InNode (clientConst64 SweepClients.u21Id SweepClients.rTargetId 21) Here Refl))
                              ::: [Erased EraseLoweredOp]
                         else singleton (Erased EraseDeadPure))
             [] law2
  in resolveIntroEndpoints (ruleGroup (chainRule r1 r2)) =
       [(KeptNode SweepClients.u21Id ::: [Lost EraseLoweredOp], IntroWorker)]
introSplitLater _ _ = Refl

0 wrongRegionFormalRejected :
  Elem (MkBlockArg SweepClients.u11Id SweepClients.clientI64 Borrow) SweepClients.roNode.args -> Void
wrongRegionFormalRejected el = case el of {}

0 headProductionFate :
  {0 x, y, u, v, t : UOpId} -> {0 r : RegionId} -> {0 a, b : OwnershipMode} ->
  {0 fn : FnId} -> {0 nm : String} -> {0 sid, cid : Nat} ->
  ( map Sweep.siteEndpoint (headFate {fn} {fnm = nm} {args = [MkBlockArg x TBool a, MkBlockArg y TBool b]}
                                     {con = allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)}
                                     {field = allocatedNode v TBool r [u] (InstField sid cid 0)}
                                     {ret = allocatedNode t TUnit r [v] InstReturn}
                                     {x} {u} {v} {t} {r}
                                     x (InFormal (MkRegionNode r Nothing RgnFnBody [MkBlockArg x TBool a, MkBlockArg y TBool b] [] [u, v] t) Here (MkBlockArg x TBool a) Here Refl)) = singleton (KeptFormal r x)
  , map Sweep.siteEndpoint (headFate {fn} {fnm = nm} {args = [MkBlockArg x TBool a, MkBlockArg y TBool b]}
                                     {con = allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)}
                                     {field = allocatedNode v TBool r [u] (InstField sid cid 0)}
                                     {ret = allocatedNode t TUnit r [v] InstReturn}
                                     {x} {u} {v} {t} {r}
                                     u (InNode (allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)) Here Refl)) = singleton (Lost EraseProjectedCon)
  , map Sweep.siteEndpoint (headFate {fn} {fnm = nm} {args = [MkBlockArg x TBool a, MkBlockArg y TBool b]}
                                     {con = allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)}
                                     {field = allocatedNode v TBool r [u] (InstField sid cid 0)}
                                     {ret = allocatedNode t TUnit r [v] InstReturn}
                                     {x} {u} {v} {t} {r}
                                     v (InNode (allocatedNode v TBool r [u] (InstField sid cid 0)) (There Here) Refl)) = singleton (Lost EraseFoldedProj)
  , map Sweep.siteEndpoint (headFate {fn} {fnm = nm} {args = [MkBlockArg x TBool a, MkBlockArg y TBool b]}
                                     {con = allocatedNode u (TSum sid) r [x, y] (InstCon sid cid FreshCell)}
                                     {field = allocatedNode v TBool r [u] (InstField sid cid 0)}
                                     {ret = allocatedNode t TUnit r [v] InstReturn}
                                     {x} {u} {v} {t} {r}
                                     t (InNode (allocatedNode t TUnit r [v] InstReturn) (There (There Here)) Refl)) = singleton (KeptNode t) )
headProductionFate = (Refl, Refl, Refl, Refl)

-- ---------------------------------------------------------------------------
-- HQ 06:53 UTC: Unified pull decision & live-intermediate chainEdit controls
-- ---------------------------------------------------------------------------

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
      [_, _, bldNd, _] = SweepClients.missingBodyGraph.nodes
  in classifyPull SweepClients.missingBodyGraph bldNd = PullMalformed (ErrMissingBuildBody pBuild rMissing)
missingBodyIsMalformed = Refl

0 missingBodyNotResidual :
  let [_, _, bldNd, _] = SweepClients.missingBodyGraph.nodes
  in (why : ArrayResidualReason ** classifyPull SweepClients.missingBodyGraph bldNd = MustKeepPull why) -> Void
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
  let [_, _, _, bldNd, _] = SweepClients.nonEmptyBodyGraph.nodes
  in classifyPull SweepClients.nonEmptyBodyGraph bldNd = MustKeepPull ResidualNonEmptyBody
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
  let [_, _, _, _, bldNd, _] = SweepClients.managedFreshGraph.nodes
  in classifyPull SweepClients.managedFreshGraph bldNd = MustKeepPull ResidualManagedNonImmortal
managedFreshResidual = Refl

exGraph : FnGraph
exGraph =
  let ([pArr, pIdx, pVal, pEx, _, _, _, _], [rRoot, _, _, _], fn) = clientIds8
      exNd = allocatedNode pEx clientI64 rRoot [pArr, pIdx, pVal] (InstExchange ScopeDevice CacheDefault)
      rootR = MkRegionNode rRoot Nothing RgnFnBody [] [] [pEx] pEx
  in MkFnGraph fn "exchange" clientI64 rRoot [exNd] [rootR]

public export
exNodeId : UOpId
exNodeId = let ([_, _, _, pEx, _, _, _, _], _, _) = clientIds8 in pEx

0 exchangeOmittedRejected : FnArrayComplete SweepClients.exGraph [] -> Void
exchangeOmittedRejected (_, (here :: _)) = absurd (here Refl)

0 exchangeAccountedOk : FnArrayComplete SweepClients.exGraph [SweepClients.exNodeId]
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
  wrongMiddleChain : {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 plain : List Nat} ->
                     {0 f, g1, g2, h : FnGraph} -> {0 d1 : Group f g1} -> {0 d2 : Group g2 h} ->
                     Rule pl p plain f g1 d1 -> Rule pl p plain g2 h d2 ->
                     Rule pl p plain f h (composeGroup d1 d2)
  wrongMiddleChain r1 r2 = chainRule r1 r2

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
    (0 law : {0 imports : RustRegistry} -> (0 m : LinkedMod p imports plain) ->
             (0 lAfter : LinkedProof p imports (replaceInMod a m.mod)) ->
             FnModLaw m (MkLinkedMod {plain} (replaceInMod a m.mod) lAfter) b a) ->
    Edit (Just lay) p plain b
  forgedPhysicalWithLogicalPre a sig sameName fate law =
    applyLocal a PreLogical sig sameName fate [] law

-- ---------------------------------------------------------------------------
-- HQ-EVAL-491 (A1) client controls: live runsDelay/runsRefl, addrAlive, mixed module
-- ---------------------------------------------------------------------------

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

0 absentViewNotAlive : addrAlive {k = Arrays SweepClients.clientI64} (At 99) UOp.Eval.emptyHeap = True -> Void
absentViewNotAlive eq = case eq of {}

0 absentViewInvalid :
  validVal False [] [] UOp.Eval.emptyHeap (TArray 1 SweepClients.clientI64 ** VView (At 99) 0 [(4, 1)]) = True -> Void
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
  map Builtin.fst (evalRegionWith oracle 3 acc [SweepClients.mixedPureFn, SweepClients.mixedExtFn] SweepClients.mixedPureFn SweepClients.mixedPureFn.root [] (MkScope [] []) UOp.Eval.emptyHeap) =
    map Builtin.fst (evalRegionWith oracle 3 acc [SweepClients.mixedPureJumped, SweepClients.mixedExtFn] SweepClients.mixedPureJumped SweepClients.mixedPureJumped.root [] (MkScope [] []) UOp.Eval.emptyHeap)
mixedModulePureVsJumped _ (Access rec) with (rec 2 (LTESucc (LTESucc (LTESucc LTEZero))))
  _ | Access rec2 with (rec2 1 (LTESucc (LTESucc LTEZero)))
    _ | Access _ = Refl

0 releaseCycleIsFault : NoMachineFault (OutFault FaultReleaseCycle emptyHeap) -> Void
releaseCycleIsFault bad = bad

0 demandCycleIsFault : {0 u : UOpId} -> NoMachineFault (OutFault (FaultDemandCycle u) emptyHeap) -> Void
demandCycleIsFault bad = bad

failing
  forgedCompleteArraysMissingProof :
    {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (src : SourceGraph hw imports) ->
    {0 b, a : UIRModule} -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc b a ->
    Revision src Nothing Nothing PhPostDefunc PhPostArrays b a
  forgedCompleteArraysMissingProof src prev = completeArrays prev

failing
  forgedLocalNoLaw :
    {0 pl : Maybe LayoutTable} -> {0 p : Phase} -> {0 plain : List Nat} -> {0 b, a : FnGraph} ->
    (0 pre : LocalPre pl) -> (0 sig : graphSignature a = graphSignature b) ->
    (0 sameName : a.fnName = b.fnName) ->
    (0 fate : (u : UOpId) -> DefIn b u -> FateOut a) ->
    Edit pl p plain b
  forgedLocalNoLaw pre sig sameName fate = applyLocal a pre sig sameName fate []

-- ---------------------------------------------------------------------------
-- HQ 16:09 UTC P0: Sealed StaticPromote promotion law controls
-- ---------------------------------------------------------------------------

public export
promoAllowed : NatMap ()
promoAllowed = nmInsert 0 () NLeaf

public export
promoSums : List (Nat, List (List Ty))
promoSums = [(0, [[clientI64], [clientI64, TSum 0]])]

public export
promoC1, promoC2, promoInF, promoInS, promoOutF, promoOutS, promoRet : UOpNode
promoC1   = clientConst64 u7Id rTargetId 10
promoC2   = clientConst64 u20Id rTargetId 20
promoInF  = (mkStmtNode u9Id (TSum 0) rTargetId [u7Id] (InstCon 0 0 FreshCell)).node
promoInS  = (mkStmtNode u9Id (TSum 0) rTargetId [u7Id] (InstCon 0 0 StaticCell)).node
promoOutF = (mkStmtNode u10Id (TSum 0) rTargetId [u20Id, u9Id] (InstCon 0 1 FreshCell)).node
promoOutS = (mkStmtNode u10Id (TSum 0) rTargetId [u20Id, u9Id] (InstCon 0 1 StaticCell)).node
promoRet  = (mkTermNode u21Id rTargetId [u10Id] InstReturn).node

public export
promoRgn : RegionNode
promoRgn = MkRegionNode rTargetId Nothing RgnFnBody [] [] [u7Id, u20Id, u9Id, u10Id] u21Id

public export
promoNestedFn, promoNestedAfter : FnGraph
promoNestedFn    = MkFnGraph splitFnId "promo_nested" (TSum 0) rTargetId [promoC1, promoC2, promoInF, promoOutF, promoRet] [promoRgn]
promoNestedAfter = MkFnGraph splitFnId "promo_nested" (TSum 0) rTargetId [promoC1, promoC2, promoInS, promoOutS, promoRet] [promoRgn]

public export
promoNestedMod, promoNestedAfterMod : UIRModule
promoNestedMod      = MkUIRModule (splitFnId ::: []) (widen emptyBound splitFnId) promoSums [] [promoNestedFn]
promoNestedAfterMod = MkUIRModule (splitFnId ::: []) (widen emptyBound splitFnId) promoSums [] [promoNestedAfter]

0 promoNestedSumsOk : ClosedPromoSums SweepClients.promoNestedMod SweepClients.promoAllowed
promoNestedSumsOk =
  MkClosedPromoSums
    [([[clientI64], [clientI64, TSum 0]] ** [0] ** (Here, Refl, [Refl]))]
    [\_ => [[]]]

0 promoNestedOrderOk : ClosedPromoOrder SweepClients.promoAllowed SweepClients.promoNestedFn [] [SweepClients.u9Id, SweepClients.u10Id]
promoNestedOrderOk =
  PromoOrderCons (\el => absurd el) promoInF (There (There Here)) Refl 0 0 Refl Refl
    [DepImmortal promoC1 Here Refl Refl]
    (PromoOrderCons (\case Here impossible) promoOutF (There (There (There Here))) Refl 0 1 Refl Refl
      [DepImmortal promoC2 (There Here) Refl Refl, DepEarlier Here]
      PromoOrderNil)

0 promoNestedNodesRel :
  All2 (NodePromoRel SweepClients.promoAllowed (promotedMapOf [SweepClients.u9Id, SweepClients.u10Id]))
       SweepClients.promoNestedFn.nodes SweepClients.promoNestedAfter.nodes
promoNestedNodesRel =
  Cons2 (PromoUnchanged Refl)
    (Cons2 (PromoUnchanged Refl)
      (Cons2 (PromoFreshToStatic 0 0 Refl Refl Refl Refl)
        (Cons2 (PromoFreshToStatic 0 1 Refl Refl Refl Refl)
          (Cons2 (PromoUnchanged Refl) Nil2))))

-- Real execution of promoteFnFromOrder + checkLinked on the exact output
-- (no universal LinkedProof assumption; fails with Left if certifier or linkage fails).
export
promoNestedCertRun :
  {0 hw : HwTarget} -> (imports : RustRegistry) -> (0 src : SourceGraph hw imports) ->
  Either String (Subset UIRModule (\out => Revision src Nothing Nothing PhPostArrays PhPostArrays SweepClients.promoNestedMod out))
promoNestedCertRun imports src = do
  lBefore <- mapFst show (checkLinked PhPostArrays imports SweepClients.promoNestedMod)
  Element after prf <- promoteFnFromOrder SweepClients.promoAllowed SweepClients.promoNestedFn [SweepClients.u9Id, SweepClients.u10Id]
  if after.nodes == SweepClients.promoNestedAfter.nodes
    then do
      lAfter <- mapFst show (checkLinked PhPostArrays imports (MkUIRModule SweepClients.promoNestedMod.roots SweepClients.promoNestedMod.nextFn SweepClients.promoSums [] [after]))
      Right (Element (MkUIRModule SweepClients.promoNestedMod.roots SweepClients.promoNestedMod.nextFn SweepClients.promoSums [] [after])
                     (promoteStaticRevision {allowed = SweepClients.promoAllowed} lBefore lAfter Refl Refl Refl Refl promoNestedSumsOk (Cons2 prf Nil2)))
    else Left "promoted nodes did not match expected promoNestedAfter"

-- Negative #0a: wrong order (`u10Id` before its dependency `u9Id`) rejected
0 promoWrongOrderRejected :
  ClosedPromoOrder SweepClients.promoAllowed SweepClients.promoNestedFn [] [SweepClients.u10Id, SweepClients.u9Id] -> Void
promoWrongOrderRejected (PromoOrderCons _ _ Here idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepEarlier el] _) = absurd el
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ Here idEq _] _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There Here) idEq _] _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There (There Here)) _ imm] _) = absurd imm
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There (There (There Here))) _ imm] _) = absurd imm
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There (There (There (There Here)))) _ imm] _) = absurd imm
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) Refl _ _ _ _ [_, DepImmortal _ (There (There (There (There (There p))))) _ _] _) = absurd p
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There (There Here)))) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoWrongOrderRejected (PromoOrderCons _ _ (There (There (There (There (There p))))) _ _ _ _ _ _ _) = absurd p

-- HQ 16:44 UTC: Low-12-bit bucket-collision controls (IDs 0 and 4096 in the same function)
public export
promoId0, promoIdLit, promoIdRet, promoId4096 : UOpId
promoId0    = idAt 0
promoIdLit  = idAt 1
promoIdRet  = idAt 2
promoId4096 = idAt 4096

public export
promoCollideLit, promoCollideInF, promoCollideInS, promoCollideOutF, promoCollideOutS, promoCollideRet : UOpNode
promoCollideLit  = clientConst64 promoIdLit rTargetId 10
promoCollideInF  = (mkStmtNode promoId0 (TSum 0) rTargetId [promoIdLit] (InstCon 0 0 FreshCell)).node
promoCollideInS  = (mkStmtNode promoId0 (TSum 0) rTargetId [promoIdLit] (InstCon 0 0 StaticCell)).node
promoCollideOutF = (mkStmtNode promoId4096 (TSum 0) rTargetId [promoIdLit, promoId0] (InstCon 0 1 FreshCell)).node
promoCollideOutS = (mkStmtNode promoId4096 (TSum 0) rTargetId [promoIdLit, promoId0] (InstCon 0 1 StaticCell)).node
promoCollideRet  = (mkTermNode promoIdRet rTargetId [promoId4096] InstReturn).node

public export
promoCollideRgn : RegionNode
promoCollideRgn = MkRegionNode rTargetId Nothing RgnFnBody [] [] [promoIdLit, promoId0, promoId4096] promoIdRet

public export
promoCollideFn, promoCollideAfter : FnGraph
promoCollideFn    = MkFnGraph splitFnId "promo_collide" (TSum 0) rTargetId [promoCollideLit, promoCollideInF, promoCollideOutF, promoCollideRet] [promoCollideRgn]
promoCollideAfter = MkFnGraph splitFnId "promo_collide" (TSum 0) rTargetId [promoCollideLit, promoCollideInS, promoCollideOutS, promoCollideRet] [promoCollideRgn]

public export
promoCollideMod, promoCollideAfterMod : UIRModule
promoCollideMod      = MkUIRModule (splitFnId ::: []) (widen emptyBound splitFnId) promoSums [] [promoCollideFn]
promoCollideAfterMod = MkUIRModule (splitFnId ::: []) (widen emptyBound splitFnId) promoSums [] [promoCollideAfter]

0 promoCollideSumsOk : ClosedPromoSums SweepClients.promoCollideMod SweepClients.promoAllowed
promoCollideSumsOk =
  MkClosedPromoSums
    [([[clientI64], [clientI64, TSum 0]] ** [0] ** (Here, Refl, [Refl]))]
    [\_ => [[]]]

0 promoCollideOrderOk : ClosedPromoOrder SweepClients.promoAllowed SweepClients.promoCollideFn [] [SweepClients.promoId0, SweepClients.promoId4096]
promoCollideOrderOk =
  PromoOrderCons (\el => absurd el) promoCollideInF (There Here) Refl 0 0 Refl Refl
    [DepImmortal promoCollideLit Here Refl Refl]
    (PromoOrderCons (\case Here impossible) promoCollideOutF (There (There Here)) Refl 0 1 Refl Refl
      [DepImmortal promoCollideLit Here Refl Refl, DepEarlier Here]
      PromoOrderNil)

0 promoCollideNodesRel :
  All2 (NodePromoRel SweepClients.promoAllowed (promotedMapOf [SweepClients.promoId0, SweepClients.promoId4096]))
       SweepClients.promoCollideFn.nodes SweepClients.promoCollideAfter.nodes
promoCollideNodesRel =
  Cons2 (PromoUnchanged Refl)
    (Cons2 (PromoFreshToStatic 0 0 Refl Refl Refl Refl)
      (Cons2 (PromoFreshToStatic 0 1 Refl Refl Refl Refl)
        (Cons2 (PromoUnchanged Refl) Nil2)))

0 promoCollideWrongOrderRejected :
  ClosedPromoOrder SweepClients.promoAllowed SweepClients.promoCollideFn [] [SweepClients.promoId4096, SweepClients.promoId0] -> Void
promoCollideWrongOrderRejected (PromoOrderCons _ _ Here idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepEarlier el] _) = absurd el
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ Here idEq _] _) = absurd (cong (.ordinal) idEq)
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ (There Here) _ imm] _) = absurd imm
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ (There (There Here)) _ imm] _) = absurd imm
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ (There (There (There Here))) _ imm] _) = absurd imm
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [_, DepImmortal _ (There (There (There (There p)))) _ _] _) = absurd p
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There (There Here))) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoCollideWrongOrderRejected (PromoOrderCons _ _ (There (There (There (There p)))) _ _ _ _ _ _ _) = absurd p

0 promoCollideDup4096Rejected :
  ClosedPromoOrder SweepClients.promoAllowed SweepClients.promoCollideFn [] [SweepClients.promoId0, SweepClients.promoId4096, SweepClients.promoId4096] -> Void
promoCollideDup4096Rejected (PromoOrderCons _ _ _ _ _ _ _ _ _ (PromoOrderCons _ _ _ _ _ _ _ _ _ (PromoOrderCons notSeen _ _ _ _ _ _ _ _ _))) =
  notSeen Here

export
promoCollideCertRun :
  {0 hw : HwTarget} -> (imports : RustRegistry) -> (0 src : SourceGraph hw imports) ->
  Either String (Subset UIRModule (\out => Revision src Nothing Nothing PhPostArrays PhPostArrays SweepClients.promoCollideMod out))
promoCollideCertRun imports src = do
  lBefore <- mapFst show (checkLinked PhPostArrays imports SweepClients.promoCollideMod)
  Element after prf <- promoteFnFromOrder SweepClients.promoAllowed SweepClients.promoCollideFn [SweepClients.promoId0, SweepClients.promoId4096]
  if after.nodes == SweepClients.promoCollideAfter.nodes
    then do
      lAfter <- mapFst show (checkLinked PhPostArrays imports (MkUIRModule SweepClients.promoCollideMod.roots SweepClients.promoCollideMod.nextFn SweepClients.promoSums [] [after]))
      Right (Element (MkUIRModule SweepClients.promoCollideMod.roots SweepClients.promoCollideMod.nextFn SweepClients.promoSums [] [after])
                     (promoteStaticRevision {allowed = SweepClients.promoAllowed} lBefore lAfter Refl Refl Refl Refl promoCollideSumsOk (Cons2 prf Nil2)))
    else Left "colliding 0/4096 promoted nodes did not match expected promoCollideAfter"

failing "MkFnPromoProof is private"
  forgedMkFnPromoProof : let _ = MkFnPromoProof in ()

-- Negative #0b: untouched node claimed in promotion order rejected (HQ 16:24 UTC)
0 promoUntouchedInOrderRejected :
  NodePromoRel SweepClients.promoAllowed (promotedMapOf [SweepClients.u9Id])
    SweepClients.promoInF SweepClients.promoInF -> Void
promoUntouchedInOrderRejected (PromoUnchanged notProm) = absurd notProm
promoUntouchedInOrderRejected (PromoFreshToStatic _ _ Refl _ _ eq) = case eq of {}

0 promoNestedEvalMatches :
  let (vF, hF) = UOp.Proofs.Pass.Sweep.nestedFreshOuter
      (vS, hS) = UOp.Proofs.Pass.Sweep.nestedStaticOuter
      aOut = the (Addr Cells) (At 2)
      aIn  = the (Addr Cells) (At 1)
  in ( vF = VCell aOut
     , vS = VCell aOut
     , map Builtin.fst (contents aOut hS) = map Builtin.fst (contents aOut hF)
     , map Builtin.fst (contents aIn hS) = map Builtin.fst (contents aIn hF)
     , readField (Node (fst (allot emptyBound))) 0 (TInt W64 Signed) [(TSum 0 ** vS)] hS = Right (word W64 Signed 20)
     , readField (Node (fst (allot emptyBound))) 0 (TInt W64 Signed) [(TSum 0 ** vF)] hF = Right (word W64 Signed 20)
     , readField (Node (fst (allot emptyBound))) 0 (TInt W64 Signed) [(TSum 0 ** VCell aIn)] hS = Right (word W64 Signed 10)
     , dupVal (TSum 0 ** vS) hS = Right hS
     , dropVal VDFull (TSum 0 ** vS) hS = Right hS
     , dropVal VDUnshare (TSum 0 ** vS) hS = Right hS
     , dropVal VDUniqueDeep (TSum 0 ** vS) hS = Left (FaultDropStatic aOut)
     , hS.liveAllocCount = 0 )
promoNestedEvalMatches with (decEqTy (TInt W64 Signed) (TInt W64 Signed))
  _ | No no = void (no Refl)
  _ | Yes Refl = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

-- Negative #1a: dynamic BlockArg field rejected
public export
promoDynArgCon, promoDynArgRet : UOpNode
promoDynArgCon = (mkStmtNode u9Id (TSum 0) rTargetId [u11Id] (InstCon 0 0 FreshCell)).node
promoDynArgRet = (mkTermNode u21Id rTargetId [u9Id] InstReturn).node

public export
promoDynArgFn : FnGraph
promoDynArgFn =
  MkFnGraph splitFnId "promo_dyn_arg" (TSum 0) rTargetId
    [promoDynArgCon, promoDynArgRet]
    [MkRegionNode rTargetId Nothing RgnFnBody [MkBlockArg u11Id clientI64 Borrow] [] [u9Id] u21Id]

0 promoDynArgRejected :
  ClosedPromoOrder SweepClients.promoAllowed SweepClients.promoDynArgFn [] [SweepClients.u9Id] -> Void
promoDynArgRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepEarlier el] _) = absurd el
promoDynArgRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ Here idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynArgRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ (There Here) idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynArgRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ (There (There p)) _ _] _) = absurd p
promoDynArgRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoDynArgRejected (PromoOrderCons _ _ (There (There p)) _ _ _ _ _ _ _) = absurd p

-- Negative #1b: dynamic InstAlu field rejected
public export
promoDynAlu, promoDynAluCon, promoDynAluRet : UOpNode
promoDynAlu    = (mkPureNode u9Id clientI64 rTargetId [u7Id, u7Id] (InstAlu AluAdd)).node
promoDynAluCon = (mkStmtNode u10Id (TSum 0) rTargetId [u9Id] (InstCon 0 0 FreshCell)).node
promoDynAluRet = (mkTermNode u21Id rTargetId [u10Id] InstReturn).node

public export
promoDynAluFn : FnGraph
promoDynAluFn =
  MkFnGraph splitFnId "promo_dyn_alu" (TSum 0) rTargetId
    [promoC1, promoDynAlu, promoDynAluCon, promoDynAluRet]
    [MkRegionNode rTargetId Nothing RgnFnBody [] [] [u7Id, u9Id, u10Id] u21Id]

0 promoDynAluRejected :
  ClosedPromoOrder SweepClients.promoAllowed SweepClients.promoDynAluFn [] [SweepClients.u10Id] -> Void
promoDynAluRejected (PromoOrderCons _ _ Here idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepEarlier el] _) = absurd el
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ Here idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ (There Here) _ imm] _) = absurd imm
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ (There (There Here)) idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ (There (There (There Here))) idEq _] _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There Here)) Refl _ _ _ _ [DepImmortal _ (There (There (There (There p)))) _ _] _) = absurd p
promoDynAluRejected (PromoOrderCons _ _ (There (There (There Here))) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoDynAluRejected (PromoOrderCons _ _ (There (There (There (There p)))) _ _ _ _ _ _ _) = absurd p

-- Negative #2: changed constructor tag rejected (`cid 0 -> cid 1`)
0 promoChangedTagRejected :
  NodePromoRel SweepClients.promoAllowed (promotedMapOf [SweepClients.u9Id])
    SweepClients.promoInF
    (mkStmtNode SweepClients.u9Id (TSum 0) SweepClients.rTargetId [SweepClients.u7Id] (InstCon 0 1 StaticCell)).node ->
  Void
promoChangedTagRejected (PromoFreshToStatic _ _ Refl _ _ eq) = case eq of {}

-- Negative #3: self-cycle rejected (`u9Id` depends on `u9Id`)
public export
promoSelfCycleCon : UOpNode
promoSelfCycleCon = (mkStmtNode u9Id (TSum 0) rTargetId [u9Id] (InstCon 0 0 FreshCell)).node

public export
promoSelfCycleFn : FnGraph
promoSelfCycleFn =
  MkFnGraph splitFnId "promo_self_cycle" (TSum 0) rTargetId
    [promoSelfCycleCon, promoDynArgRet]
    [MkRegionNode rTargetId Nothing RgnFnBody [] [] [u9Id] u21Id]

0 promoSelfCycleRejected :
  ClosedPromoOrder SweepClients.promoAllowed SweepClients.promoSelfCycleFn [] [SweepClients.u9Id] -> Void
promoSelfCycleRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepEarlier el] _) = absurd el
promoSelfCycleRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ Here Refl imm] _) = absurd imm
promoSelfCycleRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ (There Here) idEq _] _) = absurd (cong (.ordinal) idEq)
promoSelfCycleRejected (PromoOrderCons _ _ Here Refl _ _ _ _ [DepImmortal _ (There (There p)) _ _] _) = absurd p
promoSelfCycleRejected (PromoOrderCons _ _ (There Here) idEq _ _ _ _ _ _) = absurd (cong (.ordinal) idEq)
promoSelfCycleRejected (PromoOrderCons _ _ (There (There p)) _ _ _ _ _ _ _) = absurd p

-- Negative #3b: duplicate ID in promotion order rejected (A6 `notSeen` obligation)
0 promoDuplicateOrderRejected :
  ClosedPromoOrder SweepClients.promoAllowed SweepClients.promoNestedFn [] [SweepClients.u9Id, SweepClients.u9Id] -> Void
promoDuplicateOrderRejected (PromoOrderCons _ _ _ _ _ _ _ _ _ (PromoOrderCons notSeen _ _ _ _ _ _ _ _ _)) = notSeen Here

-- Negative #4: unique caller (non-identity) rejected
public export
promoUniqueField, promoUniqueRet : UOpNode
promoUniqueField = (mkStmtNode u9Id clientI64 rTargetId [u11Id] (InstField 0 0 0)).node
promoUniqueRet   = (mkTermNode u21Id rTargetId [u9Id] InstReturn).node

public export
promoUniqueFn : FnGraph
promoUniqueFn =
  MkFnGraph splitFnId "promo_unique_caller" clientI64 rTargetId
    [promoUniqueField, promoUniqueRet]
    [MkRegionNode rTargetId Nothing RgnFnBody [MkBlockArg u11Id (TSum 0) Unique] [] [u9Id] u21Id]

public export
promoUniqueCallerMod : UIRModule
promoUniqueCallerMod =
  MkUIRModule (splitFnId ::: []) (widen emptyBound splitFnId) promoSums [] [promoNestedFn, promoUniqueFn]

0 promoUniqueCallerRejected :
  ClosedPromoSums SweepClients.promoUniqueCallerMod SweepClients.promoAllowed -> Void
promoUniqueCallerRejected closed =
  let _ :: noU :: [] = closed.noUnique
      [argOk] = noU Refl
      [bad] = argOk
  in absurd (bad Refl 0 Refl)

-- Negative #5: `Sweep.unchanged` remains strictly `m -> m`
failing "Mismatch between"
  0 promoUnchangedRejectsDifferentOutput :
    {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : SourceGraph hw imports) ->
    (0 lAfter : LinkedProof PhPostArrays imports SweepClients.promoNestedAfterMod) ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays SweepClients.promoNestedMod SweepClients.promoNestedAfterMod
  promoUnchangedRejectsDifferentOutput src lAfter = unchanged lAfter

-- ---------------------------------------------------------------------------
-- HQ 16:46 / 17:00 / 17:06 UTC: Coupled multi-function revision controls
-- ---------------------------------------------------------------------------

public export
ctCallerId, ctWorkerId, ctOtherId, ctFoldGenId, ctFoldRetId : FnId
ctCallerId  = Builtin.fst (allot emptyBound)
ctWorkerId  = Builtin.fst (allot (widen emptyBound ctCallerId))
ctOtherId   = Builtin.fst (allot (widen emptyBound ctWorkerId))
ctFoldGenId = Builtin.fst (allot (widen emptyBound ctOtherId))
ctFoldRetId = Builtin.fst (allot (widen emptyBound ctFoldGenId))

public export
ctArgB, ctArgA, ctSiteB, ctSiteA, ctFld, ctRetC, ctLit10, ctLit20, ctCon, ctRetW : UOpId
ctArgB  = idAt 0
ctArgA  = idAt 5
ctSiteB = idAt 10
ctSiteA = idAt 2
ctFld   = idAt 11
ctRetC  = idAt 12
ctLit10 = idAt 1
ctLit20 = idAt 2
ctCon   = idAt 3
ctRetW  = idAt 4

public export
ctRgnC, ctRgnW : RegionId
ctRgnC = Builtin.fst (allot emptyBound)
ctRgnW = Builtin.fst (allot (widen emptyBound ctRgnC))

public export
ctSumDefs : List (Nat, List (List Ty))
ctSumDefs = [(0, [[clientI64]])]

public export
ctCallB, ctFldB, ctRetCB, ctTailA, ctLit10Nd, ctConB, ctRetWB, ctLit20Nd, ctRetWA : UOpNode
ctCallB   = (mkStmtNode ctSiteB (TSum 0) ctRgnC [] (InstCall ctWorkerId) {result = Refl}).node
ctFldB    = (mkStmtNode ctFld clientI64 ctRgnC [ctSiteB] (InstField 0 0 0)).node
ctRetCB   = (mkTermNode ctRetC ctRgnC [ctFld] InstReturn).node
ctTailA   = (mkTermNode ctSiteA ctRgnC [] (InstTailCall ctWorkerId)).node
ctLit10Nd = clientConst64 ctLit10 ctRgnW 10
ctConB    = (mkStmtNode ctCon (TSum 0) ctRgnW [ctLit10] (InstCon 0 0 FreshCell)).node
ctRetWB   = (mkTermNode ctRetW ctRgnW [ctCon] InstReturn).node
ctLit20Nd = clientConst64 ctLit20 ctRgnW 20
ctRetWA   = (mkTermNode ctRetW ctRgnW [ctLit20] InstReturn).node

public export
ctCallerB, ctCallerA, ctWorkerB, ctWorkerA, ctWorkerWrongConst, ctWorkerRebuilt, ctCallerSecond : FnGraph
ctCallerB = MkFnGraph ctCallerId "ct_caller" clientI64 ctRgnC
              [ctCallB, ctFldB, ctRetCB]
              [MkRegionNode ctRgnC Nothing RgnFnBody [MkBlockArg ctArgB clientI64 Borrow] [] [ctSiteB, ctFld] ctRetC]
ctCallerA = MkFnGraph ctCallerId "ct_caller" clientI64 ctRgnC
              [ctTailA]
              [MkRegionNode ctRgnC Nothing RgnFnBody [MkBlockArg ctArgA clientI64 Borrow] [] [] ctSiteA]
ctWorkerB = MkFnGraph ctWorkerId "ct_worker" (TSum 0) ctRgnW
              [ctLit10Nd, ctConB, ctRetWB]
              [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10, ctCon] ctRetW]
ctWorkerA = MkFnGraph ctWorkerId "ct_worker" clientI64 ctRgnW
              [ctLit10Nd, (mkTermNode ctRetW ctRgnW [ctLit10] InstReturn).node]
              [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10] ctRetW]
ctWorkerWrongConst = MkFnGraph ctWorkerId "ct_worker" clientI64 ctRgnW
              [ctLit20Nd, ctRetWA]
              [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit20] ctRetW]
ctWorkerRebuilt = MkFnGraph ctWorkerId "ct_worker" clientI64 ctRgnW
              [ctLit10Nd, ctConB, (mkTermNode ctRetW ctRgnW [ctLit10] InstReturn).node]
              [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10, ctCon] ctRetW]
ctCallerSecond = MkFnGraph ctOtherId "ct_second" (TSum 0) ctRgnC
              [(mkStmtNode ctSiteB (TSum 0) ctRgnC [] (InstCall ctWorkerId) {result = Refl}).node,
               (mkTermNode ctRetC ctRgnC [ctSiteB] InstReturn).node]
              [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [ctSiteB] ctRetC]

public export
ctBeforeMod, ctAfterMod, ctWrongAfterMod : UIRModule
ctBeforeMod     = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldRetId) ctSumDefs [] [ctWorkerB, ctCallerB]
ctAfterMod      = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldRetId) ctSumDefs [] [ctWorkerA, ctCallerA]
ctWrongAfterMod = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldRetId) ctSumDefs [] [ctWorkerWrongConst, ctCallerA]

-- The same private worker can keep an ordinary caller. The old projection
-- disappears, the call stays at its original site, and the result stays live.
0 ordinaryCall : UOpNode
ordinaryCall = (mkStmtNode ctSiteB clientI64 ctRgnC [] (InstCall ctWorkerId) {result = Refl}).node

0 ordinaryCaller : FnGraph
ordinaryCaller = MkFnGraph ctCallerId "ct_caller" clientI64 ctRgnC
  [ordinaryCall, (mkTermNode ctRetC ctRgnC [ctSiteB] InstReturn).node]
  [MkRegionNode ctRgnC Nothing RgnFnBody [MkBlockArg ctArgB clientI64 Borrow] [] [ctSiteB] ctRetC]

0 ordinaryAfter : UIRModule
ordinaryAfter = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldRetId) [] [] [ctWorkerA, ordinaryCaller]

0 ordinaryPlans : CalleePlans
ordinaryPlans fn = case fn.ordinal of
  1 => Just (PlanCall PlanNil (UnboxResult 0 clientI64))
  _ => Nothing

0 ordinarySites : Group SweepClients.ctWorkerB SweepClients.ctWorkerA
ordinarySites = unboxGroup 0 Refl Refl Refl forward origin
  where
    0 forward : (u : UOpId) -> DefIn SweepClients.ctWorkerB u ->
                Either (DefIn SweepClients.ctWorkerA u) (ForwardsField 0 SweepClients.ctWorkerB SweepClients.ctWorkerA u)
    forward _ (InFormal _ Here _ none _) = absurd none
    forward _ (InFormal _ (There none) _ _ _) = absurd none
    forward _ (InNode _ Here eq) = Left (InNode _ Here eq)
    forward _ (InNode _ (There Here) eq) =
      Right (ctConB ** ctLit10 ** (There Here, eq, Refl, Refl, InNode _ Here Refl))
    forward _ (InNode _ (There (There Here)) eq) = Left (InNode _ (There Here) eq)
    0 origin : (u : UOpId) -> DefIn SweepClients.ctWorkerA u -> DefIn SweepClients.ctWorkerB u
    origin _ (InFormal _ Here _ none _) = absurd none
    origin _ (InFormal _ (There none) _ _ _) = absurd none
    origin _ (InNode _ Here eq) = InNode _ Here eq
    origin _ (InNode _ (There Here) eq) = InNode _ (There (There Here)) eq

0 ordinaryEdges : CallsAligned SweepClients.ordinaryPlans SweepClients.ctCallerB SweepClients.ordinaryCaller
                    (directCalls SweepClients.ctCallerB) (directCalls SweepClients.ordinaryCaller)
ordinaryEdges = CallsEdit {plan=PlanNil} {result=UnboxResult 0 clientI64} Refl Refl Refl
  (Refl, Refl, Refl, Evidence ctFldB (There Here, Refl, Refl, Refl),
   [\e => absurd e, \_ => (Refl, Refl, Refl), \case Here impossible; There e => absurd e])
  MapNil CallsNil

0 ordinaryObservation : (v : Val) -> (h : Heap) ->
  observeResult (UnboxResult 0 SweepClients.clientI64) (OutReturned v h) =
  OutReturned (TSum 0 ** VPlain 0 0 [v]) h
ordinaryObservation _ _ = Refl

0 noTailProjection : {0 n, m : UOpNode} ->
  ResultAtCall (UnboxResult 0 SweepClients.clientI64) SweepClients.ctCallerB
               (MkCallTarget TailCall SweepClients.ctWorkerId) n m -> Void
noTailProjection (Refl, _) impossible

0 noEscapingWrapper : {0 n, m, use : UOpNode} -> {0 f : FnGraph} -> {0 ct : CallTarget} ->
  ResultAtCall (UnboxResult 0 SweepClients.clientI64) f ct n m ->
  Elem use f.nodes -> Elem n.nodeId use.src -> use.instr = InstReturn -> Void
noEscapingWrapper (_, _, _, _, allUses) pos consumes ret =
  case trans (sym ret) (fst (indexAll pos allUses consumes)) of Refl impossible

0 ordinaryPlan :
  {0 imports : RustRegistry} ->
  (0 lB : LinkedProof PhPostDefunc imports SweepClients.ctBeforeMod) ->
  (0 lA : LinkedProof PhPostDefunc imports SweepClients.ordinaryAfter) ->
  (0 workerLaw : (oracle : HostOracle) -> (0 ok : ValidOracle imports oracle) ->
    (h : Heap) -> (0 ent : LegalEntry SweepClients.ctBeforeMod [0] SweepClients.ctWorkerB [] h) ->
    RunsEquiv (\k => runFnWith oracle k SweepClients.ctBeforeMod.fns SweepClients.ctWorkerB [] h)
              (\k => observeResult (UnboxResult 0 SweepClients.clientI64)
                      (runFnWith oracle k SweepClients.ordinaryAfter.fns SweepClients.ctWorkerA [] h))) ->
  (0 callerLaw : FnModLaw (MkLinkedMod {plain=[0]} SweepClients.ctBeforeMod lB)
                          (MkLinkedMod {plain=[0]} SweepClients.ordinaryAfter lA)
                          SweepClients.ctCallerB SweepClients.ordinaryCaller) ->
  ModulePlan imports PhPostDefunc PhPostDefunc [0] SweepClients.ordinaryPlans
             SweepClients.ctBeforeMod SweepClients.ordinaryAfter lB lA
             [SweepClients.ctWorkerB, SweepClients.ctCallerB] [SweepClients.ctWorkerA, SweepClients.ordinaryCaller]
ordinaryPlan lB lA workerLaw callerLaw =
  MPCons (MEPlanned {beforeFn=ctWorkerB} {afterFn=ctWorkerA} {result=UnboxResult 0 clientI64}
            (\case Here impossible) Refl [] [] PlanNil Refl Refl Refl (Here, Here, Refl)
            ordinarySites (Right CallsNil) (\o, ok, _, _, PVNil, h, ent => workerLaw o ok h ent))
    (MPCons (MECaller ctCallerB ordinaryCaller Refl Refl Refl Refl (Right ordinaryEdges) callerLaw) MPNil)

0 ctIdNeq : {0 a, b : FnId} -> (a.ordinal = b.ordinal -> Void) -> Not (a = b)
ctIdNeq f eq = f (cong (.ordinal) eq)

0 ctDistinctBefore : DistinctFnIds SweepClients.ctBeforeMod.fns
ctDistinctBefore =
  DFCons [ctIdNeq (\case Refl impossible)]
         (DFCons [] DFNil)

0 ctDistinctAfter : DistinctFnIds SweepClients.ctAfterMod.fns
ctDistinctAfter =
  DFCons [ctIdNeq (\case Refl impossible)]
         (DFCons [] DFNil)

public export
ctCallerPrePack : FnGraph
ctCallerPrePack = MkFnGraph ctCallerId "ct_caller" clientI64 ctRgnC
                    [(mkTermNode ctSiteB ctRgnC [] (InstTailCall ctWorkerId)).node]
                    [MkRegionNode ctRgnC Nothing RgnFnBody [MkBlockArg ctArgB clientI64 Borrow] [] [] ctSiteB]

public export
ctDenseCaller : FnGraph
ctDenseCaller = MkFnGraph ctCallerId "ct_dense" clientI64 ctRgnC
                  [(mkTermNode (idAt 0) ctRgnC [] (InstTailCall ctWorkerId)).node]
                  [MkRegionNode ctRgnC Nothing RgnFnBody [MkBlockArg (idAt 1) clientI64 Borrow] [] [] (idAt 0)]

0 ctDensePackOk : DensePackedSite SweepClients.ctDenseCaller SweepClients.ctDenseCaller (idAt 0) (idAt 0)
ctDensePackOk = DensePackId Refl

-- HQ 17:28: wrong packed graph rejected by DensePackedSite
0 ctDensePackWrongGraphRejected :
  DensePackedSite SweepClients.ctDenseCaller SweepClients.ctCallerA (idAt 0) (idAt 0) -> Void
ctDensePackWrongGraphRejected (DensePackRun notDense _ _) = absurd notDense

-- HQ 17:28: wrong afterSite rejected by DensePackedSite
0 ctDensePackWrongSiteRejected :
  DensePackedSite SweepClients.ctDenseCaller SweepClients.ctDenseCaller (idAt 0) (idAt 1) -> Void
ctDensePackWrongSiteRejected (DensePackRun notDense _ _) = absurd notDense

-- HQ 17:17: missing root region rejected vs valid zero-arg function by RootParamSpecs
0 ctMissingRootFn : FnGraph
ctMissingRootFn = MkFnGraph ctCallerId "ct_missing_root" clientI64 ctRgnC [] []

0 ctZeroArgFn : FnGraph
ctZeroArgFn = MkFnGraph ctCallerId "ct_zero_arg" clientI64 ctRgnC
                [ctLit10Nd, (mkTermNode ctRetW ctRgnW [ctLit10] InstReturn).node]
                [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [ctLit10] ctRetW]

0 ctMissingRootSpecsRejected :
  RootParamSpecs SweepClients.ctMissingRootFn = RootParamSpecs SweepClients.ctZeroArgFn -> Void
ctMissingRootSpecsRejected eq = case eq of {}

0 ctPosPlan :
  {0 imports : RustRegistry} -> {0 hw : HwTarget} ->
  (0 lB : LinkedProof PhPostArrays imports SweepClients.ctBeforeMod) ->
  (0 lA : LinkedProof PhPostArrays imports SweepClients.ctAfterMod) ->
  (0 packEq : DensePackedSite SweepClients.ctCallerPrePack SweepClients.ctCallerA SweepClients.ctSiteB SweepClients.ctSiteA) ->
  (0 callerSteps : DirectCallerStepProof (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctBeforeMod lB)
                                         (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctAfterMod lA)
                                         SweepClients.ctCallerB SweepClients.ctCallerA) ->
  ModulePlan imports PhPostArrays PhPostArrays (plainAt Nothing hw SweepClients.ctBeforeMod) Sweep.noPlans
             SweepClients.ctBeforeMod SweepClients.ctAfterMod lB lA
             [SweepClients.ctCallerB, SweepClients.ctWorkerB] [SweepClients.ctCallerA, SweepClients.ctWorkerA]
ctPosPlan lB lA packEq callerSteps =
  MPCons
    (MECoupledTransfer
      (MkCoupledTransferEdit
         SweepClients.ctCallerB SweepClients.ctCallerPrePack SweepClients.ctCallerA
         SweepClients.ctWorkerB SweepClients.ctWorkerA
         0 SweepClients.ctSiteB SweepClients.ctSiteA
         (ctIdNeq (\case Refl impossible)) Refl Refl
         (\case Here impossible)
         Refl Refl
         (Left (\_ => Refl)) (Left (\_ => Refl))
         Refl Refl Refl Refl Refl
         [Refl, Refl]
         (SweepClients.ctCallB ** (Here, Refl, Refl))
         [[(), (), ()], [Right (Refl, Refl, Refl), (), ()]]
         packEq
         (SweepClients.ctTailA ** (Here, Refl, Refl))
         [[(), ()], [Refl]]
         callerSteps))
    MPNil

0 ctPosTransfer :
  {0 imports : RustRegistry} -> {0 hw : HwTarget} -> {0 src : SourceGraph hw imports} ->
  (0 lB : LinkedProof PhPostArrays imports SweepClients.ctBeforeMod) ->
  (0 lA : LinkedProof PhPostArrays imports SweepClients.ctAfterMod) ->
  (0 packEq : DensePackedSite SweepClients.ctCallerPrePack SweepClients.ctCallerA SweepClients.ctSiteB SweepClients.ctSiteA) ->
  (0 callerSteps : DirectCallerStepProof (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctBeforeMod lB)
                                         (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctAfterMod lA)
                                         SweepClients.ctCallerB SweepClients.ctCallerA) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays SweepClients.ctBeforeMod SweepClients.ctAfterMod
ctPosTransfer lB lA packEq callerSteps =
  commitModuleStep Refl lB lA Sweep.noPlans Sweep.noRootNoPlans Refl
    [Evidence SweepClients.ctCallerB (There Here, Refl)]
    ctDistinctBefore ctDistinctAfter
    (PermSwap SweepClients.ctCallerB SweepClients.ctWorkerB [])
    (PermSwap SweepClients.ctCallerA SweepClients.ctWorkerA [])
    (ctPosPlan lB lA packEq callerSteps)

0 ctPosObs :
  {0 imports : RustRegistry} -> {0 hw : HwTarget} ->
  (0 lB : LinkedProof PhPostArrays imports SweepClients.ctBeforeMod) ->
  (0 lA : LinkedProof PhPostArrays imports SweepClients.ctAfterMod) ->
  (0 packEq : DensePackedSite SweepClients.ctCallerPrePack SweepClients.ctCallerA SweepClients.ctSiteB SweepClients.ctSiteA) ->
  (0 callerSteps : DirectCallerStepProof (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctBeforeMod lB)
                                         (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctAfterMod lA)
                                         SweepClients.ctCallerB SweepClients.ctCallerA) ->
  LinkedModuleObs (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctBeforeMod lB)
                  (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctAfterMod lA)
ctPosObs lB lA packEq callerSteps =
  moduleStepObs [Evidence SweepClients.ctCallerB (There Here, Refl)]
    ctDistinctBefore ctDistinctAfter
    (PermSwap SweepClients.ctCallerB SweepClients.ctWorkerB [])
    (PermSwap SweepClients.ctCallerA SweepClients.ctWorkerA [])
    (ctPosPlan lB lA packEq callerSteps)

0 ctPosRootAbi :
  {0 imports : RustRegistry} -> {0 hw : HwTarget} ->
  (0 lB : LinkedProof PhPostArrays imports SweepClients.ctBeforeMod) ->
  (0 lA : LinkedProof PhPostArrays imports SweepClients.ctAfterMod) ->
  (0 packEq : DensePackedSite SweepClients.ctCallerPrePack SweepClients.ctCallerA SweepClients.ctSiteB SweepClients.ctSiteA) ->
  (0 callerSteps : DirectCallerStepProof (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctBeforeMod lB)
                                         (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctBeforeMod} SweepClients.ctAfterMod lA)
                                         SweepClients.ctCallerB SweepClients.ctCallerA) ->
  (f1 : FnGraph ** f2 : FnGraph **
    ( find (\g => g.fnId == SweepClients.ctCallerId) SweepClients.ctBeforeMod.fns = Just f1
    , find (\g => g.fnId == SweepClients.ctCallerId) SweepClients.ctAfterMod.fns = Just f2
    , RootParamSpecs f2 = RootParamSpecs f1
    , f2.retTy = f1.retTy ))
ctPosRootAbi lB lA packEq callerSteps =
  moduleStepRootAbi [Evidence SweepClients.ctCallerB (There Here, Refl)]
    ctDistinctBefore ctDistinctAfter
    (PermSwap SweepClients.ctCallerB SweepClients.ctWorkerB [])
    (PermSwap SweepClients.ctCallerA SweepClients.ctWorkerA [])
    (ctPosPlan lB lA packEq callerSteps) SweepClients.ctCallerId Here

-- Positive folds-only ModulePlan (MECaller + MERetire + MERetire + MEGenerate with FoldWorkerOrigin)
public export
ctFoldProdId : FnId
ctFoldProdId = Builtin.fst (allot (widen emptyBound ctFoldRetId))

public export
ctFoldProdFn, ctFoldGenFn, ctFoldRetFn : FnGraph
ctFoldProdFn = MkFnGraph ctFoldProdId "ct_fold_prod" (TSum 0) ctRgnW
                 [ctLit10Nd, ctConB, ctRetWB]
                 [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10, ctCon] ctRetW]
ctFoldGenFn  = MkFnGraph ctFoldGenId "ct_fold_gen" clientI64 ctRgnW
                 [ctLit10Nd, (mkTermNode ctRetW ctRgnW [ctLit10] InstReturn).node]
                 [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10] ctRetW]
ctFoldRetFn  = MkFnGraph ctFoldRetId "ct_fold_ret" clientI64 ctRgnW
                 [ctLit10Nd, (mkTermNode ctRetW ctRgnW [ctLit10] InstReturn).node]
                 [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10] ctRetW]

public export
ctFoldCallerB, ctFoldCallerA : FnGraph
ctFoldCallerB = MkFnGraph ctCallerId "ct_fold_caller" clientI64 ctRgnC
                  [(mkStmtNode ctSiteB clientI64 ctRgnC [] (InstCall ctFoldRetId) {result = Refl}).node,
                   (mkTermNode ctRetC ctRgnC [ctSiteB] InstReturn).node]
                  [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [ctSiteB] ctRetC]
ctFoldCallerA = MkFnGraph ctCallerId "ct_fold_caller" clientI64 ctRgnC
                  [(mkStmtNode ctSiteA clientI64 ctRgnC [] (InstCall ctFoldGenId) {result = Refl}).node,
                   (mkTermNode ctRetC ctRgnC [ctSiteA] InstReturn).node]
                  [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [ctSiteA] ctRetC]

public export
ctFoldBeforeMod, ctFoldAfterMod : UIRModule
ctFoldBeforeMod = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldProdId) ctSumDefs [] [ctFoldCallerB, ctFoldRetFn, ctFoldProdFn]
ctFoldAfterMod  = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldProdId) ctSumDefs [] [ctFoldCallerA, ctFoldGenFn]

0 ctFoldRetDead : UnreferencedIn SweepClients.ctFoldRetId SweepClients.ctFoldAfterMod.fns
ctFoldRetDead _ Here _ Here _ Refl eq = case cong (.ordinal) eq of {}
ctFoldRetDead _ Here _ (There Here) _ eq _ = absurd eq
ctFoldRetDead _ Here _ (There (There p)) _ _ _ = absurd p
ctFoldRetDead _ (There Here) _ Here _ eq _ = absurd eq
ctFoldRetDead _ (There Here) _ (There Here) _ eq _ = absurd eq
ctFoldRetDead _ (There Here) _ (There (There p)) _ _ _ = absurd p
ctFoldRetDead _ (There (There p)) _ _ _ _ _ = absurd p

0 ctFoldProdDead : UnreferencedIn SweepClients.ctFoldProdId SweepClients.ctFoldAfterMod.fns
ctFoldProdDead _ Here _ Here _ Refl eq = case cong (.ordinal) eq of {}
ctFoldProdDead _ Here _ (There Here) _ eq _ = absurd eq
ctFoldProdDead _ Here _ (There (There p)) _ _ _ = absurd p
ctFoldProdDead _ (There Here) _ Here _ eq _ = absurd eq
ctFoldProdDead _ (There Here) _ (There Here) _ eq _ = absurd eq
ctFoldProdDead _ (There Here) _ (There (There p)) _ _ _ = absurd p
ctFoldProdDead _ (There (There p)) _ _ _ _ _ = absurd p

0 ctPosFoldsOnly :
  {0 imports : RustRegistry} -> {0 hw : HwTarget} -> {0 src : SourceGraph hw imports} ->
  (0 lB : LinkedProof PhPostArrays imports SweepClients.ctFoldBeforeMod) ->
  (0 lA : LinkedProof PhPostArrays imports SweepClients.ctFoldAfterMod) ->
  (0 callerObs : FnModLaw (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctFoldBeforeMod} SweepClients.ctFoldBeforeMod lB)
                          (MkLinkedMod {plain = plainAt Nothing hw SweepClients.ctFoldBeforeMod} SweepClients.ctFoldAfterMod lA)
                          SweepClients.ctFoldCallerB SweepClients.ctFoldCallerA) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays SweepClients.ctFoldBeforeMod SweepClients.ctFoldAfterMod
ctPosFoldsOnly lB lA callerObs =
  let 0 genOrigin : GeneratedWorkerOrigin SweepClients.ctFoldBeforeMod SweepClients.ctFoldGenFn
      genOrigin = FoldWorkerOrigin SweepClients.ctFoldProdFn SweepClients.ctFoldRetFn 0
                    (There (There Here)) (There Here)
                    [ctIdNeq (\case Refl impossible), ctIdNeq (\case Refl impossible), ctIdNeq (\case Refl impossible)]
                    Refl Refl Refl [Refl, Refl]
      0 plan : ModulePlan imports PhPostArrays PhPostArrays (plainAt Nothing hw SweepClients.ctFoldBeforeMod) Sweep.noPlans
                          SweepClients.ctFoldBeforeMod SweepClients.ctFoldAfterMod lB lA
                          [SweepClients.ctFoldCallerB, SweepClients.ctFoldRetFn, SweepClients.ctFoldProdFn]
                          [SweepClients.ctFoldCallerA, SweepClients.ctFoldGenFn]
      plan = MPCons (MECaller SweepClients.ctFoldCallerB SweepClients.ctFoldCallerA Refl Refl Refl Refl (Left (\_ => Refl)) callerObs)
               (MPCons (MERetire SweepClients.ctFoldRetFn (\case Here impossible) Refl ctFoldRetDead)
                 (MPCons (MERetire SweepClients.ctFoldProdFn (\case Here impossible) Refl ctFoldProdDead)
                   (MPCons (MEGenerate SweepClients.ctFoldGenFn (\case Here impossible) Refl (Left (\_ => Refl)) genOrigin) MPNil)))
  in commitModuleStep Refl lB lA Sweep.noPlans Sweep.noRootNoPlans Refl
       [Evidence SweepClients.ctFoldCallerB (Here, Refl)]
       (DFCons [ctIdNeq (\case Refl impossible), ctIdNeq (\case Refl impossible)]
         (DFCons [ctIdNeq (\case Refl impossible)] (DFCons [] DFNil)))
       (DFCons [ctIdNeq (\case Refl impossible)] (DFCons [] DFNil))
       (permRefl _) (permRefl _) plan

-- Negative #1: HQ 17:00/17:06 critical soundness control —
-- different result constant (True vs False) with identical signature, identical graph shape,
-- and a real tail jump CANNOT satisfy `RunsEquiv` or obtain `CoupledTransferEdit`.
public export
wcSumDefs : List (Nat, List (List Ty))
wcSumDefs = [(0, [[TBool]])]

public export
wcCallB, wcFldB, wcRetCB, wcTailA, wcLitT, wcLitF, wcConB, wcRetWB, wcRetWA : UOpNode
wcCallB = (mkStmtNode ctSiteB (TSum 0) ctRgnC [] (InstCall ctWorkerId) {result = Refl}).node
wcFldB  = (mkStmtNode ctFld TBool ctRgnC [ctSiteB] (InstField 0 0 0)).node
wcRetCB = (mkTermNode ctRetC ctRgnC [ctFld] InstReturn).node
wcTailA = (mkTermNode ctSiteA ctRgnC [] (InstTailCall ctWorkerId)).node
wcLitT  = (mkPureNode ctLit10 TBool ctRgnW [] (InstConst (CBool True))).node
wcLitF  = (mkPureNode ctLit20 TBool ctRgnW [] (InstConst (CBool False))).node
wcConB  = (mkStmtNode ctCon (TSum 0) ctRgnW [ctLit10] (InstCon 0 0 FreshCell)).node
wcRetWB = (mkTermNode ctRetW ctRgnW [ctCon] InstReturn).node
wcRetWA = (mkTermNode ctRetW ctRgnW [ctLit20] InstReturn).node

public export
wcCallerB, wcCallerA, wcWorkerB, wcWorkerA : FnGraph
wcCallerB = MkFnGraph ctCallerId "wc_caller" TBool ctRgnC
              [wcCallB, wcFldB, wcRetCB]
              [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [ctSiteB, ctFld] ctRetC]
wcCallerA = MkFnGraph ctCallerId "wc_caller" TBool ctRgnC
              [wcTailA]
              [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [] ctSiteA]
wcWorkerB = MkFnGraph ctWorkerId "wc_worker" (TSum 0) ctRgnW
              [wcLitT, wcConB, wcRetWB]
              [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10, ctCon] ctRetW]
wcWorkerA = MkFnGraph ctWorkerId "wc_worker" TBool ctRgnW
              [wcLitF, wcRetWA]
              [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit20] ctRetW]

public export
wcBeforeMod, wcAfterMod : UIRModule
wcBeforeMod = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldRetId) wcSumDefs [] [wcWorkerB, wcCallerB]
wcAfterMod  = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldRetId) wcSumDefs [] [wcWorkerA, wcCallerA]

0 wcValTrueNeqFalse : the Val (TBool ** VBool True) = (TBool ** VBool False) -> Void
wcValTrueNeqFalse eq = case eq of {}

0 wcCellHeap : Heap
wcCellHeap = snd (construct FreshCell (MkCtorTag 0 0) [Whole (TBool ** VBool True)] UOp.Eval.emptyHeap)

0 decEqSum0 : decEqTy (TSum 0) (TSum 0) = Yes Refl
decEqSum0 with (irrelevantEq (equalNatSound 0 0 Refl))
  _ | Refl = Refl

0 noFinFuel : {0 o : EvalOutcome} -> {0 h : Heap} -> o = OutFault FaultOutOfFuel h -> Finished o -> Void
noFinFuel Refl f = case f of {}

0 evalWorkerTrue : (oracle : HostOracle) -> (0 acc : Accessible LT 1) ->
                   (le : LTE 0 1 **
                     evalRegionWith oracle 1 acc SweepClients.wcBeforeMod.fns SweepClients.wcWorkerB
                       SweepClients.wcWorkerB.root [] (MkScope [] []) UOp.Eval.emptyHeap
                       = Right ((TSum 0 ** VCell (At 1)), SweepClients.wcCellHeap, MkFuelRem 0 le))
evalWorkerTrue _ (Access _) with (irrelevantEq (equalNatSound 0 0 Refl))
  _ | Refl = (_ ** Refl)

0 evalBeforeTrueStep : (oracle : HostOracle) -> (0 acc : Accessible LT 2) ->
                       (le : LTE 0 2 **
                         evalRegionWith oracle 2 acc SweepClients.wcBeforeMod.fns SweepClients.wcCallerB
                           SweepClients.wcCallerB.root [] (MkScope [] []) UOp.Eval.emptyHeap
                           = Right ((TBool ** VBool True), SweepClients.wcCellHeap, MkFuelRem 0 le))
evalBeforeTrueStep oracle (Access rec) with (irrelevantEq (equalNatSound 0 0 Refl))
  _ | Refl with (evalWorkerTrue oracle (rec 1 (LTESucc reflexive)))
    _ | (_ ** eqW) = rewrite eqW in rewrite decEqSum0 in (_ ** Refl)

0 evalBeforeTrue : (oracle : HostOracle) ->
                   runFnWith oracle 2 SweepClients.wcBeforeMod.fns SweepClients.wcCallerB [] UOp.Eval.emptyHeap
                     = OutReturned (TBool ** VBool True) SweepClients.wcCellHeap
evalBeforeTrue oracle =
  let 0 (_ ** eq) = evalBeforeTrueStep oracle (sizeAccessible (the Nat 2))
  in rewrite eq in Refl

0 evalAfterFuel0 : (oracle : HostOracle) ->
                   runFnWith oracle Z SweepClients.wcAfterMod.fns SweepClients.wcCallerA [] UOp.Eval.emptyHeap
                     = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
evalAfterFuel0 _ = Refl

0 evalAfterFuel1 : (oracle : HostOracle) ->
                   runFnWith oracle (S Z) SweepClients.wcAfterMod.fns SweepClients.wcCallerA [] UOp.Eval.emptyHeap
                     = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
evalAfterFuel1 oracle with (sizeAccessible (the Nat 1))
  _ | Access _ = Refl

0 evalAfterFalse : (oracle : HostOracle) -> (j : Nat) ->
                   runFnWith oracle (S (S j)) SweepClients.wcAfterMod.fns SweepClients.wcCallerA [] UOp.Eval.emptyHeap
                     = OutReturned (TBool ** VBool False) UOp.Eval.emptyHeap
evalAfterFalse oracle j with (sizeAccessible (S (S j)))
  _ | Access rec with (rec (S j) (LTESucc reflexive))
    _ | Access _ = Refl

0 wcWrongConstNoRunsEquiv :
  (oracle : HostOracle) ->
  RunsEquiv (\k => runFnWith oracle k SweepClients.wcBeforeMod.fns SweepClients.wcCallerB [] UOp.Eval.emptyHeap)
            (\k => runFnWith oracle k SweepClients.wcAfterMod.fns SweepClients.wcCallerA [] UOp.Eval.emptyHeap) ->
  Void
wcWrongConstNoRunsEquiv oracle (_, fwd, _, _, _) =
  let 0 eqB = evalBeforeTrue oracle
  in go eqB (fwd 2 (rewrite eqB in FinRet))
  where
    0 checkRet : MatchObs (OutReturned (TBool ** VBool True) SweepClients.wcCellHeap)
                          (OutReturned (TBool ** VBool False) UOp.Eval.emptyHeap)
                          FinRet FinRet -> Void
    checkRet (_ ** (_, ObsScalar _ eq, _, _)) = wcValTrueNeqFalse eq

    0 matchRet : {0 o1, o2 : EvalOutcome} ->
                 (0 e1 : o1 = OutReturned (TBool ** VBool True) SweepClients.wcCellHeap) ->
                 (0 e2 : o2 = OutReturned (TBool ** VBool False) UOp.Eval.emptyHeap) ->
                 (0 f1 : Finished o1) -> (0 f2 : Finished o2) ->
                 MatchObs o1 o2 f1 f2 -> Void
    matchRet Refl Refl FinRet FinRet m = checkRet m

    0 go : (0 eqB : runFnWith oracle 2 SweepClients.wcBeforeMod.fns SweepClients.wcCallerB [] UOp.Eval.emptyHeap
                      = OutReturned (TBool ** VBool True) SweepClients.wcCellHeap) ->
           (k2 : Nat ** fin2 : Finished (runFnWith oracle k2 SweepClients.wcAfterMod.fns SweepClients.wcCallerA [] UOp.Eval.emptyHeap) **
            MatchObs (runFnWith oracle 2 SweepClients.wcBeforeMod.fns SweepClients.wcCallerB [] UOp.Eval.emptyHeap)
                     (runFnWith oracle k2 SweepClients.wcAfterMod.fns SweepClients.wcCallerA [] UOp.Eval.emptyHeap)
                     (rewrite eqB in FinRet) fin2) -> Void
    go _ (Z ** fin2 ** _) = noFinFuel (evalAfterFuel0 oracle) fin2
    go _ (S Z ** fin2 ** _) = noFinFuel (evalAfterFuel1 oracle) fin2
    go eqB (S (S j) ** fin2 ** m) =
      matchRet eqB (evalAfterFalse oracle j) (rewrite eqB in FinRet) fin2 m

0 wcWrongConstBlocked :
  {0 imports : RustRegistry} -> {0 plain : List Nat} -> {0 plans : CalleePlans} ->
  {0 lB : LinkedProof PhPostArrays imports SweepClients.wcBeforeMod} ->
  {0 lA : LinkedProof PhPostArrays imports SweepClients.wcAfterMod} ->
  (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
  (0 entry : LegalEntry SweepClients.wcBeforeMod plain SweepClients.wcCallerB [] UOp.Eval.emptyHeap) ->
  (edit : CoupledTransferEdit imports PhPostArrays PhPostArrays plain plans SweepClients.wcBeforeMod SweepClients.wcAfterMod lB lA) ->
  (0 eqB : edit.callerBefore = SweepClients.wcCallerB) ->
  (0 eqA : edit.callerAfter = SweepClients.wcCallerA) ->
  Void
wcWrongConstBlocked oracle okO entry edit eqB eqA =
  let 0 obs0 = stepProofToFnModLaw edit.callerSteps
      0 obs1 = replace {p = \f => FnModLaw (MkLinkedMod {plain} wcBeforeMod lB) (MkLinkedMod {plain} wcAfterMod lA) f edit.callerAfter} eqB obs0
      0 obs2 = replace {p = \g => FnModLaw (MkLinkedMod {plain} wcBeforeMod lB) (MkLinkedMod {plain} wcAfterMod lA) wcCallerB g} eqA obs1
  in wcWrongConstNoRunsEquiv oracle (obs2 oracle okO [] UOp.Eval.emptyHeap entry)

-- Negative #2: second caller rejected by NoOtherCallToNode
0 ctSecondCallerRejected :
  All (NoOtherCallToNode SweepClients.ctWorkerId SweepClients.ctCallerId SweepClients.ctSiteB SweepClients.ctCallerSecond)
      SweepClients.ctCallerSecond.nodes -> Void
ctSecondCallerRejected (bad :: _) = case bad of
  Left (eq, _) => absurd (cong (.ordinal) eq)
  Right (eq, _, _) => absurd (cong (.ordinal) eq)

-- Negative #3: non-tail self-recursive call in worker rejected by NoOtherCallToNode
public export
ctSelfNonTailWorker : FnGraph
ctSelfNonTailWorker =
  MkFnGraph ctWorkerId "ct_self_nontail" (TSum 0) ctRgnW
    [(mkStmtNode ctSiteB (TSum 0) ctRgnW [] (InstCall ctWorkerId) {result = Refl}).node,
     (mkTermNode ctRetW ctRgnW [ctSiteB] InstReturn).node]
    [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctSiteB] ctRetW]

0 ctNonTailSelfRejected :
  All (NoOtherCallToNode SweepClients.ctWorkerId SweepClients.ctCallerId SweepClients.ctSiteB SweepClients.ctSelfNonTailWorker)
      SweepClients.ctSelfNonTailWorker.nodes -> Void
ctNonTailSelfRejected (bad :: _) = case bad of
  Left (_, eqKind) => case eqKind of {}
  Right (eqOwner, _, _) => absurd (cong (.ordinal) eqOwner)

-- Negative #4: surviving rebuilt sum in workerAfter rejected
0 ctRebuiltSumRejected :
  NoFreshSumAlloc 0 SweepClients.ctWorkerRebuilt -> Void
ctRebuiltSumRejected (_ :: bad :: _) = absurd bad

-- Negative #4b (HQ 17:17): FoldWorkerOrigin rejects a worker that rebuilds the retired sum
-- and DerivedWorkerOrigin rejects reusing an existing module function id.
public export
ctWorkerRebuiltFold : FnGraph
ctWorkerRebuiltFold =
  MkFnGraph ctFoldProdId "ct_fold_rebuilt" clientI64 ctRgnW
    [ctLit10Nd, ctConB, (mkTermNode ctRetW ctRgnW [ctLit10] InstReturn).node]
    [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10, ctCon] ctRetW]

0 ctFoldOriginRebuiltSumRejected :
  GeneratedWorkerOrigin SweepClients.ctFoldBeforeMod SweepClients.ctWorkerRebuiltFold -> Void
ctFoldOriginRebuiltSumRejected (FoldWorkerOrigin _ _ _ Here _ _ prodRet _ _ _) = case prodRet of {}
ctFoldOriginRebuiltSumRejected (FoldWorkerOrigin _ _ _ (There Here) _ _ prodRet _ _ _) = case prodRet of {}
ctFoldOriginRebuiltSumRejected (FoldWorkerOrigin _ _ _ (There (There Here)) _ _ Refl _ _ noAlloc) =
  let (_ :: bad :: _) = noAlloc in absurd bad
ctFoldOriginRebuiltSumRejected (FoldWorkerOrigin _ _ _ (There (There (There el))) _ _ _ _ _ _) = absurd el
ctFoldOriginRebuiltSumRejected (DerivedWorkerOrigin _ _ freshId _) =
  let _ :: _ :: bad :: [] = freshId in bad Refl

-- Negative #5: retiring a module root rejected
0 ctRetireRootRejected :
  {0 imports : RustRegistry} -> {0 plain : List Nat} -> {0 plans : CalleePlans} ->
  {0 lB : LinkedProof PhPostArrays imports SweepClients.ctBeforeMod} ->
  {0 lA : LinkedProof PhPostArrays imports SweepClients.ctAfterMod} ->
  ModuleEntry imports PhPostArrays PhPostArrays plain plans SweepClients.ctBeforeMod SweepClients.ctAfterMod lB lA
              [SweepClients.ctCallerB] [] -> Void
ctRetireRootRejected (MERetire _ nonRoot _ _) = nonRoot Here
