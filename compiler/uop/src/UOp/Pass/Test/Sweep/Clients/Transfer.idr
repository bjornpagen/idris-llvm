-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Test.Sweep.Clients.Transfer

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
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.Pass
import UOp.Pass.Inline.Graph
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Pipeline.Steps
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

ctCallerId, ctWorkerId, ctOtherId, ctFoldGenId, ctFoldRetId : FnId
ctCallerId  = Builtin.fst (allot emptyBound)
ctWorkerId  = Builtin.fst (allot (widen emptyBound ctCallerId))
ctOtherId   = Builtin.fst (allot (widen emptyBound ctWorkerId))
ctFoldGenId = Builtin.fst (allot (widen emptyBound ctOtherId))
ctFoldRetId = Builtin.fst (allot (widen emptyBound ctFoldGenId))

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

ctRgnC, ctRgnW : RegionId
ctRgnC = Builtin.fst (allot emptyBound)
ctRgnW = Builtin.fst (allot (widen emptyBound ctRgnC))

ctSumDefs : List (Nat, List (List Ty))
ctSumDefs = [(0, [[clientI64]])]

ctCallB, ctFldB, ctRetCB, ctTailA, ctLit10Nd, ctConB, ctRetWB, ctRetWA : UOpNode
ctCallB   = (mkStmtNode ctSiteB (TSum 0) ctRgnC [] (InstCall ctWorkerId) {result = Refl}).node
ctFldB    = (mkStmtNode ctFld clientI64 ctRgnC [ctSiteB] (InstField 0 0 0)).node
ctRetCB   = (mkTermNode ctRetC ctRgnC [ctFld] InstReturn).node
ctTailA   = (mkTermNode ctSiteA ctRgnC [] (InstTailCall ctWorkerId)).node
ctLit10Nd = clientConst64 ctLit10 ctRgnW 10
ctConB    = (mkStmtNode ctCon (TSum 0) ctRgnW [ctLit10] (InstCon 0 0 FreshCell)).node
ctRetWB   = (mkTermNode ctRetW ctRgnW [ctCon] InstReturn).node
ctRetWA   = (mkTermNode ctRetW ctRgnW [ctLit10] InstReturn).node

ctTailCaller : String -> UOpId -> UOpId -> FnGraph
ctTailCaller name arg site = MkFnGraph ctCallerId name clientI64 ctRgnC
  [(mkTermNode site ctRgnC [] (InstTailCall ctWorkerId)).node]
  [MkRegionNode ctRgnC Nothing RgnFnBody [MkBlockArg arg clientI64 Borrow] [] [] site]

ctCallerB, ctCallerA, ctWorkerB, ctWorkerA, ctWorkerRebuilt, ctCallerSecond : FnGraph
ctCallerB = MkFnGraph ctCallerId "ct_caller" clientI64 ctRgnC
              [ctCallB, ctFldB, ctRetCB]
              [MkRegionNode ctRgnC Nothing RgnFnBody [MkBlockArg ctArgB clientI64 Borrow] [] [ctSiteB, ctFld] ctRetC]
ctCallerA = ctTailCaller "ct_caller" ctArgA ctSiteA
ctWorkerB = MkFnGraph ctWorkerId "ct_worker" (TSum 0) ctRgnW
              [ctLit10Nd, ctConB, ctRetWB]
              [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10, ctCon] ctRetW]
ctWorkerA = MkFnGraph ctWorkerId "ct_worker" clientI64 ctRgnW
              [ctLit10Nd, ctRetWA]
              [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit10] ctRetW]
ctWorkerRebuilt = { retTy := clientI64, nodes := [ctLit10Nd, ctConB, ctRetWA] } ctWorkerB
ctCallerSecond = MkFnGraph ctOtherId "ct_second" (TSum 0) ctRgnC
              [ctCallB, (mkTermNode ctRetC ctRgnC [ctSiteB] InstReturn).node]
              [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [ctSiteB] ctRetC]

ctBeforeMod, ctAfterMod : UIRModule
ctBeforeMod     = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldRetId) ctSumDefs [] [ctWorkerB, ctCallerB]
ctAfterMod      = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldRetId) ctSumDefs [] [ctWorkerA, ctCallerA]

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

0 ordinarySites : Group Sweep.Clients.Transfer.ctWorkerB Sweep.Clients.Transfer.ctWorkerA
ordinarySites = unboxGroup 0 Refl Refl Refl forward origin
  where
    0 forward : (u : UOpId) -> DefIn Sweep.Clients.Transfer.ctWorkerB u ->
                Either (DefIn Sweep.Clients.Transfer.ctWorkerA u) (ForwardsField 0 Sweep.Clients.Transfer.ctWorkerB Sweep.Clients.Transfer.ctWorkerA u)
    forward _ (InFormal _ Here _ none _) = absurd none
    forward _ (InFormal _ (There none) _ _ _) = absurd none
    forward _ (InNode _ Here eq) = Left (InNode _ Here eq)
    forward _ (InNode _ (There Here) eq) =
      Right (ctConB ** ctLit10 ** (There Here, eq, Refl, Refl, InNode _ Here Refl))
    forward _ (InNode _ (There (There Here)) eq) = Left (InNode _ (There Here) eq)
    0 origin : (u : UOpId) -> DefIn Sweep.Clients.Transfer.ctWorkerA u -> DefIn Sweep.Clients.Transfer.ctWorkerB u
    origin _ (InFormal _ Here _ none _) = absurd none
    origin _ (InFormal _ (There none) _ _ _) = absurd none
    origin _ (InNode _ Here eq) = InNode _ Here eq
    origin _ (InNode _ (There Here) eq) = InNode _ (There (There Here)) eq

0 ordinaryEdges : CallsAligned Sweep.Clients.Transfer.ordinaryPlans Sweep.Clients.Transfer.ctCallerB Sweep.Clients.Transfer.ordinaryCaller
                    (directCalls Sweep.Clients.Transfer.ctCallerB) (directCalls Sweep.Clients.Transfer.ordinaryCaller)
ordinaryEdges = CallsEdit {plan=PlanNil} {result=UnboxResult 0 clientI64} Refl Refl Refl
  (Refl, Refl, Refl, Evidence ctFldB (There Here, Refl, Refl, Refl),
   [\e => absurd e, \_ => (Refl, Refl, Refl), \case Here impossible; There e => absurd e])
  MapNil CallsNil

0 ordinaryObservation : (v : Val) -> (h : Heap) ->
  observeResult (UnboxResult 0 Sweep.Clients.Contracts.clientI64) (OutReturned v h) =
  OutReturned (TSum 0 ** VPlain 0 0 [v]) h
ordinaryObservation _ _ = Refl

0 noTailProjection : {0 n, m : UOpNode} ->
  ResultAtCall (UnboxResult 0 Sweep.Clients.Contracts.clientI64) Sweep.Clients.Transfer.ctCallerB
               (MkCallTarget TailCall Sweep.Clients.Transfer.ctWorkerId) n m -> Void
noTailProjection (Refl, _) impossible

0 noEscapingWrapper : {0 n, m, use : UOpNode} -> {0 f : FnGraph} -> {0 ct : CallTarget} ->
  ResultAtCall (UnboxResult 0 Sweep.Clients.Contracts.clientI64) f ct n m ->
  Elem use f.nodes -> Elem n.nodeId use.src -> use.instr = InstReturn -> Void
noEscapingWrapper (_, _, _, _, allUses) pos consumes ret =
  case trans (sym ret) (fst (indexAll pos allUses consumes)) of Refl impossible

0 ordinaryPlan :
  {0 imports : RustRegistry} ->
  (0 lB : LinkedProof PhPostDefunc imports Sweep.Clients.Transfer.ctBeforeMod) ->
  (0 lA : LinkedProof PhPostDefunc imports Sweep.Clients.Transfer.ordinaryAfter) ->
  (0 workerLaw : (oracle : HostOracle) -> (0 ok : ValidOracle imports oracle) ->
    (h : Heap) -> (0 ent : LegalEntry Sweep.Clients.Transfer.ctBeforeMod [0] Sweep.Clients.Transfer.ctWorkerB [] h) ->
    RunsEquiv (\k => runFnWith oracle k Sweep.Clients.Transfer.ctBeforeMod.fns Sweep.Clients.Transfer.ctWorkerB [] h)
              (\k => observeResult (UnboxResult 0 Sweep.Clients.Contracts.clientI64)
                      (runFnWith oracle k Sweep.Clients.Transfer.ordinaryAfter.fns Sweep.Clients.Transfer.ctWorkerA [] h))) ->
  (0 callerLaw : FnModLaw (MkLinkedMod {plain=[0]} Sweep.Clients.Transfer.ctBeforeMod lB)
                          (MkLinkedMod {plain=[0]} Sweep.Clients.Transfer.ordinaryAfter lA)
                          Sweep.Clients.Transfer.ctCallerB Sweep.Clients.Transfer.ordinaryCaller) ->
  ModulePlan imports PhPostDefunc PhPostDefunc [0] Sweep.Clients.Transfer.ordinaryPlans
             Sweep.Clients.Transfer.ctBeforeMod Sweep.Clients.Transfer.ordinaryAfter lB lA
             [Sweep.Clients.Transfer.ctWorkerB, Sweep.Clients.Transfer.ctCallerB] [Sweep.Clients.Transfer.ctWorkerA, Sweep.Clients.Transfer.ordinaryCaller]
ordinaryPlan lB lA workerLaw callerLaw =
  MPCons (MEPlanned {beforeFn=ctWorkerB} {afterFn=ctWorkerA} {result=UnboxResult 0 clientI64}
            (\case Here impossible) Refl [] [] PlanNil Refl Refl Refl (Here, Here, Refl)
            ordinarySites (Right CallsNil) (\o, ok, _, _, PVNil, h, ent => workerLaw o ok h ent))
    (MPCons (MECaller ctCallerB ordinaryCaller Refl Refl Refl Refl (Right ordinaryEdges) callerLaw) MPNil)

0 ctIdNeq : {0 a, b : FnId} -> (a.ordinal = b.ordinal -> Void) -> Not (a = b)
ctIdNeq f eq = f (cong (.ordinal) eq)

0 ctDistinctPair : {0 a, b : FnGraph} -> (b.fnId.ordinal = a.fnId.ordinal -> Void) -> DistinctFnIds [a,b]
ctDistinctPair apart = DFCons [ctIdNeq apart] (DFCons [] DFNil)

ctCallerPrePack, ctDenseCaller : FnGraph
ctCallerPrePack = ctTailCaller "ct_caller" ctArgB ctSiteB
ctDenseCaller = ctTailCaller "ct_dense" (idAt 1) (idAt 0)

0 ctDensePackOk : DensePackedSite Sweep.Clients.Transfer.ctDenseCaller Sweep.Clients.Transfer.ctDenseCaller (idAt 0) (idAt 0)
ctDensePackOk = DensePackId Refl

0 ctDensePackWrongGraphRejected :
  DensePackedSite Sweep.Clients.Transfer.ctDenseCaller Sweep.Clients.Transfer.ctCallerA (idAt 0) (idAt 0) -> Void
ctDensePackWrongGraphRejected (DensePackRun notDense _ _) = absurd notDense

0 ctDensePackWrongSiteRejected :
  DensePackedSite Sweep.Clients.Transfer.ctDenseCaller Sweep.Clients.Transfer.ctDenseCaller (idAt 0) (idAt 1) -> Void
ctDensePackWrongSiteRejected (DensePackRun notDense _ _) = absurd notDense

-- Deleting the root region must not turn it into a valid zero-argument root.
0 ctMissingRootFn : FnGraph
ctMissingRootFn = { regions := [] } ctWorkerA

0 ctMissingRootSpecsRejected :
  RootParamSpecs Sweep.Clients.Transfer.ctMissingRootFn = RootParamSpecs Sweep.Clients.Transfer.ctWorkerA -> Void
ctMissingRootSpecsRejected eq = case eq of {}

0 ctDistinctBefore : DistinctFnIds Sweep.Clients.Transfer.ctBeforeMod.fns
ctDistinctBefore = ctDistinctPair (\case Refl impossible)

0 ctDistinctAfter : DistinctFnIds Sweep.Clients.Transfer.ctAfterMod.fns
ctDistinctAfter = ctDistinctPair (\case Refl impossible)

parameters {0 imports : RustRegistry} {0 hw : HwTarget}
           (0 lB : LinkedProof PhPostArrays imports Sweep.Clients.Transfer.ctBeforeMod)
           (0 lA : LinkedProof PhPostArrays imports Sweep.Clients.Transfer.ctAfterMod)
           (0 packEq : DensePackedSite Sweep.Clients.Transfer.ctCallerPrePack Sweep.Clients.Transfer.ctCallerA
                                       Sweep.Clients.Transfer.ctSiteB Sweep.Clients.Transfer.ctSiteA)
           (0 callerSteps : DirectCallerStepProof
               (MkLinkedMod {plain = plainAt Nothing hw Sweep.Clients.Transfer.ctBeforeMod} Sweep.Clients.Transfer.ctBeforeMod lB)
               (MkLinkedMod {plain = plainAt Nothing hw Sweep.Clients.Transfer.ctBeforeMod} Sweep.Clients.Transfer.ctAfterMod lA)
               Sweep.Clients.Transfer.ctCallerB Sweep.Clients.Transfer.ctCallerA)
  0 ctPosPlan : ModulePlan imports PhPostArrays PhPostArrays (plainAt Nothing hw Sweep.Clients.Transfer.ctBeforeMod)
                 Sweep.Transfer.noPlans Sweep.Clients.Transfer.ctBeforeMod Sweep.Clients.Transfer.ctAfterMod lB lA
                 [Sweep.Clients.Transfer.ctCallerB, Sweep.Clients.Transfer.ctWorkerB]
                 [Sweep.Clients.Transfer.ctCallerA, Sweep.Clients.Transfer.ctWorkerA]
  ctPosPlan =
    MPCons (MECoupledTransfer
      (MkCoupledTransferEdit ctCallerB ctCallerPrePack ctCallerA ctWorkerB ctWorkerA 0 ctSiteB ctSiteA
        (ctIdNeq (\case Refl impossible)) Refl Refl (\case Here impossible) Refl Refl
        (Left (\_ => Refl)) (Left (\_ => Refl)) Refl Refl Refl Refl Refl
        [Refl, Refl]
        (ctCallB ** (Here, Refl, Refl))
        [[(), (), ()], [Right (Refl, Refl, Refl), (), ()]]
        packEq
        (ctTailA ** (Here, Refl, Refl))
        [[(), ()], [Refl]]
        callerSteps)) MPNil

  0 ctPosTransfer : {0 src : Subject hw imports} ->
    Revision src Nothing Nothing PhPostArrays PhPostArrays Sweep.Clients.Transfer.ctBeforeMod Sweep.Clients.Transfer.ctAfterMod
  ctPosTransfer =
    commitModuleStep Refl lB lA Sweep.Transfer.noPlans Sweep.Transfer.noRootNoPlans Refl
      [Evidence ctCallerB (There Here, Refl)] ctDistinctBefore ctDistinctAfter
      (PermSwap ctCallerB ctWorkerB []) (PermSwap ctCallerA ctWorkerA []) ctPosPlan

  0 ctPosObs :
    LinkedModuleObs (MkLinkedMod {plain = plainAt Nothing hw Sweep.Clients.Transfer.ctBeforeMod} Sweep.Clients.Transfer.ctBeforeMod lB)
                    (MkLinkedMod {plain = plainAt Nothing hw Sweep.Clients.Transfer.ctBeforeMod} Sweep.Clients.Transfer.ctAfterMod lA)
  ctPosObs = moduleStepObs [Evidence ctCallerB (There Here, Refl)] ctDistinctBefore ctDistinctAfter
               (PermSwap ctCallerB ctWorkerB []) (PermSwap ctCallerA ctWorkerA []) ctPosPlan

  0 ctPosRootAbi :
    (f1 : FnGraph ** f2 : FnGraph **
      ( find (\g => g.fnId == Sweep.Clients.Transfer.ctCallerId) Sweep.Clients.Transfer.ctBeforeMod.fns = Just f1
      , find (\g => g.fnId == Sweep.Clients.Transfer.ctCallerId) Sweep.Clients.Transfer.ctAfterMod.fns = Just f2
      , RootParamSpecs f2 = RootParamSpecs f1
      , f2.retTy = f1.retTy ))
  ctPosRootAbi =
    let 0 SameRootAbi f1 f2 hit1 hit2 specs result =
          moduleStepRootAbi [Evidence ctCallerB (There Here, Refl)] ctDistinctBefore ctDistinctAfter
            (PermSwap ctCallerB ctWorkerB []) (PermSwap ctCallerA ctWorkerA []) ctPosPlan ctCallerId Here
    in (f1 ** f2 ** (hit1, hit2, specs, result))

-- The same fold step retires both the observer and the producer.
ctFoldProdId : FnId
ctFoldProdId = Builtin.fst (allot (widen emptyBound ctFoldRetId))

ctFoldProdFn, ctFoldGenFn, ctFoldRetFn : FnGraph
ctFoldProdFn = { fnId := ctFoldProdId, fnName := "ct_fold_prod" } ctWorkerB
ctFoldGenFn  = { fnId := ctFoldGenId, fnName := "ct_fold_gen" } ctWorkerA
ctFoldRetFn  = { fnId := ctFoldRetId, fnName := "ct_fold_ret" } ctWorkerA

ctFoldCaller : UOpId -> FnId -> FnGraph
ctFoldCaller site callee = MkFnGraph ctCallerId "ct_fold_caller" clientI64 ctRgnC
  [(mkStmtNode site clientI64 ctRgnC [] (InstCall callee) {result = Refl}).node,
   (mkTermNode ctRetC ctRgnC [site] InstReturn).node]
  [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [site] ctRetC]

ctFoldCallerB, ctFoldCallerA : FnGraph
ctFoldCallerB = ctFoldCaller ctSiteB ctFoldRetId
ctFoldCallerA = ctFoldCaller ctSiteA ctFoldGenId

ctFoldBeforeMod, ctFoldAfterMod : UIRModule
ctFoldBeforeMod = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldProdId) ctSumDefs [] [ctFoldCallerB, ctFoldRetFn, ctFoldProdFn]
ctFoldAfterMod  = MkUIRModule (ctCallerId ::: []) (widen emptyBound ctFoldProdId) ctSumDefs [] [ctFoldCallerA, ctFoldGenFn]

0 ctFoldDead : {0 fn : FnId} -> Not (Sweep.Clients.Transfer.ctFoldGenId = fn) ->
               UnreferencedIn fn Sweep.Clients.Transfer.ctFoldAfterMod.fns
ctFoldDead other _ Here _ Here _ Refl eq = other eq
ctFoldDead _ _ Here _ (There Here) _ eq _ = absurd eq
ctFoldDead _ _ Here _ (There (There p)) _ _ _ = absurd p
ctFoldDead _ _ (There Here) _ Here _ eq _ = absurd eq
ctFoldDead _ _ (There Here) _ (There Here) _ eq _ = absurd eq
ctFoldDead _ _ (There Here) _ (There (There p)) _ _ _ = absurd p
ctFoldDead _ _ (There (There p)) _ _ _ _ _ = absurd p

0 ctPosFoldsOnly :
  {0 imports : RustRegistry} -> {0 hw : HwTarget} -> {0 src : Subject hw imports} ->
  (0 lB : LinkedProof PhPostArrays imports Sweep.Clients.Transfer.ctFoldBeforeMod) ->
  (0 lA : LinkedProof PhPostArrays imports Sweep.Clients.Transfer.ctFoldAfterMod) ->
  (0 callerObs : FnModLaw (MkLinkedMod {plain = plainAt Nothing hw Sweep.Clients.Transfer.ctFoldBeforeMod} Sweep.Clients.Transfer.ctFoldBeforeMod lB)
                          (MkLinkedMod {plain = plainAt Nothing hw Sweep.Clients.Transfer.ctFoldBeforeMod} Sweep.Clients.Transfer.ctFoldAfterMod lA)
                          Sweep.Clients.Transfer.ctFoldCallerB Sweep.Clients.Transfer.ctFoldCallerA) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays Sweep.Clients.Transfer.ctFoldBeforeMod Sweep.Clients.Transfer.ctFoldAfterMod
ctPosFoldsOnly lB lA callerObs =
  let 0 genOrigin : GeneratedWorkerOrigin Sweep.Clients.Transfer.ctFoldBeforeMod Sweep.Clients.Transfer.ctFoldGenFn
      genOrigin = FoldWorkerOrigin ctFoldProdFn ctFoldRetFn 0
                    (There (There Here)) (There Here)
                    [ctIdNeq (\case Refl impossible), ctIdNeq (\case Refl impossible), ctIdNeq (\case Refl impossible)]
                    Refl Refl Refl [Refl, Refl]
      0 plan : ModulePlan imports PhPostArrays PhPostArrays (plainAt Nothing hw Sweep.Clients.Transfer.ctFoldBeforeMod) Sweep.Transfer.noPlans
                          Sweep.Clients.Transfer.ctFoldBeforeMod Sweep.Clients.Transfer.ctFoldAfterMod lB lA
                          [Sweep.Clients.Transfer.ctFoldCallerB, Sweep.Clients.Transfer.ctFoldRetFn, Sweep.Clients.Transfer.ctFoldProdFn]
                          [Sweep.Clients.Transfer.ctFoldCallerA, Sweep.Clients.Transfer.ctFoldGenFn]
      plan = MPCons (MECaller ctFoldCallerB ctFoldCallerA Refl Refl Refl Refl (Left (\_ => Refl)) callerObs)
               (MPCons (MERetire ctFoldRetFn (\case Here impossible) Refl (ctFoldDead (ctIdNeq (\case Refl impossible))))
                 (MPCons (MERetire ctFoldProdFn (\case Here impossible) Refl (ctFoldDead (ctIdNeq (\case Refl impossible))))
                   (MPCons (MEGenerate ctFoldGenFn (\case Here impossible) Refl (Left (\_ => Refl)) genOrigin) MPNil)))
  in commitModuleStep Refl lB lA Sweep.Transfer.noPlans Sweep.Transfer.noRootNoPlans Refl
       [Evidence ctFoldCallerB (Here, Refl)]
       (DFCons [ctIdNeq (\case Refl impossible), ctIdNeq (\case Refl impossible)]
         (ctDistinctPair (\case Refl impossible)))
       (ctDistinctPair (\case Refl impossible))
       (permRefl _) (permRefl _) plan

-- Negative #1: HQ 17:00/17:06 critical soundness control —
-- different result constant (True vs False) with identical signature, identical graph shape,
-- and a real tail jump CANNOT satisfy `RunsEquiv` or obtain `CoupledTransferEdit`.
wcSumDefs : List (Nat, List (List Ty))
wcSumDefs = [(0, [[TBool]])]

wcFldB, wcLitT, wcLitF, wcRetWA : UOpNode
wcFldB  = (mkStmtNode ctFld TBool ctRgnC [ctSiteB] (InstField 0 0 0)).node
wcLitT  = (mkPureNode ctLit10 TBool ctRgnW [] (InstConst (CBool True))).node
wcLitF  = (mkPureNode ctLit20 TBool ctRgnW [] (InstConst (CBool False))).node
wcRetWA = (mkTermNode ctRetW ctRgnW [ctLit20] InstReturn).node

wcCallerB, wcCallerA, wcWorkerB, wcWorkerA : FnGraph
wcCallerB = MkFnGraph ctCallerId "wc_caller" TBool ctRgnC
              [ctCallB, wcFldB, ctRetCB]
              [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [ctSiteB, ctFld] ctRetC]
wcCallerA = MkFnGraph ctCallerId "wc_caller" TBool ctRgnC
              [ctTailA]
              [MkRegionNode ctRgnC Nothing RgnFnBody [] [] [] ctSiteA]
wcWorkerB = { fnName := "wc_worker", nodes := [wcLitT, ctConB, ctRetWB] } ctWorkerB
wcWorkerA = MkFnGraph ctWorkerId "wc_worker" TBool ctRgnW
              [wcLitF, wcRetWA]
              [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctLit20] ctRetW]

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
                     evalRegionWith oracle 1 acc Sweep.Clients.Transfer.wcBeforeMod.fns Sweep.Clients.Transfer.wcWorkerB
                       Sweep.Clients.Transfer.wcWorkerB.root [] (MkScope [] []) UOp.Eval.emptyHeap
                       = Right ((TSum 0 ** VCell (At 1)), Sweep.Clients.Transfer.wcCellHeap, MkFuelRem 0 le))
evalWorkerTrue _ (Access _) with (irrelevantEq (equalNatSound 0 0 Refl))
  _ | Refl = (_ ** Refl)

0 evalBeforeTrueStep : (oracle : HostOracle) -> (0 acc : Accessible LT 2) ->
                       (le : LTE 0 2 **
                         evalRegionWith oracle 2 acc Sweep.Clients.Transfer.wcBeforeMod.fns Sweep.Clients.Transfer.wcCallerB
                           Sweep.Clients.Transfer.wcCallerB.root [] (MkScope [] []) UOp.Eval.emptyHeap
                           = Right ((TBool ** VBool True), Sweep.Clients.Transfer.wcCellHeap, MkFuelRem 0 le))
evalBeforeTrueStep oracle (Access rec) with (irrelevantEq (equalNatSound 0 0 Refl))
  _ | Refl with (evalWorkerTrue oracle (rec 1 (LTESucc reflexive)))
    _ | (_ ** eqW) = rewrite eqW in rewrite decEqSum0 in (_ ** Refl)

0 evalBeforeTrue : (oracle : HostOracle) ->
                   runFnWith oracle 2 Sweep.Clients.Transfer.wcBeforeMod.fns Sweep.Clients.Transfer.wcCallerB [] UOp.Eval.emptyHeap
                     = OutReturned (TBool ** VBool True) Sweep.Clients.Transfer.wcCellHeap
evalBeforeTrue oracle =
  let 0 (_ ** eq) = evalBeforeTrueStep oracle (sizeAccessible (the Nat 2))
  in rewrite eq in Refl

0 evalAfterFuel0 : (oracle : HostOracle) ->
                   runFnWith oracle Z Sweep.Clients.Transfer.wcAfterMod.fns Sweep.Clients.Transfer.wcCallerA [] UOp.Eval.emptyHeap
                     = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
evalAfterFuel0 _ = Refl

0 evalAfterFuel1 : (oracle : HostOracle) ->
                   runFnWith oracle (S Z) Sweep.Clients.Transfer.wcAfterMod.fns Sweep.Clients.Transfer.wcCallerA [] UOp.Eval.emptyHeap
                     = OutFault FaultOutOfFuel UOp.Eval.emptyHeap
evalAfterFuel1 oracle with (sizeAccessible (the Nat 1))
  _ | Access _ = Refl

0 evalAfterFalse : (oracle : HostOracle) -> (j : Nat) ->
                   runFnWith oracle (S (S j)) Sweep.Clients.Transfer.wcAfterMod.fns Sweep.Clients.Transfer.wcCallerA [] UOp.Eval.emptyHeap
                     = OutReturned (TBool ** VBool False) UOp.Eval.emptyHeap
evalAfterFalse oracle j with (sizeAccessible (S (S j)))
  _ | Access rec with (rec (S j) (LTESucc reflexive))
    _ | Access _ = Refl

0 wcWrongConstNoRunsEquiv :
  (oracle : HostOracle) ->
  RunsEquiv (\k => runFnWith oracle k Sweep.Clients.Transfer.wcBeforeMod.fns Sweep.Clients.Transfer.wcCallerB [] UOp.Eval.emptyHeap)
            (\k => runFnWith oracle k Sweep.Clients.Transfer.wcAfterMod.fns Sweep.Clients.Transfer.wcCallerA [] UOp.Eval.emptyHeap) ->
  Void
wcWrongConstNoRunsEquiv oracle (_, fwd, _, _, _) =
  let 0 eqB = evalBeforeTrue oracle
  in go eqB (fwd 2 (rewrite eqB in FinRet))
  where
    0 checkRet : MatchObs (OutReturned (TBool ** VBool True) Sweep.Clients.Transfer.wcCellHeap)
                          (OutReturned (TBool ** VBool False) UOp.Eval.emptyHeap)
                          FinRet FinRet -> Void
    checkRet (_ ** (_, ObsScalar _ eq, _, _)) = wcValTrueNeqFalse eq

    0 matchRet : {0 o1, o2 : EvalOutcome} ->
                 (0 e1 : o1 = OutReturned (TBool ** VBool True) Sweep.Clients.Transfer.wcCellHeap) ->
                 (0 e2 : o2 = OutReturned (TBool ** VBool False) UOp.Eval.emptyHeap) ->
                 (0 f1 : Finished o1) -> (0 f2 : Finished o2) ->
                 MatchObs o1 o2 f1 f2 -> Void
    matchRet Refl Refl FinRet FinRet m = checkRet m

    0 go : (0 eqB : runFnWith oracle 2 Sweep.Clients.Transfer.wcBeforeMod.fns Sweep.Clients.Transfer.wcCallerB [] UOp.Eval.emptyHeap
                      = OutReturned (TBool ** VBool True) Sweep.Clients.Transfer.wcCellHeap) ->
           (k2 : Nat ** fin2 : Finished (runFnWith oracle k2 Sweep.Clients.Transfer.wcAfterMod.fns Sweep.Clients.Transfer.wcCallerA [] UOp.Eval.emptyHeap) **
            MatchObs (runFnWith oracle 2 Sweep.Clients.Transfer.wcBeforeMod.fns Sweep.Clients.Transfer.wcCallerB [] UOp.Eval.emptyHeap)
                     (runFnWith oracle k2 Sweep.Clients.Transfer.wcAfterMod.fns Sweep.Clients.Transfer.wcCallerA [] UOp.Eval.emptyHeap)
                     (rewrite eqB in FinRet) fin2) -> Void
    go _ (Z ** fin2 ** _) = noFinFuel (evalAfterFuel0 oracle) fin2
    go _ (S Z ** fin2 ** _) = noFinFuel (evalAfterFuel1 oracle) fin2
    go eqB (S (S j) ** fin2 ** m) =
      matchRet eqB (evalAfterFalse oracle j) (rewrite eqB in FinRet) fin2 m

0 wcWrongConstBlocked :
  {0 imports : RustRegistry} -> {0 plain : List Nat} -> {0 plans : CalleePlans} ->
  {0 lB : LinkedProof PhPostArrays imports Sweep.Clients.Transfer.wcBeforeMod} ->
  {0 lA : LinkedProof PhPostArrays imports Sweep.Clients.Transfer.wcAfterMod} ->
  (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
  (0 entry : LegalEntry Sweep.Clients.Transfer.wcBeforeMod plain Sweep.Clients.Transfer.wcCallerB [] UOp.Eval.emptyHeap) ->
  (edit : CoupledTransferEdit imports PhPostArrays PhPostArrays plain plans Sweep.Clients.Transfer.wcBeforeMod Sweep.Clients.Transfer.wcAfterMod lB lA) ->
  (0 eqB : edit.callerBefore = Sweep.Clients.Transfer.wcCallerB) ->
  (0 eqA : edit.callerAfter = Sweep.Clients.Transfer.wcCallerA) ->
  Void
wcWrongConstBlocked oracle okO entry edit eqB eqA =
  let 0 obs0 = stepProofToFnModLaw edit.callerSteps
      0 obs1 = replace {p = \f => FnModLaw (MkLinkedMod {plain} wcBeforeMod lB) (MkLinkedMod {plain} wcAfterMod lA) f edit.callerAfter} eqB obs0
      0 obs2 = replace {p = \g => FnModLaw (MkLinkedMod {plain} wcBeforeMod lB) (MkLinkedMod {plain} wcAfterMod lA) wcCallerB g} eqA obs1
  in wcWrongConstNoRunsEquiv oracle (obs2 oracle okO [] UOp.Eval.emptyHeap entry)

-- Negative #2: second caller rejected by NoOtherCallToNode
0 ctSecondCallerRejected :
  All (NoOtherCallToNode Sweep.Clients.Transfer.ctWorkerId Sweep.Clients.Transfer.ctCallerId Sweep.Clients.Transfer.ctSiteB Sweep.Clients.Transfer.ctCallerSecond)
      Sweep.Clients.Transfer.ctCallerSecond.nodes -> Void
ctSecondCallerRejected (bad :: _) = case bad of
  Left (eq, _) => absurd (cong (.ordinal) eq)
  Right (eq, _, _) => absurd (cong (.ordinal) eq)

-- Negative #3: non-tail self-recursive call in worker rejected by NoOtherCallToNode
ctSelfNonTailWorker : FnGraph
ctSelfNonTailWorker =
  MkFnGraph ctWorkerId "ct_self_nontail" (TSum 0) ctRgnW
    [(mkStmtNode ctSiteB (TSum 0) ctRgnW [] (InstCall ctWorkerId) {result = Refl}).node,
     (mkTermNode ctRetW ctRgnW [ctSiteB] InstReturn).node]
    [MkRegionNode ctRgnW Nothing RgnFnBody [] [] [ctSiteB] ctRetW]

0 ctNonTailSelfRejected :
  All (NoOtherCallToNode Sweep.Clients.Transfer.ctWorkerId Sweep.Clients.Transfer.ctCallerId Sweep.Clients.Transfer.ctSiteB Sweep.Clients.Transfer.ctSelfNonTailWorker)
      Sweep.Clients.Transfer.ctSelfNonTailWorker.nodes -> Void
ctNonTailSelfRejected (bad :: _) = case bad of
  Left (_, eqKind) => case eqKind of {}
  Right (eqOwner, _, _) => absurd (cong (.ordinal) eqOwner)

-- Negative #4: surviving rebuilt sum in workerAfter rejected
0 ctRebuiltSumRejected :
  NoFreshSumAlloc 0 Sweep.Clients.Transfer.ctWorkerRebuilt -> Void
ctRebuiltSumRejected (_ :: bad :: _) = absurd bad

-- Negative #4b (HQ 17:17): FoldWorkerOrigin rejects a worker that rebuilds the retired sum
-- and DerivedWorkerOrigin rejects reusing an existing module function id.
ctWorkerRebuiltFold : FnGraph
ctWorkerRebuiltFold = { fnId := ctFoldProdId, fnName := "ct_fold_rebuilt" } ctWorkerRebuilt

0 ctFoldOriginRebuiltSumRejected :
  GeneratedWorkerOrigin Sweep.Clients.Transfer.ctFoldBeforeMod Sweep.Clients.Transfer.ctWorkerRebuiltFold -> Void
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
  {0 lB : LinkedProof PhPostArrays imports Sweep.Clients.Transfer.ctBeforeMod} ->
  {0 lA : LinkedProof PhPostArrays imports Sweep.Clients.Transfer.ctAfterMod} ->
  ModuleEntry imports PhPostArrays PhPostArrays plain plans Sweep.Clients.Transfer.ctBeforeMod Sweep.Clients.Transfer.ctAfterMod lB lA
              [Sweep.Clients.Transfer.ctCallerB] [] -> Void
ctRetireRootRejected (MERetire _ nonRoot _ _) = nonRoot Here
