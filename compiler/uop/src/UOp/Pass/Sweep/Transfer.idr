-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep.Transfer

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import UOp.Arena
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Eval
import UOp.Proofs.Eval
import UOp.Proofs.Pass.Sweep
import UOp.ExtSym
import UOp.Pass.Sweep.Edits
import UOp.Pass.Body
import UOp.Pass.Layout
import UOp.Pass.Transition
import UOp.Pass.Inline.Graph
import UOp.Pass.Inline.Util
import UOp.Pass.Defunc.Types
import UOp.Pass.DirectResult

%hide UOp.Arena.before
%hide UOp.Eval.place
%hide UOp.Eval.plain
%default total

public export
0 UnreferencedIn : FnId -> List FnGraph -> Type
UnreferencedIn fn gs = (h : FnGraph) -> Elem h gs -> (n : UOpNode) -> Elem n h.nodes ->
                       (ct : CallTarget) -> directCall n = Just ct -> Not (ct.callee = fn)

public export
data ParamEdit : BlockArg -> List BlockArg -> Type where
  KeepArg : (a : BlockArg) -> ParamEdit a [a]
  DropArg : (a : BlockArg) -> (0 safe : Either (a.argMode = Borrow) (isManagedTy a.argTy = False)) -> ParamEdit a []
  SplitArg : (a : BlockArg) -> (sid : Nat) -> (0 isSum : a.argTy = TSum sid) -> (fields : List BlockArg) ->
             (0 modes : All (\f => f.argMode = a.argMode) fields) -> (0 nonUniq : Not (a.argMode = Unique)) -> ParamEdit a fields
  BorrowArg : (a : BlockArg) -> (0 owned : a.argMode = Owned) -> ParamEdit a [{ argMode := Borrow } a]

public export
data SigPlan : List BlockArg -> List BlockArg -> Type where
  PlanNil : SigPlan [] []
  PlanCons : ParamEdit a bs -> SigPlan as cs -> SigPlan (a :: as) (bs ++ cs)

-- A result change is shared by the definition and every incoming edge.
-- Reconstruct its old observation only in the erased simulation law.
public export
data ResultPlan : Ty -> Ty -> Type where
  KeepResult : ResultPlan t t
  UnboxResult : (sid : Nat) -> (field : Ty) -> ResultPlan (TSum sid) field

public export
0 ResultLayout : List (Nat, List (List Ty)) -> List Nat -> ResultPlan x y -> Type
ResultLayout _ _ KeepResult = ()
ResultLayout sums plain (UnboxResult sid field) =
  (Elem (sid, [[field]]) sums, Elem sid plain, slotElementOk RetainSlot field = True)

public export
0 observeResult : ResultPlan x y -> EvalOutcome -> EvalOutcome
observeResult KeepResult out = out
observeResult (UnboxResult sid _) (OutReturned v h) = OutReturned (TSum sid ** VPlain sid 0 [v]) h
observeResult (UnboxResult _ _) out = out

public export
data CallPlan : Type where
  PlanCall : {0 old, new : List BlockArg} -> {0 x, y : Ty} ->
             SigPlan old new -> ResultPlan x y -> CallPlan

public export
CalleePlans : Type
CalleePlans = FnId -> Maybe CallPlan

public export
data SplitField : (0 before, after : FnGraph) -> (0 sid : Nat) -> (0 oldArg : UOpId) ->
                  (0 idx : Nat) -> (0 f : BlockArg) -> (0 newArg : UOpId) -> Type where
  FromProjected : (nd : UOpNode) -> Elem nd after.nodes -> (0 hit : nd.instr = InstField sid 0 idx) ->
                  (0 src : nd.src = [oldArg]) -> (0 ty : nd.ty = f.argTy) -> (0 eq : nd.nodeId = newArg) ->
                  SplitField before after sid oldArg idx f newArg
  FromKnownCon : (nd : UOpNode) -> Elem nd before.nodes -> (0 hit : nd.instr = InstCon sid 0 FreshCell) ->
                 (0 def : nd.nodeId = oldArg) -> (0 src : listNth idx nd.src = Just newArg) ->
                 SplitField before after sid oldArg idx f newArg

public export
data SplitActuals : (0 before, after : FnGraph) -> (0 sid : Nat) -> (0 oldArg : UOpId) ->
                    (0 idx : Nat) -> (0 fields : List BlockArg) -> (0 newArgs : List UOpId) -> Type where
  SANil : SplitActuals before after sid oldArg idx [] []
  SACons : SplitField before after sid oldArg idx f w -> SplitActuals before after sid oldArg (S idx) fs ws ->
           SplitActuals before after sid oldArg idx (f :: fs) (w :: ws)

public export
data ActualsMap : (0 before, after : FnGraph) -> (0 binds : List (UOpId, Ty)) ->
                  (0 old, new : List BlockArg) -> SigPlan old new -> (0 oldArgs, newArgs : List UOpId) -> Type where
  MapNil : ActualsMap before after binds [] [] PlanNil [] []
  MapKeep : ActualsMap before after binds as cs rest us vs ->
            ActualsMap before after binds (a :: as) (a :: cs) (PlanCons (KeepArg a) rest) (u :: us) (u :: vs)
  MapBorrow : ActualsMap before after binds as cs rest us vs ->
              ActualsMap before after binds (a :: as) ({ argMode := Borrow } a :: cs) (PlanCons (BorrowArg a own) rest) (u :: us) (u :: vs)
  MapDrop : (0 tot : TotalDemand before binds u) -> ActualsMap before after binds as cs rest us vs ->
            ActualsMap before after binds (a :: as) cs (PlanCons (DropArg a sd) rest) (u :: us) vs
  MapSplit : SplitActuals before after sid u 0 fs ws -> ActualsMap before after binds as cs rest us vs ->
             ActualsMap before after binds (a :: as) (fs ++ cs) (PlanCons (SplitArg a sid isSum fs ms nu) rest) (u :: us) (ws ++ vs)

public export
directCalls : FnGraph -> List (UOpNode, CallTarget)
directCalls fg = mapMaybe (\n => map (n,) (directCall n)) fg.nodes

public export
0 ReadsPayload : Nat -> Ty -> UOpId -> UOpNode -> Type
ReadsPayload sid field u n = (n.instr = InstField sid 0 0, n.src = [u], n.ty = field)

public export
0 ResultAtCall : ResultPlan x y -> FnGraph -> CallTarget -> UOpNode -> UOpNode -> Type
ResultAtCall KeepResult _ _ n n' = n'.ty = n.ty
ResultAtCall (UnboxResult sid field) caller ct n n' =
  (ct.kind = DirectCall, n.ty = TSum sid, n'.ty = field,
   Exists (\use => (Elem use caller.nodes, ReadsPayload sid field n.nodeId use)),
   All (\use => Elem n.nodeId use.src -> ReadsPayload sid field n.nodeId use) caller.nodes)

public export
data CallsAligned : (0 plans : CalleePlans) -> (0 before, after : FnGraph) ->
                    List (UOpNode, CallTarget) -> List (UOpNode, CallTarget) -> Type where
  CallsNil : CallsAligned plans before after [] []
  CallsKept : (0 none : plans ct.callee = Nothing) -> (0 same : n' = n) ->
              CallsAligned plans before after oldCs newCs -> CallsAligned plans before after ((n, ct) :: oldCs) ((n', ct) :: newCs)
  CallsEdit : (0 entry : plans ct.callee = Just (PlanCall plan result)) ->
              (0 sameId : n'.nodeId = n.nodeId) -> (0 sameHome : n'.home = n.home) ->
              (0 uses : ResultAtCall result before ct n n') ->
              (0 mapped : ActualsMap before after (inScopeAt before n.home n.nodeId) old new plan n.src n'.src) ->
              CallsAligned plans before after oldCs newCs -> CallsAligned plans before after ((n, ct) :: oldCs) ((n', ct) :: newCs)

public export
data PlanValsRel : (0 old, new : List BlockArg) -> SigPlan old new -> List Val -> List Val -> Type where
  PVNil : PlanValsRel [] [] PlanNil [] []
  PVKeep : PlanValsRel as cs rest xs ys -> PlanValsRel (a :: as) (a :: cs) (PlanCons (KeepArg a) rest) (x :: xs) (x :: ys)
  PVBorrow : PlanValsRel as cs rest xs ys -> PlanValsRel (a :: as) ({ argMode := Borrow } a :: cs) (PlanCons (BorrowArg a own) rest) (x :: xs) (x :: ys)
  PVDrop : PlanValsRel as cs rest xs ys -> PlanValsRel (a :: as) cs (PlanCons (DropArg a sd) rest) (x :: xs) ys
  PVSplit : (0 eqTypes : map DPair.fst ws = map (.argTy) fs) -> PlanValsRel as cs rest xs ys ->
            PlanValsRel (a :: as) (fs ++ cs) (PlanCons (SplitArg a sid isSum fs ms nu) rest) ((TSum sid ** VPlain sid 0 ws) :: xs) (ws ++ ys)

public export
noPlans : CalleePlans
noPlans = const Nothing

export
0 noRootNoPlans : (fn : FnId) -> isJust (Sweep.Transfer.noPlans fn) = True -> Not (Elem fn rs)
noRootNoPlans _ eq = absurd eq

public export
0 CallRespectsPlans : (0 plans : CalleePlans) -> (0 before, after : FnGraph) -> Type
CallRespectsPlans plans before after =
  Either ((fn : FnId) -> plans fn = Nothing)
         (CallsAligned plans before after (directCalls before) (directCalls after))

public export
data GeneratedWorkerOrigin : (0 before : UIRModule) -> (0 g : FnGraph) -> Type where
  FoldWorkerOrigin : {0 g : FnGraph} ->
                     (0 prodFn, obsFn : FnGraph) -> (0 sid : Nat) ->
                     (0 prodIn : Elem prodFn before.fns) ->
                     (0 obsIn : Elem obsFn before.fns) ->
                     (0 freshId : All (\f => Not (f.fnId = g.fnId)) before.fns) ->
                     (0 prodRet : prodFn.retTy = TSum sid) ->
                     (0 obsRet : g.retTy = obsFn.retTy) ->
                     (0 notSum : (g.retTy == TSum sid) = False) ->
                     (0 noAlloc : NoFreshSumAlloc sid g) ->
                     GeneratedWorkerOrigin before g
  DerivedWorkerOrigin : {0 g : FnGraph} ->
                      (0 ownerFn : FnGraph) ->
                      (0 ownerIn : Elem ownerFn before.fns) ->
                      (0 freshId : All (\f => Not (f.fnId = g.fnId)) before.fns) ->
                      (0 reason : IntroReason) ->
                      GeneratedWorkerOrigin before g

public export
data Perm : List a -> List a -> Type where
  PermNil   : Perm [] []
  PermSkip  : (0 x : a) -> Perm xs ys -> Perm (x :: xs) (x :: ys)
  PermSwap  : (0 x, y : a) -> (0 xs : List a) -> Perm (x :: y :: xs) (y :: x :: xs)
  PermTrans : Perm xs ys -> Perm ys zs -> Perm xs zs

export
0 permRefl : (0 xs : List a) -> Perm xs xs
permRefl [] = PermNil
permRefl (x :: xs) = PermSkip x (permRefl xs)

export
0 permSym : Perm xs ys -> Perm ys xs
permSym PermNil = PermNil
permSym (PermSkip x p) = PermSkip x (permSym p)
permSym (PermSwap x y xs) = PermSwap y x xs
permSym (PermTrans p q) = PermTrans (permSym q) (permSym p)

export
0 permElem : Perm xs ys -> Elem x xs -> Elem x ys
permElem PermNil el = absurd el
permElem (PermSkip _ _) Here = Here
permElem (PermSkip _ p) (There el) = There (permElem p el)
permElem (PermSwap _ _ _) Here = There Here
permElem (PermSwap _ _ _) (There Here) = Here
permElem (PermSwap _ _ _) (There (There el)) = There (There el)
permElem (PermTrans p q) el = permElem q (permElem p el)

public export
record CoupledTransferEdit (0 imports : RustRegistry) (0 p, q : Phase) (0 plain : List Nat)
                           (0 plans : CalleePlans)
                           (0 before, after : UIRModule)
                           (0 lBefore : LinkedProof p imports before)
                           (0 lAfter  : LinkedProof q imports after) where
  constructor MkCoupledTransferEdit
  0 callerBefore   : FnGraph
  0 callerPrePack  : FnGraph
  0 callerAfter    : FnGraph
  0 workerBefore   : FnGraph
  0 workerAfter    : FnGraph
  0 sid            : Nat
  0 beforeSiteId   : UOpId
  0 afterSiteId    : UOpId
  0 distinct       : Not (callerBefore.fnId = workerBefore.fnId)
  0 sameCallerId   : callerAfter.fnId = callerBefore.fnId
  0 sameWorkerId   : workerAfter.fnId = workerBefore.fnId
  0 workerNonRoot  : Not (Elem workerBefore.fnId (forget before.roots))
  0 callerNoPlan   : plans callerBefore.fnId = Nothing
  0 workerNoPlan   : plans workerBefore.fnId = Nothing
  0 callerCallsOk  : CallRespectsPlans plans callerBefore callerAfter
  0 workerCallsOk  : CallRespectsPlans plans workerBefore workerAfter
  0 callerSpecsEq  : RootParamSpecs callerAfter = RootParamSpecs callerBefore
  0 callerRetEq    : callerAfter.retTy = callerBefore.retTy
  0 workerOldRet   : workerBefore.retTy = TSum sid
  0 workerNewRet   : workerAfter.retTy = callerBefore.retTy
  0 workerNotSum   : (workerAfter.retTy == TSum sid) = False
  0 noRebuiltSum   : NoFreshSumAlloc sid workerAfter
  0 observedSite   : (nd : UOpNode ** (Elem nd callerBefore.nodes, nd.nodeId = beforeSiteId,
                                       directCall nd = Just (MkCallTarget DirectCall workerBefore.fnId)))
  0 soleBefore     : All (\fg => All (NoOtherCallToNode workerBefore.fnId callerBefore.fnId beforeSiteId fg) fg.nodes) before.fns
  0 sitePacked     : DensePackedSite callerPrePack callerAfter beforeSiteId afterSiteId
  0 tailSite       : (nd : UOpNode ** (Elem nd callerAfter.nodes, nd.nodeId = afterSiteId,
                                       directCall nd = Just (MkCallTarget TailCall workerBefore.fnId)))
  0 onlyTailAfter  : All (\fg => All (OnlyTailCallToNode workerBefore.fnId fg) fg.nodes) after.fns
  0 callerSteps    : DirectCallerStepProof (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) callerBefore callerAfter

public export
data ModuleEntry : (0 imports : RustRegistry) -> (0 p, q : Phase) -> (0 plain : List Nat) ->
                   (0 plans : CalleePlans) ->
                   (0 before, after : UIRModule) ->
                   (0 lBefore : LinkedProof p imports before) -> (0 lAfter : LinkedProof q imports after) ->
                   (0 bs, as : List FnGraph) -> Type where
  -- Even an unchanged caller must respect rewrites of the functions it calls.
  MECaller : (0 beforeFn, afterFn : FnGraph) ->
             (0 noPlan : plans beforeFn.fnId = Nothing) ->
             (0 sameId : afterFn.fnId = beforeFn.fnId) ->
             (0 sameSpecs : RootParamSpecs afterFn = RootParamSpecs beforeFn) ->
             (0 sameRet : afterFn.retTy = beforeFn.retTy) ->
             (0 callsOk : CallRespectsPlans plans beforeFn afterFn) ->
             (0 bodyObs : FnModLaw (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) beforeFn afterFn) ->
             ModuleEntry imports p q plain plans before after lBefore lAfter [beforeFn] [afterFn]
  MEPlanned : {0 beforeFn, afterFn : FnGraph} ->
              (0 nonRoot : Not (Elem beforeFn.fnId (forget before.roots))) ->
              (0 sameId : afterFn.fnId = beforeFn.fnId) ->
              (0 old, new : List BlockArg) ->
              (0 plan : SigPlan old new) ->
              {0 result : ResultPlan beforeFn.retTy afterFn.retTy} ->
              (0 entry : plans beforeFn.fnId = Just (PlanCall plan result)) ->
              (0 oldArgs : beforeFn.rootArgs = Just old) ->
              (0 newArgs : afterFn.rootArgs = Just new) ->
              (0 layout : ResultLayout before.sums plain result) ->
              (0 sites : Group beforeFn afterFn) ->
              (0 callsOk : CallRespectsPlans plans beforeFn afterFn) ->
              (0 bodyOk : (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
                          (xs, ys : List Val) -> PlanValsRel old new plan xs ys ->
                          (h : Heap) -> (0 ent : LegalEntry before plain beforeFn xs h) ->
                          RunsEquiv (\k => runFnWith oracle k before.fns beforeFn xs h)
                                    (\k => observeResult result (runFnWith oracle k after.fns afterFn ys h))) ->
              ModuleEntry imports p q plain plans before after lBefore lAfter [beforeFn] [afterFn]
  MECoupledTransfer : (0 edit : CoupledTransferEdit imports p q plain plans before after lBefore lAfter) ->
                      ModuleEntry imports p q plain plans before after lBefore lAfter
                                  [edit.callerBefore, edit.workerBefore]
                                  [edit.callerAfter, edit.workerAfter]
  MERetire : (0 f : FnGraph) ->
             (0 nonRoot : Not (Elem f.fnId (forget before.roots))) ->
             (0 noPlan : plans f.fnId = Nothing) ->
             (0 dead : UnreferencedIn f.fnId after.fns) ->
             ModuleEntry imports p q plain plans before after lBefore lAfter [f] []
  MEGenerate : (0 g : FnGraph) ->
               (0 nonRoot : Not (Elem g.fnId (forget before.roots))) ->
               (0 noPlan : plans g.fnId = Nothing) ->
               (0 genCallsOk : Either ((fn : FnId) -> plans fn = Nothing)
                                      (All (\(_, ct) => plans ct.callee = Nothing) (directCalls g))) ->
               (0 origin : GeneratedWorkerOrigin before g) ->
               ModuleEntry imports p q plain plans before after lBefore lAfter [] [g]

public export
data ModulePlan : (0 imports : RustRegistry) -> (0 p, q : Phase) -> (0 plain : List Nat) ->
                  (0 plans : CalleePlans) ->
                  (0 before, after : UIRModule) ->
                  (0 lBefore : LinkedProof p imports before) -> (0 lAfter : LinkedProof q imports after) ->
                  (0 bs, as : List FnGraph) -> Type where
  MPNil  : ModulePlan imports p q plain plans before after lBefore lAfter [] []
  MPCons : {0 bs, as, bsRest, asRest : List FnGraph} ->
           (0 entry : ModuleEntry imports p q plain plans before after lBefore lAfter bs as) ->
           (0 rest  : ModulePlan imports p q plain plans before after lBefore lAfter bsRest asRest) ->
           ModulePlan imports p q plain plans before after lBefore lAfter (bs ++ bsRest) (as ++ asRest)

failing "Mismatch between"
  0 keepCannotChangeResult : ResultPlan (TSum 0) TBool
  keepCannotChangeResult = KeepResult

failing "Mismatch between"
  0 otherFieldCannotLicense : ResultLayout [(0, [[TUnit]])] [0] (UnboxResult 0 TBool)
  otherFieldCannotLicense = (Here, Here, Refl)

failing "Mismatch between"
  0 countedCannotLicense : ResultLayout [(0, [[TBool]])] [1] (UnboxResult 0 TBool)
  countedCannotLicense = (Here, Here, Refl)

0 elemAppendSplit : {0 xs, ys : List a} -> Elem x (xs ++ ys) -> Either (Elem x xs) (Elem x ys)
elemAppendSplit {xs = []} el = Right el
elemAppendSplit {xs = _ :: _} Here = Left Here
elemAppendSplit {xs = _ :: _} (There el) = case elemAppendSplit el of
  Left l  => Left (There l)
  Right r => Right r

0 moduleEntryRootIn :
  {0 imports : RustRegistry} -> {0 p, q : Phase} -> {0 plain : List Nat} ->
  {0 plans : CalleePlans} ->
  {0 before, after : UIRModule} ->
  {0 lBefore : LinkedProof p imports before} -> {0 lAfter : LinkedProof q imports after} ->
  {0 bs, as : List FnGraph} ->
  ModuleEntry imports p q plain plans before after lBefore lAfter bs as ->
  (f1 : FnGraph) -> Elem f1 bs -> (rid : FnId) -> f1.fnId = rid -> Elem rid (forget before.roots) ->
  (f2 : FnGraph ** (Elem f2 as, f2.fnId = rid, RootParamSpecs f2 = RootParamSpecs f1, f2.retTy = f1.retTy,
                    FnModLaw (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) f1 f2))
moduleEntryRootIn (MECaller bf af _ sameId sameSpecs sameRet _ law) bf Here rid idEq _ =
  (af ** (Here, trans sameId idEq, sameSpecs, sameRet, law))
moduleEntryRootIn (MECaller _ _ _ _ _ _ _ _) _ (There el) _ _ _ = absurd el
moduleEntryRootIn (MEPlanned nonRoot _ _ _ _ _ _ _ _ _ _ _) _ Here rid idEq isRoot =
  absurd (nonRoot (rewrite idEq in isRoot))
moduleEntryRootIn (MEPlanned _ _ _ _ _ _ _ _ _ _ _ _) _ (There el) _ _ _ = absurd el
moduleEntryRootIn (MECoupledTransfer edit) _ Here rid idEq _ =
  (edit.callerAfter ** (Here, trans edit.sameCallerId idEq, edit.callerSpecsEq, edit.callerRetEq, stepProofToFnModLaw edit.callerSteps))
moduleEntryRootIn (MECoupledTransfer edit) _ (There Here) rid idEq isRoot =
  absurd (edit.workerNonRoot (rewrite idEq in isRoot))
moduleEntryRootIn (MECoupledTransfer _) _ (There (There el)) _ _ _ = absurd el
moduleEntryRootIn (MERetire _ nonRoot _ _) _ Here rid idEq isRoot =
  absurd (nonRoot (rewrite idEq in isRoot))
moduleEntryRootIn (MERetire _ _ _ _) _ (There el) _ _ _ = absurd el
moduleEntryRootIn (MEGenerate _ _ _ _ _) _ el _ _ _ = absurd el

0 modulePlanRootIn :
  {0 imports : RustRegistry} -> {0 p, q : Phase} -> {0 plain : List Nat} ->
  {0 plans : CalleePlans} ->
  {0 before, after : UIRModule} ->
  {0 lBefore : LinkedProof p imports before} -> {0 lAfter : LinkedProof q imports after} ->
  {0 bs, as : List FnGraph} ->
  ModulePlan imports p q plain plans before after lBefore lAfter bs as ->
  (f1 : FnGraph) -> Elem f1 bs -> (rid : FnId) -> f1.fnId = rid -> Elem rid (forget before.roots) ->
  (f2 : FnGraph ** (Elem f2 as, f2.fnId = rid, RootParamSpecs f2 = RootParamSpecs f1, f2.retTy = f1.retTy,
                    FnModLaw (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) f1 f2))
modulePlanRootIn MPNil _ el _ _ _ = absurd el
modulePlanRootIn (MPCons {as} entry rest) f1 el rid idEq isRoot = case elemAppendSplit el of
  Right elR =>
    let (f2 ** (elA, eq2, sp2, rt2, law)) = modulePlanRootIn rest f1 elR rid idEq isRoot
    in (f2 ** (elemAppendRight as elA, eq2, sp2, rt2, law))
  Left elL =>
    let (f2 ** (elA, eq2, sp2, rt2, law)) = moduleEntryRootIn entry f1 elL rid idEq isRoot
    in (f2 ** (elemAppendLeft elA, eq2, sp2, rt2, law))

public export
data RootAbi : (0 before, after : UIRModule) -> (0 rid : FnId) -> Type where
  SameRootAbi : (0 f1, f2 : FnGraph) ->
                (0 hit1 : find (\g => g.fnId == rid) before.fns = Just f1) ->
                (0 hit2 : find (\g => g.fnId == rid) after.fns = Just f2) ->
                (0 params : RootParamSpecs f2 = RootParamSpecs f1) ->
                (0 result : f2.retTy = f1.retTy) -> RootAbi before after rid

parameters {0 imports : RustRegistry} {0 p : Phase} {0 q : Phase} {0 plain : List Nat}
           {0 plans : CalleePlans} {0 before : UIRModule} {0 after : UIRModule}
           {0 lBefore : LinkedProof p imports before} {0 lAfter : LinkedProof q imports after}
           {0 bFns : List FnGraph} {0 aFns : List FnGraph}
           (0 rootsInBefore : All (\rid => Exists (\f => (Elem f before.fns, f.fnId = rid))) (forget before.roots))
           (0 uniqBefore : DistinctFnIds before.fns)
           (0 uniqAfter : DistinctFnIds after.fns)
           (0 beforePart : Perm bFns before.fns)
           (0 afterPart : Perm aFns after.fns)
           (0 plan : ModulePlan imports p q plain plans before after lBefore lAfter bFns aFns)

  0 moduleStepRootMatch : (rid : FnId) -> (0 isRoot : Elem rid (forget before.roots)) ->
    (f1 : FnGraph ** f2 : FnGraph **
      ( find (\g => g.fnId == rid) before.fns = Just f1
      , find (\g => g.fnId == rid) after.fns = Just f2
      , RootParamSpecs f2 = RootParamSpecs f1
      , f2.retTy = f1.retTy
      , Elem f1 before.fns
      , FnModLaw (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter) f1 f2 ))
  moduleStepRootMatch rid isRoot =
    let 0 Evidence f1 (el1, id1) = indexAll isRoot rootsInBefore
        0 el1B = permElem (permSym beforePart) el1
        0 (f2 ** (el2A, id2, spEq, rtEq, law)) = modulePlanRootIn plan f1 el1B rid id1 isRoot
        0 el2 = permElem afterPart el2A
        0 hit1 = findUniqueFn before.fns uniqBefore f1 el1 rid id1
        0 hit2 = findUniqueFn after.fns uniqAfter f2 el2 rid id2
    in (f1 ** f2 ** (hit1, hit2, spEq, rtEq, el1, law))

  export
  0 moduleStepObs : LinkedModuleObs (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter)
  moduleStepObs rid isRoot =
    let 0 (f1 ** f2 ** (hit1, hit2, _, _, el1, law)) = moduleStepRootMatch rid isRoot
    in rewrite hit1 in rewrite hit2 in
       fnModLawToRootObs {m1 = MkLinkedMod {plain} before lBefore} {m2 = MkLinkedMod {plain} after lAfter} el1 law

  export
  0 moduleStepSim : (0 sameRoots : after.roots = before.roots) -> (0 sameSums : after.sums = before.sums) ->
                    ModuleSim (MkLinkedMod {plain} before lBefore) (MkLinkedMod {plain} after lAfter)
  moduleStepSim sameRoots sameSums =
    MkModuleSim sameRoots sameSums $ \rid, isRoot =>
      let 0 (f1 ** f2 ** (hit1, hit2, spEq, rtEq, el1, law)) = moduleStepRootMatch rid isRoot
      in rewrite hit1 in rewrite hit2 in
         fnModLawToPairSim {m1 = MkLinkedMod {plain} before lBefore} {m2 = MkLinkedMod {plain} after lAfter} spEq rtEq el1 law

  export
  0 moduleStepRootAbi : (rid : FnId) -> (0 isRoot : Elem rid (forget before.roots)) ->
                        RootAbi before after rid
  moduleStepRootAbi rid isRoot =
    let 0 (f1 ** f2 ** (hit1, hit2, spEq, rtEq, _, _)) = moduleStepRootMatch rid isRoot
    in SameRootAbi f1 f2 hit1 hit2 spEq rtEq
