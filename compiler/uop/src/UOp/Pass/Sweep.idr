-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep

import Concurrent.Parallel
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.Body
import UOp.Pass.Carrier
import UOp.Pass.Inline
import public UOp.Pass.DirectResult
import UOp.Pass.Tail
import UOp.Pass.Counted
import UOp.Pass.Perceus
import UOp.Pass.Rewrite
import UOp.Pass.Defunc
import UOp.Pass.Suspension
import UOp.Pass.StrWriter
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCycles
import UOp.Pass.FrameCredits
import UOp.Pass.SoAUnbox
import UOp.Pass.Transition
import UOp.Pass.Defunc.Types
import UOp.Pass.Inline.Graph
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Proofs.Eval
import UOp.Proofs.Pass.Sweep
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import public UOp.Pass.Sweep.Edits
import public UOp.Pass.Sweep.Transfer
import public UOp.Pass.Sweep.Promotion

%hide Prelude.(>>)
%hide UOp.Arena.before
%hide UOp.Eval.place
%hide UOp.Eval.plain
%default total

data Sweep : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) ->
             (0 stable, task : FnGraph -> Type) -> (0 input, rest, rev : List FnGraph) -> Type where
  Begin : Sweep place p plain a b xs xs []
  Kept : (0 prev : Sweep place p plain a b xs (f :: fs) acc) -> (0 reason : Verdict (a f) (b f)) -> Sweep place p plain a b xs fs (f :: acc)
  Changed : (0 prev : Sweep place p plain a b xs (f :: fs) acc) -> (0 job : b f) ->
            {0 group : Group f g} -> (0 rule : Rule place p plain f g group) -> Sweep place p plain a b xs fs (g :: acc)

export
defuncIdle : UIRModule -> Bool
defuncIdle m = null m.closures && allList (allList (closedTys Defunc.Types.Functions) . snd) m.sums && allList ready m.fns
  where
    settled : RegionNode -> Bool
    settled r = case r.kind of RgnLambda => False; RgnMemo => null r.args; RgnFnBody => not (anyList (\a => a.argMode == Owned) r.args); _ => True
    ready : FnGraph -> Bool
    ready f = allList settled f.regions && packedSource f && allClosed Defunc.Types.Functions f && allList (allowedInPhase PhPostDefunc . (.op)) f.nodes

export
arrayWork : FnGraph -> Maybe (Nat, List UOpId)
arrayWork f = scan f.nodes 0 0 []
  where
    scan : List UOpNode -> Nat -> Nat -> List UOpId -> Maybe (Nat, List UOpId)
    scan [] b r us = case (min b r, us) of (0, []) => Nothing; job => Just job
    scan (n :: ns) b r us = case n.op of
      OpArrayBuild => scan ns (S b) r us
      OpArrayIndex => scan ns b (S r) us
      OpExchange => scan ns b r (n.nodeId :: us)
      OpArrayUpdate => scan ns b r (n.nodeId :: us)
      _ => scan ns b r us

public export
0 PhaseStep : Maybe LayoutTable -> Phase -> Phase -> UIRModule -> UIRModule -> Type
PhaseStep Nothing  PhPreDefunc  PhPostDefunc _ after = defuncIdle after = True
PhaseStep Nothing  PhPostDefunc PhPostArrays _ after = allList (Data.Maybe.isNothing . Sweep.arrayWork) after.fns = True
PhaseStep (Just _) PhPostArrays PhPostMemory b after = (after.sums = b.sums, after.closures = [])
PhaseStep (Just _) PhPostMemory PhPostTRMC   b after = (after.sums = b.sums, after.closures = [])
PhaseStep (Just _) PhPostTRMC   PhPostFrames b after = (after.sums = b.sums, after.closures = [])
PhaseStep _        p            q            _ _     = p = q

-- A checked phase transition fixes both module endpoints and every fact needed to connect them.
public export
data StageEvidence : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : Subject hw imports) ->
                (0 pl0, pl1 : Maybe LayoutTable) -> (0 p, q : Phase) -> (0 before, after : UIRModule) -> Type where
  Pruned : {0 src : Subject hw imports} -> {0 m : UIRModule} ->
    {0 r : BodyRevision (\_ => ()) m.fns} ->
    (0 input : LinkedProof PhPostDefunc imports m) ->
    (0 exact : pruneDispatch m = Right r) ->
    (0 checked : LinkedProof PhPostDefunc imports (revisedModule m r)) ->
    StageEvidence src Nothing Nothing PhPostDefunc PhPostDefunc m (revisedModule m r)
  SplitColumns : {0 src : Subject hw imports} -> {0 m : UIRModule} ->
    {0 edits : BodyRevision (\_ => ()) m.fns} -> {0 stats : SoAStats} ->
    (0 prior : LinkedProof PhPostDefunc imports m) ->
    (0 exact : unboxColumns hw m = Right (edits, stats)) ->
    (0 checked : LinkedProof PhPostDefunc imports (revisedModule m edits)) ->
    StageEvidence src Nothing Nothing PhPostDefunc PhPostDefunc m (revisedModule m edits)
  LiftedFunctions : {0 src : Subject hw imports} -> {0 out : ClosedImage} -> {0 stats : DefuncStats} ->
    {0 p : Program PhPostDefunc imports} -> (0 exact : liftFunctions src.input = Right (out, stats)) ->
    (0 opened : programModule p = installClosed src.input.mod out) ->
    StageEvidence src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod (programModule p)
  ClosedDelays : {0 src : Subject hw imports} -> {0 m : UIRModule} -> {0 out : ClosedImage} ->
    (0 prior : LinkedProof PhPostArrays imports m) ->
    (0 exact : closeSuspensions hw m prior = Right out) ->
    (0 checked : LinkedProof PhPostArrays imports (installClosed m out)) ->
    StageEvidence src Nothing Nothing PhPostArrays PhPostArrays m (installClosed m out)
  WriterWorkers : {0 src : Subject hw imports} -> {0 m : UIRModule} ->
    (0 prior : LinkedProof PhPostArrays imports m) ->
    (0 checked : LinkedProof PhPostArrays imports (lowerStringWriters m).written) ->
    StageEvidence src Nothing Nothing PhPostArrays PhPostArrays m (lowerStringWriters m).written
  InlineImage : {0 src : Subject hw imports} -> {0 cfg : OptNotesConfig} ->
    {0 p : Program PhPostDefunc imports} -> {0 d : Demands} -> {0 done : Inlined imports p.roots} ->
    {0 valid : LinkedProof PhPostDefunc imports (programModule p)} ->
    (0 observed : demandProgram d = programModule p) ->
    (0 exact : runInlining cfg p d observed valid = Right done) ->
    StageEvidence src Nothing Nothing PhPostDefunc PhPostDefunc (programModule p) done.inlinedModule
  Simplification : {0 src : Subject hw imports} -> {0 m : UIRModule} -> {0 cfg : OptNotesConfig} ->
    {0 done : Simplified hw cfg m} -> (0 input : LinkedProof PhPostArrays imports m) ->
    (0 exact : simplifyAfterArrays hw cfg m = Right done) ->
    (0 checked : LinkedProof PhPostArrays imports done.simplified) ->
    StageEvidence src Nothing Nothing PhPostArrays PhPostArrays m done.simplified
  ReturnWorkers : {0 src : Subject hw imports} -> {0 calls : PromotedCalls imports} -> {0 d : Demands} ->
    (0 receipt : DirectReturns src calls d) ->
    StageEvidence src Nothing Nothing PhPostArrays PhPostArrays (demandProgram (originalCalls calls)) (demandProgram d)
  Allocated : {0 src : Subject hw imports} -> {0 d : Demands} -> {0 table : LayoutTable} ->
    {0 cfg : OptNotesConfig} -> {0 protect : FnId -> Bool} -> {0 fs : List FnGraph} ->
    {0 stats : MemoryStats} -> {0 notes : List OptNote} ->
    (0 prior : LinkedProof PhPostArrays imports (demandProgram d)) ->
    (0 exact : allocateRowsWithNotes imports cfg protect table d = Right (fs, stats, notes)) ->
    (0 checked : LinkedProof PhPostMemory imports (ownedGraph d fs)) ->
    (0 unique : checkUniquenessPromises (ownedGraph d fs) checked = Right ()) ->
    (0 paid : Charged table (demandProgram d).roots (linkedSignatures checked) fs) ->
    StageEvidence src (Just table) (Just table) PhPostArrays PhPostMemory (demandProgram d) (ownedGraph d fs)
  LoopWorkers : {0 src : Subject hw imports} -> {0 m : UIRModule} -> {0 table : LayoutTable} ->
    {0 cfg : OptNotesConfig} -> {0 entries, result : List FnGraph} -> {0 end : Bound Functions} ->
    {0 stats : TailStats} -> {0 notes : List OptNote} ->
    (0 input : LinkedProof PhPostMemory imports m) ->
    (0 exact : runTailPassWithNotes cfg table m = Right (entries, end, stats, notes)) ->
    (0 checked : LinkedProof PhPostTRMC imports (loopGraph m end entries)) ->
    (0 lowered : lowerCountedLoops table (loopGraph m end entries) = Right result) ->
    (0 valid : LinkedProof PhPostTRMC imports (loopGraph m end result)) ->
    StageEvidence src (Just table) (Just table) PhPostMemory PhPostTRMC m (loopGraph m end result)
  Framed : {0 src : Subject hw imports} -> {0 table : LayoutTable} -> {0 m, out : UIRModule} ->
    (0 prior : LinkedProof PhPostTRMC imports m) ->
    (0 credits : Counted table (linkedSignatures prior) m) ->
    (0 loans : FrameLoans table (linkedSignatures prior) m credits out) ->
    (0 checked : LinkedProof PhPostFrames imports out) -> (0 paid : FrameReceipt checked loans) ->
    StageEvidence src (Just table) (Just table) PhPostTRMC PhPostFrames m out
  ReusedCells : {0 src : Subject hw imports} -> {0 m : UIRModule} ->
    {0 table : LayoutTable} -> {0 r : BodyRevision NoShallow m.fns} ->
    (0 input : LinkedProof PhPostMemory imports m) ->
    (0 paid : Charged table m.roots (linkedSignatures input) m.fns) ->
    (0 exact : runDropSpecAndExpandReuse table m paid = Right r) ->
    (0 checked : LinkedProof PhPostMemory imports (revisedModule m r)) ->
    (0 balanced : (checkSpecializations table m input paid r checked).fst = Right ()) ->
    StageEvidence src (Just table) (Just table) PhPostMemory PhPostMemory m (revisedModule m r)
  CarrierImage : {0 src : Subject hw imports} -> (0 linkedBefore : LinkedProof PhPostDefunc imports x) ->
                 (0 linkedAfter : LinkedProof PhPostDefunc imports y) ->
                 (0 step : CarrierStep x y) ->
                 StageEvidence src Nothing Nothing PhPostDefunc PhPostDefunc x y

export
data Revision : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : Subject hw imports) ->
                (0 pl0, pl1 : Maybe LayoutTable) -> (0 p, q : Phase) -> (0 before, after : UIRModule) -> Type where
  Still : (0 linked : LinkedProof p imports m) -> Revision src pl pl p p m m
  Observed : (0 step : StageEvidence src pl0 pl1 p q x y) -> Revision src pl0 pl1 p q x y
  Chain : (0 left : Revision src pl0 pl1 p q x y) -> (0 right : Revision src pl1 pl2 q r y z) -> Revision src pl0 pl2 p r x z
  Bodies : {0 src : Subject hw imports} -> {0 m : UIRModule} -> {0 rev : List FnGraph} ->
           (0 linked : LinkedProof p imports m) -> (0 trace : Sweep pl p (plainAt pl hw m) a b m.fns [] rev) ->
           Revision src pl pl p p m (MkUIRModule m.roots m.nextFn m.sums m.closures (reverse rev))
  ModuleStep : {0 src : Subject hw imports} -> {0 before, after : UIRModule} ->
               {0 bFns, aFns : List FnGraph} ->
               (0 phaseOk : PhaseStep pl p q before after) ->
               (0 linkedBefore : LinkedProof p imports before) ->
               (0 linkedAfter : LinkedProof q imports after) ->
               (0 plans : CalleePlans) ->
               (0 noRootPlan : (fn : FnId) -> isJust (plans fn) = True -> Not (Elem fn (forget before.roots))) ->
               (0 sameRoots : after.roots = before.roots) ->
               (0 rootsInBefore : All (\rid => Exists (\f => (Elem f before.fns, f.fnId = rid))) (forget before.roots)) ->
               (0 uniqBefore : DistinctFnIds before.fns) ->
               (0 uniqAfter : DistinctFnIds after.fns) ->
               (0 beforePart : Perm bFns before.fns) ->
               (0 afterPart : Perm aFns after.fns) ->
               (0 plan : ModulePlan imports p q (plainAt pl hw before) plans before after linkedBefore linkedAfter bFns aFns) ->
               Revision src pl pl p q before after
  NoClosures : (0 src : Subject hw imports) -> (0 idle : defuncIdle src.input.mod = True) ->
               Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod src.input.mod
  NoPulls : {0 m : UIRModule} -> (0 linked : LinkedProof PhPostDefunc imports m) ->
            (0 idle : allList (Data.Maybe.isNothing . Sweep.arrayWork) m.fns = True) -> Revision src Nothing Nothing PhPostDefunc PhPostArrays m m
  CompleteArrays : {0 src : Subject hw imports} -> {0 before, after : UIRModule} ->
                   (0 prev : Revision src Nothing Nothing PhPostDefunc PhPostDefunc before after) ->
                   (0 done : ArrayPhaseComplete after) ->
                   Revision src Nothing Nothing PhPostDefunc PhPostArrays before after
  CrossLayout : {0 src : Subject hw imports} -> {0 m : UIRModule} -> {0 layouts : LayoutTable} ->
                (0 cfg : OptNotesConfig) -> (0 notes : List OptNote) ->
                (0 linked : LinkedProof PhPostArrays imports m) ->
                (0 exact : computeLayoutsWithNotesForImage src.product cfg m hw = Right (layouts, notes)) ->
                Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m
  PromoteStatic : {0 src : Subject hw imports} -> {0 before, after : UIRModule} ->
                  (0 allowed : NatMap ()) ->
                  (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
                  (0 linkedAfter : LinkedProof PhPostArrays imports after) ->
                  (0 sameRoots : after.roots = before.roots) ->
                  (0 sameNext : after.nextFn = before.nextFn) ->
                  (0 sameSums : after.sums = before.sums) ->
                  (0 sameClosures : after.closures = before.closures) ->
                  (0 sumsOk : ClosedPromoSums before allowed) ->
                  (0 fnsOk : All2 (FnPromoProof allowed) before.fns after.fns) ->
                  (0 stepLaw : StaticPromoteStepLaw) ->
                  Revision src Nothing Nothing PhPostArrays PhPostArrays before after

export
0 revisionRoots : {0 x, y : UIRModule} -> Revision src pl0 pl1 p q x y -> y.roots = x.roots
revisionRoots (Still _) = Refl
revisionRoots (Observed (Pruned {m=MkUIRModule _ _ _ _ _} _ _ _)) = Refl
revisionRoots (Observed (SplitColumns {m=MkUIRModule _ _ _ _ _} _ _ _)) = Refl
revisionRoots (Observed (LiftedFunctions {p} _ opened)) = cong (.roots) opened
revisionRoots (Observed (ClosedDelays _ _ _)) = Refl
revisionRoots (Observed (WriterWorkers {m} _ _)) = writerRoots (lowerStringWriters m)
revisionRoots (Observed (InlineImage {p} {done} _ _)) = trans (inlineRoots done) (sym (programRoots p))
revisionRoots (Observed (Simplification {done} _ _ _)) = simplifiedRoots done
revisionRoots (Observed (ReturnWorkers receipt)) = directRoots receipt
revisionRoots (Observed (Allocated _ _ _ _ _)) = Refl
revisionRoots (Observed (LoopWorkers _ _ _ _ _)) = Refl
revisionRoots (Observed (Framed _ _ loans _ _)) = frameRoots loans
revisionRoots (Observed (ReusedCells {m=MkUIRModule _ _ _ _ _} _ _ _ _ _)) = Refl
revisionRoots (Observed (CarrierImage _ _ step)) = carrierRoots step
revisionRoots (Chain l r) = trans (revisionRoots r) (revisionRoots l)
revisionRoots (Bodies _ _) = Refl
revisionRoots (ModuleStep _ _ _ _ _ same _ _ _ _ _ _) = same
revisionRoots (NoClosures _ _) = Refl
revisionRoots (NoPulls _ _) = Refl
revisionRoots (CompleteArrays prev _) = revisionRoots prev
revisionRoots (CrossLayout _ _ _ _) = Refl
revisionRoots (PromoteStatic _ _ _ sameRoots _ _ _ _ _ _) = sameRoots

export
0 recordStep : (0 step : StageEvidence src pl0 pl1 p q x y) -> Revision src pl0 pl1 p q x y
recordStep = Observed

export
0 promoteStaticRevision :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : Subject hw imports} ->
  {0 before, after : UIRModule} -> {0 allowed : NatMap ()} ->
  (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
  (0 linkedAfter : LinkedProof PhPostArrays imports after) ->
  (0 sameRoots : after.roots = before.roots) ->
  (0 sameNext : after.nextFn = before.nextFn) ->
  (0 sameSums : after.sums = before.sums) ->
  (0 sameClosures : after.closures = before.closures) ->
  (0 sumsOk : ClosedPromoSums before allowed) ->
  (0 fnsOk : All2 (FnPromoProof allowed) before.fns after.fns) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays before after
promoteStaticRevision linkedBefore linkedAfter sameRoots sameNext sameSums sameClosures sumsOk fnsOk =
  PromoteStatic allowed linkedBefore linkedAfter sameRoots sameNext sameSums sameClosures sumsOk fnsOk staticPromoteStepLaw

export
0 alreadyClosed : (src : Subject hw imports) -> defuncIdle src.input.mod = True ->
                  out = src.input.mod -> Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod out
alreadyClosed src idle Refl = NoClosures src idle

export
0 noArrayWork : (m : UIRModule) -> (0 linked : LinkedProof PhPostDefunc imports m) ->
                allList (Data.Maybe.isNothing . Sweep.arrayWork) m.fns = True -> Revision src Nothing Nothing PhPostDefunc PhPostArrays m m
noArrayWork m linked idle = NoPulls linked idle

export
0 completeArrays : {0 src : Subject hw imports} -> {0 before, after : UIRModule} ->
                   (0 _ : Revision src Nothing Nothing PhPostDefunc PhPostDefunc before after) ->
                   (0 _ : ArrayPhaseComplete after) ->
                   Revision src Nothing Nothing PhPostDefunc PhPostArrays before after
completeArrays = CompleteArrays

export
0 commitModuleStep : {0 src : Subject hw imports} -> {0 before, after : UIRModule} ->
                     {0 bFns, aFns : List FnGraph} ->
                     (0 phaseOk : PhaseStep pl p q before after) ->
                     (0 linkedBefore : LinkedProof p imports before) ->
                     (0 linkedAfter : LinkedProof q imports after) ->
                     (0 plans : CalleePlans) ->
                     (0 noRootPlan : (fn : FnId) -> isJust (plans fn) = True -> Not (Elem fn (forget before.roots))) ->
                     (0 sameRoots : after.roots = before.roots) ->
                     (0 rootsInBefore : All (\rid => Exists (\f => (Elem f before.fns, f.fnId = rid))) (forget before.roots)) ->
                     (0 uniqBefore : DistinctFnIds before.fns) ->
                     (0 uniqAfter : DistinctFnIds after.fns) ->
                     (0 beforePart : Perm bFns before.fns) ->
                     (0 afterPart : Perm aFns after.fns) ->
                     (0 plan : ModulePlan imports p q (plainAt pl hw before) plans before after linkedBefore linkedAfter bFns aFns) ->
                     Revision src pl pl p q before after
commitModuleStep = ModuleStep

export
0 unchanged : (0 linked : LinkedProof p imports m) -> Revision src pl pl p p m m
unchanged = Still

export
0 compose : (0 _ : Revision src pl0 pl1 p q x y) -> (0 _ : Revision src pl1 pl2 q r y z) -> Revision src pl0 pl2 p r x z
compose = Chain

export
0 crossLayout : {0 hw : HwTarget} -> {0 src : Subject hw imports} -> {0 m : UIRModule} ->
                (0 cfg : OptNotesConfig) -> (0 layouts : LayoutTable) -> (0 notes : List OptNote) ->
                (0 linked : LinkedProof PhPostArrays imports m) ->
                (0 exact : computeLayoutsWithNotesForImage src.product cfg m hw = Right (layouts, notes)) ->
                Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m
crossLayout cfg _ notes = CrossLayout cfg notes

export
data Completed : (0 src : Subject hw imports) -> (0 place : Maybe LayoutTable) -> (0 p : Phase) -> (0 input : UIRModule) -> Type where
  Closed : (out : UIRModule) -> (0 evidence : Revision src place place p p input out) -> Completed src place p input

export
output : Completed src place p input -> UIRModule
output (Closed out _) = out

export
0 evidence : (c : Completed src place p input) -> Revision src place place p p input (output c)
evidence (Closed _ rev) = rev

export
sweep : {0 stable, task : FnGraph -> Type} -> (0 src : Subject hw imports) -> (0 place : Maybe LayoutTable) ->
        (0 p : Phase) -> (input : UIRModule) -> (0 linked : LinkedProof p imports input) ->
        (decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
        (worker : (f : FnGraph) -> task f -> ST s (Edit place p (plainAt place hw input) f)) ->
        (changed : FnId -> ST s ()) -> ST s (Completed src place p input)
sweep {hw} {stable} {task} src place p input linked decide worker changed = walk False input.fns [] Begin
  where
    walk : (dirty : Bool) -> (fs, acc : List FnGraph) ->
           (0 trace : Sweep place p (plainAt place hw input) stable task input.fns fs acc) ->
           ST s (Completed src place p input)
    walk False [] _ _ = pure (Closed input (Still linked))
    walk True [] acc trace = pure (Closed (MkUIRModule input.roots input.nextFn input.sums input.closures (reverse acc)) (Bodies linked trace))
    walk dirty (f :: fs) acc trace = decide f >>= \case
      Reuse why => walk dirty fs (f :: acc) (Kept trace (Reuse why))
      Run job => worker f job >>= \edit =>
        useEdit edit (walk dirty fs (f :: acc) (Kept trace (Run job))) $ \g, rule =>
          changed f.fnId >> walk True fs (g :: acc) (Changed trace job rule)

public export
data ArrayFnDone : (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  FnDoneSame : (muts : List UOpId) -> (0 done : FnArrayComplete f muts) ->
               ArrayFnDone plain f
  FnDoneEdit : (after : FnGraph) -> {0 grp : Group f after} ->
               (0 rule : Rule Nothing PhPostDefunc plain f after grp) ->
               (muts : List UOpId) -> (0 done : FnArrayComplete after muts) ->
               ArrayFnDone plain f

export
chainFnDone : {0 f, g : FnGraph} -> {0 g1 : Group f g} ->
              (gLive : FnGraph) -> {0 eqG : gLive = g} ->
              (0 first : Rule Nothing PhPostDefunc plain f g g1) ->
              ArrayFnDone plain g -> ArrayFnDone plain f
chainFnDone gLive {eqG = Refl} first (FnDoneSame muts done) =
  FnDoneEdit gLive first muts done
chainFnDone _ first (FnDoneEdit h second muts done) =
  FnDoneEdit h (chainRule first second) muts done

export
data CompletedArrays : (0 src : Subject hw imports) -> (0 input : UIRModule) -> Type where
  ClosedArrays : (out : UIRModule) ->
                 (0 rev : Revision src Nothing Nothing PhPostDefunc PhPostArrays input out) ->
                 CompletedArrays src input

export
withCompletedArrays : CompletedArrays src input ->
                      ((out : UIRModule) -> (0 rev : Revision src Nothing Nothing PhPostDefunc PhPostArrays input out) -> r) -> r
withCompletedArrays (ClosedArrays out rev) k = k out rev

export
sweepArraysST : (0 src : Subject hw imports) -> (input : UIRModule) ->
                (0 linked : LinkedProof PhPostDefunc imports input) ->
                (worker : (f : FnGraph) -> ST s (Either PullLookupError (ArrayFnDone (plainAt Nothing hw input) f))) ->
                ST s (Either PullLookupError (CompletedArrays src input))
sweepArraysST {hw} src input linked worker = walk input.fns [] [] Begin []
  where
    walk : (fs, acc : List FnGraph) -> (mutsAcc : List (FnId, List UOpId)) ->
           (0 trace : Sweep Nothing PhPostDefunc (plainAt Nothing hw input) (\_ => ()) (\_ => ()) input.fns fs acc) ->
           (0 doneAcc : All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms))) acc) ->
           ST s (Either PullLookupError (CompletedArrays src input))
    walk [] acc mutsAcc trace doneAcc =
      finish (reverse acc) Refl
      where
        0 revAll : All p xs -> All p ys -> All p (reverseOnto ys xs)
        revAll [] ys = ys
        revAll (px :: pxs) ys = revAll pxs (px :: ys)

        finish : (outFns : List FnGraph) -> (0 eqFns : outFns = reverse acc) ->
                 ST s (Either PullLookupError (CompletedArrays src input))
        finish outFns eqFns =
          let 0 prev : Revision src Nothing Nothing PhPostDefunc PhPostDefunc input
                         (MkUIRModule input.roots input.nextFn input.sums input.closures outFns)
              prev = replace {p = \fs => Revision src Nothing Nothing PhPostDefunc PhPostDefunc input
                                           (MkUIRModule input.roots input.nextFn input.sums input.closures fs)}
                             (sym eqFns) (Bodies linked trace)
              0 doneOut : All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms))) outFns
              doneOut = replace {p = All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms)))}
                                (sym eqFns) (revAll doneAcc [])
              0 complete : ArrayPhaseComplete (MkUIRModule input.roots input.nextFn input.sums input.closures outFns)
              complete = MkArrayPhaseComplete mutsAcc doneOut
          in pure (Right (ClosedArrays (MkUIRModule input.roots input.nextFn input.sums input.closures outFns)
                                       (CompleteArrays prev complete)))
    walk (f :: fs) acc mutsAcc trace doneAcc = do
      Right res <- worker f | Left err => pure (Left err)
      case res of
        FnDoneSame muts ok =>
          walk fs (f :: acc) ((f.fnId, muts) :: mutsAcc) (Kept trace (Run ()))
               ((muts ** (Here, ok)) :: mapAllThere doneAcc)
        FnDoneEdit g rule muts ok =>
          walk fs (g :: acc) ((g.fnId, muts) :: mutsAcc) (Changed trace () rule)
               ((muts ** (Here, ok)) :: mapAllThere doneAcc)
      where
        0 mapAllThere : {0 hd : (FnId, List UOpId)} ->
                        All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) mutsAcc, FnArrayComplete fg ms))) xs ->
                        All (\fg => (ms : List UOpId ** (Elem (fg.fnId, ms) (hd :: mutsAcc), FnArrayComplete fg ms))) xs
        mapAllThere [] = []
        mapAllThere ((ms ** (el, ok)) :: rest) = (ms ** (There el, ok)) :: mapAllThere rest
