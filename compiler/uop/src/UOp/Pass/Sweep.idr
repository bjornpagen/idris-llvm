-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep

import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedMap
import Concurrent.Parallel
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Proofs.Eval
import UOp.Op
import public UOp.Pass.Body
import UOp.Pass.Carrier
import UOp.Pass.Counted
import UOp.Pass.Defunc
import UOp.Pass.Defunc.Types
import UOp.Pass.DirectResult
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCredits
import UOp.Pass.FrameCycles
import UOp.Pass.Inline
import UOp.Pass.Inline.Graph
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Perceus
import UOp.Pass.Rewrite.Body
import UOp.Pass.Rewrite.Split
import UOp.Pass.SoAUnbox
import UOp.Pass.StrWriter
import UOp.Pass.Suspension
import UOp.Pass.Tail
import UOp.Pass.Transition
import UOp.Proofs.Pass.Sweep
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import public UOp.Pass.Sweep.Edits
import public UOp.Pass.Sweep.Promotion

%hide Prelude.(>>)
%hide UOp.Arena.before
%hide UOp.TargetProofs.MmaGeom.m
%hide UOp.TargetProofs.Tcgen05DenseInstr.m
%default total

data Sweep : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) ->
             (0 stable, task : FnGraph -> Type) -> (0 input, rest, rev : List FnGraph) -> Type where
  Begin : Sweep place p plain a b xs xs []
  Kept : (0 prev : Sweep place p plain a b xs (f :: fs) acc) -> (0 reason : Verdict (a f) (b f)) -> Sweep place p plain a b xs fs (f :: acc)
  Changed : (0 prev : Sweep place p plain a b xs (f :: fs) acc) -> (0 job : b f) ->
            {0 group : Group f g} -> (0 rule : Rule place p plain f g group) -> Sweep place p plain a b xs fs (g :: acc)

||| Sealed per-function witness connecting a post-array optimizer output to the
||| exact mode-sealed `SpineOptimize` edit + `dceAndCompact` action computed
||| strictly under `plainAt Nothing hw source`, `rewritePermissions source`,
||| and `constructorRows source.sums`. Raw constructors stay private.
export
data RewriteRow : (0 hw : HwTarget) -> (0 source : UIRModule) ->
                  (0 before, after : FnGraph) -> Type where
  RwKeep  : {0 f : FnGraph} -> RewriteRow hw source f f
  RwSpine : {0 f, g : FnGraph} ->
            (0 edit : Maybe (SpineEdit (SpineOptimize (plainAt Nothing hw source) (rewritePermissions source) (constructorRows source.sums)) f)) ->
            (0 exact : g = Builtin.fst (dceAndCompact (rewritePermissions source) (installOps f edit).graph)) ->
            RewriteRow hw source f g

export
0 rwKeep : {0 hw : HwTarget} -> {0 source : UIRModule} -> {0 f : FnGraph} ->
           RewriteRow hw source f f
rwKeep = RwKeep

export
0 rwSpine : {0 hw : HwTarget} -> {0 source : UIRModule} -> {0 f, g : FnGraph} ->
            {0 plain : List Nat} -> {0 facts : CallPermissions ShareAndDiscard} -> {0 rows : ConstructorRows} ->
            (0 plainEq : plain = plainAt Nothing hw source) ->
            (0 factsEq : facts = rewritePermissions source) ->
            (0 rowsEq : rows = constructorRows source.sums) ->
            (0 edit : Maybe (SpineEdit (SpineOptimize plain facts rows) f)) ->
            (0 exact : g = Builtin.fst (dceAndCompact facts (installOps f edit).graph)) ->
            RewriteRow hw source f g
rwSpine Refl Refl Refl edit exact = RwSpine edit exact

public export
0 RewriteRows : (0 hw : HwTarget) -> (0 source : UIRModule) ->
                (0 before, after : List FnGraph) -> Type
RewriteRows hw source before after = All2 (\f, g => RewriteRow hw source f g) before after

export
defuncIdle : UIRModule -> Bool
defuncIdle m = null m.closures && allList (allList (closedTys Defunc.Types.Functions) . Builtin.snd) m.sums && allList ready m.fns
  where
    settled : RegionNode -> Bool
    settled r = case r.kind of RgnLambda => False; RgnMemo => null r.args; RgnFnBody => not (anyList (\a => a.argMode == Owned) r.args); _ => True
    ready : FnGraph -> Bool
    ready f = allList settled f.regions && packedSource f && allClosed Defunc.Types.Functions f && allList (allowedInPhase PhPostDefunc . (.op)) f.nodes

-- A pull needs both ends in one function. A mutation alone still requires
-- the arrays phase, regardless of how many producers are present.
export
arraysIdle : UIRModule -> Bool
arraysIdle m = allList (\f => scan False False f.nodes) m.fns
  where
    scan : Bool -> Bool -> List UOpNode -> Bool
    scan _ _ [] = True
    scan build access (n :: ns) = case n.op of
      OpArrayBuild => not access && scan True access ns
      OpArrayIndex => not build && scan build True ns
      op => not (arrayMutationOp op) && scan build access ns

export
data Revision : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : PassInput hw imports) ->
                (0 pl0, pl1 : Maybe LayoutTable) -> (0 p, q : Phase) -> (0 before, after : UIRModule) -> Type where
  Still : (0 linked : LinkedProof p imports m) -> Revision src pl pl p p m m
  Chain : (0 left : Revision src pl0 pl1 p q x y) -> (0 right : Revision src pl1 pl2 q r y z) -> Revision src pl0 pl2 p r x z
  Bodies : {0 src : PassInput hw imports} -> {0 m : UIRModule} -> {0 rev : List FnGraph} ->
           (0 linked : LinkedProof p imports m) -> (0 trace : Sweep pl p (plainAt pl hw m) a b m.fns [] rev) ->
           Revision src pl pl p p m (MkUIRModule m.roots m.nextFn m.sums m.closures (reverse rev))
  NoClosures : (0 src : PassInput hw imports) -> (0 idle : defuncIdle src.input.mod = True) ->
               Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod src.input.mod
  NoPulls : {0 m : UIRModule} -> (0 linked : LinkedProof PhPostDefunc imports m) ->
            (0 idle : arraysIdle m = True) -> Revision src Nothing Nothing PhPostDefunc PhPostArrays m m
  CompleteArrays : {0 src : PassInput hw imports} -> {0 before, after : UIRModule} ->
                   (0 prev : Revision src Nothing Nothing PhPostDefunc PhPostDefunc before after) ->
                   (0 done : ArrayPhaseComplete after) ->
                   Revision src Nothing Nothing PhPostDefunc PhPostArrays before after
  CrossLayout : {0 src : PassInput hw imports} -> {0 m : UIRModule} -> {0 layouts : LayoutTable} ->
                (0 cfg : OptNotesConfig) -> (0 notes : List OptNote) ->
                (0 linked : LinkedProof PhPostArrays imports m) ->
                (0 exact : computeLayoutsWithNotesForImage src.product cfg m hw = Right (layouts, notes)) ->
                Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m
  PromoteStatic : {0 src : PassInput hw imports} -> {0 before, after : UIRModule} ->
                  (0 allowed : SumTree ()) ->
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
  RewritePass : {0 src : PassInput hw imports} -> {0 before : UIRModule} -> {0 outFns : List FnGraph} ->
                (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
                (0 linkedAfter : LinkedProof PhPostArrays imports
                    (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)) ->
                (0 rows : RewriteRows hw before before.fns outFns) ->
                Revision src Nothing Nothing PhPostArrays PhPostArrays before
                  (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)
  SplitPass : {0 src : PassInput hw imports} -> {0 before, after : UIRModule} ->
              (0 exec : SplitExecution before after) ->
              (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
              (0 linkedAfter : LinkedProof PhPostArrays imports after) ->
              Revision src Nothing Nothing PhPostArrays PhPostArrays before after
  RevCarrier : {0 src : PassInput hw imports} -> {0 x, y : UIRModule} ->
               (0 linkedBefore : LinkedProof PhPostDefunc imports x) ->
               (0 linkedAfter : LinkedProof PhPostDefunc imports y) ->
               (0 step : CarrierStep x y) ->
               Revision src Nothing Nothing PhPostDefunc PhPostDefunc x y
  RevLiftedFunctions : {0 src : PassInput hw imports} -> {0 out : ClosedImage} -> {0 stats : DefuncStats} ->
                       {0 p : Program PhPostDefunc imports} ->
                       (0 exact : liftFunctions src.input = Right (out, stats)) ->
                       (0 opened : programModule p = installClosed src.input.mod out) ->
                       Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod (programModule p)
  RevInlineImage : {0 src : PassInput hw imports} -> {0 cfg : OptNotesConfig} ->
                   {0 p : Program PhPostDefunc imports} -> {0 d : Demands} -> {0 done : Inlined imports p.roots} ->
                   {0 valid : LinkedProof PhPostDefunc imports (programModule p)} ->
                   (0 observed : demandProgram d = programModule p) ->
                   (0 exact : runInlining cfg p d observed valid = Right done) ->
                   Revision src Nothing Nothing PhPostDefunc PhPostDefunc (programModule p) done.inlinedModule
  RevPruned : {0 src : PassInput hw imports} -> {0 m : UIRModule} ->
              {0 outFns : List FnGraph} -> {0 delta : DeltaRow m.fns outFns} ->
              (0 input : LinkedProof PhPostDefunc imports m) ->
              (0 exact : pruneDispatch m input = Right (RevisedRows outFns delta)) ->
              (0 checked : LinkedProof PhPostDefunc imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) ->
              Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
  RevSplitColumns : {0 src : PassInput hw imports} -> {0 m : UIRModule} ->
                    {0 outFns : List FnGraph} -> {0 delta : DeltaRow m.fns outFns} -> {0 stats : SoAStats} ->
                    (0 prior : LinkedProof PhPostDefunc imports m) ->
                    (0 exact : unboxColumns hw m = Right (RevisedRows outFns delta, stats)) ->
                    (0 checked : LinkedProof PhPostDefunc imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) ->
                    Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
  RevWriterWorkers : {0 src : PassInput hw imports} -> {0 m : UIRModule} ->
                     {0 nextFn : Bound Functions} -> {0 outFns : List FnGraph} ->
                     {0 delta : DeltaRow m.fns outFns} -> {0 stats : StrWriterStats} ->
                     (0 prior : LinkedProof PhPostArrays imports m) ->
                     (0 exact : lowerStringWriters m = WritersChanged m Refl nextFn outFns delta stats) ->
                     (0 checked : LinkedProof PhPostArrays imports (MkUIRModule m.roots nextFn m.sums m.closures outFns)) ->
                     Revision src Nothing Nothing PhPostArrays PhPostArrays m (MkUIRModule m.roots nextFn m.sums m.closures outFns)
  RevClosedDelays : {0 src : PassInput hw imports} -> {0 m : UIRModule} -> {0 closed : ClosedSuspensions m} ->
                    (0 prior : LinkedProof PhPostArrays imports m) ->
                    (0 exact : closeSuspensions hw m prior = Right (ClosedDelaysTo closed)) ->
                    (0 checked : LinkedProof PhPostArrays imports (installClosed m closed.image)) ->
                    Revision src Nothing Nothing PhPostArrays PhPostArrays m (installClosed m closed.image)
  RevReturnWorkers : {0 src : PassInput hw imports} -> {0 calls : PromotedCalls imports} -> {0 d : Demands} ->
                     (0 receipt : DirectReturns src calls d) ->
                     Revision src Nothing Nothing PhPostArrays PhPostArrays (demandProgram (originalCalls calls)) (demandProgram d)
  RevAllocated : {0 src : PassInput hw imports} -> {0 d : Demands} -> {0 table : LayoutTable} ->
                 {0 cfg : OptNotesConfig} -> {0 protect : FnId -> Bool} ->
                 {0 alloc : MemoryAllocation d} ->
                 (0 prior : LinkedProof PhPostArrays imports (demandProgram d)) ->
                 (0 exact : allocateRowsWithNotes imports cfg protect table d = Right alloc) ->
                 (0 checked : LinkedProof PhPostMemory imports (ownedGraph d alloc.outFns)) ->
                 (0 unique : checkUniquenessPromises table (ownedGraph d alloc.outFns) checked = Right ()) ->
                 (0 paid : Charged table (ownedGraph d alloc.outFns).roots (linkedSignatures checked) (ownedGraph d alloc.outFns).fns) ->
                 Revision src (Just table) (Just table) PhPostArrays PhPostMemory (demandProgram d) (ownedGraph d alloc.outFns)
  RevReusedCells : {0 src : PassInput hw imports} -> {0 m : UIRModule} ->
                   {0 table : LayoutTable} -> {0 r : ReuseRevision m.fns} ->
                   (0 input : LinkedProof PhPostMemory imports m) ->
                   (0 paid : Charged table m.roots (linkedSignatures input) m.fns) ->
                   (0 exact : runDropSpecAndExpandReuse table m input paid = Right r) ->
                   (0 checked : LinkedProof PhPostMemory imports (reuseModule m r)) ->
                   (0 balanced : (checkSpecializations table m input paid r checked).fst = Right ()) ->
                   Revision src (Just table) (Just table) PhPostMemory PhPostMemory m (reuseModule m r)
  RevLoopWorkers : {0 src : PassInput hw imports} -> {0 m : UIRModule} -> {0 table : LayoutTable} ->
                   {0 cfg : OptNotesConfig} -> {0 tailOut : TailOutput m} ->
                   {0 countedFns : List FnGraph} -> {0 countedDelta : DeltaRow tailOut.outFns countedFns} ->
                   {0 stats : TailStats} -> {0 notes : List OptNote} ->
                   (0 input : LinkedProof PhPostMemory imports m) ->
                   (0 exact : runTailPassWithNotes cfg table m = Right (tailOut, stats, notes)) ->
                   (0 checked : LinkedProof PhPostTRMC imports (tailModule m tailOut)) ->
                   (0 lowered : lowerCountedLoops table (tailModule m tailOut) checked = Right (countedFns ** countedDelta)) ->
                   (0 valid : LinkedProof PhPostTRMC imports (MkUIRModule m.roots tailOut.nextFn m.sums m.closures countedFns)) ->
                   Revision src (Just table) (Just table) PhPostMemory PhPostTRMC m (MkUIRModule m.roots tailOut.nextFn m.sums m.closures countedFns)
  RevFramed : {0 src : PassInput hw imports} -> {0 table : LayoutTable} -> {0 m, out : UIRModule} ->
              (0 prior : LinkedProof PhPostTRMC imports m) ->
              (0 credits : Counted table (linkedSignatures prior) m) ->
              (0 loans : FrameLoans table (linkedSignatures prior) m credits out) ->
              (0 checked : LinkedProof PhPostFrames imports out) ->
              (0 paid : FrameReceipt prior checked loans) ->
              Revision src (Just table) (Just table) PhPostTRMC PhPostFrames m out

export
0 revisionRoots : {0 x, y : UIRModule} -> Revision src pl0 pl1 p q x y -> y.roots = x.roots
revisionRoots (Still _) = Refl
revisionRoots (Chain l r) = trans (revisionRoots r) (revisionRoots l)
revisionRoots (Bodies _ _) = Refl
revisionRoots (NoClosures _ _) = Refl
revisionRoots (NoPulls _ _) = Refl
revisionRoots (CompleteArrays prev _) = revisionRoots prev
revisionRoots (CrossLayout _ _ _ _) = Refl
revisionRoots (PromoteStatic _ _ _ sameRoots _ _ _ _ _ _) = sameRoots
revisionRoots (RewritePass _ _ _) = Refl
revisionRoots (SplitPass exec _ _) = cong (.roots) (splitShape exec)
revisionRoots (RevCarrier _ _ step) = carrierRoots step
revisionRoots (RevLiftedFunctions _ opened) = cong (.roots) opened
revisionRoots (RevInlineImage {p} {done} _ _) = trans (inlineRoots done) (sym (programRoots p))
revisionRoots (RevPruned _ _ _) = Refl
revisionRoots (RevSplitColumns _ _ _) = Refl
revisionRoots (RevWriterWorkers _ _ _) = Refl
revisionRoots (RevClosedDelays _ _ _) = Refl
revisionRoots (RevReturnWorkers receipt) = directRoots receipt
revisionRoots (RevAllocated _ _ _ _ _) = Refl
revisionRoots (RevReusedCells _ _ _ _ _) = Refl
revisionRoots (RevLoopWorkers _ _ _ _ _) = Refl
revisionRoots (RevFramed _ _ loans _ _) = frameRoots loans

export
0 unchanged : {0 src : PassInput hw imports} -> (0 linked : LinkedProof p imports m) ->
              Revision src pl pl p p m m
unchanged linked = Still linked

||| Sole admission issuer for a checked post-array rewrite round preserving
||| every optimization with its exact mode-sealed `SpineOptimize` edit +
||| `dceAndCompact` bound to `plainAt Nothing hw before`, `rewritePermissions before`,
||| and `constructorRows before.sums`.
export
0 admitRewriteRound :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 before : UIRModule} -> {0 outFns : List FnGraph} ->
  (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
  (0 linkedAfter : LinkedProof PhPostArrays imports
      (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)) ->
  (0 rows : RewriteRows hw before before.fns outFns) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays before
    (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)
admitRewriteRound = RewritePass

||| Both linked proofs must name the endpoints of the same sealed split.
export
0 admitSplitPass :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 before, after : UIRModule} ->
  (0 exec : SplitExecution before after) ->
  (0 linkedBefore : LinkedProof PhPostArrays imports before) ->
  (0 linkedAfter : LinkedProof PhPostArrays imports after) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays before after
admitSplitPass = SplitPass

export
0 promoteStaticRevision :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 before, after : UIRModule} -> {0 allowed : SumTree ()} ->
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
0 admitCarrierImage :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 x, y : UIRModule} ->
  (0 linkedBefore : LinkedProof PhPostDefunc imports x) ->
  (0 linkedAfter : LinkedProof PhPostDefunc imports y) ->
  (0 step : CarrierStep x y) ->
  Revision src Nothing Nothing PhPostDefunc PhPostDefunc x y
admitCarrierImage = RevCarrier

export
0 admitLiftedFunctions :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 out : ClosedImage} -> {0 stats : DefuncStats} ->
  {0 p : Program PhPostDefunc imports} ->
  (0 exact : liftFunctions src.input = Right (out, stats)) ->
  (0 opened : programModule p = installClosed src.input.mod out) ->
  Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod (programModule p)
admitLiftedFunctions = RevLiftedFunctions

export
0 admitInlineImage :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 cfg : OptNotesConfig} -> {0 p : Program PhPostDefunc imports} ->
  {0 d : Demands} -> {0 done : Inlined imports p.roots} ->
  {0 valid : LinkedProof PhPostDefunc imports (programModule p)} ->
  (0 observed : demandProgram d = programModule p) ->
  (0 exact : runInlining cfg p d observed valid = Right done) ->
  Revision src Nothing Nothing PhPostDefunc PhPostDefunc (programModule p) done.inlinedModule
admitInlineImage = RevInlineImage

export
0 admitPruned :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 m : UIRModule} -> {0 outFns : List FnGraph} -> {0 delta : DeltaRow m.fns outFns} ->
  (0 input : LinkedProof PhPostDefunc imports m) ->
  (0 exact : pruneDispatch m input = Right (RevisedRows outFns delta)) ->
  (0 checked : LinkedProof PhPostDefunc imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) ->
  Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
admitPruned = RevPruned

export
0 admitSplitColumns :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 m : UIRModule} -> {0 outFns : List FnGraph} -> {0 delta : DeltaRow m.fns outFns} ->
  {0 stats : SoAStats} ->
  (0 prior : LinkedProof PhPostDefunc imports m) ->
  (0 exact : unboxColumns hw m = Right (RevisedRows outFns delta, stats)) ->
  (0 checked : LinkedProof PhPostDefunc imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) ->
  Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
admitSplitColumns = RevSplitColumns

export
0 admitWriterWorkers :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 m : UIRModule} -> {0 nextFn : Bound Functions} -> {0 outFns : List FnGraph} ->
  {0 delta : DeltaRow m.fns outFns} -> {0 stats : StrWriterStats} ->
  (0 prior : LinkedProof PhPostArrays imports m) ->
  (0 exact : lowerStringWriters m = WritersChanged m Refl nextFn outFns delta stats) ->
  (0 checked : LinkedProof PhPostArrays imports (MkUIRModule m.roots nextFn m.sums m.closures outFns)) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays m (MkUIRModule m.roots nextFn m.sums m.closures outFns)
admitWriterWorkers = RevWriterWorkers

export
0 admitClosedDelays :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 m : UIRModule} -> {0 closed : ClosedSuspensions m} ->
  (0 prior : LinkedProof PhPostArrays imports m) ->
  (0 exact : closeSuspensions hw m prior = Right (ClosedDelaysTo closed)) ->
  (0 checked : LinkedProof PhPostArrays imports (installClosed m closed.image)) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays m (installClosed m closed.image)
admitClosedDelays = RevClosedDelays

export
0 admitReturnWorkers :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 calls : PromotedCalls imports} -> {0 d : Demands} ->
  (0 receipt : DirectReturns src calls d) ->
  Revision src Nothing Nothing PhPostArrays PhPostArrays (demandProgram (originalCalls calls)) (demandProgram d)
admitReturnWorkers = RevReturnWorkers

export
0 admitAllocated :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 d : Demands} -> {0 table : LayoutTable} ->
  {0 cfg : OptNotesConfig} -> {0 protect : FnId -> Bool} ->
  {0 alloc : MemoryAllocation d} ->
  (0 prior : LinkedProof PhPostArrays imports (demandProgram d)) ->
  (0 exact : allocateRowsWithNotes imports cfg protect table d = Right alloc) ->
  (0 checked : LinkedProof PhPostMemory imports (ownedGraph d alloc.outFns)) ->
  (0 unique : checkUniquenessPromises table (ownedGraph d alloc.outFns) checked = Right ()) ->
  (0 paid : Charged table (ownedGraph d alloc.outFns).roots (linkedSignatures checked) (ownedGraph d alloc.outFns).fns) ->
  Revision src (Just table) (Just table) PhPostArrays PhPostMemory (demandProgram d) (ownedGraph d alloc.outFns)
admitAllocated = RevAllocated

export
0 admitReusedCells :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 m : UIRModule} -> {0 table : LayoutTable} -> {0 r : ReuseRevision m.fns} ->
  (0 input : LinkedProof PhPostMemory imports m) ->
  (0 paid : Charged table m.roots (linkedSignatures input) m.fns) ->
  (0 exact : runDropSpecAndExpandReuse table m input paid = Right r) ->
  (0 checked : LinkedProof PhPostMemory imports (reuseModule m r)) ->
  (0 balanced : (checkSpecializations table m input paid r checked).fst = Right ()) ->
  Revision src (Just table) (Just table) PhPostMemory PhPostMemory m (reuseModule m r)
admitReusedCells = RevReusedCells

export
0 admitLoopWorkers :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 m : UIRModule} -> {0 table : LayoutTable} ->
  {0 cfg : OptNotesConfig} -> {0 tailOut : TailOutput m} ->
  {0 countedFns : List FnGraph} -> {0 countedDelta : DeltaRow tailOut.outFns countedFns} ->
  {0 stats : TailStats} -> {0 notes : List OptNote} ->
  (0 input : LinkedProof PhPostMemory imports m) ->
  (0 exact : runTailPassWithNotes cfg table m = Right (tailOut, stats, notes)) ->
  (0 checked : LinkedProof PhPostTRMC imports (tailModule m tailOut)) ->
  (0 lowered : lowerCountedLoops table (tailModule m tailOut) checked = Right (countedFns ** countedDelta)) ->
  (0 valid : LinkedProof PhPostTRMC imports (MkUIRModule m.roots tailOut.nextFn m.sums m.closures countedFns)) ->
  Revision src (Just table) (Just table) PhPostMemory PhPostTRMC m (MkUIRModule m.roots tailOut.nextFn m.sums m.closures countedFns)
admitLoopWorkers = RevLoopWorkers

export
0 admitFramed :
  {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} ->
  {0 table : LayoutTable} -> {0 m, out : UIRModule} ->
  (0 prior : LinkedProof PhPostTRMC imports m) ->
  (0 credits : Counted table (linkedSignatures prior) m) ->
  (0 loans : FrameLoans table (linkedSignatures prior) m credits out) ->
  (0 checked : LinkedProof PhPostFrames imports out) ->
  (0 paid : FrameReceipt prior checked loans) ->
  Revision src (Just table) (Just table) PhPostTRMC PhPostFrames m out
admitFramed = RevFramed

export
0 alreadyClosed : (src : PassInput hw imports) -> defuncIdle src.input.mod = True ->
                  out = src.input.mod -> Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod out
alreadyClosed src idle Refl = NoClosures src idle

export
0 noArrayWork : (m : UIRModule) -> (0 linked : LinkedProof PhPostDefunc imports m) ->
                arraysIdle m = True -> Revision src Nothing Nothing PhPostDefunc PhPostArrays m m
noArrayWork m linked idle = NoPulls linked idle

export
0 completeArrays : {0 src : PassInput hw imports} -> {0 before, after : UIRModule} ->
                   (0 _ : Revision src Nothing Nothing PhPostDefunc PhPostDefunc before after) ->
                   (0 _ : ArrayPhaseComplete after) ->
                   Revision src Nothing Nothing PhPostDefunc PhPostArrays before after
completeArrays = CompleteArrays

export
0 compose : (0 _ : Revision src pl0 pl1 p q x y) -> (0 _ : Revision src pl1 pl2 q r y z) -> Revision src pl0 pl2 p r x z
compose = Chain

export
0 crossLayout : {0 hw : HwTarget} -> {0 src : PassInput hw imports} -> {0 m : UIRModule} ->
                (0 cfg : OptNotesConfig) -> (0 layouts : LayoutTable) -> (0 notes : List OptNote) ->
                (0 linked : LinkedProof PhPostArrays imports m) ->
                (0 exact : computeLayoutsWithNotesForImage src.product cfg m hw = Right (layouts, notes)) ->
                Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m
crossLayout cfg _ notes = CrossLayout cfg notes

-- A body sweep can change only functions. The one checker carries the
-- original declarations through both same-phase and phase-changing edits.
export
data Swept : (0 src : PassInput hw imports) -> (0 place : Maybe LayoutTable) ->
             (0 p, q : Phase) -> (0 input : UIRModule) -> Type where
  SweptUnchanged : (0 evidence : Revision src place place p p input input) ->
                   Swept src place p p input
  SweptChanged : (fs : List FnGraph) -> (delta : DeltaRow input.fns fs) ->
                 (0 evidence : Revision src place place p q input
                    (MkUIRModule input.roots input.nextFn input.sums input.closures fs)) ->
                 Swept src place p q input

export
checkSwept : {0 imports : RustRegistry} -> {q : Phase} -> PhaseUpgrade p q -> (input : UIRModule) ->
             LinkedProof p imports input -> Swept src place p q input ->
             Either VerifyError (out : UIRModule ** Subset (LinkedProof q imports out)
                                  (\_ => Revision src place place p q input out))
checkSwept _ input lp (SweptUnchanged ev) = Right (input ** Element lp ev)
checkSwept up input lp (SweptChanged fs delta ev) = do
  ok <- checkSameSpaceDelta up imports input lp fs delta
  Right (MkUIRModule input.roots input.nextFn input.sums input.closures fs ** Element ok ev)

export
sweep : {0 stable, task : FnGraph -> Type} -> (0 src : PassInput hw imports) -> (0 place : Maybe LayoutTable) ->
        (0 p : Phase) -> (input : UIRModule) -> (0 linked : LinkedProof p imports input) ->
        (decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
        (worker : (f : FnGraph) -> task f -> ST s (Edit place p (plainAt place hw input) f)) ->
        (changed : FnId -> ST s ()) -> ST s (Swept src place p p input)
sweep {hw} {stable} {task} src place p input linked decide worker changed =
  walk False input.fns [] Begin (\_, rest => rest)
  where
    walk : (dirty : Bool) -> (fs, acc : List FnGraph) ->
           (0 trace : Sweep place p (plainAt place hw input) stable task input.fns fs acc) ->
           (resume : (xs : List FnGraph) -> DeltaRow fs xs ->
             DeltaRow input.fns (reverseOnto xs acc)) ->
           ST s (Swept src place p p input)
    walk False [] _ _ _ = pure (SweptUnchanged (Still linked))
    walk True [] acc trace resume =
      pure (SweptChanged (reverse acc) (resume [] DeltaNil) (Bodies linked trace))
    walk dirty (f :: fs) acc trace resume = decide f >>= \case
      Reuse why => walk dirty fs (f :: acc) (Kept trace (Reuse why))
                     (\xs, tl => resume (f :: xs) (DeltaKeep tl))
      Run job => worker f job >>= \edit => useEdit edit
        (walk dirty fs (f :: acc) (Kept trace (Run job))
          (\xs, tl => resume (f :: xs) (DeltaKeep tl)))
        (\g, rule =>
          changed f.fnId >> walk True fs (g :: acc) (Changed trace job rule)
            (\xs, tl => resume (g :: xs) (DeltaReplace tl)))

public export
data ArrayFnDone : (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  FnDoneSame : (0 done : CompleteArrayFn f) -> ArrayFnDone plain f
  FnDoneEdit : (after : FnGraph) ->
               {0 grp : Group f after} ->
               (0 rule : Rule Nothing PhPostDefunc plain f after grp) ->
               (0 done : CompleteArrayFn after) -> ArrayFnDone plain f

export
chainFnDone : {0 f, g : FnGraph} -> {0 g1 : Group f g} ->
              (gLive : FnGraph) -> {0 eqG : gLive = g} ->
              (0 first : Rule Nothing PhPostDefunc plain f g g1) ->
              ArrayFnDone plain g -> ArrayFnDone plain f
chainFnDone gLive {eqG = Refl} first (FnDoneSame done) = FnDoneEdit gLive first done
chainFnDone _ first (FnDoneEdit h second done) = FnDoneEdit h (chainRule first second) done

export
sweepArraysST : (0 src : PassInput hw imports) -> (input : UIRModule) ->
                (0 linked : LinkedProof PhPostDefunc imports input) ->
                (worker : (f : FnGraph) -> ST s (Either PullLookupError (ArrayFnDone (plainAt Nothing hw input) f))) ->
                ST s (Either PullLookupError (Swept src Nothing PhPostDefunc PhPostArrays input))
sweepArraysST {hw} src input linked worker = walk input.fns [] Begin [] (\_, rest => rest)
  where
    0 revAll : All p xs -> All p ys -> All p (reverseOnto ys xs)
    revAll [] ys = ys
    revAll (px :: pxs) ys = revAll pxs (px :: ys)

    walk : (fs, acc : List FnGraph) ->
           (0 trace : Sweep Nothing PhPostDefunc (plainAt Nothing hw input) (\_ => ()) (\_ => ()) input.fns fs acc) ->
           (0 doneAcc : All CompleteArrayFn acc) ->
           (resume : (xs : List FnGraph) -> DeltaRow fs xs ->
             DeltaRow input.fns (reverseOnto xs acc)) ->
           ST s (Either PullLookupError (Swept src Nothing PhPostDefunc PhPostArrays input))
    walk [] acc trace doneAcc resume =
      pure (Right (SweptChanged (reverse acc) (resume [] DeltaNil)
                                (CompleteArrays (Bodies linked trace) (revAll doneAcc []))))
    walk (f :: fs) acc trace doneAcc resume = do
      Right res <- worker f | Left err => pure (Left err)
      case res of
        FnDoneSame ok => walk fs (f :: acc) (Kept trace (Run ())) (ok :: doneAcc)
                              (\xs, tl => resume (f :: xs) (DeltaKeep tl))
        FnDoneEdit g rule ok => walk fs (g :: acc) (Changed trace () rule) (ok :: doneAcc)
                                     (\xs, tl => resume (g :: xs) (DeltaReplace tl))
