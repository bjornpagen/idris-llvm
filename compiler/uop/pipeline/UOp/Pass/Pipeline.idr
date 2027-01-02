-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Complete pure Idris 2 middle-end pipeline:
|||   PreDefunc -> Defunc -> [Inline -> Transitions -> Columns] -> Arrays+Rangeify
|||   -> [Rewrite+Zone -> MemoizeCafs -> StrWriter] -> Suspensions
|||   -> StaticPromote -> DirectResult -> CrossLayout -> Borrow+Perceus+Reuse
|||   -> Tail+Counted -> Frames
||| with one unified layout- and phase-indexed Revision through emission.
module UOp.Pass.Pipeline

import Data.Singleton
import UOp.Contract
import Concurrent.Parallel

import Data.DPair
import Data.List1
import UOp.Arena
import UOp.Literal
import UOp.Module
import UOp.Types
import UOp.Op
import public UOp.Pass.Body
import UOp.Pass.Rewrite.Engine
import UOp.Pass.ArraysFuse
import UOp.ExtSym
import UOp.Refusal
import UOp.Pass
import UOp.Pass.Suspension
import UOp.Pass.Counted
import UOp.Pass.Demand
import UOp.Pass.DirectResult
import UOp.Pass.FrameCredits
import UOp.Pass.Inline.Caf
import UOp.Pass.Transition
import public UOp.Pass.OptNotes
import UOp.Pass.Defunc
import UOp.Pass.Inline
import UOp.Pass.Rewrite
import UOp.Pass.StrWriter
import UOp.Pass.SoAUnbox
import UOp.Pass.StaticPromote
import UOp.Pass.Carrier
import UOp.Pass.Borrow
import UOp.Pass.Perceus
import UOp.Pass.ExpandReuse
import UOp.Pass.Tail
import UOp.Pass.FrameCycles
import UOp.Pass.Sweep

%default total

public export
data PipelineError
  = ErrVerifyStage String VerifyError
  | ErrDefunc VerifyError
  | ErrSuspension VerifyError
  | ErrDemand VerifyError
  | ErrInlineFrontier Nat
  | ErrArrays PullLookupError
  | ErrRewrite RewriteError
  | ErrStaticPromote StaticPromoteError
  | ErrWasmRootClosure WasmRootClosureError
  | ErrLayoutPlan LayoutPlanError
  | ErrDirectResult DirectError
  | ErrFrames FrameError
  | ErrPerceusStage String OwnershipError
  | ErrSpecialized String OwnershipError
  | ErrRefusal UnsupportedDiag

showLayoutPlanError : LayoutPlanError -> String
showLayoutPlanError (MissingSumId owner target) = "missing sum " ++ show target ++ " referenced by sum " ++ show owner
showLayoutPlanError (CyclicByValueSum sids)     = "cyclic by-value inline sum SCC: " ++ show (forget sids)
showLayoutPlanError (IncompletePlan exp got)    = "incomplete layout plan: expected " ++ show exp ++ ", got " ++ show got

public export
Show PipelineError where
  show (ErrVerifyStage stg e)  = "verify failed at " ++ stg ++ ": " ++ show e
  show (ErrSuspension err)     = "suspension conversion failed: " ++ show err
  show (ErrDefunc errs)        = "defunctionalization failed: " ++ show errs
  show (ErrDemand e)           = "cannot plan constructor demand: " ++ show e
  show (ErrInlineFrontier n)   = "inline frontier non-empty at stop: " ++ show n
  show (ErrArrays e)           = "array fusion failed: " ++ show e
  show (ErrRewrite e)          = "rewrite pass failed: " ++ show e
  show (ErrStaticPromote e)    = "static promotion failed: " ++ show e
  show (ErrWasmRootClosure e)  = "Wasm root closure failed: " ++ show e
  show (ErrLayoutPlan e)       = "cannot build layout plan: " ++ showLayoutPlanError e
  show (ErrDirectResult e)     = "cannot transfer constructed result: " ++ show e
  show (ErrFrames e)         = "cannot lower recursive frames: " ++ show e
  show (ErrPerceusStage stg e) = "Perceus ownership failed at " ++ stg ++ ": " ++ show e
  show (ErrSpecialized name e) = "specialized ownership failed at " ++ name ++ ": " ++ show e
  show (ErrRefusal d)          = formatDiag d

public export
record PipelineStats where
  constructor MkPipelineStats
  defuncStats    : DefuncStats
  inlineStats    : InlineStats
  rwStats        : RewriteStats
  strWriterStats : StrWriterStats
  arrStats       : ArraysStats
  staticPromoted : Nat
  memStats       : MemoryStats
  tailStats      : TailStats
  frameStats     : FrameStats

public export
Show PipelineStats where
  show s = "PipelineStats{" ++ show s.defuncStats ++ ", " ++ show s.inlineStats
        ++ ", " ++ show s.rwStats ++ ", " ++ show s.strWriterStats ++ ", " ++ show s.arrStats
        ++ ", staticPromoted=" ++ show s.staticPromoted ++ ", " ++ show s.memStats
        ++ ", " ++ show s.tailStats ++ ", " ++ show s.frameStats ++ "}"

export
record ArrayProgram (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : PassInput hw imports) where
  constructor Scheduled
  graph : UIRModule
  checked : LinkedProof PhPostArrays imports graph
  0 path : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod graph
  policy : Singleton (src.product, src.improve)
  cfg : OptNotesConfig
  defunc : DefuncStats
  inline : InlineStats
  arrays : ArraysStats
  notes : List OptNote

export
arrayModule : ArrayProgram imports chip src -> UIRModule
arrayModule p = p.graph

export
arrayLink : (p : ArrayProgram imports hw src) -> LinkedProof PhPostArrays imports (arrayModule p)
arrayLink p = p.checked

export
simplifyError : SimplifyError -> PipelineError
simplifyError (SimplifyRewrite e) = ErrRewrite e
simplifyError (SimplifyVerify e)  = ErrVerifyStage "rewrite(PostArrays)" e

inlineError : InlineFailure -> PipelineError
inlineError (DemandFailure e) = ErrDemand e
inlineError (PlanFailure e) = ErrVerifyStage "constructor-plan(PostDefunc)" e
inlineError (InlineFailureAtLink e) = ErrVerifyStage "inline(PostDefunc)" e
inlineError (InlineResidualFrontier n) = ErrInlineFrontier n
inlineError (InlineRewriteFailed e) = ErrRewrite e

recorded : (e -> PipelineError) -> (r : Either e a) -> Either PipelineError (Subset a (\x => r = Right x))
recorded err (Left e) = Left (err e)
recorded _ (Right x) = Right (Element x Refl)

-- Even an empty family inventory can follow edits during call preparation.
export
defunctionalizeModuleChecked : Bool -> (imports : RustRegistry) -> (source : PassInput hw imports) ->
  Either VerifyError (Change {a=(Program PhPostDefunc imports, ClosureReport)}
    source Nothing Nothing PhPreDefunc PhPostDefunc source.input.mod (\r => programModule (fst r)))
defunctionalizeModuleChecked keepOrigins imports source with (defuncIdle source.input.mod) proof idle
  _ | True with (openProgram PhPostDefunc imports source.input.mod) proof opened
    _ | Left err = Left err
    _ | Right p = Right (Revised (p, MkDefuncStats 0 0 0 0, [])
       (alreadyClosed source idle (openedGraph PhPostDefunc imports source.input.mod opened)))
  _ | False with (liftFunctions {keepOrigins} source.input) proof exact
    _ | Left err = Left err
    _ | Right (image, stats) with (openProgram PhPostDefunc imports (installClosed source.input.mod image)) proof opened
      _ | Left err = Left err
      _ | Right p = Right (Revised (p, stats)
          (admitLiftedFunctions {src=source} {p} exact (openedGraph PhPostDefunc imports (installClosed source.input.mod image) opened)))

data Prepared : (0 src : PassInput hw imports) -> (0 phase : Phase) -> Type -> Type where
  Advanced : {0 src : PassInput hw imports} -> (m : UIRModule) ->
             (valid : LinkedProof phase imports m) ->
             (0 path : Revision src Nothing Nothing PhPreDefunc phase src.input.mod m) ->
             detail -> Prepared src phase detail

export
prepareFunctions : OptNotesConfig -> Bool -> (hw : HwTarget) -> (imports : RustRegistry) ->
                (src : PassInput hw imports) -> Either PipelineError (ArrayProgram imports hw src, List (String, String))
prepareFunctions cfg keepOrigins hw imports src = do
  let policy : Singleton (src.product, src.improve)
      policy = Val (src.product, src.improve)
  Revised (closed, ds, sources) a <- mapFst ErrDefunc (defunctionalizeModuleChecked keepOrigins imports src)
  linked <- mapFst (ErrVerifyStage "defunc(PostDefunc)") (linkProgram closed)
  Advanced preMod preLinked revPre (iStats, iNotes, owners) <-
    the (Either PipelineError (Prepared src PhPostDefunc (InlineStats, List OptNote, List (String, String)))) $
    if snd policy.unVal
      then do
        Revised observed discovery <- takeInput (\p => Either PipelineError (Change {a=DemandPlan imports} src Nothing Nothing PhPostDefunc PhPostDefunc
          (programModule p) (\r => programModule (plannedProgram r)))) (enterStage {licence = ()} (AtStartInline cfg) closed a linked) $
          \_, p, _, lk => mapFst ErrDemand (discoverDemands src imports p lk)
        Element done inlinedExact <- recorded inlineError
          (runInlining {keepOrigins} cfg (plannedProgram observed) (plannedDemands observed) (plannedGraph observed) (plannedLink observed))
        let valid = done.inlinedLink
            0 revInline = compose (compose a discovery) (admitInlineImage (plannedGraph observed) inlinedExact)
        Advanced transMod accepted revTrans _ <-
          the (Either PipelineError (Prepared src PhPostDefunc ())) $
          takeInput (\_ => Either PipelineError (Prepared src PhPostDefunc ())) (enterStage {licence = ()} AtTransitions done.inlinedModule revInline valid) $ \_, m, history, lk => do
            Element (RevisedRows transFns transDelta) transition <- recorded ErrDemand (pruneDispatch m lk)
            accepted <- mapFst (ErrVerifyStage "transitions(PostDefunc)")
              (checkSameSpaceDelta (UpgradeRefl PhPostDefunc) imports m lk transFns transDelta)
            Right (Advanced (MkUIRModule m.roots m.nextFn m.sums m.closures transFns) accepted
                            (compose history (admitPruned lk transition accepted)) ())
        Advanced colMod colOk revCol _ <-
          the (Either PipelineError (Prepared src PhPostDefunc ())) $
          takeInput (\_ => Either PipelineError (Prepared src PhPostDefunc ())) (enterStage {licence = ()} (AtColumns hw) transMod revTrans accepted) $ \spec, m, history, lk => do
            let AtColumns tHw = spec
            Element (RevisedRows colFns colDelta, _) columns <- recorded (ErrVerifyStage "column plan") (unboxColumns tHw m)
            colOk <- mapFst (ErrVerifyStage "columns(PostDefunc)")
              (checkSameSpaceDelta (UpgradeRefl PhPostDefunc) imports m lk colFns colDelta)
            Right (Advanced (MkUIRModule m.roots m.nextFn m.sums m.closures colFns) colOk
                            (compose history (admitSplitColumns lk columns colOk)) ())
        Right (Advanced colMod colOk revCol (done.inlinedStats, done.inlinedNotes, done.specializations))
      else
        Right (Advanced (programModule closed) linked a (emptyInlineStats, [], []))
  Revised (arrMod ** (ok, counts)) e <-
    mapFst (either ErrArrays (ErrVerifyStage "arrays(PostArrays)"))
           (runArraysPassWithStats src preMod preLinked)
  Right (Scheduled arrMod ok (compose revPre e) policy cfg ds iStats counts iNotes, sources ++ owners)

export
prepareArrays : OptNotesConfig -> (hw : HwTarget) -> (imports : RustRegistry) ->
                (src : PassInput hw imports) -> Either PipelineError (ArrayProgram imports hw src)
prepareArrays cfg hw imports src = map fst (prepareFunctions cfg False hw imports src)

-- The initial charge covers the owned rows. The residual check certifies
-- the entire edited spine before tail lowering changes it again.
export
data MemoryPath : (0 src : PassInput hw imports) -> (0 table : LayoutTable) ->
    (0 input, counted : UIRModule) -> (0 valid : LinkedProof PhPostTRMC imports counted) ->
    (0 credits : Counted table (linkedSignatures valid) counted) -> Type where
  Accounted : {0 src : PassInput hw imports} -> {0 table : LayoutTable} -> {0 input, counted : UIRModule} ->
    {0 valid : LinkedProof PhPostTRMC imports counted} -> {0 credits : Counted table (linkedSignatures valid) counted} ->
    (0 owned : VerifiedModule PhPostMemory imports) ->
    (0 allocated : Revision src (Just table) (Just table) PhPostArrays PhPostMemory input owned.mod) ->
    (0 unique : Promises table owned.mod owned.linked) ->
    (0 charged : Charged table owned.mod.roots (linkedSignatures owned.linked) owned.mod.fns) ->
    (0 edited : ReuseRevision owned.mod.fns) ->
    (0 reused : Revision src (Just table) (Just table) PhPostMemory PhPostMemory owned.mod (MkUIRModule owned.mod.roots owned.mod.nextFn owned.mod.sums owned.mod.closures edited.bodies)) ->
    (0 verified : LinkedProof PhPostMemory imports (MkUIRModule owned.mod.roots owned.mod.nextFn owned.mod.sums owned.mod.closures edited.bodies)) ->
    (0 balanced : (checkSpecializations table owned.mod owned.linked charged edited verified).fst = Right ()) ->
    (0 loops : Revision src (Just table) (Just table) PhPostMemory PhPostTRMC (MkUIRModule owned.mod.roots owned.mod.nextFn owned.mod.sums owned.mod.closures edited.bodies) counted) ->
    (0 countedExactly : verifySpecializations table counted valid = Right credits) ->
    MemoryPath src table input counted valid credits

record DirectReceipt (0 src : PassInput hw imports) (0 table : LayoutTable)
                     (0 input, counted : UIRModule) (0 valid : LinkedProof PhPostTRMC imports counted)
                     (0 credits : Counted table (linkedSignatures valid) counted)
                     (0 result : VerifiedModule PhPostFrames imports) where
  constructor Settled
  0 calls : PromotedCalls imports
  0 selected : Demands
  0 returns : DirectReturns src calls selected
  0 selectedGraph : demandProgram selected = input
  0 memory : MemoryPath src table input counted valid credits
  0 loans : FrameLoans table (linkedSignatures valid) counted credits result.mod
  0 paid : FrameReceipt valid result.linked loans
  0 audited : auditReturns returns result.mod loans = Right ()

export
record PipelineResult (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : PassInput hw imports) where
  constructor Sealed
  layouts : LayoutTable
  0 targetEq : layouts.target = hw
  0 imageEq : layouts.image = src.product
  layoutPlan : LayoutPlan layouts
  0 planExact : buildLayoutPlan layouts = Right layoutPlan
  0 preMemory : UIRModule
  0 postMemory : UIRModule
  0 postLinked : LinkedProof PhPostTRMC imports postMemory
  0 credits : Counted layouts (linkedSignatures postLinked) postMemory
  postTail : VerifiedModule PhPostFrames imports
  unsized : UnsizedCtors layouts postTail.mod
  roles : FnFacts FrameRole
  0 receipt : DirectReceipt src layouts preMemory postMemory postLinked credits postTail
  0 path : Revision src Nothing (Just layouts) PhPreDefunc PhPostFrames src.input.mod postTail.mod
  stats : PipelineStats
  notes : List OptNote

smallNatFor : (imports : RustRegistry) -> (0 src : PassInput hw imports) ->
              (m : UIRModule) -> (ok : LinkedProof PhPostArrays imports m) ->
              (0 prior : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
              Either PipelineError (Prepared src PhPostArrays ())
smallNatFor imports src m ok prior with (demoteSmallNats m) proof snExact
  _ | MkSmallNatOut outFns delta stats =
    if stats == zeroSmallNatStats
      then Right (Advanced m ok prior ())
      else do
        valid <- mapFst (ErrVerifyStage "smallnat(PostArrays)")
                        (checkSameSpaceDelta (UpgradeRefl PhPostArrays) imports m ok outFns delta)
        Right (Advanced (MkUIRModule m.roots m.nextFn m.sums m.closures outFns) valid
                        (compose prior (admitSmallNat ok snExact valid)) ())

writersFor : (imports : RustRegistry) -> (0 src : PassInput hw imports) ->
             (m : UIRModule) -> (ok : LinkedProof PhPostArrays imports m) ->
             (0 prior : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
             Either PipelineError (Prepared src PhPostArrays StrWriterStats)
writersFor imports src m ok prior with (lowerStringWriters m) proof made
  _ | WritersUnchanged _ _ =
    Right (Advanced m ok prior (MkStrWriterStats 0 0))
  _ | WritersChanged _ Refl nextFn outFns delta stats = do
    valid <- mapFst (ErrVerifyStage "writers(PostArrays)")
                    (checkModuleDelta (UpgradeRefl PhPostArrays) imports m ok m.roots nextFn outFns delta)
    Right (Advanced (MkUIRModule m.roots nextFn m.sums m.closures outFns) valid
                    (compose prior (admitWriterWorkers ok made valid)) stats)

closeFor : (hw : HwTarget) -> (imports : RustRegistry) -> (0 src : PassInput hw imports) ->
           (m : UIRModule) -> (ok : LinkedProof PhPostArrays imports m) ->
           (0 prior : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
           Either PipelineError (Prepared src PhPostArrays ())
closeFor hw imports src m ok prior with (closeSuspensions hw m ok) proof exact
  _ | Left err = Left (ErrSuspension err)
  _ | Right (NoSuspensions _) = Right (Advanced m ok prior ())
  _ | Right (ClosedDelaysTo closed) = do
    linked <- mapFst (ErrVerifyStage "rewrite+writers+closures(PostArrays)")
                     (checkDeclarationsExtension (UpgradeRefl PhPostArrays) imports m ok
                       m.roots closed.image.end closed.image.shapes [] closed.image.rows closed.delta)
    Right (Advanced (installClosed m closed.image) linked
                    (compose prior (admitClosedDelays ok exact linked)) ())

data MemoryBuilt : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : PassInput hw imports) ->
                   (0 layouts : LayoutTable) -> (0 selected : Demands) -> Type where
  BuiltMemory : {0 src : PassInput hw imports} -> {0 layouts : LayoutTable} -> {0 selected : Demands} ->
                (owned : UIRModule) -> (ms : MemoryStats) -> (borrowNotes : List OptNote) ->
                (checked : LinkedProof PhPostMemory imports owned) ->
                (0 mem : Revision src (Just layouts) (Just layouts) PhPostArrays PhPostMemory (demandProgram selected) owned) ->
                (0 unique : Promises layouts owned checked) ->
                (charged : Charged layouts owned.roots (linkedSignatures checked) owned.fns) ->
                MemoryBuilt src layouts selected

paidChoice : (r : Maybe a) -> Maybe (Subset a (\x => r = Just x))
paidChoice Nothing = Nothing
paidChoice (Just x) = Just (Element x Refl)

data TailBuilt : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : PassInput hw imports) ->
                 (0 layouts : LayoutTable) -> (0 preTailMod : UIRModule) -> Type where
  BuiltTail : {0 src : PassInput hw imports} -> {0 layouts : LayoutTable} -> {0 preTailMod : UIRModule} ->
              (finalMod : UIRModule) ->
              (valid : LinkedProof PhPostTRMC imports finalMod) ->
              (credits : Counted layouts (linkedSignatures valid) finalMod) ->
              (0 loops : Revision src (Just layouts) (Just layouts) PhPostMemory PhPostTRMC preTailMod finalMod) ->
              (0 countedExactly : verifySpecializations layouts finalMod valid = Right credits) ->
              (ts : TailStats) -> (tNotes : List OptNote) ->
              TailBuilt src layouts preTailMod

reuseMod : (m : UIRModule) -> ReuseRevision m.fns -> UIRModule
reuseMod m r = MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies

0 chosenImage : {0 mode : (ImageKind, Bool)} -> (s : Singleton mode) -> fst s.unVal = fst mode
chosenImage (Val _) = Refl

export
finishProgram : {hw : HwTarget} -> {imports : RustRegistry} -> (0 src : PassInput hw imports) ->
                ArrayProgram imports hw src ->
                ({0 table : LayoutTable} -> List (Activation table) -> VerifiedModule PhPostTRMC imports -> PipelineResult imports hw src -> a) ->
                Either PipelineError a
finishProgram {hw} {imports} src (Scheduled raw evidence path policy cfg ds counts as0 ns) receive = do
  let improve = snd policy.unVal
  Advanced preSusp preSuspOk revPreSusp (rwSt, cafAdd, swSt, rwNotes) <-
    the (Either PipelineError (Prepared src PhPostArrays (RewriteStats, Nat, StrWriterStats, List OptNote))) $
    if improve
      then takeInput (\_ => Either PipelineError (Prepared src PhPostArrays (RewriteStats, Nat, StrWriterStats, List OptNote))) (enterStage {licence = ()} (AtSimplify hw cfg) raw path evidence) $ \spec, m, history, lk => do
        let Data.Singleton.Val (tHw, tCfg) = settings spec
        Advanced snMod snOk snRev _ <- smallNatFor imports src m lk history
        done <- mapFst simplifyError (simplifyAfterArrays tHw tCfg snMod snOk)
        let 0 a = installSimplified snOk done
        Revised cached b <- mapFst (ErrVerifyStage "cafs(PostArrays)") (memoizePureCafs src done.simplified done.linked)
        Advanced written valid trail stats <-
          writersFor imports src cached.memoized cached.memoizedLink (compose snRev (compose a b))
        Right (Advanced written valid trail (done.rewriteStats, cached.cafCount, stats, done.splitNotes))
      else
        Right (Advanced raw evidence path (zeroRewriteStats, 0, MkStrWriterStats 0 0, []))
  Advanced postSusp postSuspLinked revPost _ <- closeFor hw imports src preSusp preSuspOk revPreSusp
  let stats = MkPipelineStats ds ({ cafsMemoized $= (+ cafAdd) } counts) rwSt swSt as0
      notes = ns ++ rwNotes
  Revised cells promoted <- mapFst ErrStaticPromote
                           (runStaticPromotion src (enterStage {licence = ()} (AtPromote imports) postSusp revPost postSuspLinked))
  let Element calls exact = afterPromotion cells
  (selected ** returns) <- mapFst ErrDirectResult (routeResults imports src calls)
  let 0 routed = replace {p = \m => Revision src Nothing Nothing PhPostArrays PhPostArrays m (demandProgram selected)}
                    exact (admitReturnWorkers returns)
      ok = directReturnsOk calls returns
  Element (layouts, layoutNotes) computed <-
    recorded ErrWasmRootClosure (computeLayoutsWithNotesForImage (fst policy.unVal) cfg (demandProgram selected) hw)
  Element plan planExact <- recorded ErrLayoutPlan (buildLayoutPlan layouts)
  let 0 layoutExact = replace {p = \i => computeLayoutsWithNotesForImage i cfg (demandProgram selected) hw = Right (layouts, layoutNotes)} (chosenImage policy) computed
      0 placed = crossLayout cfg layouts layoutNotes ok layoutExact
      0 preMem = compose (compose revPost (compose promoted routed)) placed
  BuiltMemory owned ms borrowNotes checked mem unique charged <-
    takeInput (\d => Either PipelineError (MemoryBuilt src layouts d)) (enterStage {licence = RoutedBy returns} (AtMemory cfg (isDirectTransfer returns) layouts plan planExact) selected preMem ok) $ \spec, d, _, lk => do
      let Data.Singleton.Val (tCfg, _, tLay) = settings spec
      Element alloc allocated <-
        recorded (ErrVerifyStage "borrow inference") (allocateRowsWithNotes imports tCfg (isDirectTransfer returns) tLay d)
      checked <- mapFst (ErrVerifyStage "memory(PostMemory)") (checkMemoryDelta imports (demandProgram d) lk alloc.outFns alloc.delta)
      unique <- mapFst ErrRefusal (checkUniquenessPromises tLay (ownedGraph d alloc.outFns) checked)
      charged <- mapFst (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus tLay (ownedGraph d alloc.outFns) checked)
      let 0 initial = admitAllocated lk allocated checked unique charged
          keep = BuiltMemory (ownedGraph d alloc.outFns) alloc.stats alloc.notes checked initial unique charged
      Just (Element edit applied) <- pure (paidChoice (renew tCfg tLay d alloc (isDirectTransfer returns)))
        | Nothing => Right keep
      valid <- mapFst (ErrVerifyStage "owner transfer") (checkModuleDelta (UpgradeRefl PhPostMemory) imports
                     (ownedGraph d alloc.outFns) checked (demandProgram d).roots edit.horizon edit.bodies edit.delta)
      Right paid <- pure (recheckPromises tLay (ownedGraph d alloc.outFns) checked unique edit.horizon edit.bodies edit.delta valid)
        | Left _ => Right keep
      credits <- mapFst (ErrPerceusStage "owner transfer") (verifyMemoryEdit tLay (ownedGraph d alloc.outFns) checked charged edit.horizon edit.bodies edit.delta valid)
      let 0 step = admitRenewal allocated applied valid paid credits
      Right (BuiltMemory (renewedGraph d edit) edit.stats edit.notes valid (compose initial step) paid credits)
  let atReuse = ErrVerifyStage "dropspec+expandreuse(PostMemory)"
  Element edited applied <- recorded atReuse (runDropSpecAndExpandReuse layouts owned checked charged)
  verified <- mapFst atReuse (checkSameSpaceDelta (UpgradeRefl PhPostMemory) imports owned checked edited.bodies edited.delta)
  Element () balanced <- recorded (uncurry ErrSpecialized) (checkSpecializations layouts owned checked charged edited verified).fst
  let 0 reuse = admitReusedCells checked charged applied verified balanced
      totals = stats cells.promotedCount ms
      log = notes ++ layoutNotes ++ borrowNotes
  BuiltTail finalMod valid credits loops countedExactly ts tNotes <-
    the (Either PipelineError (TailBuilt src layouts (reuseMod owned edited))) $
    takeInput (\m => Either PipelineError (TailBuilt src layouts m)) (enterStage {licence = ReuseEnd (compose preMem mem) reuse} (AtTail cfg layouts plan planExact) (reuseMod owned edited) (compose (compose preMem mem) reuse) verified) $ \spec, preTailMod, _, lk => do
      let Data.Singleton.Val (tCfg, tLay) = settings spec
      Element (tailOut, ts, tNotes) lowered <-
        recorded (ErrVerifyStage "tail workers") (runTailPassWithNotes tCfg tLay preTailMod)
      tailLinked <- mapFst (ErrVerifyStage "tail(PostTRMC)")
                           (checkModuleDelta UpgradeTRMC imports preTailMod lk
                                             preTailMod.roots tailOut.nextFn tailOut.outFns tailOut.delta)
      Element (countedFns ** countedDelta) folded <-
        recorded (ErrVerifyStage "counted loops") (lowerCountedLoops tLay (tailModule preTailMod tailOut) tailLinked)
      valid <- mapFst (ErrVerifyStage "tail+counted(PostTRMC)")
                      (checkSameSpaceDelta (UpgradeRefl PhPostTRMC) imports (tailModule preTailMod tailOut) tailLinked countedFns countedDelta)
      Element credits countedExactly <-
        recorded (uncurry ErrSpecialized)
                 (verifySpecializations tLay (MkUIRModule preTailMod.roots tailOut.nextFn preTailMod.sums preTailMod.closures countedFns) valid)
      Right (BuiltTail (MkUIRModule preTailMod.roots tailOut.nextFn preTailMod.sums preTailMod.closures countedFns) valid credits (admitLoopWorkers lk lowered tailLinked folded valid) countedExactly ts tNotes)
  let 0 memory : MemoryPath src layouts (demandProgram selected) finalMod valid credits =
        Accounted (MkVerifiedModule owned checked) mem unique charged edited reuse verified balanced loops countedExactly
  (frames ** (fs, loans)) <- mapFst ErrFrames (runFrameCyclePlanningWithStats finalMod layouts credits)
  finalRaw <- mapFst (ErrVerifyStage "tail+frames(PostFrames)")
                     (checkModuleDelta UpgradeFrames imports finalMod valid
                                       frames.roots frames.nextFn frames.fns (frameDelta loans))
  let final = replace {p = \m => LinkedProof PhPostFrames imports m} (frameModuleShape loans) finalRaw
  paid <- mapFst (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits layouts credits valid frames final loans)
  Element () audited <- recorded ErrDirectResult (auditReturns returns frames loans)
  let 0 split = admitFramed valid credits loans final paid
      0 full = compose preMem (compose (compose mem (compose reuse loops)) split)
      0 meta = computeLayoutsMeta src.product cfg (demandProgram selected) hw layouts layoutNotes layoutExact
  Right $ receive (activations loans) (MkVerifiedModule finalMod valid) $
         Sealed layouts (fst meta) (snd meta) plan planExact (demandProgram selected) finalMod valid credits
                (MkVerifiedModule frames final) (computeUnsizedCtors layouts frames) (frameRoles loans)
                (Settled calls selected returns Refl memory loans paid audited) full (totals ts fs) (log ++ tNotes)

export emissionModule : PipelineResult imports chip admitted -> UIRModule
emissionModule res = res.postTail.mod
export 0 emissionRoots : {0 src : PassInput hw imports} -> (p : PipelineResult imports hw src) ->
                         (emissionModule p).roots = src.input.mod.roots
emissionRoots p = revisionRoots p.path
export 0 emissionLinked : (p : PipelineResult imports hw src) -> LinkedProof PhPostFrames imports (emissionModule p)
emissionLinked p = p.postTail.linked
export emissionRoles : PipelineResult imports chip admitted -> FnFacts FrameRole
emissionRoles res = res.roles
export emissionLayouts : PipelineResult imports chip admitted -> LayoutTable
emissionLayouts res = res.layouts
export 0 emissionLayoutTarget : {0 src : PassInput hw imports} -> (res : PipelineResult imports hw src) ->
                                (emissionLayouts res).target = hw
emissionLayoutTarget res = res.targetEq
export 0 emissionLayoutImage : {0 src : PassInput hw imports} -> (res : PipelineResult imports hw src) ->
                               (emissionLayouts res).image = src.product
emissionLayoutImage res = res.imageEq
export emissionUnsizedCtors : (res : PipelineResult imports chip admitted) ->
                              UnsizedCtors (emissionLayouts res) (emissionModule res)
emissionUnsizedCtors res = res.unsized
export emissionLayoutPlan : (res : PipelineResult imports chip admitted) -> LayoutPlan (emissionLayouts res)
emissionLayoutPlan res = res.layoutPlan
export pipelineStats : PipelineResult imports chip admitted -> PipelineStats
pipelineStats res = res.stats
export pipelineOptNotes : PipelineResult imports chip admitted -> List OptNote
pipelineOptNotes res = res.notes
