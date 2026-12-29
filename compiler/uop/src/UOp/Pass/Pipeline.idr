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
import UOp.Module
import UOp.Types
import UOp.Typed
import UOp.Op
import public UOp.Pass.Body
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
subjectOf : SourceGraph hw imports -> Subject hw imports
subjectOf src = Optimize src.input src.product src.intent.improve src.origin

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

export
writerCounts : PipelineStats -> (Nat, Nat)
writerCounts s = (s.strWriterStats.tailAccLowered, s.strWriterStats.selfRecLowered)

public export
Eq PipelineStats where
  a == b = a.defuncStats == b.defuncStats && a.inlineStats == b.inlineStats && a.rwStats == b.rwStats
        && a.strWriterStats == b.strWriterStats && a.arrStats == b.arrStats && a.staticPromoted == b.staticPromoted
        && a.memStats == b.memStats && a.tailStats == b.tailStats && a.frameStats == b.frameStats

public export
Show PipelineStats where
  show s = "PipelineStats{" ++ show s.defuncStats ++ ", " ++ show s.inlineStats
        ++ ", " ++ show s.rwStats ++ ", " ++ show s.strWriterStats ++ ", " ++ show s.arrStats
        ++ ", staticPromoted=" ++ show s.staticPromoted ++ ", " ++ show s.memStats
        ++ ", " ++ show s.tailStats ++ ", " ++ show s.frameStats ++ "}"

export
record ArrayProgram (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : Subject hw imports) where
  constructor Scheduled
  graph : UIRModule
  checked : LinkedProof PhPostArrays imports graph
  0 path : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod graph
  cfg : OptNotesConfig
  defunc : DefuncStats
  inline : InlineStats
  arrays : ArraysStats
  notes : List OptNote

export
arrayBody : ArrayProgram imports hw src -> VerifiedModule PhPostArrays imports
arrayBody p = MkVerifiedModule p.graph p.checked

export 0
arrayPath : {0 src : Subject hw imports} -> (p : ArrayProgram imports hw src) ->
            Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod (arrayBody p).mod
arrayPath p = p.path

export
arrayModule : ArrayProgram imports chip src -> UIRModule
arrayModule p = p.graph

export
arrayLink : (p : ArrayProgram imports hw src) -> LinkedProof PhPostArrays imports (arrayModule p)
arrayLink p = p.checked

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
defunctionalizeModuleChecked : (imports : RustRegistry) -> (source : Subject hw imports) ->
  Either VerifyError (Change {a=(Program PhPostDefunc imports, DefuncStats)}
    source Nothing Nothing PhPreDefunc PhPostDefunc source.input.mod (\r => programModule (fst r)))
defunctionalizeModuleChecked imports source with (defuncIdle source.input.mod) proof idle
  _ | True with (openProgram PhPostDefunc imports source.input.mod) proof opened
    _ | Left err = Left err
    _ | Right p = Right (Revised (p, MkDefuncStats 0 0 0 0)
       (alreadyClosed source idle (openedGraph PhPostDefunc imports source.input.mod opened)))
  _ | False with (liftFunctions source.input) proof exact
    _ | Left err = Left err
    _ | Right (image, stats) with (openProgram PhPostDefunc imports (installClosed source.input.mod image)) proof opened
      _ | Left err = Left err
      _ | Right p = Right (Revised (p, stats)
          (recordStep (LiftedFunctions {src=source} {p} exact (openedGraph PhPostDefunc imports (installClosed source.input.mod image) opened))))

data Prepared : (0 src : Subject hw imports) -> (0 phase : Phase) -> Type -> Type where
  Advanced : {0 src : Subject hw imports} -> (m : UIRModule) ->
             (valid : LinkedProof phase imports m) ->
             (0 path : Revision src Nothing Nothing PhPreDefunc phase src.input.mod m) ->
             detail -> Prepared src phase detail

public export
Next : Type -> Type
Next a = () -> Either PipelineError a

export
prepareFunctions : OptNotesConfig -> (hw : HwTarget) -> (imports : RustRegistry) ->
                (src : Subject hw imports) -> Either PipelineError (Next (Next (ArrayProgram imports hw src)))
prepareFunctions cfg hw imports src = do
  Revised (closed, ds) a <- mapFst ErrDefunc (defunctionalizeModuleChecked imports src)
  linked <- mapFst (ErrVerifyStage "defunc(PostDefunc)") (linkProgram closed)
  Right $ \() => do
    Advanced preMod preLinked revPre (iStats, iNotes) <-
      the (Either PipelineError (Prepared src PhPostDefunc (InlineStats, List OptNote))) $
      if src.improve
        then do
          Revised observed discovery <- takeInput (\p => Either PipelineError (Change {a=DemandPlan imports} src Nothing Nothing PhPostDefunc PhPostDefunc
            (programModule p) (\r => programModule (plannedProgram r)))) (enterStage {licence = ()} (AtStartInline cfg) closed a linked) $
            \_, p, _, lk => mapFst ErrDemand (discoverDemands src imports p lk)
          Element done inlinedExact <- recorded inlineError
            (runInlining cfg (plannedProgram observed) (plannedDemands observed) (plannedGraph observed) (plannedLink observed))
          let valid = done.inlinedLink
              0 revInline = compose (compose a discovery) (recordStep (InlineImage (plannedGraph observed) inlinedExact))
          Advanced transMod accepted revTrans _ <-
            the (Either PipelineError (Prepared src PhPostDefunc ())) $
            takeInput (\_ => Either PipelineError (Prepared src PhPostDefunc ())) (enterStage {licence = ()} AtTransitions done.inlinedModule revInline valid) $ \_, m, history, lk => do
              Element edits transition <- recorded ErrDemand (pruneDispatch m lk)
              accepted <- mapFst (ErrVerifyStage "transitions(PostDefunc)")
                (checkRevision PhPostDefunc imports m lk edits)
              Right (Advanced (revisedModule m edits) accepted
                              (compose history (recordStep (Pruned lk transition accepted))) ())
          Advanced colMod colOk revCol _ <-
            the (Either PipelineError (Prepared src PhPostDefunc ())) $
            takeInput (\_ => Either PipelineError (Prepared src PhPostDefunc ())) (enterStage {licence = ()} (AtColumns hw) transMod revTrans accepted) $ \spec, m, history, lk => do
              let AtColumns tHw = spec
              Element (rows, _) columns <- recorded (ErrVerifyStage "column plan") (unboxColumns tHw m)
              colOk <- mapFst (ErrVerifyStage "columns(PostDefunc)")
                (checkRevision PhPostDefunc imports m lk rows)
              Right (Advanced (revisedModule m rows) colOk
                              (compose history (recordStep (SplitColumns lk columns colOk))) ())
          Right (Advanced colMod colOk revCol (done.inlinedStats, done.inlinedNotes))
        else
          Right (Advanced (programModule closed) linked a (emptyInlineStats, []))
    Right $ \() => do
      Revised (rev, counts) e <- mapFst ErrArrays (runArraysPassWithStats src preMod preLinked)
      ok <- mapFst (ErrVerifyStage "arrays(PostArrays)") (checkPhaseRevision UpgradeArrays imports preMod preLinked rev)
      Right (Scheduled (revisedModule preMod rev) ok (compose revPre e) cfg ds iStats counts iNotes)

export
prepareArrays : OptNotesConfig -> (hw : HwTarget) -> (imports : RustRegistry) ->
                (src : Subject hw imports) -> Either PipelineError (ArrayProgram imports hw src)
prepareArrays cfg hw imports src = do
  inline <- prepareFunctions cfg hw imports src
  arrays <- inline ()
  arrays ()

-- The initial charge covers the owned rows. The residual check certifies
-- the entire edited spine before tail lowering changes it again.
export
data MemoryPath : (0 src : Subject hw imports) -> (0 table : LayoutTable) ->
    (0 input, counted : UIRModule) -> (0 valid : LinkedProof PhPostTRMC imports counted) ->
    (0 credits : Counted table (linkedSignatures valid) counted) -> Type where
  Accounted : {0 src : Subject hw imports} -> {0 table : LayoutTable} -> {0 input, counted : UIRModule} ->
    {0 valid : LinkedProof PhPostTRMC imports counted} -> {0 credits : Counted table (linkedSignatures valid) counted} ->
    (0 owned : VerifiedModule PhPostMemory imports) ->
    (0 allocated : Revision src (Just table) (Just table) PhPostArrays PhPostMemory input owned.mod) ->
    (0 unique : checkUniquenessPromises owned.mod owned.linked = Right ()) ->
    (0 charged : Charged table owned.mod.roots (linkedSignatures owned.linked) owned.mod.fns) ->
    (0 edited : BodyRevision NoShallow owned.mod.fns) ->
    (0 reused : Revision src (Just table) (Just table) PhPostMemory PhPostMemory owned.mod (revisedModule owned.mod edited)) ->
    (0 verified : LinkedProof PhPostMemory imports (revisedModule owned.mod edited)) ->
    (0 balanced : (checkSpecializations table owned.mod owned.linked charged edited verified).fst = Right ()) ->
    (0 loops : Revision src (Just table) (Just table) PhPostMemory PhPostTRMC (revisedModule owned.mod edited) counted) ->
    (0 countedExactly : verifySpecializations table counted valid = Right credits) ->
    MemoryPath src table input counted valid credits

record DirectReceipt (0 src : Subject hw imports) (0 table : LayoutTable)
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
record PipelineResult (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : Subject hw imports) where
  constructor Sealed
  layouts : LayoutTable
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

writersFor : (imports : RustRegistry) -> (0 src : Subject hw imports) ->
             (m : UIRModule) -> (ok : LinkedProof PhPostArrays imports m) ->
             (0 prior : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
             Either PipelineError (Prepared src PhPostArrays StrWriterStats)
writersFor imports src m ok prior with (lowerStringWriters m) proof made
  _ | WritersUnchanged _ _ =
    Right (Advanced m ok prior (MkStrWriterStats 0 0))
  _ | WritersChanged _ Refl ext stats = do
    valid <- mapFst (ErrVerifyStage "writers(PostArrays)") (checkExtension (UpgradeRefl PhPostArrays) imports m ok ext)
    Right (Advanced (extendedModule m ext) valid (compose prior (recordStep (WriterWorkers ok made valid))) stats)

closeFor : (hw : HwTarget) -> (imports : RustRegistry) -> (0 src : Subject hw imports) ->
           (m : UIRModule) -> (ok : LinkedProof PhPostArrays imports m) ->
           (0 prior : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
           Either PipelineError (Prepared src PhPostArrays ())
closeFor hw imports src m ok prior with (closeSuspensions hw m ok) proof exact
  _ | Left err = Left (ErrSuspension err)
  _ | Right (NoSuspensions _) = Right (Advanced m ok prior ())
  _ | Right (ClosedDelaysTo closed) = do
    -- Fail-closed checkLinked until A4 exposes SumTree-backed checkDeclarationsExtension for sumsChanged == False.
    linked <- mapFst (ErrVerifyStage "rewrite+writers+closures(PostArrays)")
                     (checkLinked PhPostArrays imports (installClosed m closed.image))
    Right (Advanced (installClosed m closed.image) linked
                    (compose prior (recordStep (ClosedDelays ok exact linked))) ())

data MemoryBuilt : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : Subject hw imports) ->
                   (0 layouts : LayoutTable) -> (0 selected : Demands) -> Type where
  BuiltMemory : {0 src : Subject hw imports} -> {0 layouts : LayoutTable} -> {0 selected : Demands} ->
                (fsOwned : List FnGraph) -> (ms : MemoryStats) -> (borrowNotes : List OptNote) ->
                (checked : LinkedProof PhPostMemory imports (ownedGraph selected fsOwned)) ->
                (0 mem : Revision src (Just layouts) (Just layouts) PhPostArrays PhPostMemory (demandProgram selected) (ownedGraph selected fsOwned)) ->
                (0 unique : checkUniquenessPromises (ownedGraph selected fsOwned) checked = Right ()) ->
                (charged : Charged layouts (ownedGraph selected fsOwned).roots (linkedSignatures checked) (ownedGraph selected fsOwned).fns) ->
                MemoryBuilt src layouts selected

data TailBuilt : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : Subject hw imports) ->
                 (0 layouts : LayoutTable) -> (0 preTailMod : UIRModule) -> Type where
  BuiltTail : {0 src : Subject hw imports} -> {0 layouts : LayoutTable} -> {0 preTailMod : UIRModule} ->
              (finalMod : UIRModule) ->
              (valid : LinkedProof PhPostTRMC imports finalMod) ->
              (credits : Counted layouts (linkedSignatures valid) finalMod) ->
              (0 loops : Revision src (Just layouts) (Just layouts) PhPostMemory PhPostTRMC preTailMod finalMod) ->
              (0 countedExactly : verifySpecializations layouts finalMod valid = Right credits) ->
              (ts : TailStats) -> (tNotes : List OptNote) ->
              TailBuilt src layouts preTailMod

export
finishProgram : {hw : HwTarget} -> {imports : RustRegistry} -> (src : Subject hw imports) ->
                ArrayProgram imports hw src ->
                (VerifiedModule PhPostTRMC imports -> PipelineResult imports hw src -> a) ->
                Either PipelineError (Next (Next (Next (Next (Next (Next (Next a)))))))
finishProgram {hw} {imports} src (Scheduled raw evidence path cfg ds counts as0 ns) receive = do
  let origin = src.origin
      improve = src.improve
  Advanced preSusp preSuspOk revPreSusp (rwSt, cafAdd, swSt, rwNotes) <-
    the (Either PipelineError (Prepared src PhPostArrays (RewriteStats, Nat, StrWriterStats, List OptNote))) $
    if improve
      then takeInput (\_ => Either PipelineError (Prepared src PhPostArrays (RewriteStats, Nat, StrWriterStats, List OptNote))) (enterStage {licence = ()} (AtSimplify hw cfg) raw path evidence) $ \spec, m, history, lk => do
        let Data.Singleton.Val (tHw, tCfg) = settings spec
        Element done folded <- recorded ErrRewrite (simplifyAfterArrays tHw tCfg m)
        doneOk <- mapFst (ErrVerifyStage "rewrite(PostArrays)") (checkSimplified m lk done)
        let 0 a = recordStep (Simplification lk folded doneOk)
        Revised cached b <- mapFst (ErrVerifyStage "cafs(PostArrays)") (memoizePureCafs src done doneOk)
        Advanced written valid trail stats <-
          writersFor imports src cached.memoized cached.memoizedLink (compose history (compose a b))
        Right (Advanced written valid trail (done.rewriteStats, cached.cafCount, stats, done.splitNotes))
      else
        Right (Advanced raw evidence path (zeroRewriteStats, 0, MkStrWriterStats 0 0, []))
  Right $ \() => do
    Advanced postSusp postSuspLinked revPost _ <- closeFor hw imports src preSusp preSuspOk revPreSusp
    let stats = MkPipelineStats ds ({ cafsMemoized $= (+ cafAdd) } counts) rwSt swSt as0
        notes = ns ++ rwNotes
    Right $ \() => do
      Revised cells promoted <- mapFst ErrStaticPromote
                               (runStaticPromotion src (enterStage {licence = ()} (AtPromote imports) postSusp revPost postSuspLinked))
      (selected ** returns) <- mapFst ErrDirectResult (routeResults imports src (afterPromotion cells))
      let 0 routed = replace {p = \m => Revision src Nothing Nothing PhPostArrays PhPostArrays m (demandProgram selected)}
                        (promotedGraph cells) (recordStep (ReturnWorkers returns))
          0 ok = directReturnsOk returns
      Right $ \() => do
        Element (layouts, layoutNotes) layoutExact <-
          recorded ErrWasmRootClosure (computeLayoutsWithNotesForImage src.product cfg (demandProgram selected) hw)
        Element plan planExact <- recorded ErrLayoutPlan (buildLayoutPlan layouts)
        let 0 placed = crossLayout cfg layouts layoutNotes ok layoutExact
            0 preMem = compose (compose revPost (compose promoted routed)) placed
        Right $ \() => do
          BuiltMemory fsOwned ms borrowNotes checked mem unique charged <-
            the (Either PipelineError (MemoryBuilt src layouts selected)) $
            takeInput (\d => Either PipelineError (MemoryBuilt src layouts d)) (enterStage {licence = RoutedBy returns} (AtMemory cfg (isDirectTransfer returns) layouts plan planExact) selected preMem (KeepLink ok)) $ \spec, d, _, evidenceOnly => do
              let Data.Singleton.Val (tCfg, _, tLay) = settings spec
                  0 lk = evidenceOnly.evidence
              Element (fsOwned, ms, borrowNotes) allocated <-
                recorded (ErrVerifyStage "borrow inference") (allocateRowsWithNotes imports tCfg (isDirectTransfer returns) tLay d)
              checked <- mapFst (ErrVerifyStage "memory(PostMemory)") (checkLinked PhPostMemory imports (ownedGraph d fsOwned))
              Element () unique <- recorded (\r => ErrRefusal (MkDiag (MkRefusal RefUniqueness r.what r.guidance) (MkLoc origin 0 0)))
                                            (checkUniquenessPromises (ownedGraph d fsOwned) checked)
              charged <- mapFst (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus tLay (ownedGraph d fsOwned) checked)
              Right (BuiltMemory fsOwned ms borrowNotes checked (recordStep (Allocated lk allocated checked unique charged)) unique charged)
          let atReuse = ErrVerifyStage "dropspec+expandreuse(PostMemory)"
          Right $ \() => do
            Element edited changed <- recorded atReuse (runDropSpecAndExpandReuse layouts (ownedGraph selected fsOwned) checked charged)
            verified <- mapFst atReuse (checkRevision PhPostMemory imports (ownedGraph selected fsOwned) checked edited)
            Element () balanced <- recorded (uncurry ErrSpecialized) (checkSpecializations layouts (ownedGraph selected fsOwned) checked charged edited verified).fst
            let 0 reuseStep = ReusedCells {src} checked charged changed verified balanced
                0 reuse = recordStep reuseStep
                totals = stats cells.promotedCount ms
                log = notes ++ layoutNotes ++ borrowNotes
            Right $ \() => do
              BuiltTail finalMod valid credits loops countedExactly ts tNotes <-
                the (Either PipelineError (TailBuilt src layouts (revisedModule (ownedGraph selected fsOwned) edited))) $
                takeInput (\m => Either PipelineError (TailBuilt src layouts m)) (enterStage {licence = ReuseEnd (compose preMem mem) reuseStep} (AtTail cfg layouts plan planExact) (revisedModule (ownedGraph selected fsOwned) edited) (compose (compose preMem mem) (recordStep reuseStep)) verified) $ \spec, preTailMod, _, lk => do
                  let Data.Singleton.Val (tCfg, tLay) = settings spec
                  Element (ext, ts, tNotes) lowered <-
                    recorded (ErrVerifyStage "tail workers") (runTailPassWithNotes tCfg tLay preTailMod)
                  tailLinked <- mapFst (ErrVerifyStage "tail(PostTRMC)") (checkExtension UpgradeTRMC imports preTailMod lk ext)
                  Element counted folded <- recorded (ErrVerifyStage "counted loops") (lowerCountedLoops tLay (extendedModule preTailMod ext) tailLinked)
                  valid <- mapFst (ErrVerifyStage "tail+counted(PostTRMC)") (checkRevision PhPostTRMC imports (extendedModule preTailMod ext) tailLinked counted)
                  Element credits countedExactly <- recorded (uncurry ErrSpecialized) (verifySpecializations tLay (revisedModule (extendedModule preTailMod ext) counted) valid)
                  Right (BuiltTail (revisedModule (extendedModule preTailMod ext) counted) valid credits (recordStep (LoopWorkers lk lowered tailLinked folded valid)) countedExactly ts tNotes)
              let 0 memory : MemoryPath src layouts (demandProgram selected) finalMod valid credits =
                    Accounted (MkVerifiedModule (ownedGraph selected fsOwned) checked) mem unique charged edited reuse verified balanced loops countedExactly
              Right $ \() => do
                (frames ** (fs, loans)) <- mapFst ErrFrames (runFrameCyclePlanningWithStats finalMod layouts credits)
                final <- mapFst (ErrVerifyStage "tail+frames(PostFrames)") (checkLinked PhPostFrames imports frames)
                paid <- mapFst (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits layouts credits valid frames final loans)
                Element () audited <- recorded ErrDirectResult (auditReturns returns frames loans)
                let 0 split = recordStep (Framed valid credits loans final paid)
                    0 full = compose preMem (compose (compose mem (compose reuse loops)) split)
                Right $ receive (MkVerifiedModule finalMod valid) $
                       Sealed layouts plan planExact (demandProgram selected) finalMod valid credits
                              (MkVerifiedModule frames final) (computeUnsizedCtors layouts frames) (frameRoles loans)
                              (Settled (afterPromotion cells) selected returns Refl memory loans paid audited) full (totals ts fs) (log ++ tNotes)

export emissionModule : PipelineResult imports chip admitted -> UIRModule
emissionModule res = res.postTail.mod
export 0 emissionRoots : {0 src : Subject hw imports} -> (p : PipelineResult imports hw src) ->
                         (emissionModule p).roots = src.input.mod.roots
emissionRoots p = revisionRoots p.path
export 0 emissionLinked : (p : PipelineResult imports hw src) -> LinkedProof PhPostFrames imports (emissionModule p)
emissionLinked p = p.postTail.linked
export emissionRoles : PipelineResult imports chip admitted -> FnFacts FrameRole
emissionRoles res = res.roles
export emissionLayouts : PipelineResult imports chip admitted -> LayoutTable
emissionLayouts res = res.layouts
export emissionUnsizedCtors : (res : PipelineResult imports chip admitted) ->
                              UnsizedCtors (emissionLayouts res) (emissionModule res)
emissionUnsizedCtors res = res.unsized
export emissionLayoutPlan : (res : PipelineResult imports chip admitted) -> LayoutPlan (emissionLayouts res)
emissionLayoutPlan res = res.layoutPlan
export 0 emissionLayoutPlanExact : (res : PipelineResult imports chip admitted) ->
                                   buildLayoutPlan (emissionLayouts res) = Right (emissionLayoutPlan res)
emissionLayoutPlanExact res = res.planExact
export 0 emissionMemoryPath : {0 src : Subject hw imports} -> (res : PipelineResult imports hw src) ->
                              MemoryPath src (emissionLayouts res) res.preMemory res.postMemory res.postLinked res.credits
emissionMemoryPath res = res.receipt.memory
export pipelineStats : PipelineResult imports chip admitted -> PipelineStats
pipelineStats res = res.stats
export pipelineOptNotes : PipelineResult imports chip admitted -> List OptNote
pipelineOptNotes res = res.notes
