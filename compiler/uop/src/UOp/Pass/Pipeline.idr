-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Complete pure Idris 2 middle-end pipeline:
|||   PreDefunc -> Defunc -> [Inline -> Transitions -> Columns] -> Arrays+Rangeify
|||   -> [Rewrite+Zone -> MemoizeCafs -> StrWriter] -> Suspensions
|||   -> StaticPromote -> DirectResult -> CrossLayout -> Borrow+Perceus+Reuse
|||   -> Tail+Counted -> Frames
||| with one unified layout- and phase-indexed Revision through emission.
module UOp.Pass.Pipeline

import Data.DPair
import Data.List1
import UOp.Arena
import UOp.ExtSym
import UOp.Refusal
import UOp.Pass
import UOp.Pass.Suspension
import UOp.Pass.Counted
import UOp.Pass.Demand
import UOp.Pass.DirectResult
import UOp.Pass.FrameCredits
import UOp.Pass.InlineCaf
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
record ArrayProgram (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : SourceGraph hw imports) where
  constructor Scheduled
  body : VerifiedModule PhPostArrays imports
  0 path : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod body.mod
  cfg : OptNotesConfig
  defunc : DefuncStats
  inline : InlineStats
  arrays : ArraysStats
  notes : List OptNote

export
arrayModule : ArrayProgram imports chip src -> UIRModule
arrayModule p = p.body.mod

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
defunctionalizeModuleChecked : (imports : RustRegistry) -> (source : SourceGraph hw imports) ->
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
          (functionRevision {src=source} {p} exact (openedGraph PhPostDefunc imports (installClosed source.input.mod image) opened)))

export
prepareArrays : OptNotesConfig -> (hw : HwTarget) -> (imports : RustRegistry) ->
                (src : SourceGraph hw imports) -> Either PipelineError (ArrayProgram imports hw src)
prepareArrays cfg hw imports src = do
  Revised (closed, ds) a <- mapFst ErrDefunc (defunctionalizeModuleChecked imports src)
  linked <- mapFst (ErrVerifyStage "defunc(PostDefunc)") (linkProgram closed)
  (preMod, preLinked, revPre, iStats, iNotes) <-
    if src.intent.improve
      then do
        Revised observed discovery <- takeInput (enterStage (AtStartInline cfg) closed a linked)
          (\(Given p) => mapFst ErrDemand (discoverDemands src imports p linked))
        Element done inlinedExact <- recorded inlineError
          (runInlining cfg (plannedProgram observed) (plannedDemands observed) (plannedGraph observed))
        let inlined = done.inlinedModule
            valid = done.inlinedLink
            0 revInline = compose (compose a discovery) (inlineRevision (plannedGraph observed) inlinedExact)
        Element edits transition <- takeInput
          (enterStage AtTransitions (MkVerifiedModule inlined valid) revInline valid)
          (\(Given unit) => recorded ErrDemand (pruneDispatch unit.mod))
        accepted <- mapFst (ErrVerifyStage "transitions(PostDefunc)")
          (checkRevision PhPostDefunc imports inlined valid edits)
        let checked = MkVerifiedModule (revisedModule inlined edits) accepted
            0 revTrans = compose revInline (pruneRevision valid transition accepted)
        Element (rows, _, _) columns <- takeInput (enterStage AtColumns checked revTrans accepted)
          (\(Given unit) => recorded (ErrVerifyStage "column plan") (unboxColumns hw unit.mod))
        colOk <- mapFst (ErrVerifyStage "columns(PostDefunc)")
          (checkRevision PhPostDefunc imports checked.mod accepted rows)
        let colMod = revisedModule checked.mod rows
            0 d = columnRevision accepted columns colOk
        Right (colMod, colOk, compose revTrans d, done.inlinedStats, done.inlinedNotes)
      else
        Right (programModule closed, linked, a, MkInlineStats 0 0 0 0 0 0 0, [])
  Revised (arrays, counts) e <- mapFst ErrArrays (runArraysPassWithStats src preMod preLinked)
  ok <- mapFst (ErrVerifyStage "arrays(PostArrays)") (checkLinked PhPostArrays imports arrays)
  Right (Scheduled (MkVerifiedModule arrays ok) (compose revPre e) cfg ds iStats counts iNotes)

export
record PipelineResult (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : SourceGraph hw imports) where
  constructor Sealed
  layouts : LayoutTable
  layoutPlan : LayoutPlan layouts
  0 planExact : buildLayoutPlan layouts = Right layoutPlan
  0 sigs : Callees
  0 preMemory : UIRModule
  0 postMemory : UIRModule
  0 credits : Counted layouts sigs postMemory
  postTail : VerifiedModule PhPostFrames imports
  unsized : UnsizedCtors layouts postTail.mod
  roles : FnFacts FrameRole
  0 memoryPath : MemoryPath src layouts sigs preMemory postMemory credits
  0 path : Revision src Nothing (Just layouts) PhPreDefunc PhPostFrames src.input.mod postTail.mod
  stats : PipelineStats
  notes : List OptNote

public export
Next : Type -> Type
Next a = () -> Either PipelineError a

export
finishProgram : {hw : HwTarget} -> {imports : RustRegistry} -> (src : SourceGraph hw imports) ->
                ArrayProgram imports hw src -> Either PipelineError (Next (Next (PipelineResult imports hw src)))
finishProgram {hw} {imports} src (Scheduled input path cfg ds counts as0 ns) = do
  let origin = src.origin
      improve = src.intent.improve
  (preSusp, preSuspOk, revPreSusp, rwSt, cafAdd, swSt, rwNotes) <-
    if improve
      then do
        Element done folded <- takeInput (enterStage (AtSimplify hw cfg) input path input.linked)
          (\(Given unit) => recorded ErrRewrite (simplifyAfterArrays hw cfg unit.mod))
        doneOk <- mapFst (ErrVerifyStage "rewrite(PostArrays)") (checkLinked PhPostArrays imports done.simplified)
        let 0 a = rewriteRevision input.linked folded doneOk
            Revised cached b = memoizePureCafs src done doneOk
        cachedOk <- mapFst (ErrVerifyStage "cafs(PostArrays)") (checkLinked PhPostArrays imports cached.memoized)
        let writers = lowerStringWriters cached.memoized
        writersOk <- mapFst (ErrVerifyStage "writers(PostArrays)") (checkLinked PhPostArrays imports writers.written)
        let 0 c = writerRevision cachedOk writersOk
        Right (writers.written, writersOk, compose path (compose a (compose b c)),
               done.rewriteStats, cached.cafCount, writers.writerStats, done.splitNotes)
      else
        Right (input.mod, input.linked, path, zeroRewriteStats, 0, MkStrWriterStats 0 0, [])
  Element image exact <- recorded ErrSuspension (closeSuspensions hw preSusp)
  let closed = installClosed preSusp image
  linked <- mapFst (ErrVerifyStage "rewrite+writers+closures(PostArrays)") (checkLinked PhPostArrays imports closed)
  let 0 revPost = compose revPreSusp (delayRevision preSuspOk exact linked)
      stats = MkPipelineStats ds ({ cafsMemoized $= (+ cafAdd) } counts) rwSt swSt as0
      notes = ns ++ rwNotes
  Right $ \() => do
    Revised cells promoted <- mapFst ErrStaticPromote
                             (runStaticPromotion imports src (enterStage (AtPromote imports) closed revPost linked) linked)
    Revised (selected ** returns) routed <- mapFst ErrDirectResult (routeResults imports src (afterPromotion cells))
    let ready = demandProgram selected
        0 ok = directReturnsOk returns
    Element (layouts, layoutNotes) layoutExact <-
      recorded ErrWasmRootClosure (computeLayoutsWithNotesForImage src.product cfg ready hw)
    Element plan planExact <- recorded ErrLayoutPlan (buildLayoutPlan layouts)
    let 0 placed = crossLayout cfg layouts layoutNotes ok layoutExact
        0 preMem = compose (compose revPost (compose promoted routed)) placed
        protect = isDirectTransfer returns
    Element (fsOwned, ms, borrowNotes) allocated <- takeInput
      (enterStage (AtMemory cfg protect layouts plan planExact) selected preMem ok)
      (\(Given d) => recorded (ErrVerifyStage "borrow inference") (allocateRowsWithNotes imports cfg protect layouts d))
    let owned = ownedGraph selected fsOwned
    checked <- mapFst (ErrVerifyStage "memory(PostMemory)") (checkLinked PhPostMemory imports owned)
    Element () unique <- recorded (\r => ErrRefusal (MkDiag (MkRefusal RefUniqueness r.what r.guidance) (MkLoc origin 0 0)))
                                  (checkUniquenessPromises owned checked)
    charged <- mapFst (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus layouts owned checked)
    let 0 mem = allocationRevision ok allocated checked unique charged
        atReuse = ErrVerifyStage "dropspec+expandreuse(PostMemory)"
    Element edited changed <- recorded atReuse (runDropSpecAndExpandReuse layouts owned charged)
    verified <- mapFst atReuse (checkRevision PhPostMemory imports owned checked edited)
    Element () balanced <- recorded (uncurry ErrSpecialized) (checkSpecializations layouts owned checked charged edited verified).fst
    let program = MkVerifiedModule (revisedModule owned edited) verified
        0 reuse = cellRevision checked charged changed verified balanced
        0 preTail = compose preMem (compose mem reuse)
        totals = stats cells.promotedCount ms
        log = notes ++ layoutNotes ++ borrowNotes
    Right $ \() => do
      Element (entries, end, ts, tNotes) lowered <- takeInput
        (enterStage (AtTail cfg layouts plan planExact) program preTail verified)
        (\(Given unit) => recorded (ErrVerifyStage "tail workers") (runTailPassWithNotes cfg layouts unit.mod))
      let tailed = loopGraph program.mod end entries
      tailLinked <- mapFst (ErrVerifyStage "tail(PostTRMC)") (checkLinked PhPostTRMC imports tailed)
      Element rows folded <- recorded (ErrVerifyStage "counted loops") (lowerCountedLoops layouts tailed)
      let counted = loopGraph program.mod end rows
      valid <- mapFst (ErrVerifyStage "tail+counted(PostTRMC)") (checkLinked PhPostTRMC imports counted)
      Element credits countedExactly <- recorded (uncurry ErrSpecialized) (verifySpecializations layouts counted valid)
      let 0 loops = loopRevision verified lowered tailLinked folded valid
          0 memory : MemoryPath src layouts (linkedSignatures valid) ready counted credits =
            Accounted (MkVerifiedModule owned checked) mem unique charged edited reuse verified balanced loops valid countedExactly
      (frames ** (fs, loans)) <- mapFst ErrFrames (runFrameCyclePlanningWithStats counted layouts credits)
      final <- mapFst (ErrVerifyStage "tail+frames(PostFrames)") (checkLinked PhPostFrames imports frames)
      paid <- mapFst (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits layouts credits frames final loans)
      settled <- mapFst ErrDirectResult (checkDirectReturns returns frames loans memory paid)
      let 0 split = frameRevision valid credits loans final paid
          0 full = compose preMem (compose (directMemory settled) split)
      Right (Sealed layouts plan planExact (linkedSignatures valid) ready counted credits
                    (MkVerifiedModule frames final) (computeUnsizedCtors layouts frames) (frameRoles loans) memory full (totals ts fs) (log ++ tNotes))

export emissionModule : PipelineResult imports chip admitted -> UIRModule
emissionModule res = res.postTail.mod
export 0 emissionRoots : {0 src : SourceGraph hw imports} -> (p : PipelineResult imports hw src) ->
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
export 0 emissionMemoryPath : {0 src : SourceGraph hw imports} -> (res : PipelineResult imports hw src) ->
                              MemoryPath src (emissionLayouts res) res.sigs res.preMemory res.postMemory res.credits
emissionMemoryPath res = res.memoryPath
export pipelineStats : PipelineResult imports chip admitted -> PipelineStats
pipelineStats res = res.stats
export pipelineOptNotes : PipelineResult imports chip admitted -> List OptNote
pipelineOptNotes res = res.notes
