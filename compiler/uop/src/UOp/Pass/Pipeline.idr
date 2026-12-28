-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Complete pure Idris 2 middle-end pipeline:
|||   PreDefunc -> Defunc -> [Inline -> Transitions -> Columns] -> Arrays+Rangeify
|||   -> [Rewrite+Zone -> MemoizeCafs -> StrWriter] -> Suspensions
|||   -> StaticPromote -> DirectResult -> CrossLayout -> Borrow+Perceus+Reuse
|||   -> Tail+Counted -> Frames
||| with one unified layout- and phase-indexed Revision through emission.
module UOp.Pass.Pipeline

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
import UOp.Pass.DropSpec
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
          Revised observed discovery <- takeInput (enterStage (AtStartInline cfg) closed a linked)
            (\(Given p) => mapFst ErrDemand (discoverDemands src imports p linked))
          Element done inlinedExact <- recorded inlineError
            (runInlining cfg (plannedProgram observed) (plannedDemands observed) (plannedGraph observed) (plannedLink observed))
          let valid = done.inlinedLink
              0 revInline = compose (compose a discovery) (recordStep (InlineImage (plannedGraph observed) inlinedExact))
          Element edits transition <- takeInput
            (enterStage AtTransitions done.inlinedModule revInline valid)
            (\(Given _) => recorded ErrDemand (pruneDispatch done.inlinedModule))
          accepted <- mapFst (ErrVerifyStage "transitions(PostDefunc)")
            (checkRevision PhPostDefunc imports done.inlinedModule valid edits)
          let 0 revTrans = compose revInline (recordStep (Pruned valid transition accepted))
          Element (rows, _) columns <- takeInput (enterStage AtColumns (revisedModule done.inlinedModule edits) revTrans accepted)
            (\(Given _) => recorded (ErrVerifyStage "column plan") (unboxColumns hw (revisedModule done.inlinedModule edits)))
          colOk <- mapFst (ErrVerifyStage "columns(PostDefunc)")
            (checkRevision PhPostDefunc imports (revisedModule done.inlinedModule edits) accepted rows)
          let 0 d = recordStep (SplitColumns accepted columns colOk)
          Right (Advanced (revisedModule (revisedModule done.inlinedModule edits) rows) colOk (compose revTrans d) (done.inlinedStats, done.inlinedNotes))
        else
          Right (Advanced (programModule closed) linked a (emptyInlineStats, []))
    Right $ \() => do
      Revised (arrays, counts) e <- mapFst ErrArrays (runArraysPassWithStats src preMod preLinked)
      ok <- mapFst (ErrVerifyStage "arrays(PostArrays)") (checkLinked PhPostArrays imports arrays)
      Right (Scheduled arrays ok (compose revPre e) cfg ds iStats counts iNotes)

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
  0 paid : FrameReceipt result.linked loans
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
             (m : UIRModule) -> (0 ok : LinkedProof PhPostArrays imports m) ->
             (0 prior : Revision src Nothing Nothing PhPreDefunc PhPostArrays src.input.mod m) ->
             Either PipelineError (Prepared src PhPostArrays StrWriterStats)
writersFor imports src m ok prior with (lowerStringWriters m) proof made
  _ | workers = do
    valid <- mapFst (ErrVerifyStage "writers(PostArrays)") (checkLinked PhPostArrays imports workers.written)
    let 0 admitted = replace {p = \w => LinkedProof PhPostArrays imports w.written} (sym made) valid
        0 revision = replace {p = \w => Revision src Nothing Nothing PhPostArrays PhPostArrays m w.written}
                             made (recordStep (WriterWorkers ok admitted))
    Right (Advanced workers.written valid (compose prior revision) workers.writerStats)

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
      then do
        Element done folded <- takeInput (enterStage (AtSimplify hw cfg) (MkVerifiedModule raw evidence) path evidence)
          (\(Given _) => recorded ErrRewrite (simplifyAfterArrays hw cfg raw))
        doneOk <- mapFst (ErrVerifyStage "rewrite(PostArrays)") (checkLinked PhPostArrays imports done.simplified)
        let 0 a = recordStep (Simplification evidence folded doneOk)
            Revised cached b = memoizePureCafs src done doneOk
        cachedOk <- mapFst (ErrVerifyStage "cafs(PostArrays)") (checkLinked PhPostArrays imports cached.memoized)
        Advanced written valid trail stats <- writersFor imports src cached.memoized cachedOk (compose path (compose a b))
        Right (Advanced written valid trail (done.rewriteStats, cached.cafCount, stats, done.splitNotes))
      else
        Right (Advanced raw evidence path (zeroRewriteStats, 0, MkStrWriterStats 0 0, []))
  Right $ \() => do
    Element image exact <- recorded ErrSuspension (closeSuspensions hw preSusp preSuspOk)
    linked <- mapFst (ErrVerifyStage "rewrite+writers+closures(PostArrays)") (checkLinked PhPostArrays imports (installClosed preSusp image))
    let 0 revPost = compose revPreSusp (recordStep (ClosedDelays preSuspOk exact linked))
        stats = MkPipelineStats ds ({ cafsMemoized $= (+ cafAdd) } counts) rwSt swSt as0
        notes = ns ++ rwNotes
    Right $ \() => do
      Revised cells promoted <- mapFst ErrStaticPromote
                               (runStaticPromotion imports src (enterStage (AtPromote imports) (installClosed preSusp image) revPost linked) linked)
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
            protect = isDirectTransfer returns
        Right $ \() => do
          Element (fsOwned, ms, borrowNotes) allocated <- takeInput
            (enterStage (AtMemory cfg protect layouts plan planExact) selected preMem ok)
            (\(Given d) => recorded (ErrVerifyStage "borrow inference") (allocateRowsWithNotes imports cfg protect layouts d))
          checked <- mapFst (ErrVerifyStage "memory(PostMemory)") (checkLinked PhPostMemory imports (ownedGraph selected fsOwned))
          Element () unique <- recorded (\r => ErrRefusal (MkDiag (MkRefusal RefUniqueness r.what r.guidance) (MkLoc origin 0 0)))
                                        (checkUniquenessPromises (ownedGraph selected fsOwned) checked)
          charged <- mapFst (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus layouts (ownedGraph selected fsOwned) checked)
          let 0 mem = recordStep (Allocated ok allocated checked unique charged)
              atReuse = ErrVerifyStage "dropspec+expandreuse(PostMemory)"
          Right $ \() => do
            Element edited changed <- recorded atReuse (runDropSpecAndExpandReuse layouts (ownedGraph selected fsOwned) charged)
            verified <- mapFst atReuse (checkRevision PhPostMemory imports (ownedGraph selected fsOwned) checked edited)
            Element () balanced <- recorded (uncurry ErrSpecialized) (checkSpecializations layouts (ownedGraph selected fsOwned) checked charged edited verified).fst
            let 0 reuse = recordStep (ReusedCells checked charged changed verified balanced)
                0 preTail = compose preMem (compose mem reuse)
                totals = stats cells.promotedCount ms
                log = notes ++ layoutNotes ++ borrowNotes
            Right $ \() => do
              Element (entries, end, ts, tNotes) lowered <- takeInput
                (enterStage (AtTail cfg layouts plan planExact) (revisedModule (ownedGraph selected fsOwned) edited) preTail verified)
                (\(Given _) => recorded (ErrVerifyStage "tail workers") (runTailPassWithNotes cfg layouts (revisedModule (ownedGraph selected fsOwned) edited)))
              tailLinked <- mapFst (ErrVerifyStage "tail(PostTRMC)") (checkLinked PhPostTRMC imports (loopGraph (revisedModule (ownedGraph selected fsOwned) edited) end entries))
              Element rows folded <- recorded (ErrVerifyStage "counted loops") (lowerCountedLoops layouts (loopGraph (revisedModule (ownedGraph selected fsOwned) edited) end entries))
              valid <- mapFst (ErrVerifyStage "tail+counted(PostTRMC)") (checkLinked PhPostTRMC imports (loopGraph (revisedModule (ownedGraph selected fsOwned) edited) end rows))
              Element credits countedExactly <- recorded (uncurry ErrSpecialized) (verifySpecializations layouts (loopGraph (revisedModule (ownedGraph selected fsOwned) edited) end rows) valid)
              let 0 loops = recordStep (LoopWorkers verified lowered tailLinked folded valid)
                  0 memory : MemoryPath src layouts (demandProgram selected) (loopGraph (revisedModule (ownedGraph selected fsOwned) edited) end rows) valid credits =
                    Accounted (MkVerifiedModule (ownedGraph selected fsOwned) checked) mem unique charged edited reuse verified balanced loops countedExactly
              Right $ \() => do
                (frames ** (fs, loans)) <- mapFst ErrFrames (runFrameCyclePlanningWithStats (loopGraph (revisedModule (ownedGraph selected fsOwned) edited) end rows) layouts credits)
                final <- mapFst (ErrVerifyStage "tail+frames(PostFrames)") (checkLinked PhPostFrames imports frames)
                paid <- mapFst (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits layouts credits frames final loans)
                Element () audited <- recorded ErrDirectResult (auditReturns returns frames loans)
                let 0 split = recordStep (Framed valid credits loans final paid)
                    0 full = compose preMem (compose (compose mem (compose reuse loops)) split)
                Right $ receive (MkVerifiedModule (loopGraph (revisedModule (ownedGraph selected fsOwned) edited) end rows) valid) $
                       Sealed layouts plan planExact (demandProgram selected) (loopGraph (revisedModule (ownedGraph selected fsOwned) edited) end rows) valid credits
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
