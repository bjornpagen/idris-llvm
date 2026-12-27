-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Complete pure Idris 2 middle-end pipeline:
|||   PreDefunc -> Defunc -> Demand -> Inline -> Transitions -> Arrays+Rangeify
|||   -> Rewrite+Zone -> MemoizeCafs -> StrWriter -> Layout -> StaticPromote -> Tail transfers
|||   -> Borrow -> Perceus+FBIP -> Loops -> Frames
||| with phase-indexed witnesses through the final emission boundary.
module UOp.Pass.Pipeline

import Concurrent.Parallel
import Data.DPair
import Data.List
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Refusal
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass
import UOp.Pass.Suspension
import UOp.Pass.Counted
import UOp.Pass.Demand
import UOp.Pass.DirectResult
import UOp.Pass.FrameCredits
import UOp.Pass.InlineCaf
import UOp.Pass.Transition
import UOp.Pass.Layout
import public UOp.Pass.OptNotes
import UOp.Pass.Defunc
import UOp.Pass.Inline
import UOp.Pass.Rewrite
import UOp.Pass.StrWriter
import UOp.Pass.SoAUnbox
import UOp.Pass.Rangeify
import UOp.Pass.StaticPromote
import UOp.Pass.Borrow
import UOp.Pass.Perceus
import UOp.Pass.DropSpec
import UOp.Pass.ExpandReuse
import UOp.Pass.Tail
import UOp.Pass.FrameCycles

%default total

mapLeft : (e -> e') -> Either e a -> Either e' a
mapLeft f (Left e)  = Left (f e)
mapLeft _ (Right x) = Right x

-- Pipeline error, stats & phase-witnessed result

public export
data PipelineError
  = ErrVerifyStage String VerifyError
  | ErrDefunc VerifyError
  | ErrSuspension VerifyError
  | ErrDemand VerifyError
  | ErrDirectResult DirectError
  | ErrFrames FrameError
  | ErrPerceusStage String OwnershipError
  | ErrSpecialized String OwnershipError
  | ErrRefusal UnsupportedDiag

public export
Show PipelineError where
  show (ErrVerifyStage stg e)  = "verify failed at " ++ stg ++ ": " ++ show e
  show (ErrSuspension err)     = "suspension conversion failed: " ++ show err
  show (ErrDefunc errs)        = "defunctionalization failed: " ++ show errs
  show (ErrDemand e)           = "cannot plan constructor demand: " ++ show e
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
  a == b = a.defuncStats == b.defuncStats && a.inlineStats == b.inlineStats
        && a.rwStats == b.rwStats && a.strWriterStats == b.strWriterStats
        && a.arrStats == b.arrStats && a.staticPromoted == b.staticPromoted
        && a.memStats == b.memStats && a.tailStats == b.tailStats
        && a.frameStats == b.frameStats

public export
Show PipelineStats where
  show s = "PipelineStats{"
        ++ show s.defuncStats ++ ", "
        ++ show s.inlineStats ++ ", "
        ++ show s.rwStats ++ ", "
        ++ show s.strWriterStats ++ ", "
        ++ show s.arrStats ++ ", "
        ++ "staticPromoted=" ++ show s.staticPromoted ++ ", "
        ++ show s.memStats ++ ", "
        ++ show s.tailStats ++ ", "
        ++ show s.frameStats ++ "}"

-- A stage owns one endpoint. Its exact path to the source erases.
record Stage (0 imports : RustRegistry) (0 hw : HwTarget)
             (0 src : SourceGraph hw imports) (0 phase : Phase) where
  constructor At
  body : VerifiedModule phase imports
  0 path : Revision src hw PhPreDefunc phase src.input.mod body.mod

export
record ArrayProgram (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : SourceGraph hw imports) where
  constructor Scheduled
  scheduled : Stage imports hw src PhPostArrays
  cfg : OptNotesConfig
  defunc : DefuncStats
  inline : InlineStats
  arrays : ArraysStats
  notes : List OptNote

export
arrayModule : ArrayProgram imports chip src -> UIRModule
arrayModule p = p.scheduled.body.mod

inlineError : InlineFailure -> PipelineError
inlineError (DemandFailure e) = ErrDemand e
inlineError (PlanFailure e) = ErrVerifyStage "constructor-plan(PostDefunc)" e
inlineError (InlineFailureAtLink e) = ErrVerifyStage "inline(PostDefunc)" e

export
prepareArrays : OptNotesConfig -> (hw : HwTarget) -> (imports : RustRegistry) ->
                (src : SourceGraph hw imports) -> Either PipelineError (ArrayProgram imports hw src)
prepareArrays cfg hw imports src = do
  Revised (closed, ds) a <- mapLeft ErrDefunc (defunctionalizeModuleChecked imports src)
  linked <- mapLeft (ErrVerifyStage "defunc(PostDefunc)") (linkProgram closed)
  Revised done b <- mapLeft inlineError (runInlining src cfg imports (Begin StartInline cfg closed) linked)
  let (inlined ** valid) = done.inlinedModule
  Revised edits c <- mapLeft ErrDemand (optimizeTransitions src (Begin TransitionsAt () (MkVerifiedModule inlined valid)))
  accepted <- mapLeft (ErrVerifyStage "transitions(PostDefunc)")
    (checkRevision PhPostDefunc imports inlined valid edits)
  let checked = MkVerifiedModule (revisedModule inlined edits) accepted
      Revised columns d = runSoAUnbox src (Begin ColumnsAt () checked)
      Revised (arrays, counts) e = runArraysPassWithStats src columns
  ok <- mapLeft (ErrVerifyStage "arrays(PostArrays)") (checkLinked PhPostArrays imports arrays)
  let stage = At (MkVerifiedModule arrays ok) (compose a (compose b (compose c (compose d e))))
  Right (Scheduled stage cfg ds done.inlinedStats counts done.inlinedNotes)

export
record RewrittenProgram (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : SourceGraph hw imports) where
  constructor Rewritten
  rewritten : Stage imports hw src PhPostArrays
  cfg : OptNotesConfig
  defunc : DefuncStats
  inline : InlineStats
  arrays : ArraysStats
  rewrites : RewriteStats
  writers : StrWriterStats
  notes : List OptNote

export
rewriteArrays : {hw : HwTarget} -> (imports : RustRegistry) -> {0 src : SourceGraph hw imports} ->
                ArrayProgram imports hw src -> Either PipelineError (RewrittenProgram imports hw src)
rewriteArrays {hw} {src} imports (Scheduled (At input path) cfg ds counts as0 ns) = do
  let Revised done a = simplifyAfterArrays hw src cfg (Begin SimplifyAt (hw, cfg) input)
      Revised cached b = memoizePureCafs src done
      Revised writers c = lowerStringWriters src cached
  Revised closed d <- mapLeft ErrSuspension (closeSuspensions src writers)
  ok <- mapLeft (ErrVerifyStage "rewrite+writers+closures(PostArrays)") (checkLinked PhPostArrays imports closed)
  let stage = At (MkVerifiedModule closed ok) (compose path (compose a (compose b (compose c d))))
  Right (Rewritten stage cfg ds ({ cafsMemoized $= (+ cached.cafCount) } counts) as0
                   done.rewriteStats writers.writerStats (ns ++ done.splitNotes))

-- Replacing the table after Perceus or changing target breaks this derivation.
record Physical (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : SourceGraph hw imports)
                (0 phase : Phase) (0 out : UIRModule) (0 layouts : LayoutTable) where
  constructor Placed
  0 logical : UIRModule
  0 cfg : OptNotesConfig
  0 prior : Revision src hw PhPreDefunc PhPostArrays src.input.mod logical
  0 computed : fst (computeLayoutsWithNotes cfg logical hw) = layouts
  0 allocated : Revision src hw PhPostArrays phase logical out

export
record PreparedProgram (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : SourceGraph hw imports) where
  constructor Prepared
  program : VerifiedModule PhPostMemory imports
  layouts : LayoutTable
  0 physical : Physical imports hw src PhPostMemory program.mod layouts
  returns : DirectReturns
  cfg : OptNotesConfig
  stats : TailStats -> FrameStats -> PipelineStats
  notes : List OptNote

export
prepareMemory : {hw : HwTarget} -> {imports : RustRegistry} -> (src : SourceGraph hw imports) ->
                RewrittenProgram imports hw src -> Either PipelineError (PreparedProgram imports hw src)
prepareMemory {hw} {imports} src (Rewritten (At (MkVerifiedModule arrays linked) path) cfg ds is1 as0 rs sw ns) =
  lower (computeLayoutsWithNotes cfg arrays hw) Refl
  where
    lower : (tables : (LayoutTable, List OptNote)) -> (0 same : computeLayoutsWithNotes cfg arrays hw = tables) ->
            Either PipelineError (PreparedProgram imports hw src)
    lower tables same = do
      let layouts = fst tables
      Revised cells a <- mapLeft (ErrVerifyStage "promotion(PostArrays)")
                         (runStaticPromotion src (Begin PromoteAt imports arrays) linked)
      Revised (selected, returns) b <- mapLeft ErrDirectResult (routeResults src (afterPromotion cells))
      ok <- mapLeft (ErrVerifyStage "direct-results(PostArrays)") (checkLinked PhPostArrays imports (demandProgram selected))
      let protect = isDirectTransfer returns
          Revised (owned, stats, notes) c = allocateRowsWithNotes src cfg protect layouts
            (Begin MemoryAt (cfg, protect, layouts) selected) ok
      checked <- mapLeft (ErrVerifyStage "memory(PostMemory)") (checkLinked PhPostMemory imports owned)
      _ <- mapLeft (\r => ErrRefusal (MkDiag (MkRefusal RefUniqueness r.what r.guidance) (MkLoc src.origin 0 0)))
                   (checkUniquenessPromises owned checked)
      paid <- mapLeft (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus layouts owned checked)
      let atReuse = ErrVerifyStage "dropspec+expandreuse(PostMemory)"
      Revised edited d <- mapLeft atReuse (runDropSpecAndExpandReuse src layouts owned paid)
      verified <- mapLeft atReuse (checkRevision PhPostMemory imports owned checked edited)
      let Element answer _ = checkSpecializations layouts owned checked paid edited verified
      _ <- mapLeft (uncurry ErrSpecialized) answer
      let 0 physical = Placed arrays cfg path (cong fst same) (compose a (compose b (compose c d)))
      Right (Prepared (MkVerifiedModule (revisedModule owned edited) verified) layouts physical returns cfg
             (MkPipelineStats ds is1 rs sw as0 cells.promotedCount stats) (ns ++ snd tables ++ notes))

export
record PipelineResult (0 imports : RustRegistry) (0 hw : HwTarget) (0 src : SourceGraph hw imports) where
  constructor Sealed
  layouts : LayoutTable
  postTail : VerifiedModule PhPostFrames imports
  0 physical : Physical imports hw src PhPostFrames postTail.mod layouts
  roles : FnFacts FrameRole
  stats : PipelineStats
  notes : List OptNote

export
planFrames : {imports : RustRegistry} -> {0 src : SourceGraph hw imports} ->
             PreparedProgram imports hw src -> Either PipelineError (PipelineResult imports hw src)
planFrames {imports} {src} (Prepared program layouts physical returns cfg stats ns) = do
  let Revised tails a = runTailPassWithNotes src cfg layouts (Begin TailAt (cfg, layouts) program)
      (_, ts, tNotes) = tailOutput tails
      Revised counted b = lowerCountedLoops src layouts tails
  ok <- mapLeft (ErrVerifyStage "tail+counted(PostTRMC)") (checkLinked PhPostTRMC imports counted)
  credits <- mapLeft (uncurry ErrSpecialized) (verifySpecializations layouts counted ok)
  Revised (frames ** (fs, loans)) c <- mapLeft ErrFrames (runFrameCyclePlanningWithStats src counted layouts credits)
  linked <- mapLeft (ErrVerifyStage "tail+frames(PostFrames)") (checkLinked PhPostFrames imports frames)
  _ <- mapLeft (ErrPerceusStage "frames(PostFrames)") (verifyFrameCredits layouts credits frames linked loans)
  _ <- mapLeft ErrDirectResult (checkDirectReturns returns frames loans)
  let 0 final = Placed physical.logical physical.cfg physical.prior physical.computed
                       (compose physical.allocated (compose a (compose b c)))
  Right (Sealed layouts (MkVerifiedModule frames linked) final (frameRoles loans) (stats ts fs) (ns ++ tNotes))

export
emissionModule : PipelineResult imports chip admitted -> UIRModule
emissionModule res = res.postTail.mod

export
emissionRoles : PipelineResult imports chip admitted -> FnFacts FrameRole
emissionRoles res = res.roles

export
emissionLayouts : PipelineResult imports chip admitted -> LayoutTable
emissionLayouts res = res.layouts

export
pipelineStats : PipelineResult imports chip admitted -> PipelineStats
pipelineStats res = res.stats

export
pipelineOptNotes : PipelineResult imports chip admitted -> List OptNote
pipelineOptNotes res = res.notes
