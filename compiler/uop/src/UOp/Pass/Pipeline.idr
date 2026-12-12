-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Complete pure Idris 2 middle-end pipeline:
|||   PreDefunc -> Defunc -> Inline -> Rewrite+Zone -> MemoizeCafs -> StrWriter
|||   -> Arrays+Rangeify -> Layout -> StaticPromote -> Borrow -> Perceus+FBIP
|||   -> Tail -> Frames
||| with phase-indexed `VerifiedModule` witnesses at every stage boundary and
||| direct canonical `UIRM\x01` binary serialization via `UOp.Wire`.
module UOp.Pass.Pipeline

import Data.List
import Data.SortedMap
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Types
import UOp.Wire
import public UOp.Pass.Layout
import public UOp.Pass.Defunc
import public UOp.Pass.Inline
import public UOp.Pass.Rewrite
import public UOp.Pass.DivConst
import public UOp.Pass.Aegraph
import public UOp.Pass.StrWriter
import public UOp.Pass.SoAUnbox
import public UOp.Pass.Rangeify
import public UOp.Pass.StaticPromote
import public UOp.Pass.Borrow
import public UOp.Pass.Perceus
import public UOp.Pass.DropSpec
import public UOp.Pass.ExpandReuse
import public UOp.Pass.Tail
import public UOp.Pass.FrameCycles

%default total

||| Every member of the module was checked using the same linked index.
||| Both the spine and the individual certificates erase after elaboration.
data AllVerifiedAt : (0 ph : Phase) -> (0 ix : VerifyIndex) -> (0 fns : List FnGraph) -> Type where
  AVNil  : AllVerifiedAt ph ix []
  AVCons : (0 ok : CheckedFn ph ix fg) -> (0 rest : AllVerifiedAt ph ix gs) ->
           AllVerifiedAt ph ix (fg :: gs)

export
data VerifiedModule : (0 ph : Phase) -> Type where
  MkVerifiedModule : (m : UIRModule) ->
                     (0 ok : AllVerifiedAt ph (moduleVerifyIndex m.sums m.fns) m.fns) ->
                     VerifiedModule ph

export
(.mod) : VerifiedModule ph -> UIRModule
(.mod) (MkVerifiedModule m _) = m

export
verifyModule : (ph : Phase) -> (m : UIRModule) -> Either VerifyError (VerifiedModule ph)
verifyModule ph m = do
  ok <- go (moduleVerifyIndex m.sums m.fns) m.fns
  Right (MkVerifiedModule m ok)
  where
    go : (ix : VerifyIndex) -> (fns : List FnGraph) ->
         Either VerifyError (AllVerifiedAt ph ix fns)
    go _ [] = Right AVNil
    go ix (fg :: rest) = do
      Right here <- pure (checkFnAt ph ix fg)
        | Left err => Left (ErrInFunction fg.fnName err)
      there <- go ix rest
      Right (AVCons here there)

verifyOwnership : (Ty -> Bool) -> Phase -> UIRModule -> Either OwnershipError ()
verifyOwnership managed ph m =
  let sigs = indexSignatures (moduleFnSigs m)
  in traverse_ (\fg => case verifyPerceusWith managed ph sigs fg of
                   Left err => Left (ErrOwnershipInFunction fg.fnName err)
                   Right () => Right ()) m.fns

public export
verifyModulePerceusStrict : Phase -> UIRModule -> Either OwnershipError ()
verifyModulePerceusStrict = verifyOwnership isManagedTy

||| Unboxed values carry no reference count. Their neighbours still do.
public export
verifyModulePerceus : Phase -> LayoutTable -> UIRModule -> Either OwnershipError ()
verifyModulePerceus ph layouts = verifyOwnership (\t => isTrackedLayoutTy t layouts) ph

-- Pipeline error, stats & phase-witnessed result

public export
data PipelineError
  = ErrVerifyStage String VerifyError
  | ErrDefunc (List (Nat, String))
  | ErrScalarWrapper String
  | ErrPerceusStage String OwnershipError
  | ErrRefusal UniquenessRefusal

public export
Show PipelineError where
  show (ErrVerifyStage stg e)  = "verify failed at " ++ stg ++ ": " ++ show e
  show (ErrDefunc errs)        = "defunctionalization failed: " ++ show errs
  show (ErrScalarWrapper e)    = "scalar wrapper lowering failed: " ++ e
  show (ErrPerceusStage stg e) = "Perceus ownership failed at " ++ stg ++ ": " ++ show e
  show (ErrRefusal r)          = show r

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

public export
record PipelineResult where
  constructor MkPipelineResult
  postDefunc  : VerifiedModule PhPostDefunc
  postInline  : VerifiedModule PhPostDefunc
  postRewrite : VerifiedModule PhPostDefunc
  postArrays  : VerifiedModule PhPostArrays
  layouts     : LayoutTable
  postMemory  : VerifiedModule PhPostMemory
  postTail    : VerifiedModule PhPostFrames
  stats       : PipelineStats

mapLeft : (e -> e') -> Either e a -> Either e' a
mapLeft f (Left e)  = Left (f e)
mapLeft _ (Right x) = Right x

runAegraphAndDivConst : HwTarget -> UIRModule -> UIRModule
runAegraphAndDivConst target m0 =
  let tenv = UOp.Pass.Rewrite.moduleTypeEnv m0
      fns' = map (\fg0 =>
               let fg1 = Builtin.fst (aegraphFnWith FpStrict target tenv fg0)
                   fg2 = rewriteDivConstFn fg1
               in if fg2 == fg1 then fg1
                  else Builtin.fst (aegraphFnWith FpStrict target tenv fg2)) m0.fns
  in { fns := fns' } m0

checkStage : String -> (ph : Phase) -> UIRModule -> Either PipelineError (VerifiedModule ph)
checkStage stage ph m = mapLeft (ErrVerifyStage stage) (verifyModule ph m)

closeFunctions : VerifiedModule PhPreDefunc ->
                 Either PipelineError (VerifiedModule PhPostDefunc, DefuncStats)
closeFunctions input = do
  (closed, stats) <- mapLeft ErrDefunc (defunctionalizeModuleChecked input.mod)
  verified <- checkStage "defunc(PostDefunc)" PhPostDefunc closed
  Right (verified, stats)

inlineFunctions : VerifiedModule PhPostDefunc ->
                  Either PipelineError (VerifiedModule PhPostDefunc, InlineStats)
inlineFunctions closed = do
  scalars <- mapLeft ErrScalarWrapper (unboxScalarWrappers closed.mod)
  let (inlined, stats) = inlineModuleWithStats (UOp.Pass.Rewrite.moduleTypeEnv scalars) scalars
  verified <- checkStage "inline(PostDefunc)" PhPostDefunc inlined
  Right (verified, stats)

rewriteFunctions : Bool -> HwTarget -> VerifiedModule PhPostDefunc ->
                   Either PipelineError (VerifiedModule PhPostDefunc, RewriteStats, Nat, StrWriterStats)
rewriteFunctions skip target input = do
  let (m, stats) = if skip then (input.mod, MkRewriteStats 0 0 0 0 0) else rewriteModuleWithStats input.mod
  let simplified = if skip then m else runAegraphAndDivConst target m
  let (memoized, n) = memoizePureCafs (UOp.Pass.Rewrite.moduleTypeEnv simplified) simplified
  let (writers, sw) = lowerStringWritersWithStats memoized
  verified <- checkStage "rewrite+aegraph+caf+strwriter(PostDefunc)" PhPostDefunc writers
  Right (verified, stats, n, sw)

lowerArrays : HwTarget -> VerifiedModule PhPostDefunc ->
              Either PipelineError (VerifiedModule PhPostArrays, ArraysStats)
lowerArrays target input = do
  let (unboxed, _) = runSoAUnboxWithStats input.mod
  let (arrays, stats) = runArraysPassWithStats target unboxed
  verified <- checkStage "arrays(PostArrays)" PhPostArrays arrays
  Right (verified, stats)

||| Layouts and the memory-lowered module travel together to frame planning.
record MemoryPlan where
  constructor MkMemoryPlan
  program : VerifiedModule PhPostMemory
  layouts : LayoutTable

lowerMemory : HwTarget -> VerifiedModule PhPostArrays ->
              Either PipelineError (MemoryPlan, Nat, MemoryStats)
lowerMemory target arrays = do
  let layouts = computeLayouts arrays.mod target
  let (promoted, n) = runStaticPromotion (UOp.Pass.Rewrite.moduleTypeEnv arrays.mod) arrays.mod
  let (owned, stats) = runMemoryPassWithStats promoted layouts
  _ <- mapLeft ErrRefusal (checkUniquenessPromises owned)
  checked <- checkStage "memory(PostMemory)" PhPostMemory owned
  _ <- mapLeft (ErrPerceusStage "memory(PostMemory)") (verifyModulePerceus PhPostMemory layouts checked.mod)
  let (expanded, _) = runDropSpecAndExpandReuseWithStats layouts checked.mod
  verified <- checkStage "dropspec+expandreuse(PostMemory)" PhPostMemory expanded
  Right (MkMemoryPlan verified layouts, n, stats)

lowerFrames : MemoryPlan -> Either PipelineError (VerifiedModule PhPostFrames, TailStats, FrameStats)
lowerFrames plan = do
  let (loops, ts) = runTailPassWithStats plan.program.mod plan.layouts
  let (frames, fs) = runFrameCyclePlanningWithStats loops plan.layouts
  verified <- checkStage "tail+frames(PostFrames)" PhPostFrames frames
  Right (verified, ts, fs)

export
runMiddleEndOpts : Bool -> HwTarget -> UIRModule -> Either PipelineError PipelineResult
runMiddleEndOpts skipRewrite target raw = do
  input <- checkStage "input(PreDefunc)" PhPreDefunc raw
  (closed, ds) <- closeFunctions input
  (inlined, is0) <- inlineFunctions closed
  (rewritten, rs, n, sw) <- rewriteFunctions skipRewrite target inlined
  (arrays, as0) <- lowerArrays target rewritten
  (plan, promoted, ms) <- lowerMemory target arrays
  (frames, ts, fs) <- lowerFrames plan
  let is1 = { cafsMemoized $= (+ n) } is0
  Right (MkPipelineResult closed inlined rewritten arrays plan.layouts plan.program frames
           (MkPipelineStats ds is1 rs sw as0 promoted ms ts fs))

export
runMiddleEnd : HwTarget -> UIRModule -> Either PipelineError PipelineResult
runMiddleEnd = runMiddleEndOpts False

||| Run the full pure Idris 2 middle-end and serialize the verified `PhPostFrames`
||| module directly to canonical `UIRM\x01` binary wire bytes for LLVM codegen.
public export
compileMiddleEndToUirm : HwTarget -> UIRModule -> Either PipelineError (List Bits8, PipelineResult)
compileMiddleEndToUirm target mod0 = do
  res <- runMiddleEnd target mod0
  Right (encodeModule res.postTail.mod, res)
