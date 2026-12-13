-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module-level LLVM 24 orchestration in flat `Linear.ST`: single-CGU and
||| sharded multi-CGU emission (`dso_local hidden` cross-CGU visibility),
||| `tailcc` signatures, `nofree` / `nosync` / `mustprogress` inference, sound
||| `noalias` gating, sum release & SCC step helper generation, NVPTX kernel
||| annotations, runtime entry trampoline (`__idris_body`,
||| `__idris_release_cells`, `@__idris_program`, `@main`), and linear
||| `fastConcat` LLVM 24 `.ll` rendering.
module UOp.Emit.LLVM.Module

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Emit.Analysis
import UOp.Emit.Driver
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Drop
import UOp.Emit.LLVM.MemoStr
import UOp.Emit.LLVM.Control
import UOp.Emit.LLVM.Ordered
import UOp.Emit.LLVM.Contraction
import UOp.Emit.LLVM.Shard
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

||| Array clients lend raw storage and a fresh output. Managed Idris
||| functions keep their own calling convention and ownership lowering.
export
emitArrayModule : VerifiedKernel -> Either String String
emitArrayModule kernel = do
  body <- emitCpuContraction kernel
  pure ("target triple = \"" ++ (kernelTarget kernel).triple ++ "\"\n\n" ++ body)

-- 1. Runtime Entry Trampoline (`__idris_body`, `__idris_release_cells`, `@main`)

emitRuntimeEntry : ModCtx s -> String -> CallConv -> Ty -> ST s ()
emitRuntimeEntry mod entryName entryCC entryRetTy = do
  let entryRetLlvm = llvmTy mod.layouts entryRetTy
  bodySym <- emitHelperFn mod "__idris_body" lVoid "" [] CCC False False (\ctx, _ => do
    cr <- emitCall ctx entryCC entryRetLlvm entryName []
    closeOrderedDomain ctx
    whenST (isManagedTy entryRetTy) (emitDropOfTy ctx cr entryRetTy DropFull)
    emitRetVoid ctx)
  progDef <-
    ifST mod.opts.checkedRuntime
      (do relSym <- emitHelperFn mod "__idris_release_cells" lVoid "" [] CCC False False (\ctx, _ => do
            -- Drop CAFs in exact reverse insertion order (LIFO).
            cafs <- toListSTVec mod.cafGlobals
            forEachST (reverse cafs) (\(cafNm, dropNm) => do
              _ <- emitCall ctx CCC lVoid dropNm [mkConst lPtr (llvmGlobalRef cafNm)]
              pure ())
            emitClearLiveMemos ctx
            emitRetVoid ctx)
          pure ("@__idris_program = private constant { ptr, i64, ptr } { ptr " ++ llvmGlobalRef bodySym
                ++ ", i64 0, ptr " ++ llvmGlobalRef relSym ++ " }, align 8"))
      (pure ("@__idris_program = private constant { ptr, i64 } { ptr " ++ llvmGlobalRef bodySym
             ++ ", i64 0 }, align 8"))
  addGlobal mod progDef
  -- External `main(i32 %argc, ptr %argv)` calling `idris_rt_start[_checked]`
  let startName = if mod.opts.checkedRuntime then "idris_rt_start_checked" else "idris_rt_start"
  mGrp <- internAttrGroup mod (targetFnAttrs mod.opts False False)
  let dso = if mod.opts.emitNvptxIr then "" else "dso_local "
      hdr = "define " ++ dso ++ "i32 @main(i32 %argc, ptr %argv)"
            ++ maybe "" (\g => " #" ++ show g) mGrp ++ " {"
  withEmittedFnBuf mod hdr (\ctx => do
    startSym <- declRt mod startName lVoid [lPtr, lI32, lPtr] EffDefault True False False
    _ <- emitCall ctx CCC lVoid startSym
           [mkConst lPtr "@__idris_program", mkReg lI32 "%argc", mkReg lPtr "%argv"]
    emitUnreachable ctx)

-- 2. Module & Sharded CGU Function Emission Orchestration

findEntryFn : String -> List FnGraph -> Maybe FnGraph
findEntryFn "" _  = Nothing
findEntryFn _  [] = Nothing
findEntryFn nm (f :: fs) = if f.fnName == nm then Just f else findEntryFn nm fs

formatParamList : LayoutTable -> Bool -> Nat -> List (Ty, OwnershipMode) -> String
formatParamList tbl noFree i ps = fastJoinBy ", " (go i ps)
  where
    go : Nat -> List (Ty, OwnershipMode) -> List String
    go _ [] = []
    go k ((t, mode) :: rest) =
      let lt    = llvmTy tbl t
          attrs = paramAttrsForTy tbl t (noFree && mode == Unique)
          seg   = showLlvmTy lt ++ (if attrs == "" then " " else " " ++ attrs ++ " ") ++ "%arg" ++ show k
      in seg :: go (S k) rest

emitCrossCguFnDecl : ModCtx s -> STVec s FnGraph -> Nat -> ST s ()
emitCrossCguFnDecl mod fnsVec idx = do
  mFg  <- readSTVec fnsVec idx
  mSig <- readSTVec mod.fnSigsByIdx idx
  case (mFg, mSig) of
    (Just fg, Just sig) => do
      let localOnly      = not mod.opts.emitNvptxIr && isNothing (orderedAt mod idx)
          (noFree, noSy) = if localOnly then fnIsNoFree fg else (False, False)
          mustProg       = localOnly && fnIsMustProgress fg
          retAttrs       = retAttrsForTy mod.layouts fg.retTy
          fnAttrs        = fmtAttrs
                             [ Just "nounwind"
                             , if noFree then Just "nofree" else Nothing
                             , if noFree && noSy then Just "nosync" else Nothing
                             , if mustProg then Just "mustprogress" else Nothing
                             ]
          pSpecs         = map (\(t, mode) =>
                                 (llvmTy mod.layouts t, paramAttrsForTy mod.layouts t (noFree && mode == Unique)))
                               fg.params
      _ <- declareHiddenExtern mod (MkExternDecl fg.fnName retAttrs fnAttrs sig.retTy pSpecs (not mod.opts.emitNvptxIr) sig.cc)
      pure ()
    _ => pure ()

emitModuleFn : ModCtx s -> Bool -> Nat -> FnGraph -> ST s ()
emitModuleFn mod hasMainEntry idx fg = do
  mSig <- readSTVec mod.fnSigsByIdx idx
  let fnCC           = maybe CCC (.cc) mSig
      fnGlobalRef    = maybe (llvmGlobalRef fg.fnName) (.globalRef) mSig
      retLlvm        = maybe (llvmTy mod.layouts fg.retTy) (.retTy) mSig
      job            = orderedAt mod idx
      localOnly      = not mod.opts.emitNvptxIr && isNothing job
      (noFree, noSy) = if localOnly then fnIsNoFree fg else (False, False)
      mustProg       = localOnly && fnIsMustProgress fg
      retAttrs       = retAttrsForTy mod.layouts fg.retTy
      baseAttrs      = targetFnAttrs mod.opts False False
      fullAttrs      = fmtAttrs
                         [ if baseAttrs == "" then Nothing else Just baseAttrs
                         , if noFree then Just "nofree" else Nothing
                         , if noFree && noSy then Just "nosync" else Nothing
                         , if mustProg then Just "mustprogress" else Nothing
                         ]
  mGrp <- internAttrGroup mod fullAttrs
  let qual = case mod.shardRole of
               ShardSingle =>
                 (if hasMainEntry then "internal " else "")
                 ++ (if mod.opts.emitNvptxIr then "" else "dso_local ")
               _ =>
                 if mod.opts.emitNvptxIr then "hidden " else "dso_local hidden "
      ra   = if retAttrs == "" then "" else retAttrs ++ " "
      ps   = formatParamList mod.layouts noFree 0 fg.params
      ga   = maybe "" (\g => " #" ++ show g) mGrp
      hdr  = "define " ++ qual ++ targetCC mod.opts fnCC ++ ra ++ showLlvmTy retLlvm
             ++ " " ++ fnGlobalRef ++ "(" ++ ps ++ ")" ++ ga ++ " {"
  withEmittedFnBuf mod hdr (\ctx => case job of
    Just task => emitOrderedJob ctx task
    Nothing => emitFunctionBody ctx fg fnCC retLlvm)
  whenST (mod.opts.emitNvptxIr && isKernelFn fg) $ do
    _ <- pushSTVec mod.nvptxKernels fg.fnName
    pure ()

emitShardST : ModCtx s -> STVec s FnGraph -> Bool -> CguShard -> ST s ()
emitShardST base fnsVec hasSharedPop shard = do
  let mod = { shardRole := shard.role } base
      mEntry  = if mod.opts.emitNvptxIr || mod.shardRole == ShardMultiLeaf then Nothing
                else findEntryFn mod.uir.entryName mod.uir.fns
      hasMain = case mEntry of
                  Just ef => mod.opts.target.arch /= ArchWasm64 && isNil ef.params
                  Nothing => False
  emitSumReleases mod hasSharedPop shard.releases
  whenST (mod.shardRole /= ShardMultiLeaf) (emitOrderedDomain mod)
  forEachST shard.externCallees (emitCrossCguFnDecl mod fnsVec)
  forEachST shard.fnEntries (\(idx, fg) => do
    err <- hasError mod
    unlessST err (emitModuleFn mod hasMain idx fg))
  err <- hasError mod
  unlessST err $ whenJustST mEntry (\ef =>
    whenST hasMain $ do
      let entryCC = maybe CCC (.cc) (smLookup ef.fnName mod.fnSigByName)
      emitRuntimeEntry mod ef.fnName entryCC ef.retTy)

public export
emitAllST : ModCtx s -> ST s ()
emitAllST mod = do
  fnsVec <- fromListSTVec mod.uir.fns
  let plan = partitionModule mod.uir (releaseGroups mod.layouts mod.opts) mod.opts.jobs (PrimaryPlus 0) (CguFixed 1) True
  case plan.shards of
    (sh :: _) => emitShardST mod fnsVec (any needsSharedPop sh.releases) sh
    []        => pure ()

-- 3. Canonical Linear-Time LLVM 24 `.ll` Module Rendering (`fastConcat`)

resolveTripleAndDL : LlvmEmitOptions -> (String, String)
resolveTripleAndDL opts =
  if opts.emitNvptxIr
    then ("nvptx64-nvidia-cuda", nvptx64DataLayout)
    else (opts.target.hw.triple, opts.target.dataLayout)

renderModuleWithNameST : ModCtx s -> String -> ST s String
renderModuleWithNameST mod srcName = do
  let (triple, dl) = resolveTripleAndDL mod.opts
  chunks <- newSTVec 16
  _ <- pushSTVec chunks (fastUnlines
         [ "source_filename = \"" ++ escapeLlvmString srcName ++ "\""
         , "target datalayout = \"" ++ dl ++ "\""
         , "target triple = \"" ++ triple ++ "\""
         ])
  gs <- toListSTVec mod.globals
  unlessST (isNil gs) (do _ <- pushSTVec chunks "\n"; _ <- pushSTVec chunks (fastUnlines gs); pure ())
  ds <- toListSTVec mod.externDecls
  unlessST (isNil ds) (do _ <- pushSTVec chunks "\n"; _ <- pushSTVec chunks (fastUnlines ds); pure ())
  hs <- toListSTVec mod.helperFns
  unlessST (isNil hs) (do _ <- pushSTVec chunks "\n"; _ <- pushSTVec chunks (fastJoinBy "\n" hs); pure ())
  fs <- toListSTVec mod.emittedFns
  unlessST (isNil fs) (do _ <- pushSTVec chunks "\n"; _ <- pushSTVec chunks (fastJoinBy "\n" fs); pure ())
  nAttrs <- lenSTVec mod.attrGroupList
  whenST (nAttrs > 0) $ do
    attrLines <- newSTVec nAttrs
    forRangeST 0 nAttrs (\gid => do
      mt <- readSTVec mod.attrGroupList gid
      whenJustST mt (\txt => do
        _ <- pushSTVec attrLines ("attributes #" ++ show gid ++ " = { " ++ txt ++ " }")
        pure ()))
    al <- toListSTVec attrLines
    _ <- pushSTVec chunks "\n"
    _ <- pushSTVec chunks (fastUnlines al)
    pure ()
  -- Named module metadata (`!llvm.module.flags`, `!nvvm.annotations`) + `!0..!N` definitions.
  baseMdLen <- lenSTVec mod.mdList
  namedMd <- newSTVec 4
  extraMd <- newSTVec 4
  nextIdRef <- newSTRef baseMdLen
  unlessST (mod.opts.emitNvptxIr || mod.opts.target.arch == ArchWasm64) $ do
    picId <- readSTRef nextIdRef
    let pieId = S picId
    writeSTRef nextIdRef (S pieId)
    _ <- pushSTVec namedMd ("!llvm.module.flags = !{!" ++ show picId ++ ", !" ++ show pieId ++ "}")
    _ <- pushSTVec extraMd (picId, "!{i32 8, !\"PIC Level\", i32 2}")
    _ <- pushSTVec extraMd (pieId, "!{i32 7, !\"PIE Level\", i32 2}")
    pure ()
  ks <- toListSTVec mod.nvptxKernels
  unlessST (isNil ks) $ do
    refsVec <- newSTVec (length ks)
    forEachST ks (\fnNm => do
      mid <- readSTRef nextIdRef
      writeSTRef nextIdRef (S mid)
      _ <- pushSTVec refsVec ("!" ++ show mid)
      _ <- pushSTVec extraMd (mid, "!{ptr " ++ llvmGlobalRef fnNm ++ ", !\"kernel\", i32 1}")
      pure ())
    refs <- toListSTVec refsVec
    _ <- pushSTVec namedMd ("!nvvm.annotations = !{" ++ fastJoinBy ", " refs ++ "}")
    pure ()
  ns <- toListSTVec namedMd
  unlessST (isNil ns) (do _ <- pushSTVec chunks "\n"; _ <- pushSTVec chunks (fastUnlines ns); pure ())
  totalMd <- readSTRef nextIdRef
  whenST (totalMd > 0) $ do
    mdLines <- newSTVec totalMd
    forRangeST 0 baseMdLen (\mid => do
      mr <- readSTVec mod.mdList mid
      whenJustST mr (\rhs => do _ <- pushSTVec mdLines ("!" ++ show mid ++ " = " ++ rhs); pure ()))
    forEachVecST extraMd (\(mid, rhs) => do
      _ <- pushSTVec mdLines ("!" ++ show mid ++ " = " ++ rhs)
      pure ())
    ml <- toListSTVec mdLines
    _ <- pushSTVec chunks "\n"
    _ <- pushSTVec chunks (fastUnlines ml)
    pure ()
  allChunks <- toListSTVec chunks
  pure (fastConcat allChunks)

public export
renderModuleST : ModCtx s -> ST s String
renderModuleST mod =
  let srcName = if mod.opts.programName == "" then "idris_module" else mod.opts.programName
  in renderModuleWithNameST mod srcName

-- The cache needs the names of generated release functions in the
-- same unit as the corresponding definitions.
releaseNames : ReleaseGroup -> List String
releaseNames g = concatMap names g.members
  where
    names : SumLayoutInfo -> List String
    names si = sumReleaseName si.sumId ::
      (if isJust g.stepGroup then [sumSccStepName si.sumId] else [])

||| Each result occupies exactly its position in the chosen plan.
public export
record Emission (0 plan : List CguShard) where
  constructor Emitted
  units : List EmittedShard
  0 ordered : map (.shardIdx) units = map (.shardIdx) plan

emitOrdered : (shards : List CguShard) -> (CguShard -> ST s (Either String String)) ->
              ST s (Either String (Emission shards))
emitOrdered [] _ = pure (Right (Emitted [] Refl))
emitOrdered (sh :: rest) render = do
  result <- render sh
  case result of
    Left err => pure (Left err)
    Right ir => do
      following <- emitOrdered rest render
      pure $ case following of
        Left err => Left err
        Right (Emitted units order) =>
          let names = map (\(_, fg) => fg.fnName) sh.fnEntries ++ concatMap releaseNames sh.releases
          in Right (Emitted (MkEmittedShard sh.shardIdx names ir :: units) (cong (sh.shardIdx ::) order))

public export
emitLlvmShards : UIRModule -> LayoutTable -> LlvmEmitOptions -> (plan : ShardPlan) ->
                 Either String (Emission plan.shards)
emitLlvmShards uir tbl opts plan = runST (\s => do
  shared <- newSharedModMeta {s} uir tbl opts
  fnsVec <- fromListSTVec {s} uir.fns
  let hasSharedPop = any (any needsSharedPop . releases) plan.shards
      baseSrc = if opts.programName == "" then "idris_module" else opts.programName
  emitOrdered plan.shards (\shard => do
    ctx <- newModCtxFromShared uir tbl opts shared (length shard.fnEntries)
    emitShardST ctx fnsVec hasSharedPop shard
    mErr <- readSTRef ctx.errRef
    case mErr of
      Just err => pure (Left err)
      Nothing  =>
        let srcName = case shard.role of
                        ShardSingle => baseSrc
                        _ => baseSrc ++ ".cgu" ++ show shard.shardIdx
        in map Right (renderModuleWithNameST ctx srcName)))

||| Top-level single-module pure-Idris LLVM 24 IR emitter.
public export
emitLlvmModule : UIRModule -> LayoutTable -> LlvmEmitOptions -> Either String String
emitLlvmModule mod tbl opts =
  case emitLlvmShards mod tbl opts (partitionModule mod (releaseGroups tbl opts) opts.jobs (PrimaryPlus 0) (CguFixed 1) True) of
    Left err           => Left err
    Right (Emitted (unit :: _) _) => Right unit.llvmIr
    Right (Emitted [] _) => Left "empty CGU shard plan"
