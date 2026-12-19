-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module-level LLVM 24 orchestration in flat `Linear.ST`: single-CGU and
||| sharded multi-CGU emission (`dso_local hidden` cross-CGU visibility),
||| `tailcc` signatures, `nofree` / `nosync` / `mustprogress` inference,
||| sum release & SCC step helper generation, NVPTX kernel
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
import UOp.Emit.LLVM.Control
import UOp.Emit.LLVM.Ordered
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Contraction
import UOp.Emit.LLVM.Shard
import UOp.Pass.Pipeline
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Schedule.Contraction
import UOp.Schedule.Physical
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

||| Array clients lend raw storage and a fresh output. Managed Idris
||| functions keep their own calling convention and ownership lowering.
export
emitArrayModule : VerifiedKernel -> List LaunchArg -> Either String String
emitArrayModule kernel args = do
  body <- emitCpuContraction kernel args
  pure ("target triple = \"" ++ targetTriple (hwTargetId (kernelTarget kernel)) ++ "\"\n\n" ++ body)

-- 1. Runtime Entry Trampoline (`__idris_body`, `__idris_release_cells`, `@main`)

emitRuntimeEntry : ModCtx s -> String -> CallConv -> Ty -> ST s ()
emitRuntimeEntry mod entryName entryCC entryRetTy = do
  let entryRetLlvm = llvmTy mod.layouts entryRetTy
  bodySym <- emitHelperFn mod bodyName lVoid "" [] CCC OptHot False (\ctx, _ => do
    cr <- emitCall ctx entryCC entryRetLlvm entryName []
    closeOrderedDomain ctx
    whenST (isManagedTy entryRetTy) (emitDropOfTy ctx cr entryRetTy DropFull)
    emitRetVoid ctx)
  progDef <-
    ifST mod.opts.checkedRuntime
      (do relSym <- emitHelperFn mod "__idris_release_cells" lVoid "" [] CCC OptColdSize False (\ctx, _ => do
            -- Each CAF owns its current payload, never its static header.
            (_, roots) <- readSTRef mod.cafGlobals
            forEachST roots (\(cell, sid) => do
              let ty = TSum sid
              value <- loadAt ctx (llvmTy mod.layouts ty) cell cellHeaderBytes wordBytes
              emitDropOfTy ctx value ty DropFull)
            emitRetVoid ctx)
          pure ("@__idris_program = private constant { ptr, i64, ptr } { ptr " ++ llvmGlobalRef bodySym
                ++ ", i64 0, ptr " ++ llvmGlobalRef relSym ++ " }, align 8"))
      (pure ("@__idris_program = private constant { ptr, i64 } { ptr " ++ llvmGlobalRef bodySym
             ++ ", i64 0 }, align 8"))
  addGlobal mod progDef
  -- External `main(i32 %argc, ptr %argv)` calling `idris_rt_start[_checked]`
  let startName = if mod.opts.checkedRuntime then "idris_rt_start_checked" else "idris_rt_start"
  mGrp <- internAttrGroup mod (targetFnAttrs mod.opts OptHot False)
  (dbgHdr, dbgLoc) <- attachFnDebug mod "main" "main" Nothing
  let dso = if mod.opts.emitNvptxIr then "" else "dso_local "
      hdr = "define " ++ dso ++ "i32 @main(i32 %argc, ptr %argv)"
            ++ maybe "" (\g => " #" ++ show g) mGrp ++ dbgHdr ++ " {"
  withEmittedFnBuf mod hdr dbgLoc (\fb => do
    let ctx = MkEmitCtx mod fb
    startSym <- declRt mod startName lVoid [lPtr, lI32, lPtr] EffDefault True False False
    _ <- emitCall ctx CCC lVoid startSym
           [mkConst lPtr "@__idris_program", mkReg lI32 "%argc", mkReg lPtr "%argv"]
    emitUnreachable ctx)

-- 2. Module & Sharded CGU Function Emission Orchestration

formatParamList : LayoutTable -> List (Ty, OwnershipMode) -> String
formatParamList tbl ps = fastJoinBy ", " (go 0 ps)
  where
    go : Nat -> List (Ty, OwnershipMode) -> List String
    go _ [] = []
    go k ((t, _) :: rest) =
      let lt    = llvmTy tbl t
          attrs = valueAttrs tbl t
          seg   = showLlvmTy lt ++ (if attrs == "" then " " else " " ++ attrs ++ " ") ++ "%arg" ++ show k
      in seg :: go (S k) rest

-- Keep each definition together with the exact ABI selected for its body.
-- A missing signature cannot be replaced with the C calling convention.
emitCrossCguFnDecl : ModCtx s -> Nat -> ST s ()
emitCrossCguFnDecl mod idx = do
  Just sig <- readSTVec mod.fnSigsByIdx idx
    | Nothing => recordError mod "missing cross-unit function"
  let fg = sig.graph
  let localOnly      = not mod.opts.emitNvptxIr && isNothing (orderedAt mod idx)
      (noFree, noSy) = if localOnly then fnIsNoFree fg else (False, False)
      mustProg       = localOnly && fnIsMustProgress fg
      retAttrs       = valueAttrs mod.layouts fg.retTy
      fnAttrs        = fmtAttrs
                         [ Just "nounwind"
                         , if noFree then Just "nofree" else Nothing
                         , if noFree && noSy then Just "nosync" else Nothing
                         , if mustProg then Just "mustprogress" else Nothing
                         ]
      pSpecs         = map (\(t, _) => (llvmTy mod.layouts t, valueAttrs mod.layouts t)) fg.params
  _ <- declareHiddenExtern mod (MkExternDecl fg.fnName retAttrs fnAttrs sig.retTy pSpecs (not mod.opts.emitNvptxIr) sig.cc)
  pure ()

firstRealLoc : List UOpNode -> Maybe Loc
firstRealLoc [] = Nothing
firstRealLoc (nd :: rest) = case nd.instr of
  InstGuard _ _ loc => if loc.file /= "" && loc.line > 0 then Just loc else firstRealLoc rest
  InstCrash _ loc   => if loc.file /= "" && loc.line > 0 then Just loc else firstRealLoc rest
  InstMemoForce loc => if loc.file /= "" && loc.line > 0 then Just loc else firstRealLoc rest
  _                 => firstRealLoc rest

moduleFileFromDispName : String -> Maybe Loc
moduleFileFromDispName disp =
  let parts = takeUpperMod (splitDots (unpack disp))
  in case parts of
       [] => Nothing
       ms => Just (MkLoc (fastJoinBy "/" ms ++ ".idr") 1 1)
  where
    splitDots : List Char -> List String
    splitDots cs = go cs [] []
      where
        go : List Char -> List Char -> List String -> List String
        go [] cur acc = reverse (pack (reverse cur) :: acc)
        go ('.' :: rs) cur acc = go rs [] (pack (reverse cur) :: acc)
        go (c :: rs) cur acc = go rs (c :: cur) acc

    takeUpperMod : List String -> List String
    takeUpperMod [] = []
    takeUpperMod [_] = []
    takeUpperMod (seg :: rest) = case unpack seg of
      (c0 :: _) => if c0 >= 'A' && c0 <= 'Z' then seg :: takeUpperMod rest else []
      []        => []

emitModuleFn : ModCtx s -> Bool -> Nat -> ST s ()
emitModuleFn mod hasMainEntry idx = do
  Just sig <- readSTVec mod.fnSigsByIdx idx
    | Nothing => recordError mod "missing function definition"
  let fg             = sig.graph
      fnCC           = sig.cc
      fnGlobalRef    = sig.globalRef
      retLlvm        = sig.retTy
      job            = orderedAt mod idx
      localOnly      = not mod.opts.emitNvptxIr && isNothing job
      (noFree, noSy) = if localOnly then fnIsNoFree fg else (False, False)
      mustProg       = localOnly && fnIsMustProgress fg
      retAttrs       = valueAttrs mod.layouts fg.retTy
  (fnTier, fnNoInline) <- map (fromMaybe (OptHot, False)) (readSTVec mod.fnOptTiers idx)
  let baseAttrs      = targetFnAttrs mod.opts fnTier fnNoInline
      isOptHot       = case fnTier of OptHot => True; _ => False
      isHotFn        = isOptHot && fnHotness mod.opts.profileHints fg.fnName == HotHint
      fullAttrs      = fmtAttrs
                         [ if baseAttrs == "" then Nothing else Just baseAttrs
                         , if noFree then Just "nofree" else Nothing
                         , if noFree && noSy then Just "nosync" else Nothing
                         , if mustProg then Just "mustprogress" else Nothing
                         , if isHotFn then Just "hot" else Nothing
                         ]
  mGrp <- internAttrGroup mod fullAttrs
  let dispName = demangleCrashFnName fg.fnName
      mDbgLoc  = case mod.debugCtx of
                   Nothing => Nothing
                   Just _  => firstRealLoc fg.nodes <|> moduleFileFromDispName dispName
  (dbgHdr, dbgLoc) <- attachFnDebug mod dispName fg.fnName mDbgLoc
  profMd <- case fnEntryCountHint mod.opts.profileHints fg.fnName of
    Nothing => pure ""
    Just cnt => do
      mid <- internMd mod ("!{!\"function_entry_count\", i64 " ++ show cnt ++ "}")
      pure (" !prof !" ++ show mid)
  let qual = case mod.shardRole of
               ShardSingle =>
                 (if hasMainEntry then "internal " else "")
                 ++ (if mod.opts.emitNvptxIr then "" else "dso_local ")
               _ =>
                 if mod.opts.emitNvptxIr then "hidden " else "dso_local hidden "
      ra   = if retAttrs == "" then "" else retAttrs ++ " "
      ps   = formatParamList mod.layouts fg.params
      ga   = maybe "" (\g => " #" ++ show g) mGrp
      hdr  = "define " ++ qual ++ targetCC mod.opts fnCC ++ ra ++ showLlvmTy retLlvm
             ++ " " ++ fnGlobalRef ++ "(" ++ ps ++ ")" ++ ga ++ dbgHdr ++ profMd ++ " {"
  withEmittedFnBuf mod hdr dbgLoc (\fb => case job of
    Just task => emitOrderedJob (MkEmitCtx mod fb) task
    Nothing => emitFunctionBody (MkEmitCtx mod fb) fg fnCC FreshCells)
  whenST (mod.opts.emitNvptxIr && isGpuKernelFn fg) $ do
    _ <- pushSTVec mod.nvptxKernels fg.fnName
    pure ()

data EntryMode = LibraryOrKernel | ExecutableEntry FnEmitSig

resolveEntry : ModCtx s -> Either AdmitError EntryMode
resolveEntry mod =
  if mod.opts.emitNvptxIr || mod.shardRole == ShardMultiLeaf || hwBackend mod.opts.target.hw == BackendWasm64
    then Right LibraryOrKernel
    else ExecutableEntry <$> imageEntry ProgramImage mod.uir.entryName (\ef => ef.graph.params)
                               (smLookup mod.uir.entryName mod.fnSigByName)

emitShardST : ModCtx s -> Bool -> CguShard -> ST s ()
emitShardST base hasSharedPop shard = do
  let mod = { shardRole := shard.role } base
  Right entryMode <- pure (resolveEntry mod)
    | Left err => recordError mod (show err)
  let hasMain = case entryMode of ExecutableEntry _ => True; LibraryOrKernel => False
  emitSumReleases mod hasSharedPop shard.releases
  whenST (mod.shardRole /= ShardMultiLeaf) (emitOrderedDomain mod)
  forEachST shard.externCallees (emitCrossCguFnDecl mod)
  forEachST shard.fnEntries (\(idx, _) => do
    err <- hasError mod
    unlessST err (emitModuleFn mod hasMain idx))
  err <- hasError mod
  unlessST err $ case entryMode of
    LibraryOrKernel => pure ()
    ExecutableEntry ef => emitRuntimeEntry mod ef.graph.fnName ef.cc ef.graph.retTy

public export
emitAllST : ModCtx s -> ST s ()
emitAllST mod =
  let sh = singleUnit mod.uir (releaseGroups mod.layouts mod.opts)
  in do indexSteps mod.sumSccGroup sh.releases
        emitShardST mod (any needsSharedPop sh.releases) sh

-- 3. Canonical Linear-Time LLVM 24 `.ll` Module Rendering (`fastConcat`)

resolveTripleAndDL : LlvmEmitOptions -> (String, String)
resolveTripleAndDL opts =
  if opts.emitNvptxIr
    then (targetTriple (TgtPtx PtxSm86), targetDataLayout (TgtPtx PtxSm86))
    else (targetTriple opts.target.targetId, opts.target.dataLayout)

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
  unlessST (mod.opts.emitNvptxIr || hwBackend mod.opts.target.hw == BackendWasm64) $ do
    picId <- readSTRef nextIdRef
    let pieId = S picId
    _ <- pushSTVec extraMd (picId, "!{i32 8, !\"PIC Level\", i32 2}")
    _ <- pushSTVec extraMd (pieId, "!{i32 7, !\"PIE Level\", i32 2}")
    case mod.debugCtx of
      Nothing => do
        writeSTRef nextIdRef (S pieId)
        _ <- pushSTVec namedMd ("!llvm.module.flags = !{!" ++ show picId ++ ", !" ++ show pieId ++ "}")
        pure ()
      Just dctx => do
        let dwVerId = S pieId
            diVerId = S dwVerId
        writeSTRef nextIdRef (S diVerId)
        _ <- pushSTVec extraMd (dwVerId, "!{i32 7, !\"Dwarf Version\", i32 4}")
        _ <- pushSTVec extraMd (diVerId, "!{i32 2, !\"Debug Info Version\", i32 3}")
        _ <- pushSTVec namedMd ("!llvm.dbg.cu = !{!" ++ show dctx.cuId ++ "}")
        _ <- pushSTVec namedMd ("!llvm.module.flags = !{!" ++ show picId ++ ", !" ++ show pieId
                                ++ ", !" ++ show dwVerId ++ ", !" ++ show diVerId ++ "}")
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
          Right (Emitted (MkEmittedShard sh.shardIdx ir :: units) (cong (sh.shardIdx ::) order))

public export
emitLlvmShards : (uir : UIRModule) -> (tbl : LayoutTable) -> LlvmEmitOptions -> (plan : ShardPlan uir tbl) ->
                 Either String (Emission (codeUnits plan))
emitLlvmShards uir tbl opts plan = runST (\s => do
  shared <- newSharedModMeta {s} uir tbl opts
  indexShards shared (codeUnits plan)
  let hasSharedPop = any (any needsSharedPop . releases) (codeUnits plan)
      baseSrc = if opts.programName == "" then "idris_module" else opts.programName
  emitOrdered (codeUnits plan) (\shard => do
    ctx <- newModCtxFromShared uir tbl opts (planJobs plan) shared (length shard.fnEntries)
    emitShardST ctx hasSharedPop shard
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
  case emitLlvmShards mod tbl opts (partitionModule mod tbl (releaseGroups tbl opts) serial (PrimaryPlus 0) (CguFixed 1) True) of
    Left err           => Left err
    Right (Emitted (unit :: _) _) => Right unit.llvmIr
    Right (Emitted [] _) => Left "empty CGU shard plan"
