-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module-level LLVM 24 orchestration in flat `Linear.ST`: `tailcc` signatures,
||| `nofree` / `nosync` / `mustprogress` inference, sound `noalias` gating, sum
||| release & SCC step helper generation, NVPTX kernel annotations, runtime entry
||| trampoline (`__idris_body`, `__idris_release_cells`, `@__idris_program`,
||| `@main`), and linear `fastConcat` LLVM 24 `.ll` module rendering.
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
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- 1. Runtime Entry Trampoline (`__idris_body`, `__idris_release_cells`, `@main`)

emitRuntimeEntry : ModCtx s -> String -> CallConv -> Ty -> ST s ()
emitRuntimeEntry mod entryName entryCC entryRetTy = do
  let entryRetLlvm = llvmTy mod.layouts entryRetTy
  bodySym <- emitHelperFn mod "__idris_body" lVoid "" [] CCC False False (\ctx, _ => do
    cr <- emitCall ctx entryCC entryRetLlvm entryName []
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

-- 2. Module Function Emission Orchestration (`emitAllST`)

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

emitModuleFn : ModCtx s -> Bool -> Nat -> FnGraph -> ST s ()
emitModuleFn mod hasMainEntry idx fg = do
  mSig <- readSTVec mod.fnSigsByIdx idx
  let fnCC           = maybe CCC (.cc) mSig
      fnGlobalRef    = maybe (llvmGlobalRef fg.fnName) (.globalRef) mSig
      retLlvm        = maybe (llvmTy mod.layouts fg.retTy) (.retTy) mSig
      (noFree, noSy) = if mod.opts.emitNvptxIr then (False, False) else fnIsNoFree fg
      mustProg       = not mod.opts.emitNvptxIr && fnIsMustProgress fg
      retAttrs       = retAttrsForTy mod.layouts fg.retTy
      baseAttrs      = targetFnAttrs mod.opts False False
      fullAttrs      = fmtAttrs
                         [ if baseAttrs == "" then Nothing else Just baseAttrs
                         , if noFree then Just "nofree" else Nothing
                         , if noFree && noSy then Just "nosync" else Nothing
                         , if mustProg then Just "mustprogress" else Nothing
                         ]
  mGrp <- internAttrGroup mod fullAttrs
  let lnk  = if hasMainEntry then "internal " else ""
      dso  = if mod.opts.emitNvptxIr then "" else "dso_local "
      ra   = if retAttrs == "" then "" else retAttrs ++ " "
      ps   = formatParamList mod.layouts noFree 0 fg.params
      ga   = maybe "" (\g => " #" ++ show g) mGrp
      hdr  = "define " ++ lnk ++ dso ++ showCC fnCC ++ ra ++ showLlvmTy retLlvm
             ++ " " ++ fnGlobalRef ++ "(" ++ ps ++ ")" ++ ga ++ " {"
  withEmittedFnBuf mod hdr (\ctx => emitFunctionBody ctx fg fnCC retLlvm)
  whenST (mod.opts.emitNvptxIr && isKernelFn fg) $ do
    _ <- pushSTVec mod.nvptxKernels fg.fnName
    pure ()

public export
emitAllST : ModCtx s -> ST s ()
emitAllST mod = do
  let mEntry  = if mod.opts.emitNvptxIr then Nothing else findEntryFn mod.uir.entryName mod.uir.fns
      hasMain = case mEntry of
                  Just ef => isNil ef.params
                  Nothing => False
  -- Pre-generate all O(1)-stack sum release & mutually-recursive SCC step helpers.
  emitAllSumReleaseHelpers mod
  idxRef <- newSTRef (the Nat 0)
  forEachST mod.uir.fns (\fg => do
    err <- hasError mod
    unlessST err $ do
      i <- readSTRef idxRef
      writeSTRef idxRef (S i)
      emitModuleFn mod hasMain i fg)
  err <- hasError mod
  unlessST err $
    whenJustST mEntry (\ef =>
      whenST hasMain $ do
        let entryCC = maybe CCC (.cc) (smLookup ef.fnName mod.fnSigByName)
        emitRuntimeEntry mod ef.fnName entryCC ef.retTy)

-- 3. Canonical Linear-Time LLVM 24 `.ll` Module Rendering (`fastConcat`)

resolveTripleAndDL : LlvmEmitOptions -> (String, String)
resolveTripleAndDL opts =
  if opts.emitNvptxIr
    then ("nvptx64-nvidia-cuda", nvptx64DataLayout)
    else (opts.target.hw.triple, opts.target.dataLayout)

public export
renderModuleST : ModCtx s -> ST s String
renderModuleST mod = do
  let (triple, dl) = resolveTripleAndDL mod.opts
      srcName      = if mod.opts.programName == "" then "idris_module" else mod.opts.programName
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
  unlessST mod.opts.emitNvptxIr $ do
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

||| Top-level pure-Idris LLVM 24 IR emitter entry point covering all 45 UOps.
public export
emitLlvmModule : UIRModule -> LayoutTable -> LlvmEmitOptions -> Either String String
emitLlvmModule mod tbl opts = runST (\s => do
  ctx <- newModCtx {s} mod tbl opts
  emitAllST ctx
  mErr <- readSTRef ctx.errRef
  case mErr of
    Just err => pure (Left err)
    Nothing  => do
      ir <- renderModuleST ctx
      pure (Right ir))
