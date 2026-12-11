-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module-level LLVM 24 orchestration: `tailcc` fixpoint analysis, `nofree` /
||| `nosync` / `mustprogress` inference, sound `noalias` gating, sum release
||| & SCC step helper generation, NVPTX kernel annotations, runtime entry
||| trampoline (`__idris_body`, `__idris_release_cells`, `@__idris_program`,
||| `@main`), and canonical LLVM 24 `.ll` module rendering.
module UOp.Emit.LLVM.Module

import Data.Bits
import Data.List
import Data.Maybe
import Data.SnocList
import Data.String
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
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

-- 1. Runtime Entry Trampoline (`__idris_body`, `__idris_release_cells`, `@main`)

emitRuntimeEntry : String -> CallConv -> Ty -> EmitM ()
emitRuntimeEntry entryName entryCC entryRetTy = do
  st <- getState
  let entryRetLlvm = llvmTy st.layouts entryRetTy
  bodySym <- emitHelperFn "__idris_body" lVoid "" [] CCC False False (\_ => do
    cr <- emitCall entryCC entryRetLlvm entryName []
    if isManagedTy entryRetTy then emitDropOfTy cr entryRetTy DropFull else pure ()
    emitRetVoid)
  progDef <-
    if st.opts.checkedRuntime
      then do
        relSym <- emitHelperFn "__idris_release_cells" lVoid "" [] CCC False False (\_ => do
          stCur <- getState
          -- Drop CAFs in exact reverse insertion order (LIFO).
          forEachM (reverse (stCur.cafGlobals <>> [])) (\(cafNm, dropNm) => do
            _ <- emitCall CCC lVoid dropNm [mkConst lPtr (llvmGlobalRef cafNm)]
            pure ())
          emitClearLiveMemos
          emitRetVoid)
        pure ("@__idris_program = private constant { ptr, i64, ptr } { ptr " ++ llvmGlobalRef bodySym
              ++ ", i64 0, ptr " ++ llvmGlobalRef relSym ++ " }, align 8")
      else
        pure ("@__idris_program = private constant { ptr, i64 } { ptr " ++ llvmGlobalRef bodySym
              ++ ", i64 0 }, align 8")
  addGlobal progDef
  -- External `main(i32 %argc, ptr %argv)` calling `idris_rt_start[_checked]`
  let startName = if st.opts.checkedRuntime then "idris_rt_start_checked" else "idris_rt_start"
  mGrp <- internAttrGroup (targetFnAttrs st.opts False False)
  let dso = if st.opts.emitNvptxIr then "" else "dso_local "
      hdr = "define " ++ dso ++ "i32 @main(i32 %argc, ptr %argv)"
            ++ maybe "" (\g => " #" ++ show g) mGrp ++ " {"
  prev <- beginFn hdr
  startSym <- declRt startName lVoid [lPtr, lI32, lPtr] EffDefault True False False
  _ <- emitCall CCC lVoid startSym
         [mkConst lPtr "@__idris_program", mkReg lI32 "%argc", mkReg lPtr "%argv"]
  emitUnreachable
  finishFn prev

-- 2. Module Function Emission Orchestration (`emitAll`)

findEntryFn : String -> List FnGraph -> Maybe FnGraph
findEntryFn "" _  = Nothing
findEntryFn _  [] = Nothing
findEntryFn nm (f :: fs) = if f.fnName == nm then Just f else findEntryFn nm fs

formatParamList : LayoutTable -> Bool -> Nat -> List (Ty, OwnershipMode) -> String
formatParamList tbl noFree i ps = joinBy ", " (go i ps)
  where
    go : Nat -> List (Ty, OwnershipMode) -> List String
    go _ [] = []
    go k ((t, mode) :: rest) =
      let lt    = llvmTy tbl t
          attrs = paramAttrsForTy tbl t (noFree && mode == Unique)
          seg   = showLlvmTy lt ++ (if attrs == "" then " " else " " ++ attrs ++ " ") ++ "%arg" ++ show k
      in seg :: go (S k) rest

emitModuleFn : Bool -> Nat -> FnGraph -> EmitM ()
emitModuleFn hasMainEntry idx fg = do
  st <- getState
  let fnCC           = if nsMember idx st.usesTailCC then CCTail else CCC
      (noFree, noSy) = if st.opts.emitNvptxIr then (False, False) else fnIsNoFree fg
      mustProg       = not st.opts.emitNvptxIr && fnIsMustProgress fg
      retLlvm        = llvmTy st.layouts fg.retTy
      retAttrs       = retAttrsForTy st.layouts fg.retTy
      baseAttrs      = targetFnAttrs st.opts False False
      fullAttrs      = fmtAttrs
                         [ if baseAttrs == "" then Nothing else Just baseAttrs
                         , if noFree then Just "nofree" else Nothing
                         , if noFree && noSy then Just "nosync" else Nothing
                         , if mustProg then Just "mustprogress" else Nothing
                         ]
  mGrp <- internAttrGroup fullAttrs
  let lnk  = if hasMainEntry then "internal " else ""
      dso  = if st.opts.emitNvptxIr then "" else "dso_local "
      ra   = if retAttrs == "" then "" else retAttrs ++ " "
      ps   = formatParamList st.layouts noFree 0 fg.params
      ga   = maybe "" (\g => " #" ++ show g) mGrp
      hdr  = "define " ++ lnk ++ dso ++ showCC fnCC ++ ra ++ showLlvmTy retLlvm
             ++ " " ++ llvmGlobalRef fg.fnName ++ "(" ++ ps ++ ")" ++ ga ++ " {"
  prev <- beginFn hdr
  emitFunctionBody fg fnCC retLlvm
  finishFn prev
  st1 <- getState
  if st1.opts.emitNvptxIr && isKernelFn fg
    then modifyState (\s => { nvptxKernels := s.nvptxKernels :< fg.fnName } s)
    else pure ()

emitAllFns : Bool -> Nat -> List FnGraph -> EmitM ()
emitAllFns _ _ [] = pure ()
emitAllFns hasMain idx (f :: fs) = do
  emitModuleFn hasMain idx f
  emitAllFns hasMain (S idx) fs

public export
emitAll : EmitM ()
emitAll = do
  st0 <- getState
  let (tailSet, tailByName) = computeTailCallConventions st0.uir st0.opts
      retByName = smFromList (map (\f => (f.fnName, llvmTy st0.layouts f.retTy)) st0.uir.fns)
      nameByIdx = nmFromIndexed 0 (map (.fnName) st0.uir.fns)
      mEntry    = if st0.opts.emitNvptxIr then Nothing else findEntryFn st0.uir.entryName st0.uir.fns
      hasMain   = case mEntry of
                    Just ef => isNil ef.params
                    Nothing => False
  putState ({ usesTailCC := tailSet
            , fnCCByName := tailByName
            , fnRetTyByName := retByName
            , fnNameByIdx := nameByIdx } st0)
  -- Pre-generate all O(1)-stack sum release & mutually-recursive SCC step helpers.
  emitAllSumReleaseHelpers
  emitAllFns hasMain 0 st0.uir.fns
  case mEntry of
    Just ef =>
      if hasMain
        then do
          let entryCC = fromMaybe CCC (smLookup ef.fnName tailByName)
          emitRuntimeEntry ef.fnName entryCC ef.retTy
        else pure ()
    Nothing => pure ()

-- 3. Canonical LLVM 24 `.ll` Module Rendering

resolveTripleAndDL : LlvmEmitOptions -> (String, String)
resolveTripleAndDL opts =
  if opts.emitNvptxIr
    then ("nvptx64-nvidia-cuda", nvptx64DataLayout)
    else (opts.target.hw.triple, opts.target.dataLayout)

renderNamedModuleMeta : LlvmEmitState -> (List String, List (Nat, String))
renderNamedModuleMeta st =
  let (flagLines, nextId1, flagDefs) : (List String, Nat, List (Nat, String)) =
        if st.opts.emitNvptxIr then ([], st.nextMd, [])
        else
          let picId = st.nextMd
              pieId = S picId
          in ( ["!llvm.module.flags = !{!" ++ show picId ++ ", !" ++ show pieId ++ "}"]
             , S pieId
             , [ (picId, "!{i32 8, !\"PIC Level\", i32 2}")
               , (pieId, "!{i32 7, !\"PIE Level\", i32 2}") ] )
      (nvLines, nvDefs) : (List String, List (Nat, String)) =
        case st.nvptxKernels <>> [] of
          [] => ([], [])
          ks =>
            let indexed = assignMeta nextId1 ks
                refs    = joinBy ", " (map (\(mid, _) => "!" ++ show mid) indexed)
                defs    = map (\(mid, fnNm) =>
                                 (mid, "!{ptr " ++ llvmGlobalRef fnNm ++ ", !\"kernel\", i32 1}"))
                              indexed
            in (["!nvvm.annotations = !{" ++ refs ++ "}"], defs)
  in (flagLines ++ nvLines, (st.mdList <>> []) ++ flagDefs ++ nvDefs)
  where
    assignMeta : Nat -> List String -> List (Nat, String)
    assignMeta _ []        = []
    assignMeta i (x :: xs) = (i, x) :: assignMeta (S i) xs

public export
renderModule : LlvmEmitState -> String
renderModule st =
  let (triple, dl)     = resolveTripleAndDL st.opts
      srcName          = if st.opts.programName == "" then "idris_module" else st.opts.programName
      headerBlock      = unlines
                           [ "source_filename = \"" ++ escapeLlvmString srcName ++ "\""
                           , "target datalayout = \"" ++ dl ++ "\""
                           , "target triple = \"" ++ triple ++ "\""
                           ]
      globBlock        = case st.globals <>> [] of
                           [] => ""
                           gs => "\n" ++ unlines gs
      declLines        = mapMaybe (\k => map (\d => formatExternDecl (smLookup d.fnAttrs st.attrGroupMap) d)
                                             (smLookup k st.externs.byName))
                                  (st.externs.order <>> [])
      declBlock        = case declLines of
                           [] => ""
                           ds => "\n" ++ unlines ds
      helperBlock      = case st.helperFns <>> [] of
                           [] => ""
                           hs => "\n" ++ joinBy "\n" hs
      fnBlock          = case st.emittedFns <>> [] of
                           [] => ""
                           fs => "\n" ++ joinBy "\n" fs
      attrBlock        = case st.attrGroupList <>> [] of
                           [] => ""
                           as => "\n" ++ unlines (map (\(gid, txt) => "attributes #" ++ show gid ++ " = { " ++ txt ++ " }") as)
      (namedMd, allMd) = renderNamedModuleMeta st
      namedBlock       = case namedMd of
                           [] => ""
                           ns => "\n" ++ unlines ns
      mdDefsBlock      = case allMd of
                           [] => ""
                           ms => "\n" ++ unlines (map (\(mid, rhs) => "!" ++ show mid ++ " = " ++ rhs) ms)
  in headerBlock ++ globBlock ++ declBlock ++ helperBlock ++ fnBlock ++ attrBlock ++ namedBlock ++ mdDefsBlock

||| Emit a complete canonical LLVM 24 `.ll` module string along with final `LlvmEmitState`.
public export
emitLlvmModuleWithState : UIRModule -> LayoutTable -> LlvmEmitOptions ->
                          Either String (String, LlvmEmitState)
emitLlvmModuleWithState mod tbl opts =
  case runEmitM emitAll (initEmitState mod tbl opts) of
    Left err      => Left err
    Right ((), s) => Right (renderModule s, s)

||| Top-level pure-Idris LLVM 24 IR emitter entry point covering all 45 UOps.
public export
emitLlvmModule : UIRModule -> LayoutTable -> LlvmEmitOptions -> Either String String
emitLlvmModule mod tbl opts = map Builtin.fst (emitLlvmModuleWithState mod tbl opts)
