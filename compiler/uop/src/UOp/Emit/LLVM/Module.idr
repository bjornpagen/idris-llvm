-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module-level LLVM 24 orchestration: `tailcc` fixpoint analysis, `nofree` /
||| `nosync` / `mustprogress` inference, sound `noalias` gating, sum release
||| helper pre-generation, NVPTX kernel annotations, runtime entry trampoline
||| (`__idris_body`, `__idris_release_cells`, `@__idris_program`, `@main`), and
||| canonical LLVM 24 `.ll` module rendering.
module UOp.Emit.LLVM.Module

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Emit.Analysis
import UOp.Emit.Driver
import UOp.Emit.LLVM.Control
import UOp.Emit.LLVM.EmitIR
import UOp.Emit.LLVM.MemoStr
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Rangeify
import UOp.Pass.TailLoop
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

-- 1. Whole-Module Calling Convention & Attribute Analyses

||| Returns `(noFree, noSync)` matching `core/Emit/LLVM/Constants.cpp::fnIsNoFree`.
public export
fnIsNoFree : FnGraph -> (Bool, Bool)
fnIsNoFree fg = foldl step (True, True) fg.nodes
  where
    step : (Bool, Bool) -> UOpNode -> (Bool, Bool)
    step (False, _) _ = (False, False)
    step (True, ns) nd =
      case nd.op of
        OpDrop      => (False, False)
        OpReset     => (False, False)
        OpReuse     => (False, False)
        OpCall      => (False, False)
        OpTailCall  => (False, False)
        OpMemoForce => (False, False)
        OpWait      => (False, False)
        OpApply     => (False, False)
        OpBarrier   => (True, False)
        OpExtCall   =>
          case nd.arg of
            ArgExtSym sid nm =>
              case resolveBuiltinSym sid nm of
                Nothing => (False, False)
                Just bs =>
                  let s = builtinExtSym bs
                  in if s.mem == MemWrite then (False, False)
                     else if s.effects /= pureEff then (True, False)
                     else (True, ns)
            _ => (False, False)
        _ => (True, ns)

||| True iff `fg` is provably free of non-terminating loops, calls, memo forces,
||| waits, or diverging/waiting extcalls (soundly licenses LLVM `mustprogress`).
public export
fnIsMustProgress : FnGraph -> Bool
fnIsMustProgress fg = all nodeTerminates fg.nodes
  where
    nodeTerminates : UOpNode -> Bool
    nodeTerminates nd =
      case nd.op of
        OpLoop      => False
        OpCall      => False
        OpTailCall  => False
        OpMemoForce => False
        OpWait      => False
        OpApply     => False
        OpExtCall   =>
          case nd.arg of
            ArgExtSym sid nm =>
              case resolveBuiltinSym sid nm of
                Nothing => False
                Just bs =>
                  let eff = (builtinExtSym bs).effects
                  in not (eff.diverge || eff.wait)
            _ => False
        _ => True

isKernelFn : FnGraph -> Bool
isKernelFn fg = any (\nd => hasFlag nd.flags nfGpuKernel) fg.nodes

||| Exact fuel-free fixpoint over `mod.fns` computing which functions use `tailcc`
||| so every eligible `OpTailCall` with `nfMustTail` and matching `retTy` lowers
||| to `musttail call tailcc`.
public export
computeTailCallConventions : UIRModule -> LlvmEmitOptions -> (NatMap Bool, StrMap Bool)
computeTailCallConventions mod opts =
  if opts.emitNvptxIr then (nmEmpty, smEmpty)
  else
    let indexed  = zipIdx 0 mod.fns
        nameIdx  = smFromList (map (\(i, f) => (f.fnName, i)) indexed)
        retByIdx = nmFromList (map (\(i, f) => (i, f.retTy)) indexed)
        flags    = fixpoint mod.fns indexed nameIdx retByIdx nmEmpty
        byName   = smFromList (map (\(i, f) => (f.fnName, fromMaybe False (nmLookup i flags))) indexed)
    in (flags, byName)
  where
    zipIdx : Nat -> List a -> List (Nat, a)
    zipIdx _ []        = []
    zipIdx i (x :: xs) = (i, x) :: zipIdx (S i) xs

    stepFn : StrMap Nat -> NatMap Ty -> (NatMap Bool, Bool) -> (Nat, FnGraph) -> (NatMap Bool, Bool)
    stepFn nameIdx retByIdx acc (i, fg) = foldl (stepNode i fg.retTy) acc fg.nodes
      where
        markBoth : Nat -> Nat -> (NatMap Bool, Bool) -> (NatMap Bool, Bool)
        markBoth a b (m, chg) =
          let ca  = not (fromMaybe False (nmLookup a m))
              m1  = if ca then nmInsert a True m else m
              cb  = not (fromMaybe False (nmLookup b m1))
              m2  = if cb then nmInsert b True m1 else m1
          in (m2, chg || ca || cb)

        stepNode : Nat -> Ty -> (NatMap Bool, Bool) -> UOpNode -> (NatMap Bool, Bool)
        stepNode callerIdx callerRet st nd =
          if nd.op /= OpTailCall || not (hasFlag nd.flags nfMustTail) then st
          else case nd.arg of
            ArgCall _ nm =>
              case smLookup nm nameIdx of
                Nothing => st
                Just calleeIdx =>
                  if nmLookup calleeIdx retByIdx == Just callerRet
                    then markBoth callerIdx calleeIdx st
                    else st
            _ => st

    fixpoint : List FnGraph -> List (Nat, FnGraph) -> StrMap Nat -> NatMap Ty -> NatMap Bool -> NatMap Bool
    fixpoint [] _ _ _ m = m
    fixpoint (_ :: rest) indexed nameIdx retByIdx m =
      let (m', changed) = foldl (stepFn nameIdx retByIdx) (m, False) indexed
      in if changed then fixpoint rest indexed nameIdx retByIdx m' else m'

-- 2. Runtime Entry Trampoline (`__idris_body`, `__idris_release_cells`, `@main`)

emitRuntimeEntry : OpsCallbacks -> String -> Bool -> Ty -> EmitM ()
emitRuntimeEntry ops entryName entryTailCC entryRetTy = do
  st <- getState
  let entryRetLlvm = lowerTy st.layouts entryRetTy
      entryCC      = if entryTailCC then "tailcc" else ""
  bodySym <- emitHelperFn "__idris_body" LLVoid [] False False $ do
    cr <- emitCallWith "" entryCC entryRetLlvm (llvmGlobalName entryName) []
    when (isManagedTy entryRetTy) (ops.emitDropOfTy cr entryRetTy DropFull)
    emitRetVoid
  progDef <-
    if st.opts.checkedRuntime
      then do
        relSym <- emitHelperFn "__idris_release_cells" LLVoid [] False False $ do
          stCur <- getState
          -- `cafGlobals` is stored in reverse insertion order (exact LIFO drop order).
          traverse_ (\(cafSym, dropSym) => ignore (emitCall LLVoid dropSym [valGlobalPtr cafSym]))
                    stCur.cafGlobals
          emitClearLiveMemos
          emitRetVoid
        pure ("@__idris_program = private constant { ptr, i64, ptr } { ptr " ++ bodySym
              ++ ", i64 0, ptr " ++ relSym ++ " }, align 8")
      else
        pure ("@__idris_program = private constant { ptr, i64 } { ptr " ++ bodySym
              ++ ", i64 0 }, align 8")
  addGlobalDef progDef
  -- External `main(i32 %argc, ptr %argv)` calling `idris_rt_start[_checked]`
  let startName = if st.opts.checkedRuntime then "idris_rt_start_checked" else "idris_rt_start"
      mainHdr   = MkFnHeader "" (not st.opts.emitNvptxIr) "" [] llI32 "main"
                    [(llI32, [], "%argc"), (LLPtr, [], "%argv")]
                    (targetFnAttrs st.opts)
      entryBlk  = emptyBlock "entry"
      fb0       = MkFnBuild mainHdr (smInsert "entry" entryBlk smEmpty) ["entry"] "entry" 0 0
  st1 <- getState
  putState ({ activeFn := Just fb0 } st1)
  startSym <- declRtSimple startName LLVoid [LLPtr, llI32, LLPtr] Nothing True False False
  ignore (emitCall LLVoid startSym [valGlobalPtr "@__idris_program", MkLlvmVal llI32 "%argc", MkLlvmVal LLPtr "%argv"])
  emitUnreachable
  st2 <- getState
  case st2.activeFn of
    Nothing => emitFail "internal: main builder lost"
    Just fb =>
      putState ({ definedFns := renderFnBuild fb :: st2.definedFns, activeFn := Nothing } st2)

-- 3. Module Emission Orchestration (`emitAll`)

findEntryFn : String -> List FnGraph -> Maybe FnGraph
findEntryFn "" _  = Nothing
findEntryFn _  [] = Nothing
findEntryFn nm (f :: fs) = if f.fnName == nm then Just f else findEntryFn nm fs

buildParamHeaders : LayoutTable -> Bool -> Nat -> List (Ty, OwnershipMode) ->
                    List (LlvmTy, List String, String)
buildParamHeaders _ _ _ [] = []
buildParamHeaders tbl noFree i ((t, mode) :: ps) =
  let lt    = lowerTy tbl t
      attrs = tyAttrSuffix tbl lt t (noFree && mode == Unique)
  in (lt, attrs, "%arg" ++ show i) :: buildParamHeaders tbl noFree (S i) ps

emitModuleFn : OpsCallbacks -> Bool -> Nat -> FnGraph -> EmitM ()
emitModuleFn ops hasMainEntry idx fg = do
  st <- getState
  let useTail        = fromMaybe False (nmLookup idx st.usesTailCC)
      (noFree, noSy) = if st.opts.emitNvptxIr then (False, False) else fnIsNoFree fg
      mustProg       = not st.opts.emitNvptxIr && fnIsMustProgress fg
      retLlvm        = lowerTy st.layouts fg.retTy
      retAttrs       = tyAttrSuffix st.layouts retLlvm fg.retTy False
      paramsHdr      = buildParamHeaders st.layouts noFree 0 fg.params
      fnAttrs        = targetFnAttrs st.opts
                    ++ (if noFree then ["nofree"] else [])
                    ++ (if noFree && noSy then ["nosync"] else [])
                    ++ (if mustProg then ["mustprogress"] else [])
      linkage        = if hasMainEntry then "internal" else ""
      cc             = if useTail then "tailcc" else ""
      hdr            = MkFnHeader linkage (not st.opts.emitNvptxIr) cc retAttrs retLlvm fg.fnName paramsHdr fnAttrs
      fb0            = MkFnBuild hdr (smInsert "entry" (emptyBlock "entry") smEmpty) ["entry"] "entry" 0 0
  putState ({ activeFn := Just fb0 } st)
  emitFunctionBody ops fg useTail retLlvm
  st1 <- getState
  case st1.activeFn of
    Nothing => emitFail ("internal: lost builder for function " ++ fg.fnName)
    Just fb => do
      let rendered = renderFnBuild fb
          nvvm'    = if st1.opts.emitNvptxIr && isKernelFn fg
                       then fg.fnName :: st1.nvvmKernels
                       else st1.nvvmKernels
      putState ({ definedFns := rendered :: st1.definedFns
                , nvvmKernels := nvvm'
                , activeFn := Nothing } st1)

emitAllFns : OpsCallbacks -> Bool -> Nat -> List FnGraph -> EmitM ()
emitAllFns _ _ _ [] = pure ()
emitAllFns ops hasMain idx (f :: fs) = do
  emitModuleFn ops hasMain idx f
  emitAllFns ops hasMain (S idx) fs

public export
emitAll : OpsCallbacks -> EmitM ()
emitAll ops = do
  st0 <- getState
  let (tailByIdx, tailByName) = computeTailCallConventions st0.uir st0.opts
      retByName = smFromList (map (\f => (f.fnName, lowerTy st0.layouts f.retTy)) st0.uir.fns)
      nameByIdx = nmFromIndexed 0 (map (.fnName) st0.uir.fns)
      mEntry    = if st0.opts.emitNvptxIr then Nothing else findEntryFn st0.uir.entryName st0.uir.fns
      hasMain   = case mEntry of
                    Just ef => isNil ef.params
                    Nothing => False
  putState ({ usesTailCC := tailByIdx
            , fnTailCCByName := tailByName
            , fnRetTyByName := retByName
            , fnNameByIdx := nameByIdx } st0)
  -- Pre-generate sum release helpers when not targeting NVPTX.
  when (not st0.opts.emitNvptxIr) $
    traverse_ (\s => when (ops.sumNeedsReleaseHelper s) (ignore (ops.ensureSumReleaseHelper s)))
              st0.layouts.sums
  emitAllFns ops hasMain 0 st0.uir.fns
  case mEntry of
    Just ef =>
      when hasMain $ do
        let entryTail = fromMaybe False (smLookup ef.fnName tailByName)
        emitRuntimeEntry ops ef.fnName entryTail ef.retTy
    Nothing => pure ()

-- 4. Canonical LLVM 24 `.ll` Module Rendering

resolveTripleAndDL : LlvmEmitOptions -> (String, String)
resolveTripleAndDL opts =
  if opts.emitNvptxIr
    then ("nvptx64-nvidia-cuda", nvptx64DataLayout)
    else (opts.target.hw.triple, opts.target.dataLayout)

renderNamedModuleMeta : ModuleState -> (List String, List (Nat, String))
renderNamedModuleMeta st =
  let (flagLines, nextId1, flagDefs) : (List String, Nat, List (Nat, String)) =
        if st.opts.emitNvptxIr then ([], st.metaNext, [])
        else
          let picId = st.metaNext
              pieId = S picId
          in ( ["!llvm.module.flags = !{!" ++ show picId ++ ", !" ++ show pieId ++ "}"]
             , S pieId
             , [ (picId, "!{i32 8, !\"PIC Level\", i32 2}")
               , (pieId, "!{i32 7, !\"PIE Level\", i32 2}") ] )
      (nvLines, nvDefs) : (List String, List (Nat, String)) =
        case reverse st.nvvmKernels of
          [] => ([], [])
          ks =>
            let indexed = assignMeta nextId1 ks
                refs    = joinBy ", " (map (\(mid, _) => "!" ++ show mid) indexed)
                defs    = map (\(mid, fnNm) =>
                                 (mid, "!{ptr " ++ llvmGlobalName fnNm ++ ", !\"kernel\", i32 1}"))
                              indexed
            in (["!nvvm.annotations = !{" ++ refs ++ "}"], defs)
  in (flagLines ++ nvLines, reverse st.metaNodes ++ flagDefs ++ nvDefs)
  where
    assignMeta : Nat -> List String -> List (Nat, String)
    assignMeta _ []        = []
    assignMeta i (x :: xs) = (i, x) :: assignMeta (S i) xs

public export
renderModule : ModuleState -> String
renderModule st =
  let (triple, dl)     = resolveTripleAndDL st.opts
      srcName          = if st.opts.programName == "" then "idris_module" else st.opts.programName
      headerBlock      = unlines
                           [ "source_filename = \"" ++ escapeLlvmString srcName ++ "\""
                           , "target datalayout = \"" ++ dl ++ "\""
                           , "target triple = \"" ++ triple ++ "\""
                           ]
      globBlock        = case reverse st.globals of
                           [] => ""
                           gs => "\n" ++ unlines gs
      declLines        = mapMaybe (\k => smLookup k st.decls) (reverse st.declOrder)
      declBlock        = case declLines of
                           [] => ""
                           ds => "\n" ++ unlines ds
      helperBlock      = case reverse st.helperFns of
                           [] => ""
                           hs => "\n" ++ joinBy "\n" hs
      fnBlock          = case reverse st.definedFns of
                           [] => ""
                           fs => "\n" ++ joinBy "\n" fs
      (namedMd, allMd) = renderNamedModuleMeta st
      namedBlock       = case namedMd of
                           [] => ""
                           ns => "\n" ++ unlines ns
      mdDefsBlock      = case allMd of
                           [] => ""
                           ms => "\n" ++ unlines (map (\(mid, rhs) => "!" ++ show mid ++ " = " ++ rhs) ms)
  in headerBlock ++ globBlock ++ declBlock ++ helperBlock ++ fnBlock ++ namedBlock ++ mdDefsBlock

||| Emit a complete canonical LLVM 24 `.ll` module string along with final `ModuleState`.
public export
emitLlvmModuleWithState : OpsCallbacks -> UIRModule -> LayoutTable -> LlvmEmitOptions ->
                          Either String (String, ModuleState)
emitLlvmModuleWithState ops mod tbl opts =
  case (emitAll ops).runEmit (initModuleState mod tbl opts) of
    Left err      => Left err
    Right ((), s) => Right (renderModule s, s)

||| Top-level pure-Idris LLVM 24 IR emitter entry point.
public export
emitLlvmModule : OpsCallbacks -> UIRModule -> LayoutTable -> LlvmEmitOptions -> Either String String
emitLlvmModule ops mod tbl opts = map fst (emitLlvmModuleWithState ops mod tbl opts)
