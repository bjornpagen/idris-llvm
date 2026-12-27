-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module-level LLVM 24 orchestration in flat `Linear.ST`: single- and
||| multi-CGU emission, `tailcc`/attribute inference, sum release helpers,
||| runtime entry trampoline, and consuming ordered emission.
module UOp.Emit.LLVM.Module

import Data.List.Elem
import Data.Maybe
import Data.String
import Linear.ST
import UOp.Arena
import UOp.TargetProofs
import UOp.Pass.Pipeline
import Front
import UOp.Emit.Error
import UOp.Emit.Wasm
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.Drop
import UOp.Emit.LLVM.Control
import UOp.Emit.LLVM.Contraction
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Shard
import UOp.ExtSym
import UOp.Op
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Emit.Stack
import UOp.Schedule.Contraction
import UOp.Schedule.Physical
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

||| Array clients lend raw storage and a fresh output. Managed Idris
||| functions keep their own calling convention and ownership lowering.
export
emitArrayModule : VerifiedKernel -> List LaunchArg -> Either KernelError String
emitArrayModule kernel args = do
  body <- emitCpuContraction kernel args
  pure ("target triple = \"" ++ targetTriple (hwTargetId (kernelTarget kernel)) ++ "\"\n\n" ++ body)

-- 1. Runtime Entry Trampoline (`__idris_body`, `__idris_release_cells`, `@main`)

emitRuntimeEntry : ModCtx s -> String -> CallConv -> Ty -> ST s ()
emitRuntimeEntry mod entryName entryCC entryRetTy = do
  bodySym <- emitHelperFn mod bodyName lVoid "" [] CCC OptHot False (\ctx, _ => do
    cr <- emitCall ctx entryCC (llvmTy mod.layouts entryRetTy) entryName []
    whenST (isManagedTy entryRetTy) (emitDropOfTy ctx cr entryRetTy DropFull)
    emitRetVoid ctx)
  (rtTy, rtExtra) <- ifST mod.opts.checkedRuntime
    (do relSym <- emitHelperFn mod "__idris_release_cells" lVoid "" [] CCC OptColdSize False (\ctx, _ => do
          -- Each CAF owns its current payload, never its static header.
          (_, roots) <- readSTRef mod.cafGlobals
          emitReleaseCafRoots ctx roots
          emitRetVoid ctx)
        pure (", ptr", ", ptr " ++ llvmGlobalRef relSym))
    (pure ("", ""))
  addGlobal mod ("@__idris_program = private constant { ptr, i64" ++ rtTy
                 ++ " } { ptr " ++ llvmGlobalRef bodySym ++ ", i64 0" ++ rtExtra ++ " }, align 8")
  -- External `main(i32 %argc, ptr %argv)` calling `idris_rt_start[_checked]`
  define <- defineFn mod OptHot False []
  (dbgHdr, dbgLoc) <- attachFnDebug mod "main" "main" Nothing
  let hdr = "\n" ++ define ("dso_local "
            ++ "i32 @main(i32 %argc, ptr %argv)") dbgHdr
  withEmittedFnBuf mod hdr dbgLoc (\ctx => do
    startSym <- declRt mod (if mod.opts.checkedRuntime then "idris_rt_start_checked" else "idris_rt_start")
                  lVoid [lPtr, lI32, lPtr] EffDefault True False False
    _ <- emitCall ctx CCC lVoid startSym
           [mkConst lPtr "@__idris_program", mkReg lI32 "%argc", mkReg lPtr "%argv"]
    emitUnreachable ctx)

-- 2. Module & Sharded CGU Function Emission Orchestration

-- Keep each definition together with the exact ABI selected for its body.
-- A missing signature cannot be replaced with the C calling convention.
emitCrossCguFnDecl : ModCtx s -> FnId -> ST s ()
emitCrossCguFnDecl mod fn = do
  let Just sig = factAt mod.fnSigs fn
    | Nothing => recordError mod (ErrMissingFunction fn)
  let fg      = sig.graph
      fnAttrs = fmtAttrs ((True, "nounwind") :: localFnAttrs fg)
      pSpecs  = map (\(t, _) => (llvmTy mod.layouts t, valueAttrs mod.layouts t)) fg.params
  ignore $ declareHiddenExtern mod
    (MkExternDecl fg.fnName (valueAttrs mod.layouts fg.retTy) fnAttrs sig.retTy pSpecs True sig.cc)

data EntryMode = LibraryOrKernel | ExecutableEntry FnEmitSig

resolveEntry : ModCtx s -> Either AdmitError EntryMode
resolveEntry mod =
  if mod.shardRole == ShardMultiLeaf || hwBackend mod.opts.target.hw == BackendWasm64
    then Right LibraryOrKernel
    else ExecutableEntry <$> imageEntry ProgramImage mod.uir.entry (.graph) (factAt mod.fnSigs mod.uir.entry)

emitShardST : ModCtx s -> Bool -> ST s ()
emitShardST mod hasSharedPop = do
  Right entryMode <- pure (resolveEntry mod) | Left err => recordRefusal mod err
  let shard = mod.shard
  emitSumReleases mod hasSharedPop shard.releases
  forEachST shard.externCallees (emitCrossCguFnDecl mod)
  emitAssignedFunctions mod
  unlessST !(hasError mod) $ case entryMode of
    LibraryOrKernel => pure ()
    ExecutableEntry ef => emitRuntimeEntry mod ef.graph.fnName ef.cc ef.graph.retTy

-- Drain each module section in canonical byte order via `popSTVec`, releasing
-- every `ModCtx` vector slot without intermediate `chunks` or section copies.

planBaseSrc : LlvmEmitOptions -> String
planBaseSrc opts = if opts.programName == "" then "idris_module" else opts.programName

drainPrefixed : STVec s String -> (Nat -> String -> List String -> List String) -> List String -> ST s (List String)
drainPrefixed vec step tail =
  ifST (!(lenSTVec vec) == 0) (pure tail) (map ("\n" ::) (drainBackST vec (\k, x => pure . step k x) tail))

drainModuleWithNameST : ModCtx s -> String -> ST s (List String)
drainModuleWithNameST mod srcName = do
  baseMdLen <- lenSTVec mod.mdList
  let pie = S baseMdLen
      picPie = [(baseMdLen, "!{i32 8, !\"PIC Level\", i32 2}"), (pie, "!{i32 7, !\"PIE Level\", i32 2}")]
      (flagNamed, flagExtra) : (List String, List (Nat, String)) =
        if hwBackend mod.opts.target.hw == BackendWasm64
          then ([], [])
          else case mod.debugCtx of
            Nothing => (["!llvm.module.flags = !{!" ++ show baseMdLen ++ ", !" ++ show pie ++ "}"], picPie)
            Just d =>
              (
                [ "!llvm.dbg.cu = !{!" ++ show d.cuId ++ "}"
                , "!llvm.module.flags = !{!" ++ show baseMdLen ++ ", !" ++ show pie ++ ", !" ++ show (S pie) ++ ", !" ++ show (S (S pie)) ++ "}" ]
              , picPie ++ [(S pie, "!{i32 7, !\"Dwarf Version\", i32 4}"), (S (S pie), "!{i32 2, !\"Debug Info Version\", i32 3}")])
      fmtMd = \mid, rhs => "!" ++ show mid ++ " = " ++ rhs ++ "\n"
  sec8 <- ifST (baseMdLen == 0 && isNil flagExtra) (pure [])
            (map ("\n" ::) (drainBackST mod.mdList (\mid, rhs, acc => pure (fmtMd mid rhs :: acc)) (map (uncurry fmtMd) flagExtra)))
  let sec7 = case flagNamed of [] => sec8; ns => "\n" :: fastUnlines ns :: sec8
  sec6 <- drainPrefixed mod.attrGroupList (\gid, txt, acc => ("attributes #" ++ show gid ++ " = { " ++ txt ++ " }\n") :: acc) sec7
  sec5 <- drainBackST mod.emittedFns (\_, body, acc => pure (body :: acc)) sec6
  sec4 <- drainBackST mod.helperFns (\_, body, acc => pure ("\n" :: body :: acc)) sec5
  sec3 <- drainPrefixed mod.externDecls (\_, line, acc => line :: "\n" :: acc) sec4
  sec2 <- drainPrefixed mod.globals (\_, line, acc => line :: "\n" :: acc) sec3
  let tid = mod.opts.target.targetId
  pure (fastUnlines [ "source_filename = \"" ++ escapeLlvmString srcName ++ "\""
                    , "target datalayout = \"" ++ targetDataLayout tid ++ "\""
                    , "target triple = \"" ++ targetTriple tid ++ "\"" ] :: sec2)


render : (kind : ImageKind) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
         (work : Distribution opts image) -> PlanIndex work -> (shard : CguShard) ->
         (0 assigned : Elem shard (codeUnits (partitionPlan work))) -> ST s (Either CompileError (List String))
render kind opts image work idx shard assigned = do
  ctx <- ctxFromPlanIndex kind opts image work idx shard assigned
  right <- case ctx.product of
    ProgramImage => pure (Right (pure ()))
    LibraryImage _ => prepareLibrary ctx
  Right finish <- pure right | Left e => pure (Left e)
  emitShardST ctx (planSharedPop idx)
  Nothing <- readSTRef ctx.errRef | Just err => pure (Left (BrokenGraph err))
  finish
  Nothing <- readSTRef ctx.errRef | Just err => pure (Left (BrokenGraph err))
  let name = case shard.role of
        ShardSingle => planBaseSrc opts
        _ => planBaseSrc opts ++ ".cgu" ++ show shard.shardIdx
  Right <$> drainModuleWithNameST ctx name

-- Keep the traversal linear. Membership is carried at quantity zero.
export
consumeLlvmShards : (kind : ImageKind) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
                    Distribution opts image -> (CguShard -> List String -> Build ()) -> Build ()
consumeLlvmShards kind opts image work sink =
  go (buildPlanIndex opts image work) (codeUnits (partitionPlan work)) (\p => p)
  where
    go : PlanIndex work -> (rest : List CguShard) ->
         (0 assigned : {0 sh : CguShard} -> Elem sh rest -> Elem sh (codeUnits (partitionPlan work))) -> Build ()
    go _ [] _ = pure ()
    go idx (sh :: rest) assigned = do
      ir <- liftEither (runST (\s => render {s} kind opts image work idx sh (assigned Here)))
      sink sh ir
      go idx rest (\p => assigned (There p))
