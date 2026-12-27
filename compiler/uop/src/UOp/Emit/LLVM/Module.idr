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
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Shard
import UOp.ExtSym
import UOp.Op
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Emit.Stack
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

emitRuntimeEntry : ModCtx s -> FnEmitSig -> ST s String
emitRuntimeEntry mod entry = do
  bodySym <- emitHelperFn mod bodyName lVoid "" [] CCC OptHot False (\ctx, _ => do
    cr <- emitCallRef ctx entry.cc entry.retTy entry.globalRef []
    whenST (isManagedTy entry.graph.retTy) (emitDropOfTy ctx cr entry.graph.retTy DropFull)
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
  ctx <- beginBlocks mod
  startSym <- declRt mod (if mod.opts.checkedRuntime then "idris_rt_start_checked" else "idris_rt_start")
                lVoid [lPtr, lI32, lPtr] EffDefault True False False
  _ <- emitCall ctx CCC lVoid startSym
         [mkConst lPtr "@__idris_program", mkReg lI32 "%argc", mkReg lPtr "%argv"]
  emitUnreachable ctx
  pure (fastConcat (hdr :: !(finishBlocks ctx dbgLoc)))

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

drainModule : (mod : ModCtx s) -> FunctionSection mod -> Maybe String -> ST s (List String)
drainModule mod bodies entry = do
  metadata <- drainMetadata mod
  functions <- drainFunctions bodies (maybe metadata (:: metadata) entry)
  sections <- drainDeclarations mod functions
  let tid = mod.opts.target.targetId
      srcName = case mod.shardRole of
        ShardSingle => mod.opts.programName
        _ => mod.opts.programName ++ ".cgu" ++ show mod.shard.shardIdx
  pure (fastUnlines [ "source_filename = \"" ++ escapeLlvmString srcName ++ "\""
                    , "target datalayout = \"" ++ targetDataLayout tid ++ "\""
                    , "target triple = \"" ++ targetTriple tid ++ "\"" ] :: sections)

render : (kind : ImageKind) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
         (work : Distribution opts image) -> PlanIndex work -> (shard : CguShard) ->
         (0 assigned : Elem shard (codeUnits (partitionPlan work))) -> ST s (Either CompileError (List String))
render kind opts image work idx shard assigned = do
  ctx <- ctxFromPlanIndex kind opts image work idx shard assigned
  let prepare : ST s (Either CompileError (ST s (Maybe String)))
      prepare = case ctx.product of
        LibraryImage _ => map (map (Nothing <$)) (prepareLibrary ctx)
        ProgramImage => case shard.role of
          ShardMultiLeaf => pure (Right (pure Nothing))
          _ => case imageEntry ProgramImage ctx.uir.entry (.graph) (factAt ctx.fnSigs ctx.uir.entry) of
            Left err => pure (Left (BrokenGraph err))
            Right entry => pure (Right (Just <$> emitRuntimeEntry ctx entry))
  Right finish <- prepare | Left e => pure (Left e)
  emitSumReleases ctx ctx.sharedPop shard.releases
  forEachST shard.externCallees (emitCrossCguFnDecl ctx)
  bodies <- emitAssignedFunctions ctx
  Nothing <- emissionError ctx | Just err => pure (Left (BrokenGraph err))
  entry <- finish
  Nothing <- emissionError ctx | Just err => pure (Left (BrokenGraph err))
  Right <$> drainModule ctx bodies entry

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
