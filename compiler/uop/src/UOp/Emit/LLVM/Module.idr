-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Module-level LLVM 24 orchestration in flat `Linear.ST`: single- and
||| multi-CGU emission, `tailcc`/attribute inference, sum release helpers,
||| runtime entry trampoline, and consuming ordered emission.
module UOp.Emit.LLVM.Module

import Front
import UOp.Emit.LLVM.PieceLayout
import Data.Buffer
import Data.DPair
import Data.List.Elem
import Data.Maybe
import Data.String
import Decidable.Equality
import Linear.ST
import System.File
import UOp.Arena
import UOp.TargetProofs
import UOp.Pass.Pipeline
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
import UOp.Wire

%hide Prelude.(>>)
%default total

emitRuntimeEntry : ModCtx s -> FnEmitSig -> ST s String
emitRuntimeEntry mod entry = do
  bodySym <- emitHelperFn mod bodyName lVoid "" [] CCC OptHot False (\ctx, _ => do
    cr <- emitWorker ctx entry []
    whenST (isTrackedLayoutTy entry.graph.retTy mod.layouts) (emitDropOfTy ctx cr entry.graph.retTy DropFull)
    emitRetVoid ctx)
  (rtTy, rtExtra) <- ifST mod.opts.checkedRuntime
    (do relSym <- emitHelperFn mod "__idris_release_cells" lVoid "" [] CCC OptColdSize False (\ctx, _ => do
          -- Each CAF owns its current payload, never its static header.
          (_, roots) <- readSTRef mod.cafGlobals
          emitReleaseCafRoots ctx roots
          emitRetVoid ctx)
        pure (", ptr", ", ptr " ++ helperRef relSym))
    (pure ("", ""))
  addGlobal mod ("@__idris_program = private constant { ptr, i64" ++ rtTy
                 ++ " } { ptr " ++ helperRef bodySym ++ ", i64 0" ++ rtExtra ++ " }, align 8")
  -- External `main(i32 %argc, ptr %argv)` calling `idris_rt_start[_checked]`
  define <- defineFn mod OptHot False []
  (dbgHdr, dbgLoc) <- attachFnDebug mod "main" "main" Nothing
  let hdr = "\n" ++ define (formatFnHeader mod.opts.target.hw LinkExported CCC (plainAbi lI32) "@main"
                                           [(plainAbi lI32, "%argc"), (plainAbi lPtr, "%argv")]) dbgHdr
  ctx <- beginBlocks mod
  startSym <- declRtSym ctx.mod (RtStart ctx.mod.opts.checkedRuntime)
  _ <- emitRuntime ctx startSym
         [mkConst lPtr "@__idris_program", mkReg lI32 "%argc", mkReg lPtr "%argv"]
  emitUnreachable ctx
  pure (fastConcat (hdr :: !(finishBlocks ctx dbgLoc)))

-- Single-signature cross-CGU declaration: reuses the exact `FnEmitSig`
-- (including `cold`/`optsize`/`noinline`, `abiExt`, `declAttrs`, and `cc`).
emitCrossCguFnDecl : ModCtx s -> FnId -> ST s ()
emitCrossCguFnDecl mod fn = do
  let Just sig = factAt mod.fnSigs fn
    | Nothing => recordError mod (ErrMissingFunction fn)
  declareHiddenExtern mod (sigToExternDecl sig)

data EntrySection = NoEntry | WithEntry String

drainModule : (mod : ModCtx s) -> FunctionSection mod -> EntrySection -> ST s (List String)
drainModule mod bodies entry = do
  metadata <- drainMetadata mod
  let tailSections = case entry of NoEntry => metadata; WithEntry e => e :: metadata
  functions <- drainFunctions bodies tailSections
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
  Right (ctx, action) <- openShard kind opts image work idx shard assigned | Left e => pure (Left e)
  emitSumReleases ctx
  forEachST shard.externCallees (emitCrossCguFnDecl ctx)
  bodies <- emitAssignedFunctions ctx
  Nothing <- emissionError ctx | Just err => pure (Left (BrokenGraph err))
  entry <- case action of
    Left fn => WithEntry <$> emitRuntimeEntry ctx fn
    Right finish => NoEntry <$ finish
  Nothing <- emissionError ctx | Just err => pure (Left (BrokenGraph err))
  Right <$> drainModule ctx bodies entry

export
unitPath : String -> CguShard -> String -> String
unitPath dir sh suffix = dir ++ "/module.cgu" ++ show sh.shardIdx ++ suffix

-- Close before readback. Reuse one readback buffer instead of allocating
-- a fresh Buffer per 1-byte newline chunk.
putIr : (path : String) -> (ir : List String) -> Exists (\done : Type => Build (Proven done))
putIr path ir = Evidence (Readback path ir 0) $ onFile (WriteScratch path) $ do
  Right () <- withFile path WriteTruncate pure (\file => write file ir) | Left err => pure (Left err)
  let maxChunk = foldl (\mx, c => max mx (stringByteLength c)) 64 ir
  Just buf <- newBuffer maxChunk | Nothing => pure (Left FileReadError)
  withFile path Read pure (\file => inspect file buf ir 0 id)
  where
    data Readback : String -> List String -> Int -> Type where [noHints]
      End : (0 size : Int) -> (0 exact : size = used) -> Readback path [] used
      Chunk : (0 count : Int) -> (0 full : count = stringByteLength chunk) ->
              (0 got : String) -> (0 same : got = chunk) ->
              Readback path rest (used + count) -> Readback path (chunk :: rest) used

    write : File -> List String -> IO (Either FileError ())
    write _ [] = pure (Right ())
    write file (chunk :: rest) = do
      Right () <- fPutStr file chunk | Left err => pure (Left err)
      write file rest

    inspect : File -> Buffer -> (xs : List String) -> (used : Int) ->
              (0 close : Readback path xs used -> Readback path ir 0) ->
              IO (Either FileError (Proven (Readback path ir 0)))
    inspect file _ [] used close = do
      Right size <- fileSize file | Left err => pure (Left err)
      Yes exact <- pure (decEq size used) | No _ => pure (Left FileWriteError)
      pure (Right (Because (close (End size exact))))
    inspect file buf (chunk :: rest) used close = do
      Right count <- readBufferData file buf 0 (stringByteLength chunk) | Left err => pure (Left err)
      Yes full <- pure (decEq count (stringByteLength chunk)) | No _ => pure (Left FileReadError)
      got <- getString buf 0 count
      Yes same <- pure (decEq got chunk) | No _ => pure (Left FileWriteError)
      inspect file buf rest (used + count) (\more => close (Chunk count full got same more))

-- Each occurrence carries its exact rendering and matching write receipt.
export
stageLlvm : (kind : ImageKind) -> (opts : LlvmEmitOptions) -> (image : Image src kind opts) ->
            (work : Distribution opts image) -> (dir : String) ->
            Exists (\done : Type => Build (Proven done))
stageLlvm kind opts image work dir =
  case buildPlanIndex opts image work of
    Left err => Evidence Void (throwE (BrokenGraph (ErrAdmitVerify err)))
    Right idx => Evidence (Complete idx) (go idx (codeUnits (partitionPlan work)) (\_, p => p) id)
  where
    Members : List CguShard -> Type
    Members xs = (sh : CguShard) -> Elem sh xs -> Elem sh (codeUnits (partitionPlan work))
    data Written : PlanIndex work -> String -> (xs : List CguShard) -> Members xs -> Type where [noHints]
      Done : Written idx dir [] assigned
      Flushed : (0 assigned : Members (sh :: tail)) -> (0 ir : List String) ->
                (0 exact : runST (\s => render {s} kind opts image work idx sh (assigned sh Here)) = Right ir) ->
                (0 stored : (putIr (unitPath dir sh ".ll") ir).fst) ->
                Written idx dir tail (\x, p => assigned x (There p)) -> Written idx dir (sh :: tail) assigned

    Complete : PlanIndex work -> Type
    Complete idx = Written idx dir (codeUnits (partitionPlan work)) (\_, p => p)

    go : (idx : PlanIndex work) -> (rest : List CguShard) -> (0 assigned : Members rest) ->
         (0 close : Written idx dir rest assigned -> Complete idx) ->
         Build (Proven (Complete idx))
    go _ [] _ close = pure (Because (close Done))
    go idx (sh :: rest) assigned close with (runST (\s => render {s} kind opts image work idx sh (assigned sh Here))) proof exact
      _ | Left err = throwE err
      _ | Right ir = do
        Because stored <- (putIr (unitPath dir sh ".ll") ir).snd
        go idx rest (\x, p => assigned x (There p))
           (\more => close (Flushed assigned ir exact stored more))
