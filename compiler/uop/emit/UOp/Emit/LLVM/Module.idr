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
import Data.String
import Linear.ST
import System.File
import System.File.Buffer
import UOp.Arena
import UOp.TargetProofs
import UOp.Pass.Pipeline
import UOp.Emit.Error
import UOp.Emit.Wasm
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Constants
import UOp.Emit.LLVM.Drop
import UOp.Emit.LLVM.Control
import UOp.Emit.LLVM.Shard
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Emit.Stack
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

emitRuntimeEntry : (mod : ModCtx s) -> FnEmitSig mod.uir -> ST s (List String)
emitRuntimeEntry mod entry = do
  bodySym <- emitHelperFn mod bodyName lVoid "" [] CCC OptHot False (\ctx, same, _ => do
    cr <- emitWorker ctx (replace {p = \m => FnEmitSig m.uir} (sym same) entry) []
    whenST (isTrackedLayoutTy entry.graph.retTy mod.layouts) (emitDropOfTy ctx cr entry.graph.retTy DropFull)
    emitRetVoid ctx)
  (rtTy, rtExtra) <- ifST mod.opts.checkedRuntime
    (do relSym <- emitHelperFn mod "__idris_release_cells" lVoid "" [] CCC OptColdSize False (\ctx, _, _ => do
          -- Each CAF owns its current payload, never its static header.
          (_, roots) <- readSTRef mod.cafGlobals
          emitReleaseCafRoots ctx roots
          emitRetVoid ctx)
        pure (", ptr", ", ptr " ++ helperRef relSym))
    (pure ("", ""))
  addGlobal mod ("@__idris_program = private constant { ptr, i64" ++ rtTy
                 ++ " } { ptr " ++ helperRef bodySym ++ ", i64 0" ++ rtExtra ++ " }, align 8")
  -- External `main(i32 %argc, ptr %argv)` calling `idris_rt_start[_checked]`
  define <- defineFn mod "main" OptHot False []
  (dbgHdr, dbgLoc) <- attachFnDebug mod "main" "main" Nothing
  let hdr = "\n" ++ define (formatFnHeader mod.opts.target.hw LinkExported CCC (plainAbi lI32) "@main"
                                           [(plainAbi lI32, "%argc"), (plainAbi lPtr, "%argv")]) dbgHdr
  Element ctx _ <- beginBlocks mod
  startSym <- declRtSym ctx.mod (RtStart ctx.mod.opts.checkedRuntime)
  _ <- emitRuntime ctx startSym
         [mkConst lPtr "@__idris_program", mkReg lI32 "%argc", mkReg lPtr "%argv"]
  emitUnreachable ctx
  pure (hdr :: !(finishBlocks ctx dbgLoc))

-- Single-signature cross-CGU declaration: reuses the exact `FnEmitSig`
-- (including `cold`/`optsize`/`noinline`, `abiExt`, `declAttrs`, and `cc`).
emitCrossCguFnDecl : ModCtx s -> FnId -> ST s ()
emitCrossCguFnDecl mod fn = do
  let Just sig = factAt mod.fnSigs fn
    | Nothing => recordError mod (ErrMissingFunction fn)
  declareHiddenExtern mod (sigToExternDecl sig)

data EntrySection = NoEntry | WithEntry (List String)

drainModule : (mod : ModCtx s) -> FunctionSection mod -> EntrySection -> ST s (List String)
drainModule mod bodies entry = do
  metadata <- drainMetadata mod
  let tailSections = case entry of NoEntry => metadata; WithEntry e => e ++ metadata
  functions <- drainFunctions bodies tailSections
  sections <- drainDeclarations mod functions
  let srcName = case mod.shardRole of
        ShardSingle => mod.opts.programName
        _ => mod.opts.programName ++ ".cgu" ++ show mod.shard.shardIdx
  pure (formatModuleHeader mod.opts.target.targetId srcName :: sections)

render : (opts : LlvmEmitOptions) -> (image : Image src opts) ->
         (work : Distribution opts image) -> PlanIndex work ->
         (shard : CguShard (emissionModule image.result) (emissionLayouts image.result)) ->
         (0 assigned : Elem shard (codeUnits (partitionPlan work))) -> ST s (Either CompileError (List String))
render opts image work idx shard assigned = do
  Right (ctx ** action) <- openShard opts image work idx shard assigned | Left e => pure (Left e)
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
unitPath : String -> CguShard m lays -> String -> String
unitPath dir sh suffix = dir ++ "/module.cgu" ++ show sh.shardIdx ++ suffix

irBufCap : Int
irBufCap = 262144

flushIrBuf : File -> Buffer -> (off, rem : Nat) -> IO (Either FileError ())
flushIrBuf file buf off rem = go rem off rem
  where
    go : (fuel, pos, left : Nat) -> IO (Either FileError ())
    go _ _ Z = pure (Right ())
    go Z _ (S _) = pure (Left FileWriteError)
    go (S f) pos left = case !(writeBufferData file buf (cast pos) (cast left)) of
      Right () => pure (Right ())
      Left (err, wrote) =>
        if wrote <= 0 || cast wrote >= left then pure (Left err)
        else go f (pos + cast wrote) (minus left (cast wrote))

-- Batch IR chunks into a reusable 256 KiB buffer before writing to disk and
-- verify final byte count via fstat (zero per-chunk fPutStr overhead).
putIr : (path : String) -> (ir : List String) -> Exists (\done : Type => Build (Proven done))
putIr path ir = Evidence (WrittenIr path ir) $ onFile (WriteScratch path) $ do
  Right written <- withFile path WriteTruncate pure (\file => writeAll file ir) | Left err => pure (Left err)
  withFile path Read pure $ \file => do
    Right size <- fileSize file | Left err => pure (Left err)
    if size == written
      then pure (Right (Because (MkWrittenIr size)))
      else pure (Left FileWriteError)
  where
    data WrittenIr : String -> List String -> Type where [noHints]
      MkWrittenIr : (0 size : Int) -> WrittenIr path ir

    write : File -> Buffer -> Int -> Int -> List String -> IO (Either FileError Int)
    write file buf used acc [] =
      if used == 0 then pure (Right acc)
      else map (map (const acc)) (flushIrBuf file buf 0 (cast used))
    write file buf used acc (chunk :: rest) =
      let len = stringByteLength chunk
      in if len == 0 then write file buf used acc rest
         else if used + len <= irBufCap
           then setString buf used chunk >>= \_ =>
                  write file buf (used + len) (acc + len) rest
           else do
             let flushStep : IO (Either FileError ())
                 flushStep = if used == 0 then pure (Right ()) else flushIrBuf file buf 0 (cast used)
             Right () <- flushStep | Left err => pure (Left err)
             if len <= irBufCap
               then setString buf 0 chunk >>= \_ =>
                      write file buf len (acc + len) rest
               else do Right () <- fPutStr file chunk | Left err => pure (Left err)
                       write file buf 0 (acc + len) rest

    writeAll : File -> List String -> IO (Either FileError Int)
    writeAll file chunks = do
      Just buf <- newBuffer irBufCap | Nothing => pure (Left FileWriteError)
      write file buf 0 0 chunks

-- Each occurrence carries its exact rendering and matching write receipt.
export
stageLlvm : (opts : LlvmEmitOptions) -> (image : Image src opts) ->
            (work : Distribution opts image) -> (dir : String) ->
            Exists (\done : Type => Build (Proven done))
stageLlvm opts image work dir =
  case buildPlanIndex opts image work of
    Left err => Evidence Void (throwE (BrokenGraph (ErrAdmitVerify err)))
    Right idx => Evidence (Complete idx) (go idx (codeUnits (partitionPlan work)) (\_, p => p) id)
  where
    Members : List (CguShard (emissionModule image.result) (emissionLayouts image.result)) -> Type
    Members xs = (sh : CguShard (emissionModule image.result) (emissionLayouts image.result)) -> Elem sh xs -> Elem sh (codeUnits (partitionPlan work))
    data Written : PlanIndex work -> String -> (xs : List (CguShard (emissionModule image.result) (emissionLayouts image.result))) -> Members xs -> Type where [noHints]
      Done : Written idx dir [] assigned
      Flushed : (0 assigned : Members (sh :: tail)) -> (0 ir : List String) ->
                (0 exact : runST (\s => render {s} opts image work idx sh (assigned sh Here)) = Right ir) ->
                (0 stored : (putIr (unitPath dir sh ".ll") ir).fst) ->
                Written idx dir tail (\x, p => assigned x (There p)) -> Written idx dir (sh :: tail) assigned

    Complete : PlanIndex work -> Type
    Complete idx = Written idx dir (codeUnits (partitionPlan work)) (\_, p => p)

    go : (idx : PlanIndex work) -> (rest : List (CguShard (emissionModule image.result) (emissionLayouts image.result))) ->
         (0 assigned : Members rest) ->
         (0 close : Written idx dir rest assigned -> Complete idx) ->
         Build (Proven (Complete idx))
    go _ [] _ close = pure (Because (close Done))
    go idx (sh :: rest) assigned close with (runST (\s => render {s} opts image work idx sh (assigned sh Here))) proof exact
      _ | Left err = throwE err
      _ | Right ir = do
        Because stored <- (putIr (unitPath dir sh ".ll") ir).snd
        go idx rest (\x, p => assigned x (There p))
           (\more => close (Flushed assigned ir exact stored more))
