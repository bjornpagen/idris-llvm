-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Planning and emission consume the same typed graph from lowering or
||| explicit replay. The graph never carries a precomputed layout or plan.
module UOp.Emit.Main

import Data.Buffer
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.String
import System
import System.Directory
import System.File
import System.File.Buffer
import UOp.Arena
import UOp.Codec
import UOp.Emit.Analysis
import UOp.Emit.Driver
import public UOp.Emit.Error
import UOp.Emit.TimeTrace
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Drop
import UOp.Emit.LLVM.Shard
import UOp.Emit.LLVM.Module
import UOp.Emit.Wasm
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Pipeline
import UOp.Refusal
import UOp.Request
import UOp.Rust
import UOp.TargetProofs
import UOp.Types

%default covering

||| The one place where a failed build is told to the user.
export
runBuild : Build a -> IO a
runBuild build = runEitherT build >>= either stop pure
  where
    stop : CompileError -> IO a
    stop (MiddleEnd (ErrRefusal d)) = ignore (fPutStrLn stderr (formatDiag d)) >> exitWith (ExitFailure 3)
    stop e = ignore (fPutStrLn stderr ("idris-llvm: error: " ++ show e)) >> exitWith (ExitFailure 1)

readBufBytes : Buffer -> Int -> List Bits8 -> IO (List Bits8)
readBufBytes buf i acc =
  if i < 0 then pure acc
  else do
    b <- getBits8 buf i
    readBufBytes buf (i - 1) (b :: acc)

readBinaryFile : String -> Build (List Bits8)
readBinaryFile path = do
  buf <- onFile (OpenRequest path) (createBufferFromFile path)
  sz <- rawSize buf
  liftIO (readBufBytes buf (sz - 1) [])

export
targetProduct : TargetProfile -> SourceProduct
targetProduct tp = case hwBackend tp.hw of
  BackendWasm64 => PublicLibrary
  _             => MainProgram

request : TargetProfile -> (imports : RustRegistry) -> List Bits8 -> Either CompileError (SourceGraph imports)
request tp imports bytes = case targetProduct tp of
  PublicLibrary => do
    (api, source, m) <- mapFst BadRequest (decodeLibrary tp.hw bytes)
    mapFst NotAdmitted (admitSource imports (LibraryImage api) source m)
  MainProgram => do
    (source, m) <- mapFst BadRequest (decodeRequest tp.hw bytes)
    mapFst NotAdmitted (admitSource imports ProgramImage source m)

findRepoRootFrom : Nat -> String -> IO (Maybe FileName)
findRepoRootFrom Z _ = pure Nothing
findRepoRootFrom (S k) dir =
  if !(exists (dir ++ "/.toolchain/llvm/bin/clang")) then pure (fileName dir) else case parentDir dir of
    Nothing => pure Nothing
    Just up => if up.text == dir then pure Nothing else findRepoRootFrom k up.text

discoverRoot : IO String
discoverRoot = do
  Nothing <- (>>= fileName) <$> getEnv "IDRIS_LLVM_ROOT" | Just root => pure root.text
  Just cwd <- currentDir | Nothing => pure "."
  Nothing <- findRepoRootFrom 16 cwd | Just root => pure root.text
  Just exeDir <- (\args => head' args >>= parentDir) <$> getArgs | Nothing => pure cwd
  maybe cwd (.text) <$> findRepoRootFrom 16 exeDir.text

discoverRuntimeDir : String -> IO String
discoverRuntimeDir root = do
  Nothing <- (>>= fileName) <$> getEnv "IDRIS_LLVM_RUNTIME_DIR" | Just dir => pure dir.text
  let devDir = root ++ "/build/dev/runtime"
      relDir = root ++ "/build/release/runtime"
  True <- pure (not !(complete devDir)) | False => pure devDir
  pure (if !(complete relDir) then relDir else devDir)
  where
    complete : String -> IO Bool
    complete dir = do
      True <- exists (dir ++ "/libidris_rt.a") | False => pure False
      exists (dir ++ "/idris_rt.thin.o")

discoverToolchain : IO ToolchainPaths
discoverToolchain = do
  root  <- discoverRoot
  rtDir <- discoverRuntimeDir root
  let gmp = root ++ "/.toolchain/sysroot/usr/lib/libgmp.a"
  hasGmp <- exists gmp
  pure (MkToolchainPaths (root ++ "/.toolchain/llvm/bin") rtDir (if hasGmp then fileName gmp else Nothing))

-- Output sent to stdout must not borrow a filename beside the input. Two
-- compilers can read the same module, including from a read-only directory.
stdoutTemp : Build String
stdoutTemp = trim <$> runStep "temporary output" ["mktemp"]

writeTextOrStdout : String -> String -> Build ()
writeTextOrStdout path content =
  if path == "" || path == "-" then putStr content else onFile (WriteOutput path) (writeFile path content)

resolveRuntimeTarget : ToolchainPaths -> TargetSpec -> Build TargetProfile
resolveRuntimeTarget tc SpecHost = do
  let path = tc.runtimeDir ++ "/rust-target"
  txt <- trim <$> onFile (ReadHostTarget path) (readFile path)
  maybe (throwE (UnknownHost path txt)) (pure . targetProfileFor) (parseRuntimeHostTarget txt)
resolveRuntimeTarget _ (SpecConcrete tid) = pure (targetProfileFor tid)

export
runQuery : QueryKind -> TargetSpec -> Build ()
runQuery QueryHelp _ = putStr usageText
runQuery query spec = do
  tc <- liftIO discoverToolchain
  tp <- resolveRuntimeTarget tc spec
  case query of
    QueryHelp => putStr usageText
    QueryCpuFlags => putStrLn (cpuFlagsForTarget tp)
    QueryTargetTriple => putStrLn (targetTriple tp.targetId)
    QueryLinkFlags request => do
      flags <- liftEither (linkFlagsForTarget tp request)
      putStrLn (flags ++ if hwBackend tp.hw == BackendWasm64 then "" else maybe "" ((" " ++) . (.text)) tc.gmpArchive)

trimTrailingSlashes : String -> String
trimTrailingSlashes s =
  let cs = reverse (dropWhile (== '/') (reverse (unpack s)))
  in case cs of
       [] => "/"
       _  => pack cs

resolveLtoCacheDir : LtoCachePolicy -> Build (Maybe FileName)
resolveLtoCacheDir LtoCacheDisabled = pure Nothing
resolveLtoCacheDir (LtoCacheDir dir) = pure (fileName (trimTrailingSlashes (trim dir.text)))
resolveLtoCacheDir LtoCacheDefault = do
  base <- maybe "/tmp" (trimTrailingSlashes . trim . (.text)) . (>>= fileName) <$> getEnv "TMPDIR"
  pure (fileName (base ++ "/idris-llvm-lto-cache"))

-- One verification covers the ordered providers. The binding key belongs
-- to the compiler cache, never to a public name or a saved graph.
public export
record NativeBindings where
  constructor MkNativeBindings
  sourceKey : String
  providers : List RustPackage
  tools : ToolchainPaths

loadRust : HwTarget -> ToolchainPaths -> List String -> Build NativeBindings
loadRust hw tc paths = do
  Just cwd <- currentDir | Nothing => throwE (NoPlace RustDirectory)
  let dirs = map (\p => if isPrefixOf "/" p then p else cwd ++ "/" ++ p) paths
  ids <- runStep "Rust package verification"
    (["env", "IDRIS_LLVM_RUNTIME_DIR=" ++ tc.runtimeDir, "rust2idris", "verify",
      "--native-bindings", show (hwPageBytes hw)] ++ dirs)
  let (key :: digests) = words ids | [] => throwE BadRustReceipt
  unless (length key == 64 && all isHexDigit (unpack key) && length dirs == length digests) $
    throwE BadRustReceipt
  providers <- traverse load (zip dirs digests)
  pure (MkNativeBindings key providers tc)
  where
    load : (String, String) -> Build RustPackage
    load (dir, digest) = do
      bs <- readBinaryFile (dir ++ "/native/imports.r2i")
      pkg <- liftEither (mapFst BadRustPackage (decodeRustPackage hw dir bs))
      unless (pkg.digest == digest) (throwE (RustChanged dir))
      pure pkg

public export
record BuildInputs where
  constructor MkBuildInputs
  profile : TargetProfile
  leaves : RustRegistry
  bindings : Maybe NativeBindings
  budget : Maybe ProcessBudget

export
loadInputs : CompileCli -> Build BuildInputs
loadInputs cli = do
  -- A refused request must cost nothing, so capacity is measured before any other work.
  budget <- traverse (MkEitherT . map (mapFst BadBudget) . admitProcessBudget) cli.toolProcesses
  case (cli.targetSpec, cli.rustPackages) of
    (SpecConcrete tid, []) => pure (MkBuildInputs (targetProfileFor tid) noImports Nothing budget)
    (target, dirs) => do
      tc <- liftIO discoverToolchain
      tp <- resolveRuntimeTarget tc target
      if isNil dirs then pure (MkBuildInputs tp noImports Nothing budget) else do
        bindings <- loadRust tp.hw tc dirs
        imports <- liftEither (mapFst RustConflict (rustLeaves bindings.providers))
        pure (MkBuildInputs tp imports (Just bindings) budget)

emitOptNotesOutput : OptNotesTarget -> List OptNote -> Build ()
emitOptNotesOutput OptNotesNone _ = pure ()
emitOptNotesOutput (OptNotesStderr _) notes = ignore (fPutStr stderr (renderOptNotesReport notes))
emitOptNotesOutput (OptNotesFile path _) notes =
  onFile (WriteOptNotes path) (writeFile path (renderOptNotesReport notes))

loadProfileHints : Maybe FileName -> Build ProfileHints
loadProfileHints = maybe (pure emptyProfileHints)
  (\path => parseProfileHints <$> onFile (ReadProfile path.text) (readFile path.text))

emitImage : {0 f : CguShard -> Type} -> TimeTracer -> ImageKind -> (m : UIRModule) -> (tbl : LayoutTable) ->
            LlvmEmitOptions -> (plan : ShardPlan m tbl) ->
            ((sh : CguShard) -> List String -> Build (f sh)) -> Build (All f (codeUnits plan))
emitImage tr ProgramImage m tbl opts plan sink =
  traceIO tr "llvm.emit_write_shards" "llvm" [("fns", show (length m.fns)), ("cgus", show (length (codeUnits plan)))] $
    map unitPayloads (consumeLlvmShards m tbl opts plan sink)
emitImage tr (LibraryImage contract) m tbl opts plan sink with (codeUnits plan)
  _ | [sh] = do
    ir <- liftEither =<< tracePure tr "llvm.emit_wasm_ir" "llvm" [] (\() => emitWasm m tbl opts contract)
    (:: []) <$> sink sh ir
  _ | _ = throwE WrongUnits

emitProgram : TimeTracer -> CompileCli -> ProfileHints -> (inputs : BuildInputs) -> (src : SourceGraph inputs.leaves) ->
              PipelineResult inputs.leaves inputs.profile.hw src -> Build ()
emitProgram tracer cli prof (MkBuildInputs tp imports bindings budget) src planned = do
  let product = src.product
      packages = maybe [] (.providers) bindings
      mod = emissionModule planned
      layouts = emissionLayouts planned
  when cli.showStats $
    ignore (fPutStrLn stderr (show (pipelineStats planned)))
  when cli.dumpLayout $
    ignore (fPutStr stderr (dumpLayoutTable layouts))
  emitOptNotesOutput cli.optNotes (pipelineOptNotes planned)
  case cli.emit of
    EmitUir => writeTextOrStdout cli.outputPath (printModuleAscii mod)
    EmitMetal => throwE MetalElsewhere
    EmitPtx => throwE PtxElsewhere
    _ => do
      let isWasm = hwBackend tp.hw == BackendWasm64
          isPtx  = hwBackend tp.hw == BackendPTX
      when (cli.emit == EmitExe && hwBackend tp.hw == BackendCpu && isNothing budget) (throwE NoBudget)
      count <- liftEither (resolveCguCount budget cli.cguPolicy (length mod.fns))
      tc <- maybe (liftIO discoverToolchain) (pure . (.tools)) bindings
      let wantStdout  = (cli.emit == EmitLlvm || cli.emit == EmitAsm)
                        && (cli.outputPath == "" || cli.outputPath == "-")
          progName    = if wantStdout then "a.out" else baseName cli.outputPath
          emitOpts    = MkLlvmEmitOptions tp cli.checkedRuntime cli.optimize
                          isPtx cli.debugInfo progName imports prof (emissionRoles planned)
      plan <- tracePure tracer "llvm.partition_shards" "llvm"
                [("fns", show (length mod.fns))]
                (\() => partitionModuleWithProfile prof (emissionModule planned) (emissionLayouts planned)
                          (releaseGroups layouts emitOpts) count)
      let cguCount = length (codeUnits plan)
      case cli.cguPolicy of
        ExactUnits n => when (cguCount /= n) (throwE EmptyUnits)
        WithinBudget => pure ()
      when (cguCount == 0 || (cli.emit /= EmitExe && cguCount /= 1)) $ throwE WrongUnits
      when (isWasm && cli.checkedRuntime) $ throwE CheckedWasm
      if wantStdout && cli.emit == EmitLlvm && not cli.optimize
        then ignore $ emitImage {f=const ()} tracer product (emissionModule planned) (emissionLayouts planned)
                        emitOpts plan (\_, ir => onFile WriteStdout (putIr stdout ir))
        else do
          reactor <- reactorFrames tc packages
          cacheDir <- resolveLtoCacheDir cli.ltoCache
          actualOut <- if wantStdout then stdoutTemp else pure cli.outputPath
          let drvOpts = MkDriverOptions tp cli.emit cli.optimize cli.checkedRuntime
                                cli.enableLto cacheDir cli.debugInfo tracer progName actualOut tc budget packages reactor
          result <- tryError $ runStagedPipeline (emissionModule planned) plan drvOpts
                      (\_, sink => emitImage tracer product (emissionModule planned) (emissionLayouts planned) emitOpts plan sink)
          text <- if wantStdout then readFile actualOut <* removeFile actualOut else pure (Right "")
          res <- liftEither result
          when cli.showStats $
            ignore (fPutStr stderr (describeTargetProfile tp
                     ++ "llvm: cpus=" ++ maybe "none" (show . budgetProcesses) budget ++ " cgu=" ++ show cguCount
                     ++ (if isWasm then "" else " " ++ show res.stackReport) ++ "\n"))
          putStr =<< onFile ReadCopy (pure text)

export
runModuleTraced : TimeTracer -> CompileCli -> (inputs : BuildInputs) -> SourceGraph inputs.leaves -> Build ()
runModuleTraced tracer cli inputs source = do
  prof <- loadProfileHints cli.profilePath
  let opts = MkPipelineOptions (optNotesConfigOf cli.optNotes) prof
      nFns = [("fns", show (length source.input.mod.fns))]
  scheduled <- stage "middle.defunc_inline_arrays" nFns
                 (\() => scheduleSourceWith opts inputs.profile.hw inputs.leaves source)
  rewritten <- stage "middle.rewrite_caf_str_susp" [("fns", show (length (arrayModule scheduled).fns))]
                 (\() => rewriteArraysWith opts inputs.leaves scheduled)
  prepared <- stage "middle.layout_perceus_reuse" [] (\() => lowerPreparedMemoryWith opts source rewritten)
  planned <- stage "middle.tail_frames_verify" [] (\() => finishMiddleEnd prepared)
  emitProgram tracer cli prof inputs source planned
  where
    stage : String -> List (String, String) -> (() -> Either PipelineError a) -> Build a
    stage name detail run = liftEither . mapFst MiddleEnd =<< tracePure tracer name "middle" detail run

export
replay : CompileCli -> Build ()
replay cli = do
  tracer <- startTracer cli.timeTrace
  inputs <- traceIO tracer "front.load_inputs" "front" [] (loadInputs cli)
  bytes <- traceIO tracer "front.read_request" "front" [] (readBinaryFile cli.inputPath)
  source <- liftEither =<< tracePure tracer "front.decode_admit" "front" []
                             (\() => request inputs.profile inputs.leaves bytes)
  runModuleTraced tracer cli inputs source
  finishTracer tracer
