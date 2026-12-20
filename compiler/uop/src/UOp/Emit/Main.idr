-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Planning and emission consume the same typed graph from lowering or
||| explicit replay. The graph never carries a precomputed layout or plan.
module UOp.Emit.Main

import Data.Buffer
import Data.List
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
import UOp.Request
import UOp.Rust
import UOp.TargetProofs
import UOp.Types

%default covering

export
failExit : String -> IO a
failExit msg = do
  ignore (fPutStrLn stderr ("idris-llvm: error: " ++ msg))
  exitWith (ExitFailure 1)

readBufBytes : Buffer -> Int -> List Bits8 -> IO (List Bits8)
readBufBytes buf i acc =
  if i < 0 then pure acc
  else do
    b <- getBits8 buf i
    readBufBytes buf (i - 1) (b :: acc)

readBinaryFile : String -> IO (Either String (List Bits8))
readBinaryFile path = do
  Right buf <- createBufferFromFile path
    | Left err => pure (Left ("cannot open input file '" ++ path ++ "': " ++ show err))
  sz <- rawSize buf
  bs <- readBufBytes buf (sz - 1) []
  pure (Right bs)

export
targetProduct : TargetProfile -> SourceProduct
targetProduct tp = case hwBackend tp.hw of
  BackendWasm64 => PublicLibrary
  _             => MainProgram

request : TargetProfile -> (imports : RustRegistry) -> List Bits8 -> Either String (SourceGraph imports)
request tp imports bytes = case targetProduct tp of
  PublicLibrary => do
    (api, source, m) <- either (Left . show) Right (decodeLibrary tp.hw bytes)
    either (Left . show) Right (admitSource imports (LibraryImage api) source m)
  MainProgram => do
    (source, m) <- either (Left . show) Right (decodeRequest tp.hw bytes)
    either (Left . show) Right (admitSource imports ProgramImage source m)

parentDir : String -> Maybe String
parentDir p =
  let rev = dropWhile (== '/') (reverse (unpack p))
  in case break (== '/') rev of
       (_, [])        => Nothing
       (_, _ :: rest) =>
         let up = pack (reverse rest)
         in Just (if up == "" then "/" else up)

basenameOfPath : String -> String
basenameOfPath "" = "a.out"
basenameOfPath p  =
  case reverse (unpack p) of
    [] => "a.out"
    cs => case pack (reverse (fst (break (== '/') cs))) of
            "" => "a.out"
            nm => nm

findRepoRootFrom : Nat -> String -> IO (Maybe String)
findRepoRootFrom Z _ = pure Nothing
findRepoRootFrom (S k) dir = do
  ok <- exists (dir ++ "/.toolchain/llvm/bin/clang")
  if ok
    then pure (Just dir)
    else case parentDir dir of
      Nothing => pure Nothing
      Just up => if up == dir then pure Nothing else findRepoRootFrom k up

discoverRoot : IO String
discoverRoot = do
  mEnv <- getEnv "IDRIS_LLVM_ROOT"
  case mEnv of
    Just r => if r /= "" then pure r else walkCwd
    Nothing => walkCwd
  where
    walkCwd : IO String
    walkCwd = do
      Just cwd <- currentDir | Nothing => pure "."
      mFound <- findRepoRootFrom 16 cwd
      case mFound of
        Just r  => pure r
        Nothing => do
          argv0 <- head' <$> getArgs
          case argv0 >>= parentDir of
            Just exeDir => fromMaybe cwd <$> findRepoRootFrom 16 exeDir
            Nothing     => pure cwd

discoverRuntimeDir : String -> IO String
discoverRuntimeDir root = do
  mEnv <- getEnv "IDRIS_LLVM_RUNTIME_DIR"
  case mEnv of
    Just d => if d /= "" then pure d else probe
    Nothing => probe
  where
    complete : String -> IO Bool
    complete dir = do
      True <- exists (dir ++ "/libidris_rt.a") | False => pure False
      exists (dir ++ "/idris_rt.thin.o")

    probe : IO String
    probe = do
      let devDir = root ++ "/build/dev/runtime"
          relDir = root ++ "/build/release/runtime"
      okDev <- complete devDir
      if okDev
        then pure devDir
        else do
          okRel <- complete relDir
          pure (if okRel then relDir else devDir)

discoverToolchain : IO ToolchainPaths
discoverToolchain = do
  root  <- discoverRoot
  rtDir <- discoverRuntimeDir root
  let gmp = root ++ "/.toolchain/sysroot/usr/lib/libgmp.a"
  hasGmp <- exists gmp
  pure (MkToolchainPaths (root ++ "/.toolchain/llvm/bin") rtDir (if hasGmp then Just gmp else Nothing) (PrimaryPlus 0))

-- Verifying a provider needs the chosen runtime, never a link grant.
withGrant : Bool -> ToolchainPaths -> IO ToolchainPaths
withGrant False tc = pure tc
withGrant True tc = do
  grant <- discoverGrant >>= either failExit pure
  pure ({ grant := grant } tc)

-- Output sent to stdout must not borrow a filename beside the input. Two
-- compilers can read the same module, including from a read-only directory.
stdoutTemp : IO String
stdoutTemp = do
  Right path <- runCommand "temporary output" Nothing ["mktemp"]
    | _ => failExit "cannot create temporary output"
  pure (trim path)

writeTextOrStdout : String -> String -> IO ()
writeTextOrStdout path content =
  if path == "" || path == "-"
    then putStr content
    else do
      Right () <- writeFile path content
        | Left err => failExit ("cannot write '" ++ path ++ "': " ++ show err)
      pure ()

resolveRuntimeTarget : ToolchainPaths -> TargetSpec -> IO TargetProfile
resolveRuntimeTarget tc SpecHost = do
  let path = tc.runtimeDir ++ "/rust-target"
  Right txt <- readFile path
    | Left err => failExit ("cannot read host target descriptor " ++ path ++ ": " ++ show err)
  case parseRuntimeHostTarget (trim txt) of
    Just tid => pure (targetProfileFor tid)
    Nothing => failExit ("unrecognized host target descriptor in " ++ path ++ ": " ++ trim txt)
resolveRuntimeTarget _ (SpecConcrete tid) = pure (targetProfileFor tid)

export
runQuery : QueryKind -> TargetSpec -> IO ()
runQuery QueryHelp _ = putStr usageText
runQuery QueryCpuFlags SpecHost = do
  tc <- discoverToolchain
  tp <- resolveRuntimeTarget tc SpecHost
  putStrLn (cpuFlagsForTarget tp)
runQuery QueryCpuFlags (SpecConcrete tid) = putStrLn (cpuFlagsForTarget (targetProfileFor tid))
runQuery QueryTargetTriple SpecHost = do
  tc <- discoverToolchain
  tp <- resolveRuntimeTarget tc SpecHost
  putStrLn (targetTriple tp.targetId)
runQuery QueryTargetTriple (SpecConcrete tid) = putStrLn (targetTriple tid)
runQuery QueryLinkFlags spec = do
  tc <- discoverToolchain
  tp <- resolveRuntimeTarget tc spec
  let isWasm = hwBackend tp.hw == BackendWasm64
  tc <- withGrant (not isWasm) tc
  let gmpSuf = if isWasm then "" else maybe "" (\g => " " ++ g) tc.gmpArchive
  putStrLn (linkFlagsForTarget tp tc.grant ++ gmpSuf)

trimTrailingSlashes : String -> String
trimTrailingSlashes s =
  let cs = reverse (dropWhile (== '/') (reverse (unpack s)))
  in case cs of
       [] => "/"
       _  => pack cs

resolveLtoCacheDir : LtoCachePolicy -> IO (Maybe String)
resolveLtoCacheDir LtoCacheDisabled = pure Nothing
resolveLtoCacheDir (LtoCacheDir d)  = pure (Just (trimTrailingSlashes (trim d)))
resolveLtoCacheDir LtoCacheDefault  = do
  mTmp <- getEnv "TMPDIR"
  let base = case mTmp of
               Just t  => if trim t /= "" then trimTrailingSlashes (trim t) else "/tmp"
               Nothing => "/tmp"
  pure (Just (base ++ "/idris-llvm-lto-cache"))

-- One verification covers the ordered providers. The binding key belongs
-- to the compiler cache, never to a public name or a saved graph.
public export
record NativeBindings where
  constructor MkNativeBindings
  sourceKey : String
  providers : List RustPackage
  tools : ToolchainPaths

loadVerified : HwTarget -> ToolchainPaths -> String -> List String -> List String -> IO NativeBindings
loadVerified hw tc label verifierCmd paths = do
  Just cwd <- currentDir | Nothing => failExit ("cannot resolve " ++ label ++ " directory")
  let dirs = map (\p => if isPrefixOf "/" p then p else cwd ++ "/" ++ p) paths
  Right ids <- runCommand (label ++ " verification") Nothing (verifierCmd ++ dirs)
    | Left msg => failExit msg
  let (key :: digests) = words ids | [] => failExit ("missing " ++ label ++ " binding key")
  unless (length key == 64 && all isHexDigit (unpack key) && length dirs == length digests) $
    failExit ("invalid " ++ label ++ " binding receipt")
  providers <- traverse load (zip dirs digests)
  pure (MkNativeBindings key providers tc)
  where
    load : (String, String) -> IO RustPackage
    load (dir, digest) = do
      Right bs <- readBinaryFile (dir ++ "/native/imports.r2i") | Left msg => failExit msg
      pkg <- either (failExit . show) pure (decodeRustPackage hw dir bs)
      unless (pkg.digest == digest) (failExit (label ++ " contract changed at " ++ dir))
      pure pkg

loadRust : HwTarget -> ToolchainPaths -> List String -> IO NativeBindings
loadRust hw tc paths =
  loadVerified hw tc "Rust package"
    ["env", "IDRIS_LLVM_RUNTIME_DIR=" ++ tc.runtimeDir, "rust2idris", "verify",
     "--native-bindings", show (hwPageBytes hw)] paths

loadHost : HwTarget -> String -> ToolchainPaths -> List String -> IO NativeBindings
loadHost hw root tc paths =
  loadVerified hw tc "host package"
    [root ++ "/packages/native-host/host-verify", "--native-bindings", show (hwPageBytes hw)] paths

public export
record BuildInputs where
  constructor MkBuildInputs
  profile : TargetProfile
  leaves : RustRegistry
  bindings : Maybe NativeBindings

loadAllBindings : HwTarget -> String -> ToolchainPaths -> List String -> List String -> IO (Maybe NativeBindings)
loadAllBindings _  _    _  []    []    = pure Nothing
loadAllBindings hw _    tc rDirs []    = Just <$> loadRust hw tc rDirs
loadAllBindings hw root tc []    hDirs = Just <$> loadHost hw root tc hDirs
loadAllBindings hw root tc rDirs hDirs = do
  rb <- loadRust hw tc rDirs
  hb <- loadHost hw root tc hDirs
  pure (Just (MkNativeBindings (rb.sourceKey ++ "-" ++ hb.sourceKey) (rb.providers ++ hb.providers) tc))

export
loadInputs : CompileCli -> IO BuildInputs
loadInputs cli = case (cli.targetSpec, cli.rustPackages, cli.hostPackages) of
  (SpecHost, [], []) => do
    tc <- discoverToolchain
    tp <- resolveRuntimeTarget tc SpecHost
    pure (MkBuildInputs tp noImports Nothing)
  (SpecHost, rDirs, hDirs) => do
    root <- discoverRoot
    tc <- discoverToolchain
    tp <- resolveRuntimeTarget tc SpecHost
    mb <- loadAllBindings tp.hw root tc rDirs hDirs
    let provs = maybe [] (.providers) mb
    Right imports <- pure (rustLeaves provs) | Left msg => failExit (show msg)
    pure (MkBuildInputs tp imports mb)
  (SpecConcrete tid, [], []) => pure (MkBuildInputs (targetProfileFor tid) noImports Nothing)
  (SpecConcrete tid, rDirs, hDirs) => do
    let tp = targetProfileFor tid
    root <- discoverRoot
    tc <- discoverToolchain
    mb <- loadAllBindings tp.hw root tc rDirs hDirs
    let provs = maybe [] (.providers) mb
    Right imports <- pure (rustLeaves provs) | Left msg => failExit (show msg)
    pure (MkBuildInputs tp imports mb)

emitOptNotesOutput : OptNotesTarget -> List OptNote -> IO ()
emitOptNotesOutput OptNotesNone _ = pure ()
emitOptNotesOutput (OptNotesStderr _) notes =
  ignore (fPutStr stderr (renderOptNotesReport notes))
emitOptNotesOutput (OptNotesFile path _) notes = do
  Right () <- writeFile path (renderOptNotesReport notes)
    | Left err => failExit ("cannot write opt-notes file '" ++ path ++ "': " ++ show err)
  pure ()

loadProfileHints : Maybe String -> IO ProfileHints
loadProfileHints Nothing = pure emptyProfileHints
loadProfileHints (Just path) = do
  Right txt <- readFile path
    | Left err => failExit ("cannot read profile file '" ++ path ++ "': " ++ show err)
  pure (parseProfileHints txt)

emitProgram : TimeTracer -> CompileCli -> ProfileHints -> (inputs : BuildInputs) -> ImageKind -> PipelineResult inputs.leaves -> IO ()
emitProgram tracer cli prof (MkBuildInputs tp imports bindings) product planned = do
  let packages = maybe [] (.providers) bindings
      mod = emissionModule planned
      layouts = emissionLayouts planned
  when cli.showStats $
    ignore (fPutStrLn stderr (show (pipelineStats planned)))
  when cli.dumpLayout $
    ignore (fPutStr stderr (dumpLayoutTable layouts))
  emitOptNotesOutput cli.optNotes (pipelineOptNotes planned)
  case cli.emit of
    EmitUir => writeTextOrStdout cli.outputPath (printModuleAscii mod)
    EmitMetal => failExit "Metal emission is handled by UOp.Emit.Metal (use --emit=llvm/obj/asm/exe here)"
    EmitPtx => failExit "PTX emission is handled by UOp.Emit.PTX (use --emit=llvm/obj/asm/exe here)"
    _ => do
      let isWasm = hwBackend tp.hw == BackendWasm64
          isPtx  = hwBackend tp.hw == BackendPTX
      tc <- maybe discoverToolchain (pure . (.tools)) bindings >>= withGrant (cli.emit == EmitExe && not isWasm)
      let wantStdout  = (cli.emit == EmitLlvm || cli.emit == EmitAsm)
                        && (cli.outputPath == "" || cli.outputPath == "-")
          progName    = if wantStdout then "a.out" else basenameOfPath cli.outputPath
          jobs        = case cli.placement of
                          SingleShard => serial
                          AdmittedShards => orderedJobs planned
          emitOpts    = MkLlvmEmitOptions tp cli.checkedRuntime cli.optimize
                          isPtx cli.debugInfo progName imports prof
          forceSingle = cli.emit /= EmitExe || isPtx || isWasm
      plan <- tracePure tracer "llvm.partition_shards" "llvm"
                [("fns", show (length mod.fns))]
                (\() => partitionModuleWithProfile prof (emissionModule planned) (emissionLayouts planned)
                          (releaseGroups layouts emitOpts) jobs tc.grant cli.cguPolicy forceSingle)
      shards <- case product of
        LibraryImage contract => do
          when cli.checkedRuntime $ failExit "the native checked runtime cannot be linked into wasm64"
          Right ir <- tracePure tracer "llvm.emit_wasm_ir" "llvm" [] (\() => emitWasm mod layouts emitOpts contract)
            | Left err => failExit (show err)
          pure [MkEmittedShard 0 ir]
        ProgramImage => do
          res <- tracePure tracer "llvm.emit_ir" "llvm"
                   [("fns", show (length mod.fns)), ("cgus", show (length (codeUnits plan)))]
                   (\() => emitLlvmShards (emissionModule planned) (emissionLayouts planned) emitOpts plan)
          either failExit (pure . units) res
      case (wantStdout && cli.emit == EmitLlvm && not cli.optimize, shards) of
        (True, first :: _) => putStr first.llvmIr
        _ => do
          Right reactor <- reactorFrames tc packages | Left err => failExit err
          cacheDir <- resolveLtoCacheDir cli.ltoCache
          actualOut <- if wantStdout then stdoutTemp else pure cli.outputPath
          let drvOpts = MkDriverOptions tp cli.emit cli.optimize cli.checkedRuntime
                                cli.enableLto cacheDir cli.debugInfo tracer progName actualOut tc False packages reactor
          Right res <- runLlvmPipeline (emissionModule planned) plan shards drvOpts
            | Left err => do
                when wantStdout $ ignore (removeFile actualOut)
                failExit err
          when cli.showStats $
            ignore (fPutStr stderr (describeTargetProfile tp
                     ++ "llvm: cpus=" ++ show (processors tc.grant) ++ " cgu=" ++ show (length (codeUnits plan))
                     ++ (if isWasm then "" else " " ++ show res.stackReport) ++ "\n"))
          when wantStdout $ do
            txt <- readFile actualOut
            ignore (removeFile actualOut)
            case txt of
              Left err => failExit ("cannot read temp output: " ++ show err)
              Right s => putStr s

failPipeline : SourceGraph imports -> PipelineError -> IO a
failPipeline source (ErrRefusal r) = do
  ignore (fPutStrLn stderr (uniquenessDiagnostic source.origin r))
  exitWith (ExitFailure 3)
failPipeline _ err = failExit ("middle-end failed: " ++ show err)

export
runModuleTraced : TimeTracer -> CompileCli -> (inputs : BuildInputs) -> SourceGraph inputs.leaves -> IO ()
runModuleTraced tracer cli inputs source = do
  prof <- loadProfileHints cli.profilePath
  let opts = MkPipelineOptions (optNotesConfigOf cli.optNotes) prof
      nFns = [("fns", show (length source.input.mod.fns))]
  Right scheduled <- tracePure tracer "middle.defunc_inline_arrays" "middle" nFns
                       (\() => scheduleSourceWith opts inputs.profile.hw inputs.leaves source)
    | Left err => failPipeline source err
  Right rewritten <- tracePure tracer "middle.rewrite_caf_str_susp" "middle"
                       [("fns", show (length (arrayModule scheduled).fns))]
                       (\() => rewriteArraysWith opts inputs.leaves scheduled)
    | Left err => failPipeline source err
  Right prepared <- tracePure tracer "middle.layout_perceus_reuse" "middle" []
                      (\() => lowerPreparedMemoryWith opts rewritten)
    | Left err => failPipeline source err
  Right planned <- tracePure tracer "middle.tail_frames_verify" "middle" []
                     (\() => finishMiddleEnd prepared)
    | Left err => failPipeline source err
  emitProgram tracer cli prof inputs source.product planned

export
runModule : CompileCli -> (inputs : BuildInputs) -> SourceGraph inputs.leaves -> IO ()
runModule = runModuleTraced TracerOff

export
replay : CompileCli -> IO ()
replay cli = do
  tracer <- startTracer cli.timeTrace
  inputs <- traceIO tracer "front.load_inputs" "front" [] (loadInputs cli)
  Right bytes <- traceIO tracer "front.read_request" "front" [] (readBinaryFile cli.inputPath)
    | Left err => failExit err
  Right source <- tracePure tracer "front.decode_admit" "front" []
                    (\() => request inputs.profile inputs.leaves bytes)
    | Left err => failExit ("decode failed: " ++ err)
  runModuleTraced tracer cli inputs source
  finishTracer tracer
