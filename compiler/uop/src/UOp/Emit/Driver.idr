-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris native LLVM 24 pipeline driver, hardware target descriptors,
||| CLI schema, compile-time acyclic stack-depth verification, and parallel
||| sharded CGU + ThinLTO + lld linking across all four first-class targets.
module UOp.Emit.Driver

import Data.Buffer
import Data.DPair
import Hash.KT128
import Idris.Snapshot
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import System
import System.Directory
import System.File
import UOp.Wire
import UOp.Arena
import UOp.Codec
import UOp.Emit.Analysis
import UOp.Emit.Delivery
import UOp.ExtSym
import UOp.Refusal
import UOp.Bits
import public UOp.Emit.Error
import Concurrent.Process
import UOp.Emit.LLVM.Shard
import Front
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Module
import public UOp.Emit.Stack
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.TimeTrace
import UOp.Pass.Pipeline
import UOp.Op
import UOp.Pass.Layout
import UOp.Rust
import public UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

(.mitigationFlags) : TargetProfile -> List String
(.mitigationFlags) tp = case tp.targetId of
  TgtX86 _ => ["-fcf-protection=full"]
  t => if isArm64Target t then ["-mbranch-protection=standard"] else []

cpuFlagsForTarget : TargetProfile -> String
cpuFlagsForTarget tp = case tp.targetId of
  TgtMac MacHost => "-mcpu=apple-m1+nossbs"
  TgtX86 _       => "-march=" ++ targetCpuFlag tp.targetId
  TgtWasm64      => "-msimd128 -mbulk-memory -mtail-call"
  tid            => "-mcpu=" ++ targetCpuFlag tid ++ if isTaggedMacTarget tid then "+memtag" else ""

||| Use the same executable layout when linking and when reporting flags.
||| Mach-O already separates executable text and gives the stack no execute
||| permission. ELF resolves relocations before protecting their pages. Match
||| the RELRO boundary and text isolation to the target's actual page size.
executableLayoutArgs : TargetProfile -> List String
executableLayoutArgs tp =
  let page = show (hwPageBytes tp.hw)
      -- LLVM can lower floating primitives to libm calls on Linux.
      elf = ["-Wl,--push-state,--as-needed,-lm,--pop-state",
             "-pie", "-Wl,-z,relro,-z,now,-z,noexecstack,-z,separate-code",
             "-Wl,-z,max-page-size=" ++ page ++ ",-z,common-page-size=" ++ page]
      policy = if tp.isDarwin then ["-Wl,-pie"] else elf
      collect = if tp.isDarwin then "-Wl,-dead_strip" else "-Wl,--gc-sections"
  in policy ++ [collect, "-Wl,--icf=all"]

thinLtoFlags : String -> List String
thinLtoFlags lvl = ["-flto=thin", "-Wl,--lto-O" ++ lvl, "-Wl,--lto-CGO" ++ lvl]

||| Default link flags across all CPU targets: single-pass ThinLTO O3 + lld everywhere (never mold).
linkFlagsForTarget : TargetProfile -> Maybe ProcessRequest -> Either CompileError String
linkFlagsForTarget tp request =
  let triple = "--target=" ++ targetTriple tp.targetId in
  case (hwBackend tp.hw, request) of
    (BackendWasm64, Nothing) => Right (triple ++ " -nostdlib -Wl,--no-entry -Wl,--export-memory")
    (BackendCpu, Just n) => Right (unwords (triple :: thinLtoFlags "3" ++ ["-fuse-ld=lld", "-Wl,--threads=" ++ show (requestedProcesses n)] ++ executableLayoutArgs tp))
    (BackendCpu, Nothing) => Left NoLinkBudget
    _ => Left NoLinkFlags

describeTargetProfile : TargetProfile -> String
describeTargetProfile tp =
  let tid = tp.targetId; h = tp.hw
      fmtDims : Nat -> Nat -> Nat -> String
      fmtDims m n k = ", mma: " ++ show m ++ "x" ++ show n ++ "x" ++ show k
      fmtGpuMma : GpuMmaSpec -> String
      fmtGpuMma (MmaWarpAtom (MkMmaGeom m n k _ _ _)) = fmtDims m n k
      fmtGpuMma (MmaTcgen05Dense (MkTcgen05DenseInstr m n _ _) dk _) = fmtDims m n dk ++ " (tcgen05)"
      gpu = \g => "  page: " ++ show (pageSizeBytes g.pageSize) ++ "B, cache-line: "
               ++ show g.cacheLineBytes ++ "B, vector: " ++ show g.vectorBits ++ "b, warp: "
               ++ show g.warpWidth ++ ", shared-mem: " ++ show g.sharedMemBytes ++ "B" ++ fmtGpuMma g.mma ++ "\n"
      geom = case hwCaps h of
        CapsCpu c => "  page: " ++ show (pageSizeBytes c.pageSize) ++ "B, cache-line: "
                  ++ show c.cacheLineBytes ++ "B, vector: " ++ show c.vectorBits ++ "b"
                  ++ maybe "" (\(MkMmaGeom m n k _ _ _) => fmtDims m n k) c.mma ++ "\n"
        CapsWasm64 => "  page: 65536B, vector: 128b\n"
        CapsMetal g => gpu g
        CapsPtx g => gpu g
      flags = fastJoinBy " " . map snd . filter fst $
        [ (hwHasDmp h, "dmp"), (hwHasFastBmi2 h, "fast-bmi2"), (hwHasFma h, "fma")
        , (hwHasUnifiedMemory h, "unified-mem"), (hwHasAsyncCopy h, "async-copy")
        , (tp.isDarwin, "darwin"), (tp.prefer256BitVec, "prefer-256b-vec") ]
  in "target: " ++ targetName tid ++ " (backend=" ++ backendName (hwBackend h) ++ ")\n"
  ++ "  triple: " ++ targetTriple tid ++ ", cpu: " ++ targetCpuFlag tid ++ "\n"
  ++ (if tp.features == "" then "" else "  features: " ++ tp.features ++ "\n")
  ++ (case tp.mitigationFlags of [] => ""; ms => "  mitigations: " ++ fastJoinBy " " ms ++ "\n")
  ++ geom ++ "  flags:" ++ (if flags == "" then "" else " " ++ flags) ++ "\n"

-- 2. Driver CLI Schema (representation-first: queries and builds are disjoint)

parseEmitKind : String -> Maybe EmitKind
parseEmitKind "exe"   = Just EmitExe
parseEmitKind "obj"   = Just EmitObj
parseEmitKind "llvm"  = Just EmitLlvm
parseEmitKind "asm"   = Just EmitAsm
parseEmitKind "uir"   = Just EmitUir
parseEmitKind _       = Nothing

public export
data QueryKind = QueryHelp | QueryCpuFlags | QueryTargetTriple | QueryLinkFlags (Maybe ProcessRequest)

||| ThinLTO incremental disk cache policy parsed once at the CLI boundary.
||| Defaults to disabled so builds never touch shared `$TMPDIR` caches.
data LtoCachePolicy
  = LtoCacheDisabled
  | LtoCacheDir FileName

record Parsed where
  constructor Arguments
  inputPath      : String
  outputPath     : String
  targetSpec     : TargetSpec
  emit           : EmitKind
  cguCount       : Nat
  toolProcesses  : Maybe ProcessRequest
  checkedRuntime : Bool
  showStats      : Bool
  dumpLayout     : Bool
  optNotes       : OptNotesTarget
  optimize       : Bool
  enableLto      : Bool
  ltoCache       : LtoCachePolicy
  debugInfo      : Bool
  timeTrace      : Maybe FileName
  rustPackages   : List String
  llvmBinDir     : Maybe FileName
  gmpPath        : Maybe FileName
  runtimeDir     : Maybe FileName
  delivery       : Delivery

-- Expose only the paths the checker needs. Code generation consumes the
-- command admitted with its target, toolchain and provider packages.
export
data CompileCli = Command Parsed

export (.inputPath) : CompileCli -> String
(.inputPath) (Command c) = c.inputPath
export (.outputPath) : CompileCli -> String
(.outputPath) (Command c) = c.outputPath
export (.timeTrace) : CompileCli -> Maybe FileName
(.timeTrace) (Command c) = c.timeTrace

public export
record SourceOptions where
  constructor MkSourceOptions
  sourceDir, prefixDir : Maybe FileName
  pkgPaths, packages, rewriteRules : List String
  noPrelude, dumpUir, totalDefault, traceLower : Bool

public export
data PackageAction = BuildPackage | InstallPackage

public export
data SourceProduct = MainProgram | PublicLibrary

public export
data SourceCommand = CheckDraft | DescribeAPI | Lower SourceProduct

public export
data CliAction
  = ActQuery QueryKind TargetSpec
  | ActPackage SourceOptions PackageAction CompileCli
  | ActSource SourceOptions SourceCommand CompileCli

data Selection = SelectLibrary | SelectCheck | SelectInterface | SelectPkg PackageAction String

data OutputSelection = ByTarget | RequestFile | OutputKind EmitKind

record RawCli where
  constructor MkRawCli
  query          : Maybe QueryKind
  inputPath      : Maybe FileName
  output         : OutputSelection
  saveRequest    : Maybe (RequestUse, FileName)
  selection      : Maybe Selection
  source         : SourceOptions
  config         : Parsed

emptyRawCli : RawCli
emptyRawCli = MkRawCli Nothing Nothing ByTarget Nothing Nothing
  (MkSourceOptions Nothing Nothing [] [] [] False False False False)
  (Arguments "" "" SpecHost EmitExe 1 Nothing False False False
                OptNotesNone True True LtoCacheDisabled False Nothing [] Nothing Nothing Nothing (GenerateCode Nothing))

public export
usageText : String
usageText =
  "Usage: idris-llvm [options] <input.idr|input.lidr>\n\nOptions:\n"
  ++ "  --check, -c                   Check the source without lowering\n"
  ++ "  --interface                   Read a draft from stdin and write IDRC\n"
  ++ "  --library                     Lower public operations for Wasm64\n"
  ++ "  --install-pkg, --build-pkg    Build a package and its declared native executable\n"
  ++ "  --prefix, --package-path      Set the package prefix or search path\n"
  ++ "  --source-dir <path>           Set the root of the source namespace\n"
  ++ "  -p, --package <name>          Import a package\n"
  ++ "  --no-prelude, --total         Suppress the Prelude or require totality\n"
  ++ "  --rewrite-rule <name>         Admit and apply a proof-checked rewrite rule\n"
  ++ "  --trace, --dump-uir           Trace lowering or print the source graph\n"
  ++ "  --emit=request -o <path>      Write the canonical request and stop\n"
  ++ "  --save-request=<path>         Save the canonical request and continue\n"
  ++ "  --replay-request=<path>       Require an exact match against current source and packages\n"
  ++ "  --target=<host|apple-m1..m6|apple-ipad|apple-iphone18-pro|aarch64-linux-4k|aarch64-linux-16k|zen3|zen4|zen5|" ++ fastJoinBy "|" (map show allGpuProfiles) ++ "|wasm64-unknown-unknown>\n"
  ++ "  --emit=<exe|obj|llvm|asm|uir>\n"
  ++ "  --tool-processes=N            Positive tool budget for native links and link flags\n"
  ++ "  --cgu=N                       Exact number of nonempty codegen units (default: 1)\n"
  ++ "  -o <path>                     Output file path\n"
  ++ "  --checked                     Link libidris_rt_checked.a (leak/UAF checks)\n"
  ++ "  --no-opt                      Disable LLVM O3 optimization\n"
  ++ "  --rust-package <dir>          Verify and link a Rust2Idris native package\n"
  ++ "  --no-lto                      Disable ThinLTO (still links with lld)\n"
  ++ "  --lto-cache=<dir>             Enable ThinLTO incremental cache in <dir> (default: disabled)\n"
  ++ "  --no-lto-cache                Disable incremental ThinLTO cache\n"
  ++ "  --llvm-bin=<dir>              Explicit absolute path to LLVM bin directory\n"
  ++ "  --gmp=<path>                  Explicit absolute path to libgmp.a\n"
  ++ "  --runtime-dir=<dir>           Explicit absolute path to runtime archive directory\n"
  ++ "  -g, --debug                   Emit DWARF v4 line/inline debug info (and .dSYM on macOS)\n"
  ++ "  --time-trace=<path.json>      Write Chrome/Perfetto/Tracy JSON phase trace\n"
  ++ "  --stats                       Print target, CGU, layout, and stack-size stats\n"
  ++ "  --dump-layout                 Print DMP pointer-first and niche ADT layouts\n"
  ++ "  --opt-notes[=<path>]          Emit structured optimization notes (stderr or file)\n"
  ++ "  --opt-notes-filter=<substr>   Filter optimization notes by function name substring\n"
  ++ "  --print-cpu-flags             Print target clang CPU flags and exit\n"
  ++ "  --print-target-triple         Print target LLVM triple and exit\n"
  ++ "  --print-link-flags            Print target ThinLTO+lld linker flags and exit\n"
  ++ "  --help                        Show this help message\n"

export
parseCli : List String -> Either UsageError CliAction
parseCli args = go args emptyRawCli
  where
    delivery : RawCli -> Either UsageError Delivery
    delivery r = case (r.output, r.saveRequest) of
      (RequestFile, Just _) => Left SaveAndRequest
      (RequestFile, Nothing) => if r.config.outputPath == "" || r.config.outputPath == "-"
                                  then Left RequestPath
                                  else Right RequestOnly
      (_, Just (use, path)) => if path.text == r.config.outputPath || path.text == "-"
                            then Left SavePath
                            else Right (GenerateCode (Just (use, path.text)))
      _ => Right (GenerateCode Nothing)

    sourceAction : SourceProduct -> RawCli -> Parsed -> Either UsageError CliAction
    sourceAction product r cli = do
      dest <- delivery r
      pure (ActSource r.source (Lower product) (Command ({ delivery := dest } cli)))

    finishInput : RawCli -> String -> Either UsageError CliAction
    finishInput r inp =
      let bk = targetBackend (resolveHost r.config.targetSpec)
          em = case r.output of
                 OutputKind kind => kind
                 _ => EmitExe
          cli = {inputPath := inp, emit := em} r.config
          nativeLink = case em of EmitExe => bk == BackendCpu; _ => False
          noLink = case (r.selection, r.output) of
                     (Just SelectCheck, _) => True
                     (Just SelectInterface, _) => True
                     (_, RequestFile) => True
                     _ => not nativeLink
          inspect = \cmd => case (r.output, r.saveRequest, r.config.outputPath) of
                  (ByTarget, Nothing, "") => Right (ActSource r.source cmd (Command cli))
                  _ => Left InspectionOutput
      in if noLink && isJust cli.toolProcesses then Left ProcessesUnused
         else case r.selection of
          Just (SelectPkg cmd _) => case (r.output, r.saveRequest, r.config.outputPath) of
            (ByTarget, Nothing, "") =>
              if nativeLink
                then Right (ActPackage r.source cmd (Command cli))
                else Left PackageTarget
            _ => Left PackageFile
          Just SelectCheck => inspect CheckDraft
          Just SelectInterface => inspect DescribeAPI
          Just SelectLibrary => sourceAction PublicLibrary r cli
          Nothing => if isSuffixOf ".idr" inp || isSuffixOf ".lidr" inp
                       then sourceAction MainProgram r cli
                       else Left RequestSource

    finish : RawCli -> Either UsageError CliAction
    finish r = case (r.query, r.inputPath, r.selection) of
      (Just (QueryLinkFlags _), _, _) => Right (ActQuery (QueryLinkFlags r.config.toolProcesses) r.config.targetSpec)
      (Just q, _, _) => if isJust r.config.toolProcesses then Left ProcessesUnused
                       else Right (ActQuery q r.config.targetSpec)
      (_, Nothing, Just (SelectPkg _ path)) => finishInput r path
      (_, Just _, Just (SelectPkg _ _)) => Left PackageFile
      (_, Nothing, _) => Left NoInput
      (_, Just inp, _) => finishInput r inp.text

    select : Selection -> RawCli -> Either UsageError RawCli
    select cmd r = case r.selection of
      Nothing => Right ({selection := Just cmd} r)
      _ => Left ManyActions

    setOutput : String -> RawCli -> Either UsageError RawCli
    setOutput "request" r = Right ({output := RequestFile} r)
    setOutput name r = case parseEmitKind name of
      Just kind => Right ({output := OutputKind kind} r)
      Nothing => Left (UnknownEmit name)

    optFilter : OptNotesTarget -> String
    optFilter OptNotesNone       = ""
    optFilter (OptNotesStderr f) = f
    optFilter (OptNotesFile _ f) = f

    setOptFilter : String -> OptNotesTarget -> OptNotesTarget
    setOptFilter pat OptNotesNone       = OptNotesStderr pat
    setOptFilter pat (OptNotesStderr _) = OptNotesStderr pat
    setOptFilter pat (OptNotesFile p _) = OptNotesFile p pat

    named : ValuePlace -> String -> Either UsageError FileName
    named place = maybe (Left (EmptyPath place)) Right . fileName

    -- Single source of truth for value-taking flags (eliminates `acceptsValue` drift).
    valueOption : String -> Maybe (String -> ValuePlace -> RawCli -> Either UsageError RawCli)
    valueOption k =
      let req = \mode, v, place, r => case r.saveRequest of
            Just _ => Left SaveAndRequest
            Nothing => named place v >>= \d => Right ({ saveRequest := Just (mode, d) } r)
          withPath : (FileName -> RawCli -> RawCli) -> String -> ValuePlace -> RawCli -> Either UsageError RawCli
          withPath = \upd, v, place, r => named place v >>= \d => Right (upd d r)
          pureSet : (String -> RawCli -> RawCli) -> String -> ValuePlace -> RawCli -> Either UsageError RawCli
          pureSet = \upd, v, _, r => Right (upd v r)
      in case k of
        "--tool-processes" => Just $ \v, _, r => case r.config.toolProcesses of
          Just _ => Left RepeatedProcesses
          Nothing => mapFst BadProcesses (parseProcessRequest v) >>= \n => Right ({ config->toolProcesses := Just n } r)
        "--target" => Just $ \v, _, r => maybe (Left (UnknownTarget v)) (\t => Right ({ config->targetSpec := t } r)) (parseTargetSpec v)
        "--emit" => Just $ \v, _, r => setOutput v r
        "--cgu" => Just $ \v, _, r => bimap (const (BadUnits v)) (\c => { config->cguCount := requestedProcesses c } r) (parseProcessRequest v)
        "--lto-cache" => Just $ withPath (\d => { config->ltoCache := LtoCacheDir d })
        "--llvm-bin" => Just $ withPath (\d => { config->llvmBinDir := Just d })
        "--gmp" => Just $ withPath (\d => { config->gmpPath := Just d })
        "--runtime-dir" => Just $ withPath (\d => { config->runtimeDir := Just d })
        "--save-request" => Just $ req Save; "--replay-request" => Just $ req Revalidate
        "--time-trace" => Just $ withPath (\d => { config->timeTrace := Just d })
        "--opt-notes" => Just $ withPath (\d, r => { config->optNotes := OptNotesFile d.text (optFilter r.config.optNotes) } r)
        "--opt-notes-filter" => Just $ pureSet (\v, r => { config->optNotes := setOptFilter v r.config.optNotes } r)
        "--rewrite-rule" => Just $ \v, place, r => if trim v == "" then Left (EmptyName place) else Right ({ source->rewriteRules $= (++ [trim v]) } r)
        "--prefix" => Just $ withPath (\d => { source->prefixDir := Just d })
        "--source-dir" => Just $ withPath (\d => { source->sourceDir := Just d })
        "--package-path" => Just $ pureSet (\v => { source->pkgPaths $= (++ [v]) })
        "--package" => Just $ pureSet (\v => { source->packages $= (++ [v]) })
        "-p" => Just $ pureSet (\v => { source->packages $= (++ [v]) })
        "--rust-package" => Just $ pureSet (\v => { config->rustPackages $= (++ [v]) })
        "-o" => Just $ pureSet (\v => { config->outputPath := v })
        _ => Nothing

    boolFlags : List (String, RawCli -> RawCli)
    boolFlags =
      [ ("--total", { source->totalDefault := True })
      , ("--no-prelude", { source->noPrelude := True })
      , ("--dump-uir", { source->dumpUir := True })
      , ("--trace", { source->traceLower := True })
      , ("--print-cpu-flags", { query := Just QueryCpuFlags })
      , ("--print-target-triple", { query := Just QueryTargetTriple })
      , ("--print-link-flags", { query := Just (QueryLinkFlags Nothing) })
      , ("--checked", { config->checkedRuntime := True })
      , ("--stats", { config->showStats := True })
      , ("--debug", { config->debugInfo := True })
      , ("-g", { config->debugInfo := True })
      , ("--dump-layout", { config->dumpLayout := True })
      , ("--opt-notes", \r => { config->optNotes := OptNotesStderr (optFilter r.config.optNotes) } r)
      , ("--no-opt", { config->optimize := False })
      , ("--no-lto", { config->enableLto := False })
      , ("--no-lto-cache", { config->ltoCache := LtoCacheDisabled }) ]

    selectFlags : List (String, Selection)
    selectFlags = [("--interface", SelectInterface), ("--library", SelectLibrary), ("--check", SelectCheck), ("-c", SelectCheck)]

    go : List String -> RawCli -> Either UsageError CliAction
    go [] r = finish r
    go ("--install-pkg" :: p :: more) r = select (SelectPkg InstallPackage p) r >>= go more
    go ("--build-pkg" :: p :: more) r = select (SelectPkg BuildPackage p) r >>= go more
    go (arg :: rest) r =
      if arg == "--help" || arg == "-h" then Right (ActQuery QueryHelp r.config.targetSpec)
      else case (lookup arg selectFlags, lookup arg boolFlags) of
        (Just sel, _) => select sel r >>= go rest
        (_, Just upd) => go rest (upd r)
        _ => case valueOption arg of
          Just apply => case rest of
            v :: more => apply v (After arg) r >>= go more
            [] => Left (if arg == "--rewrite-rule" then MissingRule else MissingValue arg)
          Nothing =>
            if isPrefixOf "-" arg then
              case break (== '=') (unpack arg) of
                (k, '=' :: cs) =>
                  let key = pack k; val = pack cs
                  in maybe (Left (UnknownOption arg)) (\apply => apply val (Beside key) r >>= go rest) (valueOption key)
                _ => Left (UnknownOption arg)
            else case r.inputPath of
              Nothing => go rest ({ inputPath := fileName arg } r)
              Just _ => Left ManyInputs

-- 3. Pure `idris_rt_program_built` LLVM IR Emitter & External Opt Boundary

||| Closed ledger of independent LLVM / linker optimization passes outside the
||| Idris proof boundary (preserved for full `-O3` + ThinLTO code generation).
public export
data ExternalPass
  = OptModuleO3
  | OptThinSummary
  | LlcCodegen Bool    -- True = -O3, False = -O0
  | LldThinLto Bool    -- True = -O3/--lto-CGO3, False = -O0
  | LldGcSections
  | WasmLdGcStrip

Show ExternalPass where
  show OptModuleO3        = "opt-O3"
  show OptThinSummary     = "opt-thinlto-bc"
  show (LlcCodegen True)  = "llc-O3"
  show (LlcCodegen False) = "llc-O0"
  show (LldThinLto True)  = "lld-thinlto-O3"
  show (LldThinLto False) = "lld-thinlto-O0"
  show LldGcSections      = "lld-gc-sections"
  show WasmLdGcStrip      = "wasm-ld-gc-strip"

-- All native, checked and Wasm64 artifacts come from one runtime build.
record ToolchainPaths where
  constructor MkToolchainPaths
  llvmDir    : String
  runtimeDir : String
  gmpArchive : String

public export
record NativeBindings where
  constructor MkNativeBindings
  sourceKey      : String
  providers      : List RustPackage
  archiveDigests : List (String, String)

record Environment where
  constructor Located
  cli : Parsed
  options : SourceOptions
  profile : TargetProfile
  tools : ToolchainPaths
  cache : Maybe FileName
  bindings : Maybe NativeBindings
  budget : Maybe ProcessBudget

(.imports) : Environment -> List RustPackage
(.imports) env = maybe [] (.providers) env.bindings

externalOptBoundary : Environment -> List ExternalPass
externalOptBoundary env =
  let opt = env.cli.optimize
      isWasm = hwBackend env.profile.hw == BackendWasm64
  in case env.cli.emit of
    EmitUir => []
    EmitLlvm => if opt then [OptModuleO3] else []
    EmitAsm => (if opt then [OptModuleO3] else []) ++ [LlcCodegen opt]
    EmitObj => (if opt then [OptModuleO3] else []) ++ [LlcCodegen opt]
    EmitExe =>
      if isWasm then (if opt then [OptModuleO3] else []) ++ [LlcCodegen opt, WasmLdGcStrip]
      else if env.cli.enableLto
        then [OptThinSummary, LldThinLto opt, LldGcSections]
        else (if opt then [OptModuleO3] else []) ++ [LlcCodegen opt, LldGcSections]
    EmitKernel {} => []

-- Closed runtime archive set indexed by `RuntimeMode` and LTO flag so
-- `idris_rt.thin.o` can never be mixed with `libidris_rt_checked.a`, and
-- Wasm64 can never link native or checked archives.
data RuntimeLinkSet : TargetProfile -> RuntimeMode -> Bool -> Type where
  LinkThinRelease   : (thinObj, rtLib, gmp : String) -> RuntimeLinkSet tp RtRelease True
  LinkDirectRelease : (rtLib, gmp : String)          -> RuntimeLinkSet tp RtRelease False
  LinkDirectChecked : (checkedLib, gmp : String)     -> RuntimeLinkSet tp RtChecked lto
  LinkWasm64        : (wasmLib : String)             -> RuntimeLinkSet tp RtRelease lto

linkSetPaths : RuntimeLinkSet tp mode lto -> List String
linkSetPaths (LinkThinRelease thin rt gmp) = [thin, rt, gmp]
linkSetPaths (LinkDirectRelease rt gmp)    = [rt, gmp]
linkSetPaths (LinkDirectChecked chk gmp)   = [chk, gmp]
linkSetPaths (LinkWasm64 wasm)             = [wasm]

resolveLinkSet : (env : Environment) -> Build (RuntimeLinkSet env.profile (runtimeModeOf env.cli.checkedRuntime) env.cli.enableLto)
resolveLinkSet env = do
  selected <- choose (hwBackend env.profile.hw) (runtimeModeOf env.cli.checkedRuntime) env.cli.enableLto
  traverse_ mustExist (linkSetPaths selected)
  pure selected
  where
    mustExist : String -> Build ()
    mustExist p = exists p >>= \ok => unless ok (throwE (MissingArtifact p))

    runtime : String -> String
    runtime f = env.tools.runtimeDir ++ "/" ++ f

    choose : BackendKind -> (mode : RuntimeMode) -> (lto : Bool) -> Build (RuntimeLinkSet env.profile mode lto)
    choose BackendWasm64 RtChecked _ = throwE CheckedWasm
    choose BackendWasm64 RtRelease _ = pure (LinkWasm64 (runtime "wasm64-unknown-unknown/libidris_rt.a"))
    choose _ RtChecked _ = pure (LinkDirectChecked (runtime "libidris_rt_checked.a") env.tools.gmpArchive)
    choose _ RtRelease True = pure (LinkThinRelease (runtime "idris_rt.thin.o") (runtime "libidris_rt.a") env.tools.gmpArchive)
    choose _ RtRelease False = pure (LinkDirectRelease (runtime "libidris_rt.a") env.tools.gmpArchive)

||| Compute `(stackBytes, frameBytes)` embedded in `idris_rt_program_built`.
||| Uses a 128 KiB stack floor (64 KiB margin + up to 64 KiB acyclic frames)
||| and 4 KiB guard floor so virtually all programs link in one ThinLTO pass.
builtStackPlan : TargetProfile -> Nat -> Nat -> (Nat, Nat)
builtStackPlan tp maxStackBytes maxFrameBytes =
  ( maxOf (maxStackBytes + 65536) 131072
  , maxOf maxFrameBytes 4096
  )

||| Canonical LLVM 24 IR for `idris_rt_program_built` carrying the compile-time
||| stack bound, guard frame margin, signal stack margin, and program name.
emitProgramBuiltIR : TargetProfile -> String -> Nat -> Nat -> String
emitProgramBuiltIR tp progName maxStackBytes maxFrameBytes =
  let nameLen    = length (unpack progName)
      (stackBytes, frameBytes) = builtStackPlan tp maxStackBytes maxFrameBytes
      sigBytes   : Nat = 65536
      arrInit    = "c\"" ++ escapeLlvmString progName ++ "\""
  in unlines
       [ "source_filename = \"idris_rt_program_built\""
       , "target datalayout = \"" ++ targetDataLayout tp.targetId ++ "\""
       , "target triple = \"" ++ targetTriple tp.targetId ++ "\""
       , ""
       , "@__idris_prog_name = private unnamed_addr constant [" ++ show nameLen ++ " x i8] " ++ arrInit ++ ", align 1"
       , "@idris_rt_program_built = dso_local constant { i64, i64, i64, ptr, i64 } { i64 "
         ++ show stackBytes ++ ", i64 " ++ show frameBytes ++ ", i64 " ++ show sigBytes
         ++ ", ptr @__idris_prog_name, i64 " ++ show nameLen ++ " }, align 8"
       , ""
       , "!llvm.module.flags = !{!0, !1}"
       , "!0 = !{i32 8, !\"PIC Level\", i32 2}"
       , "!1 = !{i32 7, !\"PIE Level\", i32 2}"
       ]

-- 5. Pure Toolchain Command Builders (opt, llc, clang, lld, llvm-readobj)

record RustStack where
  constructor MkRustStack
  depth : Nat
  largest : Nat

covering
reactorFrames : ToolchainPaths -> List RustPackage -> Build RustStack
reactorFrames tc packages =
  if not (any (.usesReactor) packages) then pure (MkRustStack 0 0) else do
    text <- onFile ReadReactorStack (readFile (tc.runtimeDir ++ "/reactor-stack"))
    let [Just depth, Just frame] = map parseDecNat (lines (trim text)) | _ => throwE BadReactorStack
    if depth >= frame && frame > 0 then pure (MkRustStack depth frame) else throwE BadReactorStack

export
data BuildInputs : Type where
  Admitted : (env : Environment) -> (leaves : RustRegistry) ->
             (0 exact : rustLeaves env.imports = Right leaves) -> BuildInputs

export (.command) : BuildInputs -> CompileCli
(.command) (Admitted env _ _) = Command env.cli
export (.options) : BuildInputs -> SourceOptions
(.options) (Admitted env _ _) = env.options
export (.profile) : BuildInputs -> TargetProfile
(.profile) (Admitted env _ _) = env.profile
export (.leaves) : BuildInputs -> RustRegistry
(.leaves) (Admitted _ leaves _) = leaves
export (.bindings) : BuildInputs -> Maybe NativeBindings
(.bindings) (Admitted env _ _) = env.bindings

-- A package discovers its destination before lowering. Changing it
-- produces a new input, so a previous translation cannot accompany it.
export
namedOutput : String -> BuildInputs -> BuildInputs
namedOutput out (Admitted (Located cli cfg tp tc cache native budget) leaves exact) =
  Admitted (Located ({ outputPath := out } cli) cfg tp tc cache native budget) leaves exact

baseName : String -> String
baseName "-" = "a.out"
baseName p = case pack (reverse (fst (break (== '/') (reverse (unpack p))))) of
  "" => "a.out"
  name => name

export
execution : (i : BuildInputs) -> Execution i.profile.hw i.leaves
execution inputs@(Admitted env _ _) =
  let c = env.cli in
  Requested c.cguCount env.budget c.checkedRuntime c.optimize c.debugInfo c.enableLto
            env.options.rewriteRules (map (.digest) env.imports) c.emit (baseName c.outputPath) c.delivery (BoundInputs inputs)

data Artifact : BackendKind -> EmitKind -> Maybe ProcessBudget -> Type where
  LlvmText : Artifact backend EmitLlvm Nothing
  NativeAsm : Artifact BackendCpu EmitAsm Nothing
  NativeObj : Artifact BackendCpu EmitObj Nothing
  WebLibrary : Artifact BackendWasm64 EmitExe Nothing
  WebAsm : Artifact BackendWasm64 EmitAsm Nothing
  WebObj : Artifact BackendWasm64 EmitObj Nothing
  LinkNative : (grant : ProcessBudget) -> (0 issued : budget = Just grant) ->
               Artifact BackendCpu EmitExe budget

onNativeLink : Artifact backend emit budget -> Lazy (Build ()) -> Build ()
onNativeLink (LinkNative _ _) act = act
onNativeLink _ _ = pure ()

checkUnits : Artifact backend emit budget -> Nat -> Build ()
checkUnits (LinkNative _ _) _ = pure ()
checkUnits _ n = unless (n == 1) (throwE WrongUnits)

record Stage {0 src : SourceGraph hw imports} {0 image : Image src kind cg}
             (0 work : Distribution cg image) (0 emit : EmitKind) where
  constructor Staging
  env : Environment
  0 providers : rustLeaves env.imports = Right imports
  0 exact : src.intent ~=~ execution (Admitted env imports providers)
  0 target : env.profile = cg.target
  action : Artifact (hwBackend env.profile.hw) emit env.budget
  0 chosen : emit = env.cli.emit
  name : String
  0 named : name = src.intent.programName
  tracer : TimeTracer
  dir : String
  0 written : (stageLlvm kind cg image work dir).fst
  reactor : RustStack

-- No tool receives the user's output path. Relinks, debug symbols
-- and code signing all operate on the same private image.
productPath : Stage work emit -> String
productPath job = job.dir ++ "/module.image"

llvmTargetArgs : TargetProfile -> List String
llvmTargetArgs tp =
  ["-mtriple=" ++ targetTriple tp.targetId, "-mcpu=" ++ targetCpuFlag tp.targetId]
  ++ (if tp.features == "" then [] else ["-mattr=" ++ tp.features])

data OptOutput = IRText | IRBitcode | ThinSummary

-- Summary bitcode leaves optimization and cross-unit imports to lld's ThinLTO pool.
optArgs : Environment -> OptOutput -> String -> String -> List String
optArgs env output src dest =
  let passes = if env.cli.optimize then "-passes=default<O3>" else "-passes=verify"
      flags = case output of
        ThinSummary => ["-passes=verify", "--thinlto-bc"]
        IRBitcode => [passes]
        IRText => [passes, "-S"]
  in [env.tools.llvmDir ++ "/opt"] ++ flags ++ llvmTargetArgs env.profile ++ [src, "-o", dest]

llcArgs : Environment -> List String -> String -> String -> List String
llcArgs env flags src dest =
  [env.tools.llvmDir ++ "/llc"] ++ flags ++ llvmTargetArgs env.profile
  ++ ["-pass-remarks-analysis=prolog-epilog", if env.cli.optimize then "-O3" else "-O0", src, "-o", dest]

||| Stage 3b: Emit native `.o` with `-fstack-size-section`, PIE, and CPU mitigations.
emitObjArgs : ToolchainPaths -> TargetProfile -> Bool -> String -> String -> List String
emitObjArgs tc tp optimize inPath outObj =
  [ tc.llvmDir ++ "/clang"
  , "--target=" ++ targetTriple tp.targetId
  , "-Wno-override-module"
  , "-c"
  , "-fPIE"
  , "-fstack-size-section"
  , "-Rpass-analysis=prolog-epilog"
  , cpuFlagsForTarget tp
  , if optimize then "-O3" else "-O0"
  ]
  ++ tp.mitigationFlags
  ++ (if tp.isDarwin then [] else ["-ffunction-sections", "-fdata-sections"])
  ++ [inPath, "-o", outObj]

||| Stage 4: Read `.stack_sizes` section via `llvm-readobj --stack-sizes`.
readStackSizesArgs : ToolchainPaths -> String -> List String
readStackSizesArgs tc objPath =
  [tc.llvmDir ++ "/llvm-readobj", "--stack-sizes", objPath]

||| Bounded 512 MiB ThinLTO disk cache policy (24h expiry, 1h prune interval).
thinLtoCachePolicy : String
thinLtoCachePolicy = "cache_size_bytes=536870912:prune_after=86400s:prune_interval=3600s"

||| Target-specific `lld` incremental ThinLTO cache flags (Darwin Mach-O vs ELF).
thinLtoCacheArgs : TargetProfile -> FileName -> List String
thinLtoCacheArgs tp dir =
  if tp.isDarwin
    then ["-Wl,-cache_path_lto," ++ dir.text, "-Wl,--thinlto-cache-policy=" ++ thinLtoCachePolicy]
    else ["-Wl,--thinlto-cache-dir=" ++ dir.text, "-Wl,--thinlto-cache-policy=" ++ thinLtoCachePolicy]

data LinkMode : Bool -> Type where
  ThinUncached : (objsDir : String) -> LinkMode True
  ThinCached   : (cacheDir : FileName) -> (objsDir : String) -> LinkMode True
  Direct       : LinkMode False

-- Compile links using a `RuntimeMode`-verified `RuntimeLinkSet`.
linkCommand : (work : Distribution cg image) -> (opts : Stage work EmitExe) ->
              (budget : ProcessBudget) -> (0 issued : opts.env.budget = Just budget) ->
              LinkMode opts.env.cli.enableLto -> List String -> List String -> List String
linkCommand work opts budget _ mode rustArchives rtLinks =
  let tc     = opts.env.tools
      tp     = opts.env.profile
      dir    = opts.dir
      ltoLvl = if opts.env.cli.optimize then "3" else "0"
      objFlags : String -> List String
      objFlags objs =
        ["-Wl,-mllvm,-pass-remarks-analysis=prolog-epilog",
         if tp.isDarwin then "-Wl,-object_path_lto," ++ objs
         else "-Wl,-mllvm,-stack-size-section"]
         ++ (if tp.isDarwin then [] else ["-Wl,--lto-obj-path=" ++ objs ++ "/unit"])
      linkFlags : LinkMode flag -> List String
      linkFlags Direct = []
      linkFlags (ThinUncached objs) =
        ("-O" ++ ltoLvl) :: thinLtoFlags ltoLvl ++ objFlags objs
      linkFlags (ThinCached cache objs) =
        ("-O" ++ ltoLvl) :: thinLtoFlags ltoLvl ++ thinLtoCacheArgs tp cache ++ objFlags objs
  in [ tc.llvmDir ++ "/clang"
     , "--target=" ++ targetTriple tp.targetId
     , "-Wno-override-module"
     , "-fuse-ld=lld"
     , "-Wl,--threads=" ++ show (budgetProcesses budget)
     ]
     ++ linkFlags mode
     ++ (if tp.isDarwin then ["-Wl,-oso_prefix," ++ dir ++ "/"] else [])
     ++ tp.mitigationFlags
     ++ [cpuFlagsForTarget tp]
     ++ map (\sh => unitPath dir sh ".o") (codeUnits (partitionPlan work))
     ++ [dir ++ "/module.built.o"]
     ++ rustArchives
     ++ rtLinks
     ++ executableLayoutArgs tp
     ++ ["-o", productPath opts]

parentDir : String -> Maybe FileName
parentDir p = case break (== '/') (dropWhile (== '/') (reverse (unpack p))) of
  (_, []) => Nothing
  (_, _ :: rest) => fileName (if isNil rest then "/" else pack (reverse rest))

covering
ensureDirExists : HasIO io => String -> io ()
ensureDirExists dir = unless !(exists dir) $ do
  whenJust (parentDir dir) $ \up => when (up.text /= dir) (ensureDirExists up.text)
  ignore (createDir dir)

runStep : String -> List String -> Build String
runStep label = MkEitherT . map (mapFst ToolFailed) . runCommand label ""

-- Stop the clock before propagating a failed build step.
traceBuild : TimeTracer -> String -> String -> List (String, String) -> Build a -> Build a
traceBuild TracerOff _ _ _ act = act
traceBuild tr name cat detail act = MkEitherT (traceIO tr name cat detail (runEitherT act))

traceCgus : TimeTracer -> List CguShard -> List (String, String)
traceCgus TracerOff _ = []
traceCgus (TracerOn {}) units = [("cgus", show (length units))]

-- Count generated allocation sites, never executions. Charge the graph
-- scan to tracing itself so stage timings exclude observation overhead.
traceSites : TimeTracer -> UIRModule -> PipelineStats -> IO ()
traceSites TracerOff _ _ = pure ()
traceSites (TracerOn tr) m stats = do
  t0 <- nowMicros
  let (shared, fresh, writers) = foldl (\acc, f => foldl countSite acc f.nodes) (0,0,0) m.fns
      (tailCount, recCount) = writerCounts stats
      details = [("staticCafSites", show shared), ("ioRefSites", show fresh),
                 ("builderSites", show writers), ("tailWriters", show tailCount),
                 ("recursiveWriters", show recCount)]
  t1 <- nowMicros
  recordSpanUs tr "trace.output_graph" "trace" t0 t1 details
  where
    countSite : (Nat,Nat,Nat) -> UOpNode -> (Nat,Nat,Nat)
    countSite counts@(a,b,c) n = case n.instr of
      InstAlloc AllocCaf => (S a,b,c)
      InstAlloc AllocIORef => (a,S b,c)
      InstAlloc AllocBuilder => (a,b,S c)
      _ => counts

buildCguJob : Stage work EmitExe -> CguShard -> ParallelJob
buildCguJob opts sh =
  let env = opts.env
      dir = opts.dir
      tc = env.tools
      tp = env.profile
      ir = unitPath dir sh ".ll"
      obj = unitPath dir sh ".o"
      job = MkParallelJob ("cgu " ++ show sh.shardIdx) (ir ++ ".log")
      sizes = if tp.isDarwin then [] else [Invoke (readStackSizesArgs tc obj) (SaveStdout (unitPath dir sh ".ro.log"))]
  in if env.cli.enableLto
        then job (Invoke (optArgs env ThinSummary ir obj) Together) []
        else job (Invoke (emitObjArgs tc tp env.cli.optimize ir obj) (SaveStderr (unitPath dir sh ".warn.log"))) sizes

-- Consume every frame capture requested by the executed commands;
-- reject missing captures instead of silently skipping `Together`.
covering
collectCguStackFrames : Bool -> List ParallelJob -> Build (List FrameCapture)
collectCguStackFrames expectDirect = foldlM capture [] . concatMap (\j => j.first :: j.rest)
  where
    capture : List FrameCapture -> Concurrent.Process.Invocation -> Build (List FrameCapture)
    capture acc step = case step.capture of
      Together => if expectDirect
                    then throwE (MissingFrameReceipt (unwords step.args))
                    else pure acc
      SaveStderr path => do
        txt <- onFile (ReadFrames path) (readFile path)
        pure (Codegen txt :: acc)
      SaveStdout path => do
        txt <- onFile (ReadFrames path) (readFile path)
        pure (ElfReadObj path txt :: acc)

streamHashFile : FileUse -> String -> Build (Int, String)
streamHashFile use path = do
  Just buf <- newBuffer 65536 | Nothing => throwE (NoSpace 65536)
  onFile use $ withFile path Read pure $ \h => do
    Right sz <- fileSize h | Left err => pure (Left err)
    if sz < 0 then pure (Left FileReadError) else do
      (eOk, digest) <- withTtcInput $ \_, hasher => loop h buf hasher 0
      case eOk of
        Left err => pure (Left err)
        Right totalRead =>
          if totalRead == sz
            then pure (Right (sz, toHex digest))
            else pure (Left FileReadError)
  where
    loop : {0 s : Type} -> File -> Buffer -> Hasher s -> Int -> IO (Either FileError Int)
    loop h buf hasher acc = do
      Right got <- readBufferData h buf 0 65536 | Left err => pure (Left err)
      if got == 0 then pure (Right acc)
      else if got < 0 || got > 65536 then pure (Left FileReadError)
      else do
        Just sl <- slice buf 0 got | Nothing => pure (Left FileReadError)
        update hasher sl
        loop h buf hasher (acc + got)

sha256File : String -> Build String
sha256File path = do
  out <- runStep "sha256" ["sh", "-c", "if command -v sha256sum >/dev/null 2>&1; then sha256sum \"$1\"; else shasum -a 256 \"$1\"; fi", "_", path]
  let (digest :: _) = words out | [] => throwE (BadArchive path "empty sha256 output")
  pure digest

-- Stage Rust archives into private scratch and verify exact SHA-256 against
-- `rust2idris verify --native-bindings`, closing the T0->T2 swap TOCTOU.
stageRustArchives : Environment -> String -> Build (List String)
stageRustArchives env dir = case env.bindings of
  Nothing => pure []
  Just nb => go 0 (zip env.imports nb.archiveDigests)
  where
    go : Nat -> List (RustPackage, (String, String)) -> Build (List String)
    go _ [] = pure []
    go i ((pkg, (archPath, expectedSha)) :: rest) = do
      unless (pkg.archive == archPath) (throwE (BadArchive pkg.archive "archive binding mismatch"))
      let dst = dir ++ "/rust-lib-" ++ show i ++ ".a"
      ignore (runStep "stage Rust archive" ["/bin/cp", "--", pkg.archive, dst])
      actualSha <- sha256File dst
      unless (actualSha == expectedSha) (throwE (BadArchive pkg.archive "digest mismatch after verify"))
      (dst ::) <$> go (S i) rest

record CacheDirs where
  constructor MkCacheDirs
  lldDir     : FileName
  receiptDir : FileName

-- Keep lld's pruning directory strictly separate from PEI measurement receipts
-- so llvm::pruneCache can never evict receipts independently.
covering
openThinCacheDirs : FileName -> Build CacheDirs
openThinCacheDirs root = do
  let lldPath = root.text ++ "/lld-cache"
      peiPath = root.text ++ "/pei-receipts-v3"
  ensureDirExists lldPath
  ensureDirExists peiPath
  Right h1 <- openDir lldPath | Left err => throwE (FileFailed (WriteScratch lldPath) err)
  closeDir h1
  Right h2 <- openDir peiPath | Left err => throwE (FileFailed (WriteScratch peiPath) err)
  closeDir h2
  case (fileName lldPath, fileName peiPath) of
    (Just l, Just r) => pure (MkCacheDirs l r)
    _ => throwE BadCache

-- lld writes the exact backend objects, including cache hits. Its remarks
-- only describe cache misses. Receipts are returned pending and persisted
-- ONLY AFTER `chargeFrames` succeeds (prevents self-poisoning on Run 1 failure).
objectMeasurements : Maybe FileName -> String -> MachineRows -> List String ->
                     Build (FrameCapture, Maybe (String, String))
objectMeasurements Nothing _ fresh names =
  case sizesFor fresh names of
    Right text => pure (LinkedObject names text, Nothing)
    Left err   => throwE err
objectMeasurements (Just receiptDir) path fresh names = do
  (_, key) <- streamHashFile (ReadFrames path) path
  let recordPath = receiptDir.text ++ "/pei-" ++ key
      checksum : String -> Build String
      checksum text = do
        let n = stringByteLength text
            kLen = stringByteLength key
        Just buf <- newBuffer n | Nothing => throwE (NoSpace n)
        Just kb <- newBuffer kLen | Nothing => throwE (NoSpace kLen)
        setString buf 0 text
        setString kb 0 key
        rows <- wholeBuffer buf
        ks <- wholeBuffer kb
        (_, d) <- withTtcInput $ \_, h => do
          update h ks
          update h rows
        pure (toHex d)
  case sizesFor fresh names of
    Right text => do
      stamp <- checksum text
      pure (LinkedObject names text, Just (recordPath, stamp ++ "\n" ++ text))
    Left _ => do
      receipt <- readArtifact recordPath Nothing
      stored <- getString receipt 0 !(rawSize receipt)
      let (stamp, rest) = break (== '\n') (unpack stored)
      (_ :: body) <- pure rest | _ => throwE (CutFrames recordPath)
      let text = pack body
      unless (pack stamp == !(checksum text)) (throwE (UnreadFrames recordPath "object mismatch"))
      pure (LinkedObject names text, Nothing)

covering
linkedFrames : Environment -> StackPlan -> Maybe FileName -> String -> String ->
               Build (List FrameCapture, List (String, String))
linkedFrames env plan receiptDir dir log = do
  fresh <- liftEither (machineRows log)
  files <- onFile (ReadFrames dir) (listDir dir)
  when (null files) (throwE (MissingFrameReceipt dir))
  results <- for files $ \file => do
    let obj = dir ++ "/" ++ file
    -- ELF lld also saves a zero-byte slot for an unneeded backend.
    nonempty <- if env.profile.isDarwin then pure True else
      onFile (ReadFrames obj) $ withFile obj Read pure $ \h => do
        Right sz <- fileSize h | Left e => pure (Left e)
        pure (Right (sz > 0))
    if not nonempty then pure Nothing else do
      report <- runStep "llvm-nm" [env.tools.llvmDir ++ "/llvm-nm", "--defined-only", "-P", "--no-sort", obj]
      names <- case classifyObjectSymbols env.imports plan report of
        AllOwned ns        => pure ns
        UnownedSymbols bad => throwE (UnownedObjectSymbols obj bad)
      if not env.profile.isDarwin
        then do
          txt <- runStep "llvm-readobj" (readStackSizesArgs env.tools obj)
          pure (Just (ElfReadObj obj txt, Nothing))
        else do
          -- Never skip objects even when `names` is empty: unowned clones already failed above.
          if null names then pure Nothing
            else Just <$> objectMeasurements receiptDir obj fresh names
  let present = catMaybes results
  pure (LinkWarnings log :: map Builtin.fst present, catMaybes (map Builtin.snd present))

-- Object and assembly output have the same import obligations as a linked
-- executable. A wait can poll a child in another package. Closed, acyclic
-- Rust call graphs allow us to charge each frame once across all packages.
stackAccount : (work : Distribution cg image) -> Stage work emit -> Measured (stackPlan work) ->
               Either CompileError StackReport
stackAccount work opts observed = do
  base <- computeMaxStackBytes (stackPlan work) observed
  let extra = foldl chargePackage opts.reactor opts.env.imports
  pure (MkStackReport (maxOf extra.largest base.maxFrameBytes) (base.maxStackBytes + extra.depth))
  where
    charge : RustStack -> (String, Nat) -> RustStack
    charge acc (name, bound) =
      let size = maybe bound (maxOf bound) (smLookup name (frameSizes observed))
               + returnSlot opts.env.profile
      in MkRustStack (acc.depth + size) (maxOf size acc.largest)

    -- A slice occupies a pointer and a length at the call. Charge the
    -- flattened arguments outside the maximum of the two frame observations.
    chargeLeaf : RustStack -> RustLeaf -> RustStack
    chargeLeaf acc leaf =
      let used = charge acc (leaf.symbol, leaf.frameBytes)
          area = incomingArea Nothing opts.env.profile CCC leaf.result (rustParams leaf)
      in { depth := used.depth + area } used

    chargePackage : RustStack -> RustPackage -> RustStack
    chargePackage acc pkg = foldl chargeLeaf (foldl charge acc pkg.helpers) pkg.leaves

-- The provisional numbers in built.o are never stack evidence. A report
-- which can leave this stage must be computed for this distribution.
record Charge {0 work : Distribution cg image} (0 job : Stage work emit) where
  constructor Charged
  report : StackReport
  0 evidence : Measured (stackPlan work)
  0 exact : stackAccount work job evidence = Right report

chargeFrames : (work : Distribution cg image) -> (job : Stage work emit) ->
               List FrameCapture -> Either CompileError (Charge job)
chargeFrames work job captures = do
  measured <- claimBackendFrames job.env.imports (stackPlan work) captures
  check measured
  where
    check : Measured (stackPlan work) -> Either CompileError (Charge job)
    check sizes with (stackAccount work job sizes) proof priced
      _ | Left err = Left err
      _ | Right report = Right (Charged report sizes priced)

data Account : {0 work : Distribution cg image} -> {0 emit : EmitKind} -> Stage work emit -> Type where
  Printed : {0 job : Stage work EmitLlvm} -> Account job
  Sized : Charge job -> Account job

-- Only written units can feed a tool. All paths come from the staged
-- distribution, including single-unit and Wasm output.
covering
compileShards : (work : Distribution cg image) -> (opts : Stage work emit) ->
                (action : Artifact backend emit budget) -> (0 actual : action ~=~ opts.action) ->
                (0 granted : opts.env.budget = budget) -> Build (Account opts)
compileShards work opts action actual granted = do
  let works = codeUnits (partitionPlan work)
      dir = opts.dir
      baseTmp = dir ++ "/module"
      tc = opts.env.tools
      tp = opts.env.profile
      outPath = productPath opts
      bc = baseTmp ++ ".bc"
      raw = \sh => unitPath dir sh ".ll"
      priced : List FrameCapture -> String -> Build (Charge opts)
      priced = \extra, log => liftEither (chargeFrames work opts (Codegen log :: extra))
      assembly : CguShard -> List String -> String -> Build (Charge opts)
      assembly = \sh, flags, obj => do
        ignore (traceBuild opts.tracer "driver.opt" "driver" [] (runStep "opt" (optArgs opts.env IRBitcode (raw sh) bc)))
        sizes <- traceBuild opts.tracer "driver.llc" "driver" [] (runStep "llc" (llcArgs opts.env flags bc obj))
        ignore (removeFile (raw sh))
        ignore (removeFile bc)
        priced [] sizes
  case (action, works) of
    -- Fix live `--emit=llvm` bug: pass `raw sh` as input file path, not stdin.
    (LlvmText, [sh]) => do
      ignore (traceBuild opts.tracer "driver.opt" "driver" [] (runStep "opt" (optArgs opts.env IRText (raw sh) outPath)))
      ignore (removeFile (raw sh))
      pure Printed
    (NativeAsm, [sh]) => Sized <$> assembly sh ["-filetype=asm", "-relocation-model=pic"] outPath
    (NativeObj, [sh]) => do
      log <- traceBuild opts.tracer "driver.clang_obj" "driver" [] (runStep "clang(obj)" (emitObjArgs tc tp opts.env.cli.optimize (raw sh) outPath))
      ignore (removeFile (raw sh))
      section <- if tp.isDarwin then pure [] else
                   (\txt => [ElfReadObj outPath txt]) <$> traceBuild opts.tracer "driver.readobj" "driver" [] (runStep "llvm-readobj" (readStackSizesArgs tc outPath))
      Sized <$> priced section log
    (WebObj, [sh]) => Sized <$> assembly sh ["-filetype=obj"] outPath
    (WebAsm, [sh]) => Sized <$> assembly sh ["-filetype=asm"] outPath
    (WebLibrary, [sh]) => do
      let obj = baseTmp ++ ".o"
      account <- assembly sh ["-filetype=obj"] obj
      linkSet <- resolveLinkSet opts.env
      let exports = map ("--export=" ++) ["begin", "input", "run", "output", "length", "end"]
          (stackBytes, _) = builtStackPlan tp account.report.maxStackBytes account.report.maxFrameBytes
      traceBuild opts.tracer "driver.wasm_ld" "driver" [] $
        runStep "wasm-ld" ([tc.llvmDir ++ "/wasm-ld", "-mwasm64", "--threads=1", "--no-entry", "--export-memory", "--stack-first",
                    "-z", "stack-size=" ++ show stackBytes, "--fatal-warnings", "--gc-sections", "--strip-debug"] ++
                    exports ++ [obj] ++ linkSetPaths linkSet ++ ["-o", outPath])
      ignore (removeFile obj)
      pure (Sized account)
    (LinkNative budget issued, _ :: _) => Sized <$> link opts budget (trans granted issued) opts.env.cli.enableLto Refl
    _ => throwE WrongUnits
  where
    link : (opts : Stage work EmitExe) -> (grant : ProcessBudget) ->
           (0 issued : opts.env.budget = Just grant) -> (use : Bool) ->
           (0 selected : opts.env.cli.enableLto = use) -> Build (Charge opts)
    link opts grant issued use selected = do
      let tc = opts.env.tools
          tp = opts.env.profile
          base = opts.dir ++ "/module.built"
          units = codeUnits (partitionPlan work)
          object = emitObjArgs tc tp False (base ++ ".ll") (base ++ ".o")
          jobs = map (buildCguJob opts) units
          metadata : StackReport -> Build ()
          metadata r = onFile (WriteScratch (base ++ ".ll"))
            (writeFile (base ++ ".ll") (emitProgramBuiltIR tp opts.name r.maxStackBytes r.maxFrameBytes))
          bounds : StackReport -> (Nat, Nat)
          bounds r = builtStackPlan tp r.maxStackBytes r.maxFrameBytes
          counts = traceCgus opts.tracer units
          compile : List ParallelJob -> Build ()
          compile tasks = traceBuild opts.tracer "driver.compile_cgus" "driver" counts $ case opts.tracer of
            TracerOff => MkEitherT . map (mapFst ToolFailed) . runJobs grant $ tasks
            TracerOn tr => do
              receipts <- MkEitherT . map (mapFst ToolFailed) . runJobsTraced grant $ tasks
              liftIO (ingestProcessReceipts tr 2 "cgu" receipts)
          unlinkIr : Build ()
          unlinkIr = traverse_ (\sh => ignore (removeFile (unitPath opts.dir sh ".ll"))) units
          publishReceipts : List (String, String) -> Build ()
          publishReceipts = traverse_ $ \(recPath, body) => do
            let dir = maybe "." (.text) (parentDir recPath)
            tmp <- trim <$> runStep "temp frame receipt" ["mktemp", dir ++ "/.idris-pei.XXXXXX"]
            case !(liftIO (writeFile tmp body)) of
              Left _ => ignore (removeFile tmp)
              Right () => ignore (runCommand "publish object measurements" "" ["/bin/mv", "-f", "--", tmp, recPath])
          account : String -> Build (List FrameCapture, List (String, String)) -> Build (Charge opts)
          account phase collect = traceBuild opts.tracer "driver.stack_account" "driver" [("image", phase)] $ do
            (captures, pending) <- collect
            charge <- liftEither (chargeFrames work opts captures)
            publishReceipts pending
            pure charge
      linkSet <- resolveLinkSet opts.env
      rustArchives <- stageRustArchives opts.env opts.dir
      let rtPaths = linkSetPaths linkSet
          command : LinkMode use -> List String
          command mode = linkCommand work opts grant issued (rewrite selected in mode) rustArchives rtPaths
          runTracedLink : String -> String -> List String -> Build String
          runTracedLink phase label cmd = case opts.tracer of
            TracerOff => runStep label cmd
            TracerOn tr => traceBuild opts.tracer phase "driver" counts $ do
              let lldTrace = opts.dir ++ "/lld." ++ phase ++ ".json"
                  fullCmd = cmd ++ ["-Wl,--time-trace=" ++ lldTrace, "-Wl,--time-trace-granularity=500"]
              t0 <- liftIO nowMicros
              (out, mRec) <- MkEitherT (map (mapFst ToolFailed) (runCommandTraced label "" fullCmd))
              t1 <- liftIO nowMicros
              let (w0, w1) = maybe (t0, t1) (\r => (r.startUs, r.endUs)) mRec
              whenJust mRec (\r => liftIO (ingestProcessReceipts tr 2 phase [r]))
              liftIO (ingestLldTimeTrace tr lldTrace w0 w1)
              ignore (removeFile lldTrace)
              pure out
          relink : String -> Charge opts -> List String -> Build String
          relink phase c cmd = do
            metadata c.report
            ignore (runStep "clang(built.o)" object)
            runTracedLink phase "clang(lld)" cmd
          run : (flag : Bool) -> (LinkMode flag -> List String) -> Build (Charge opts)
          run False cmd = do
            compile jobs
            charge <- account "direct" $ do
              captures <- collectCguStackFrames True jobs
              unlinkIr
              pure (captures, [])
            charge <$ relink "driver.direct_link" charge (cmd Direct)
          run True cmd = do
            let initial = MkStackReport 0 0
            metadata initial
            compile (jobs ++ [MkParallelJob "built.o" (base ++ ".err.log") (Invoke object Together) []])
            unlinkIr
            mCache <- traverse openThinCacheDirs opts.env.cache
            let receiptDir = map (.receiptDir) mCache
                mkMode : String -> LinkMode True
                mkMode objs = case mCache of
                  Nothing => ThinUncached objs
                  Just cs => ThinCached cs.lldDir objs
                objects = opts.dir ++ "/lto_objs"
            onFile (WriteScratch objects) (createDir objects)
            let measure = linkedFrames opts.env (stackPlan work) receiptDir
            log <- runTracedLink "driver.thinlto_link" "clang(thinlto+lld)" (cmd (mkMode objects))
            charge <- account "initial" (measure objects log)
            if bounds charge.report == bounds initial then pure charge else do
              -- A relink creates a new image. Old frame rows cannot discharge it.
              let finalObjects = opts.dir ++ "/lto_final"
              onFile (WriteScratch finalObjects) (createDir finalObjects)
              finalLog <- relink "driver.thinlto_relink" charge (cmd (mkMode finalObjects))
              actual <- account "final" (measure finalObjects finalLog)
              if bounds actual.report == bounds charge.report then pure actual else throwE StackMoved
      run use command

-- The ISA flag lets LLVM use MTE. Process enforcement comes from the
-- signature on the final executable, after any stack-size relink.
taggedEntitlements : String
taggedEntitlements =
  "<plist version=\"1.0\"><dict>" ++
  "<key>com.apple.security.hardened-process</key><true/>" ++
  "<key>com.apple.security.hardened-process.enhanced-security-version-string</key><string>1</string>" ++
  "<key>com.apple.security.hardened-process.checked-allocations</key><true/>" ++
  "<key>com.apple.security.hardened-process.checked-allocations.enable-pure-data</key><true/>" ++
  "</dict></plist>"

-- Keep staging on the destination volume. Remove the exact known scratch
-- directories (including Mach-O `.dSYM` bundle levels) without magic depth caps.
covering
withScratch : Maybe FileName -> (String -> Build ()) -> Build ()
withScratch output build = do
  -- Darwin strips the object prefix after making debug paths absolute.
  Just cwd <- currentDir | Nothing => throwE (NoPlace StartDirectory)
  let args = case output of
        Nothing => []
        Just file =>
          let parent = maybe cwd (.text) (parentDir file.text)
              base = if isPrefixOf "/" parent then parent else cwd ++ "/" ++ parent
          in [base ++ "/.idris-llvm.XXXXXXXX"]
  dir <- trim <$> runStep "compiler working directory" (["mktemp", "-d", "--"] ++ args)
  result <- tryError (build dir)
  traverse_ removeFlatDir
    [ dir ++ "/lto_objs", dir ++ "/lto_final", dir ++ "/lto_relink"
    , dir ++ "/module.image.dSYM/Contents/Resources/DWARF"
    , dir ++ "/module.image.dSYM/Contents/Resources"
    , dir ++ "/module.image.dSYM/Contents", dir ++ "/module.image.dSYM", dir ]
  liftEither result
  where
    removeFlatDir : String -> Build ()
    removeFlatDir sub = do
      Right names <- listDir sub | Left _ => pure ()
      traverse_ (\f => ignore (removeFile (sub ++ "/" ++ f))) names
      removeDir sub

%default covering

||| The one place where a failed build is told to the user.
export
runBuild : Build a -> IO a
runBuild build = runEitherT build >>= either stop pure
  where
    stop : CompileError -> IO a
    stop (CheckerFailed status text) = ignore (fPutStrLn stderr text) >> exitWith status
    stop (MiddleEnd (ErrRefusal d)) = ignore (fPutStrLn stderr (formatDiag d)) >> exitWith (ExitFailure 3)
    stop e = ignore (fPutStrLn stderr ("idris-llvm: error: " ++ show e)) >> exitWith (ExitFailure 1)

export
targetProduct : TargetProfile -> SourceProduct
targetProduct tp = case hwBackend tp.hw of
  BackendWasm64 => PublicLibrary
  _             => MainProgram

-- A compiler invocation names one installed toolchain and runtime.
-- Explicit CLI flags (--llvm-bin, --gmp, --runtime-dir) take precedence so
-- hermetic build actions avoid recreating `.toolchain/` directory layouts.
requireToolchain : Maybe FileName -> Maybe FileName -> Maybe FileName -> Build ToolchainPaths
requireToolchain mLlvm mGmp mRt = do
  llvmDir <- case mLlvm of
    Just d => checkAbs "llvm-bin" d.text
    Nothing => (\r => r ++ "/.toolchain/llvm/bin") <$> requirePath "IDRIS_LLVM_ROOT"
  gmpPath <- case mGmp of
    Just p => checkAbs "gmp" p.text
    Nothing => (\r => r ++ "/.toolchain/sysroot/usr/lib/libgmp.a") <$> requirePath "IDRIS_LLVM_ROOT"
  rtDir <- case mRt of
    Just d => checkAbs "runtime-dir" d.text
    Nothing => requirePath "IDRIS_LLVM_RUNTIME_DIR"
  pure (MkToolchainPaths llvmDir rtDir gmpPath)
  where
    checkAbs : String -> String -> Build String
    checkAbs key dir = if isPrefixOf "/" dir then pure dir else throwE (MissingBinding key)

    requirePath : String -> Build String
    requirePath key = do
      Just dir <- getEnv key | Nothing => throwE (MissingBinding key)
      checkAbs key dir

readHostTarget : ToolchainPaths -> Build ConcreteTarget
readHostTarget tc = do
  let path = tc.runtimeDir ++ "/rust-target"
  txt <- trim <$> onFile (ReadHostTarget path) (readFile path)
  maybe (throwE (UnknownHost path txt)) pure (parseRuntimeHostTarget txt)

-- An explicit profile is sufficient for IR, assembly and unlinked objects.
-- Linking or admitting Rust providers also consumes the installed runtime.
data TargetUse = ProfileOnly | InstalledRuntime

resolveTarget : ToolchainPaths -> TargetUse -> TargetSpec -> Build TargetProfile
resolveTarget tc _ SpecHost = targetProfileFor <$> readHostTarget tc
resolveTarget _ ProfileOnly (SpecConcrete tid) = pure (targetProfileFor tid)
resolveTarget tc InstalledRuntime (SpecConcrete tid) = case targetBackend tid of
  BackendWasm64 => do
    let wasm = tc.runtimeDir ++ "/wasm64-unknown-unknown/libidris_rt.a"
    ok <- exists wasm
    if ok then pure (targetProfileFor tid) else throwE (MissingArtifact wasm)
  _ => do
    got <- readHostTarget tc
    if got == tid then pure (targetProfileFor tid)
                  else throwE (RuntimeTargetMismatch tid got)

export
runQuery : QueryKind -> TargetSpec -> Build ()
runQuery QueryHelp _ = putStr usageText
runQuery query spec = do
  tc <- requireToolchain Nothing Nothing Nothing
  let use = case query of QueryLinkFlags _ => InstalledRuntime; _ => ProfileOnly
  tp <- resolveTarget tc use spec
  case query of
    QueryCpuFlags => putStrLn (cpuFlagsForTarget tp)
    QueryTargetTriple => putStrLn (targetTriple tp.targetId)
    QueryLinkFlags request => do
      flags <- liftEither (linkFlagsForTarget tp request)
      putStrLn (flags ++ if hwBackend tp.hw == BackendWasm64 then "" else " " ++ tc.gmpArchive)
    QueryHelp => putStr usageText

stripSlash : String -> String
stripSlash s = case reverse (dropWhile (== '/') (reverse (unpack (trim s)))) of [] => "/"; cs => pack cs

resolveLtoCacheDir : LtoCachePolicy -> Maybe FileName
resolveLtoCacheDir LtoCacheDisabled  = Nothing
resolveLtoCacheDir (LtoCacheDir dir) = fileName (stripSlash dir.text)

parseDigestPairs : List String -> Maybe (List (String, String))
parseDigestPairs [] = Just []
parseDigestPairs (d :: a :: rest) = ((d, a) ::) <$> parseDigestPairs rest
parseDigestPairs [_] = Nothing

loadRust : HwTarget -> ToolchainPaths -> List String -> Build NativeBindings
loadRust hw tc paths = do
  Just cwd <- currentDir | Nothing => throwE (NoPlace RustDirectory)
  let dirs = map (\p => if isPrefixOf "/" p then p else cwd ++ "/" ++ p) paths
  ids <- runStep "Rust package verification"
    (["env", "IDRIS_LLVM_RUNTIME_DIR=" ++ tc.runtimeDir, "rust2idris", "verify",
      "--native-bindings", show (hwPageBytes hw)] ++ dirs)
  let (key :: rest) = words ids | [] => throwE BadRustReceipt
  Just pairs <- pure (parseDigestPairs rest) | Nothing => throwE BadRustReceipt
  unless (length key == 64 && all isHexDigit (unpack key) && length dirs == length pairs) $
    throwE BadRustReceipt
  loaded <- traverse load (zip dirs pairs)
  pure (MkNativeBindings key (map Builtin.fst loaded) (map Builtin.snd loaded))
  where
    load : (String, (String, String)) -> Build (RustPackage, (String, String))
    load (dir, (digest, archiveSha)) = do
      bs <- bufferData' !(readArtifact (dir ++ "/native/imports.r2i") Nothing)
      pkg <- liftEither (mapFst BadRustPackage (decodeRustPackage hw dir bs))
      unless (pkg.digest == digest) (throwE (RustChanged dir))
      unless (length archiveSha == 64 && all isHexDigit (unpack archiveSha)) (throwE BadRustReceipt)
      pure (pkg, (pkg.archive, archiveSha))

export
loadInputs : CompileCli -> SourceOptions -> Build BuildInputs
loadInputs (Command cli) cfg = do
  budget <- traverse (MkEitherT . map (mapFst BadBudget) . admitProcessBudget) cli.toolProcesses
  tc <- requireToolchain cli.llvmBinDir cli.gmpPath cli.runtimeDir
  -- Every native link carries a process grant. Only the Wasm library
  -- consumes an archive without one. Saving or replaying never changes that.
  let use = case (budget, cli.rustPackages) of
        (Nothing, []) => case (cli.delivery, cli.emit, targetBackend (resolveHost cli.targetSpec)) of
          (GenerateCode _, EmitExe, BackendWasm64) => InstalledRuntime
          _ => ProfileOnly
        _ => InstalledRuntime
  tp <- resolveTarget tc use cli.targetSpec
  let cache = resolveLtoCacheDir cli.ltoCache
  native <- if isNil cli.rustPackages then pure Nothing else Just <$> loadRust tp.hw tc cli.rustPackages
  bind (Located cli cfg tp tc cache native budget)
  where
    bind : Environment -> Build BuildInputs
    bind env with (rustLeaves env.imports) proof checked
      _ | Left err = throwE (RustConflict err)
      _ | Right imports = pure (Admitted env imports checked)

data OutputRoute : BackendKind -> ImageKind -> EmitKind -> Maybe ProcessBudget -> Type where
  InspectGraph : (0 inspect : emit = EmitUir) -> (0 localOnly : budget = Nothing) -> OutputRoute backend kind emit budget
  Submit : (0 permit : Managed backend kind) -> (0 physical : machineOutput emit = True) ->
           Artifact backend emit budget -> OutputRoute backend kind emit budget

destination : (backend : BackendKind) -> (kind : ImageKind) -> (emit : EmitKind) -> (budget : Maybe ProcessBudget) ->
              Either CompileError (OutputRoute backend kind emit budget)
destination _ _ EmitUir Nothing = Right (InspectGraph Refl Refl)
destination BackendMetal _ _ _ = Left MetalElsewhere
destination BackendPTX _ _ _ = Left PtxElsewhere
destination BackendCpu ProgramImage EmitExe (Just grant) = Right (Submit NativeImage Refl (LinkNative grant Refl))
destination BackendCpu ProgramImage EmitExe Nothing = Left NoBudget
destination BackendCpu ProgramImage EmitAsm Nothing = Right (Submit NativeImage Refl NativeAsm)
destination BackendCpu ProgramImage EmitObj Nothing = Right (Submit NativeImage Refl NativeObj)
destination BackendCpu ProgramImage EmitLlvm Nothing = Right (Submit NativeImage Refl LlvmText)
destination BackendWasm64 (LibraryImage _) EmitExe Nothing = Right (Submit PortableImage Refl WebLibrary)
destination BackendWasm64 (LibraryImage _) EmitAsm Nothing = Right (Submit PortableImage Refl WebAsm)
destination BackendWasm64 (LibraryImage _) EmitObj Nothing = Right (Submit PortableImage Refl WebObj)
destination BackendWasm64 (LibraryImage _) EmitLlvm Nothing = Right (Submit PortableImage Refl LlvmText)
destination _ _ _ _ = Left WrongImage

-- Resolve defaults and package output renaming before any capture,
-- notes or trace can open a path. Only text is eligible for stdout.
outputFile : Environment -> Maybe FileName
outputFile env =
  let p = env.cli.outputPath
      file = \def => fileName (if p == "" then def else p)
      text = if p == "" || p == "-" then Nothing else fileName p
  in case env.cli.delivery of
    RequestOnly => fileName p
    GenerateCode _ => case env.cli.emit of
      EmitExe => file (if hwBackend env.profile.hw == BackendWasm64 then "a.wasm" else "a.out")
      EmitObj => file "a.o"
      EmitUir => text
      EmitAsm => text
      EmitLlvm => text
      EmitKernel {} => fileName p

-- Compare directory identities even when neither basename exists yet.
-- Existing aliases must also be disjoint as files. Reject symlink sinks.
distinctFiles : Parsed -> Maybe FileName -> List String -> Build ()
distinctFiles cli output sources = do
  let req = case cli.delivery of GenerateCode (Just (_,p)) => Just p; _ => Nothing
      notes = case cli.optNotes of OptNotesFile p _ => Just p; _ => Nothing
      files = catMaybes [map (.text) output, req, notes, map (.text) cli.timeTrace]
  for_ files $ \p => do
    different cli.inputPath p
    ignore (runStep "output path must not be a symlink" ["/bin/test","!","-L",p])
    when !(exists p) (traverse_ (apart p) sources)
  disjoint files
  where
    apart : String -> String -> Build ()
    apart x y = ignore (runStep "overlapping compiler paths" ["/bin/test","!",x,"-ef",y])
    different : String -> String -> Build ()
    different x y = do
      apart x y
      when (toLower (baseName x) == toLower (baseName y)) $
        apart (maybe "." (.text) (parentDir x)) (maybe "." (.text) (parentDir y))
    disjoint : List String -> Build ()
    disjoint [] = pure ()
    disjoint (p :: ps) = traverse_ (different p) ps *> disjoint ps

-- A checker-only command has no implicit executable destination.
export
inspectOutputs : CompileCli -> List String -> Build ()
inspectOutputs (Command cli) sources =
  when (isJust cli.timeTrace) (distinctFiles cli Nothing sources)

-- A package rename changes the input, invalidating the old path check.
export
data Outputs : BuildInputs -> Type where
  Distinct : Outputs i

export
distinctOutputs : (i : BuildInputs) -> List String -> Build (Outputs i)
distinctOutputs (Admitted env _ _) sources =
  Distinct <$ distinctFiles env.cli (outputFile env) sources

-- Stack accounting alone cannot release a product. The only issuer
-- also completes the post-link steps for this particular private path.
prepareArtifact : (work : Distribution cg image) -> (job : Stage work emit) ->
                  Exists (\ready : Type => Build (Proven ready))
prepareArtifact work job = Evidence (Ready job) build
  where
    data Ready : Stage work emit -> Type where [noHints]
      Finished : (0 evidence : Account job) -> Ready job

    build : Build (Proven (Ready job))
    build = do
      approved <- compileShards work job job.action Refl Refl
      let cli = job.env.cli
          tp = job.env.profile
          path = productPath job
      onNativeLink job.action $ when (cli.debugInfo && tp.isDarwin) $ ignore $ traceBuild job.tracer "driver.dsymutil" "driver" []
        (runStep "dsymutil" ["/usr/bin/dsymutil", "--oso-prepend-path", job.dir, path, "-o", path ++ ".dSYM"])
      onNativeLink job.action $ when (isTaggedMacTarget tp.targetId) $ do
          let plist = job.dir ++ "/module.plist"
          onFile (WriteScratch plist) (writeFile plist taggedEntitlements)
          ignore $ traceBuild job.tracer "driver.codesign" "driver" []
            (runStep "sign tagged executable" ["/usr/bin/codesign", "--force", "--sign", "-",
                      "--timestamp=none", "--options", "runtime", "--entitlements", plist, path])
          ignore $ traceBuild job.tracer "driver.codesign_verify" "driver" []
            (runStep "verify tagged executable" ["/usr/bin/codesign", "--verify", "--strict", path])
      when cli.showStats $ do
        let detail = case approved of Printed => ""; Sized charge => " " ++ show charge.report
            extOpt = case externalOptBoundary job.env of
                       [] => "none"
                       ps => fastJoinBy "," (map show ps)
        onFile WriteStdout $ fPutStr stderr (describeTargetProfile tp
          ++ "llvm: cpus=" ++ maybe "none" (show . budgetProcesses) job.env.budget
          ++ " cgu=" ++ show cli.cguCount ++ detail ++ " ext-opt=" ++ extOpt ++ "\n")
      pure (Because (Finished approved))

verifyArtifactFile : String -> Build (Int, String)
verifyArtifactFile path = do
  (sz, digest) <- streamHashFile ReadCopy path
  unless (sz > 0) (throwE (ArtifactWriteFailed path))
  pure (sz, digest)

atomicWriteText : FileUse -> String -> String -> Build ()
atomicWriteText use path content = do
  Right _ <- liftIO (runCommand "output path must not be a symlink" "" ["/bin/test", "!", "-L", path])
    | Left err => throwE (ToolFailed err)
  Left _ <- liftIO (openDir path)
    | Right found => liftIO (closeDir found) >> throwE (OutputIsDirectory path)
  let dir = maybe "." (.text) (parentDir path)
  tmp <- trim <$> runStep "allocate temp output" ["mktemp", dir ++ "/.idris-out.XXXXXX"]
  when (tmp == "") (throwE (ArtifactWriteFailed path))
  let abort : CompileError -> Build a
      abort err = liftIO (ignore (removeFile tmp)) >> throwE err
  case !(liftIO (writeFile tmp content)) of
    Left err => abort (FileFailed use err)
    Right () => do
      Left _ <- liftIO (openDir path)
        | Right found => liftIO (closeDir found) >> abort (OutputIsDirectory path)
      Right _ <- liftIO (runCommand "publish output" "" ["/bin/mv", "-f", "--", tmp, path])
        | Left err => abort (ToolFailed err)
      Left _ <- liftIO (openDir path)
        | Right found => liftIO (closeDir found) >> throwE (OutputIsDirectory path)
      pure ()

deliver : (work : Distribution cg image) -> (job : Stage work emit) -> Build ()
deliver work job = do
  Because ready <- (prepareArtifact work job).snd
  publish ready
  where
    publish : (0 ready : (prepareArtifact work job).fst) -> Build ()
    publish _ = do
      let path = productPath job
      expected <- verifyArtifactFile path
      case outputFile job.env of
        Nothing => do
          text <- onFile ReadCopy (readFile path)
          onFile WriteStdout (fPutStr stdout text)
        Just destName => do
          let dest = destName.text
              hasDsym = case job.action of
                LinkNative _ _ => job.env.cli.debugInfo && job.env.profile.isDarwin
                _ => False
          Left _ <- openDir dest | Right found => do closeDir found; throwE (OutputIsDirectory dest)
          -- Check colliding `.dSYM` BEFORE moving the executable so a failure
          -- never overwrites `dest`.
          when hasDsym $
            ignore (runStep "existing dSYM" ["/bin/test", "!", "-e", dest ++ ".dSYM"])
          ignore (runStep "publish" ["/bin/mv", "-f", "--", path, dest])
          Left _ <- openDir dest | Right found => do closeDir found; throwE (OutputIsDirectory dest)
          actual <- verifyArtifactFile dest
          unless (actual == expected) (throwE (ArtifactWriteFailed dest))
          when hasDsym $
            ignore (runStep "publish dSYM" ["/bin/mv", "-f", "--", path ++ ".dSYM", dest ++ ".dSYM"])

public export 0
Translation : (0 i : BuildInputs) -> CheckedWorld -> Type
Translation i w = AdmittedSource i.profile.hw i.leaves (execution i) w

export
runModuleTraced : TimeTracer -> (i : BuildInputs) -> (0 paths : Outputs i) -> Exists (Translation i) -> Build ()
runModuleTraced tracer (Admitted env imports providers) _ (Evidence world (Element src agreement)) = do
  let 0 exact = Builtin.fst agreement
  delivery <- traceBuild tracer "driver.authorize_output" "driver" []
                (authorizeOutput env.profile.hw env.cli.outputPath src)
  when env.options.dumpUir $ putStr (printModuleAscii src.input.mod)
  Just permission <- pure delivery | Nothing => pure ()
  let cli = env.cli
      opts = optNotesConfigOf cli.optNotes
  dest <- liftEither (destination (hwBackend env.profile.hw) src.product env.cli.emit env.budget)
  inline <- stage "middle.defunc" (sizeOfModule src.input.mod)
              (\() => prepareFunctions opts env.profile.hw imports (subjectOf src))
  arrays <- stage "middle.inline_transitions_columns" [] inline
  scheduled <- stage "middle.arrays" [] arrays
  suspend <- stage "middle.rewrite_caf_writers" (sizeOfModule (arrayModule scheduled))
               (\() => finishProgram (subjectOf src) scheduled (\_, result => result))
  promote <- stage "middle.suspensions" [] suspend
  layout <- stage "middle.promotion_direct_results" [] promote
  allocate <- stage "middle.layout" [] layout
  reuse <- stage "middle.perceus_ownership" [] allocate
  loops <- stage "middle.reuse" [] reuse
  frames <- stage "middle.tail_counted" [] loops
  planned <- stage "middle.frames_verify" [] frames
  let mod = emissionModule planned
  liftIO (traceSites tracer mod (pipelineStats planned))
  when cli.showStats $ ignore (fPutStrLn stderr (show (pipelineStats planned)))
  when cli.dumpLayout $ ignore (fPutStr stderr (dumpLayoutTable (emissionLayouts planned)))
  case cli.optNotes of
    OptNotesNone        => pure ()
    OptNotesStderr _    => ignore (fPutStr stderr (renderOptNotesReport (pipelineOptNotes planned)))
    OptNotesFile path _ => atomicWriteText (WriteOptNotes path) path (renderOptNotesReport (pipelineOptNotes planned))
  case dest of
    InspectGraph _ _ =>
      let txt = printModuleAscii mod in
      if cli.outputPath == "" || cli.outputPath == "-"
        then onFile WriteStdout (fPutStr stdout txt) else atomicWriteText (WriteOutput cli.outputPath) cli.outputPath txt
    Submit permit physical action => do
      checkUnits action cli.cguCount
      let image = Rendering {src} {tp=env.profile} planned Refl permit permission (rewrite exact in physical)
      work <- liftEither =<< tracePure tracer "llvm.partition_stack" "llvm"
                (sizeOfModule mod) (\() => distribute src (llvmOptions src env.profile imports planned) image)
      reactor <- reactorFrames env.tools env.imports
      withScratch (outputFile env) $ \dir => do
        Because written <- traceBuild tracer "llvm.emit_write_shards" "llvm"
          (traceCgus tracer (codeUnits (partitionPlan work))) (stageLlvm src.product (llvmOptions src env.profile imports planned) image work dir).snd
        deliver work (Staging env providers exact Refl action Refl src.intent.programName Refl tracer dir written reactor)

  where
    sizeOfModule : UIRModule -> List (String, String)
    sizeOfModule input = case tracer of
      TracerOff => []
      _ => [("fns", show (length input.fns))]

    stage : String -> List (String, String) -> (() -> Either PipelineError a) -> Build a
    stage name detail run = liftEither . mapFst MiddleEnd =<< tracePure tracer name "middle" detail run
