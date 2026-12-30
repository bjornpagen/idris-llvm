-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris native LLVM 24 pipeline driver, hardware target descriptors,
||| CLI schema, compile-time acyclic stack-depth verification, and parallel
||| sharded CGU + ThinLTO + lld linking across all four first-class targets.
module UOp.Emit.Driver

import Concurrent.Parallel
import Control.WellFounded
import UOp.Pass.STTables
import Data.Buffer
import Data.DPair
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
import UOp.Emit.TimeTrace
import UOp.Pass.Pipeline
import UOp.Op
import UOp.Pass.Layout
import UOp.Rust
import public UOp.TargetProofs
import UOp.Literal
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

executableLayoutArgs : TargetProfile -> List String
executableLayoutArgs tp =
  let page = show (hwPageBytes tp.hw)
      policy = if tp.isDarwin then ["-Wl,-pie"]
               else ["-Wl,--push-state,--as-needed,-lm,--pop-state", "-pie",
                     "-Wl,-z,relro,-z,now,-z,noexecstack,-z,separate-code",
                     "-Wl,-z,max-page-size=" ++ page ++ ",-z,common-page-size=" ++ page]
  in policy ++ [if tp.isDarwin then "-Wl,-dead_strip" else "-Wl,--gc-sections", "-Wl,--icf=all"]

thinLtoFlags : String -> List String
thinLtoFlags lvl = ["-flto=thin", "-Wl,--lto-O" ++ lvl, "-Wl,--lto-CGO" ++ lvl]

linkFlagsForTarget : TargetProfile -> Maybe ProcessRequest -> Either CompileError String
linkFlagsForTarget tp request =
  let triple = "--target=" ++ targetTriple tp.targetId in
  case (hwBackend tp.hw, request) of
    (BackendWasm64, Nothing) => Right (triple ++ " -nostdlib -Wl,--no-entry -Wl,--export-memory")
    (BackendCpu, Just n) => Right (unwords (triple :: thinLtoFlags "2" ++ ["-fuse-ld=lld", "-Wl,--threads=" ++ show (requestedProcesses n)] ++ executableLayoutArgs tp))
    (BackendCpu, Nothing) => Left NoLinkBudget
    _ => Left NoLinkFlags

describeTargetProfile : TargetProfile -> String
describeTargetProfile tp =
  let tid = tp.targetId
      h = tp.hw
      fmtDims = \m, n, k => ", mma: " ++ show m ++ "x" ++ show n ++ "x" ++ show k
      fmtGpuMma : GpuMmaSpec -> String
      fmtGpuMma (MmaWarpAtom (MkMmaGeom m n k _ _ _)) = fmtDims m n k
      fmtGpuMma (MmaTcgen05Dense (MkTcgen05DenseInstr m n _ _) dk _) = fmtDims m n dk ++ " (tcgen05)"
      gpu = \g => "  page: " ++ show (pageSizeBytes g.pageSize) ++ "B, cache-line: " ++ show g.cacheLineBytes
               ++ "B, vector: " ++ show g.vectorBits ++ "b, warp: " ++ show g.warpWidth
               ++ ", shared-mem: " ++ show g.sharedMemBytes ++ "B" ++ fmtGpuMma g.mma ++ "\n"
      geom = case hwCaps h of
        CapsCpu c => "  page: " ++ show (pageSizeBytes c.pageSize) ++ "B, cache-line: " ++ show c.cacheLineBytes
                  ++ "B, vector: " ++ show c.vectorBits ++ "b" ++ maybe "" (\(MkMmaGeom m n k _ _ _) => fmtDims m n k) c.mma ++ "\n"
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
  ++ (case tp.mitigationFlags of
        [] => ""
        ms => "  mitigations: " ++ fastJoinBy " " ms ++ "\n")
  ++ geom ++ "  flags:" ++ (if flags == "" then "" else " " ++ flags) ++ "\n"

dumpLayoutTable : LayoutTable -> String
dumpLayoutTable lt = fastConcat $
  ("=== Physical ADT Layouts (" ++ targetName (hwTargetId lt.target) ++ ", DMP=" ++ (if hwHasDmp lt.target then "on" else "off") ++ ") ===\n")
  :: map dumpSum lt.sums
  where
    dumpSlot : FieldSlot -> String
    dumpSlot fs = "    off=" ++ show fs.byteOffset ++ " sz=" ++ show fs.byteSize ++ " logical=" ++ show fs.logicalIdx
               ++ (if fs.isDmpPtr then " [DMP-ptr] " else " [scalar]  ") ++ showTy fs.ty ++ "\n"
    dumpCtor : CtorLayout -> String
    dumpCtor cl = fastConcat $ ("  ctor #" ++ show cl.ctorId ++ (if ctorIsAtom cl then " [atom]" else " [cell]")
      ++ " size=" ++ show (ctorTotalBytes cl) ++ "B align=" ++ show (ctorAlign cl)
      ++ " dmpPtrs=" ++ show (ctorPtrFieldCount cl) ++ "\n") :: map dumpSlot (ctorFields cl)
    reprCounts : SumRepr -> (Nat, Nat)
    reprCounts (ScalarBits _ (SDEnum n)) = (0, n)
    reprCounts (NullablePtr _ _ (PPDirect _ _ _)) = (0, 1)
    reprCounts (ScalarBits _ (SDNiche _ _ _ _ _)) = (0, 1)
    reprCounts (InlineUnion (UTOption _ _) _ _) = (0, 1)
    reprCounts (NullablePtr atom lim (PPBoxed u)) = (if u == 0 then 1 else 0, lim)
    reprCounts _ = (0, 0)
    dumpSum : SumLayoutInfo -> String
    dumpSum si = let (u, n) = reprCounts si.repr in fastConcat $
      ("sum #" ++ show si.sumId ++ " [" ++ show (sumKind si) ++ "] maxCell=" ++ show si.maxCellBytes
       ++ "B untagged=" ++ show u ++ " niches=" ++ show n ++ " repr=" ++ show si.repr ++ "\n") :: map dumpCtor si.ctors

-- 2. Driver CLI Schema (representation-first: queries and builds are disjoint)

parseEmitKind : String -> Maybe EmitKind
parseEmitKind "exe" = Just EmitExe
parseEmitKind "obj" = Just EmitObj
parseEmitKind "llvm" = Just EmitLlvm
parseEmitKind "asm" = Just EmitAsm
parseEmitKind "uir" = Just EmitUir
parseEmitKind _ = Nothing

public export
data QueryKind = QueryHelp | QueryCpuFlags | QueryTargetTriple | QueryLinkFlags (Maybe ProcessRequest)

record Parsed where
  constructor Arguments
  inputPath, outputPath : String
  targetSpec     : TargetSpec
  emit           : EmitKind
  cguCount       : Nat
  toolProcesses  : Maybe ProcessRequest
  checkedRuntime, showStats, dumpLayout : Bool
  optNotes       : OptNotesTarget
  optimize, enableLto : Bool
  ltoCache       : Maybe FileName
  debugInfo      : Bool
  timeTrace      : Maybe FileName
  rustPackages   : List String
  llvmBinDir, gmpPath, runtimeDir : Maybe FileName
  delivery       : Delivery

export
data CompileCli = Command Parsed

export
(.inputPath) : CompileCli -> String
(.inputPath) (Command c) = c.inputPath

export
(.outputPath) : CompileCli -> String
(.outputPath) (Command c) = c.outputPath

export
(.timeTrace) : CompileCli -> Maybe FileName
(.timeTrace) (Command c) = c.timeTrace

public export
record SourceOptions where
  constructor MkSourceOptions
  sourceDir, prefixDir : Maybe FileName
  pkgPaths, packages : List String
  noPrelude, dumpUir, totalDefault, traceLower : Bool

public export data PackageAction = BuildPackage | InstallPackage
public export data SourceProduct = MainProgram | PublicLibrary
public export data SourceCommand = CheckDraft | DescribeAPI | Lower SourceProduct
public export
data CliAction
  = ActQuery QueryKind TargetSpec
  | ActPackage SourceOptions PackageAction CompileCli
  | ActSource SourceOptions SourceCommand CompileCli

data Selection = SelectLibrary | SelectCheck | SelectInterface | SelectPkg PackageAction String
data OutputSelection = ByTarget | RequestFile | OutputKind EmitKind

record RawCli where
  constructor MkRawCli
  query       : Maybe QueryKind
  inputPath   : Maybe FileName
  output      : OutputSelection
  saveRequest : Maybe (RequestUse, FileName)
  selection   : Maybe Selection
  source      : SourceOptions
  config      : Parsed

emptyRawCli : RawCli
emptyRawCli = MkRawCli Nothing Nothing ByTarget Nothing Nothing
  (MkSourceOptions Nothing Nothing [] [] False False False False)
  (Arguments "" "" SpecHost EmitExe 1 Nothing False False False OptNotesNone True True Nothing False Nothing [] Nothing Nothing Nothing (GenerateCode Nothing))

public export
usageText : String
usageText = fastUnlines
  [ "Usage: idris-llvm [options] <input.idr>", "", "Options:"
  , "  --check, -c                   Check the source without lowering"
  , "  --interface                   Read a draft from stdin and write IDRC"
  , "  --library                     Lower public operations for Wasm64"
  , "  --install-pkg, --build-pkg    Build a package and its declared native executable"
  , "  --prefix, --package-path      Set the package prefix or search path"
  , "  --source-dir <path>           Set the root of the source namespace"
  , "  -p, --package <name>          Import a package"
  , "  --no-prelude, --total         Suppress the Prelude or require totality"
  , "  --trace, --dump-uir           Trace lowering or print the source graph"
  , "  --emit=request -o <path>      Write the canonical request and stop"
  , "  --save-request=<path>         Save the canonical request and continue"
  , "  --replay-request=<path>       Require an exact match against current source and packages"
  , "  --target=<host|apple-m1..m6|apple-ipad|apple-iphone18-pro|aarch64-linux-4k|aarch64-linux-16k|zen3|zen4|zen5|" ++ fastJoinBy "|" (map show allGpuProfiles) ++ "|wasm64-unknown-unknown>"
  , "  --emit=<exe|obj|llvm|asm|uir>"
  , "  --tool-processes=N            Positive tool budget for native links and link flags"
  , "  --cgu=N                       Exact number of nonempty codegen units (default: 1)"
  , "  -o <path>                     Output file path"
  , "  --checked                     Link libidris_rt_checked.a (leak/UAF checks)"
  , "  --no-opt                      Disable LLVM O3 optimization"
  , "  --rust-package <dir>          Verify and link a Rust2Idris native package"
  , "  --no-lto                      Disable ThinLTO (still links with lld)"
  , "  --lto-cache=<dir>             Enable ThinLTO incremental cache in <dir> (default: disabled)"
  , "  --no-lto-cache                Disable incremental ThinLTO cache"
  , "  --llvm-bin=<dir>              Explicit absolute path to LLVM bin directory"
  , "  --gmp=<path>                  Explicit absolute path to libgmp.a"
  , "  --runtime-dir=<dir>           Explicit absolute path to runtime archive directory"
  , "  -g, --debug                   Emit DWARF v4 line/inline debug info (and .dSYM on macOS)"
  , "  --time-trace=<path.json>      Write Chrome/Perfetto/Tracy JSON phase trace"
  , "  --stats                       Print target, CGU, layout, and stack-size stats"
  , "  --dump-layout                 Print DMP pointer-first and niche ADT layouts"
  , "  --opt-notes[=<path>]          Emit structured optimization notes (stderr or file)"
  , "  --opt-notes-filter=<substr>   Filter optimization notes by function name substring"
  , "  --print-cpu-flags             Print target clang CPU flags and exit"
  , "  --print-target-triple         Print target LLVM triple and exit"
  , "  --print-link-flags            Print target ThinLTO+lld linker flags and exit"
  , "  --help                        Show this help message" ]

export
parseCli : List String -> Either UsageError CliAction
parseCli args = go args emptyRawCli
  where
    delivery : RawCli -> Either UsageError Delivery
    delivery r = case (r.output, r.saveRequest) of
      (RequestFile, Just _) => Left SaveAndRequest
      (RequestFile, Nothing) => if r.config.outputPath == "" || r.config.outputPath == "-" then Left RequestPath else Right RequestOnly
      (_, Just (use, path)) => if path.text == r.config.outputPath || path.text == "-" then Left SavePath else Right (GenerateCode (Just (use, path.text)))
      _ => Right (GenerateCode Nothing)

    sourceAction : SourceProduct -> RawCli -> Parsed -> Either UsageError CliAction
    sourceAction product r cli = delivery r >>= \dest => pure (ActSource r.source (Lower product) (Command ({ delivery := dest } cli)))

    finishInput : RawCli -> String -> Either UsageError CliAction
    finishInput r inp =
      let bk = targetBackend (resolveHost r.config.targetSpec)
          em = case r.output of
                 OutputKind kind => kind
                 _ => EmitExe
          cli = {inputPath := inp, emit := em} r.config
          nativeLink = case em of
                         EmitExe => bk == BackendCpu
                         _ => False
          noLink = case (r.selection, r.output) of
                     (Just SelectCheck, _) => True
                     (Just SelectInterface, _) => True
                     (_, RequestFile) => True
                     _ => not nativeLink
          inspect = \cmd => case (r.output, r.saveRequest, r.config.outputPath) of
            (ByTarget, Nothing, "") => Right (ActSource r.source cmd (Command cli))
            _ => Left InspectionOutput
      in if noLink && isJust cli.toolProcesses then Left ProcessesUnused else case r.selection of
          Just (SelectPkg cmd _) => case (r.output, r.saveRequest, r.config.outputPath) of
            (ByTarget, Nothing, "") => if nativeLink then Right (ActPackage r.source cmd (Command cli)) else Left PackageTarget
            _ => Left PackageFile
          Just SelectCheck => inspect CheckDraft
          Just SelectInterface => inspect DescribeAPI
          Just SelectLibrary => sourceAction PublicLibrary r cli
          Nothing => if isSuffixOf ".idr" inp then sourceAction MainProgram r cli else Left RequestSource

    finish : RawCli -> Either UsageError CliAction
    finish r = case (r.query, r.inputPath, r.selection) of
      (Just (QueryLinkFlags _), _, _) => Right (ActQuery (QueryLinkFlags r.config.toolProcesses) r.config.targetSpec)
      (Just q, _, _) => if isJust r.config.toolProcesses then Left ProcessesUnused else Right (ActQuery q r.config.targetSpec)
      (_, Nothing, Just (SelectPkg _ path)) => finishInput r path
      (_, Just _, Just (SelectPkg _ _)) => Left PackageFile
      (_, Nothing, _) => Left NoInput
      (_, Just inp, _) => finishInput r inp.text

    select : Selection -> RawCli -> Either UsageError RawCli
    select cmd r = maybe (Right ({selection := Just cmd} r)) (const (Left ManyActions)) r.selection

    setOutput : String -> RawCli -> Either UsageError RawCli
    setOutput "request" r = Right ({output := RequestFile} r)
    setOutput name r = maybe (Left (UnknownEmit name)) (\k => Right ({output := OutputKind k} r)) (parseEmitKind name)

    optFilter : OptNotesTarget -> String
    optFilter OptNotesNone = ""
    optFilter (OptNotesStderr f) = f
    optFilter (OptNotesFile _ f) = f

    setOptFilter : String -> OptNotesTarget -> OptNotesTarget
    setOptFilter pat (OptNotesFile p _) = OptNotesFile p pat
    setOptFilter pat _ = OptNotesStderr pat

    named : ValuePlace -> String -> Either UsageError FileName
    named place = maybe (Left (EmptyPath place)) Right . fileName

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
        "--lto-cache" => Just $ withPath (\d => { config->ltoCache := Just d })
        "--llvm-bin" => Just $ withPath (\d => { config->llvmBinDir := Just d })
        "--gmp" => Just $ withPath (\d => { config->gmpPath := Just d })
        "--runtime-dir" => Just $ withPath (\d => { config->runtimeDir := Just d })
        "--save-request" => Just $ req Save
        "--replay-request" => Just $ req Revalidate
        "--time-trace" => Just $ withPath (\d => { config->timeTrace := Just d })
        "--opt-notes" => Just $ withPath (\d, r => { config->optNotes := OptNotesFile d.text (optFilter r.config.optNotes) } r)
        "--opt-notes-filter" => Just $ pureSet (\v, r => { config->optNotes := setOptFilter v r.config.optNotes } r)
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
      [ ("--total", { source->totalDefault := True }), ("--no-prelude", { source->noPrelude := True })
      , ("--dump-uir", { source->dumpUir := True }), ("--trace", { source->traceLower := True })
      , ("--print-cpu-flags", { query := Just QueryCpuFlags }), ("--print-target-triple", { query := Just QueryTargetTriple })
      , ("--print-link-flags", { query := Just (QueryLinkFlags Nothing) }), ("--checked", { config->checkedRuntime := True })
      , ("--stats", { config->showStats := True }), ("--debug", { config->debugInfo := True }), ("-g", { config->debugInfo := True })
      , ("--dump-layout", { config->dumpLayout := True }), ("--opt-notes", \r => { config->optNotes := OptNotesStderr (optFilter r.config.optNotes) } r)
      , ("--no-opt", { config->optimize := False }), ("--no-lto", { config->enableLto := False })
      , ("--no-lto-cache", { config->ltoCache := Nothing }) ]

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
            [] => Left (MissingValue arg)
          Nothing => if isPrefixOf "-" arg then (case break (== '=') (unpack arg) of
            (k, '=' :: cs) => maybe (Left (UnknownOption arg)) (\apply => apply (pack cs) (Beside (pack k)) r >>= go rest) (valueOption (pack k))
            _ => Left (UnknownOption arg))
            else maybe (go rest ({ inputPath := fileName arg } r)) (const (Left ManyInputs)) r.inputPath

-- 3. Toolchain, Environment, and Pure IR/Command Builders

record ToolchainPaths where
  constructor MkToolchainPaths
  llvmDir, runtimeDir, gmpArchive : String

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
  runtimePkg : Maybe RustPackage
  bindings : Maybe NativeBindings
  budget : Maybe ProcessBudget

namespace Environment
  (.imports) : Environment -> List RustPackage
  (.imports) env = maybe [] (\p => [p]) env.runtimePkg ++ maybe [] (.providers) env.bindings

externalOptSummary : Environment -> String
externalOptSummary env =
  let opt = env.cli.optimize
      o3 = if opt then "opt-O3" else ""
      llc = if opt then "llc-O3" else "llc-O0"
      ps = case env.cli.emit of
        EmitLlvm => [o3 | opt]
        EmitAsm => [o3 | opt] ++ [llc]
        EmitObj => [o3 | opt] ++ [llc]
        EmitExe => if hwBackend env.profile.hw == BackendWasm64 then [o3 | opt] ++ [llc, "wasm-ld-gc-strip"]
                   else if env.cli.enableLto then ["opt-thinlto-bc", if opt then "lld-thinlto-O2" else "lld-thinlto-O0", "lld-gc-sections"]
                   else [o3 | opt] ++ [llc, "lld-gc-sections"]
        _ => []
  in case ps of
       [] => "none"
       _ => fastJoinBy "," ps

record RuntimeLink where
  constructor Linking
  bitcode : Maybe (String, String)
  libraries : List String

builtStackPlan : TargetProfile -> Nat -> Nat -> (Nat, Nat)
builtStackPlan _ maxStackBytes maxFrameBytes = (maxOf (maxStackBytes + 65536) 131072, maxOf maxFrameBytes 4096)

emitProgramBuiltIR : TargetProfile -> String -> Nat -> Nat -> String
emitProgramBuiltIR tp progName maxStackBytes maxFrameBytes =
  let nameLen = length (unpack progName)
      (stackBytes, frameBytes) = builtStackPlan tp maxStackBytes maxFrameBytes
      (flagsLine, flagDefs) = picPieFlags 0
  in unlines $
       [ formatModuleHeader tp.targetId "idris_rt_program_built"
       , "@__idris_prog_name = private unnamed_addr constant [" ++ show nameLen ++ " x i8] c\"" ++ escapeLlvmString progName ++ "\", align 1"
       , "@idris_rt_program_built = dso_local constant { i64, i64, i64, ptr, i64 } { i64 "
         ++ show stackBytes ++ ", i64 " ++ show frameBytes ++ ", i64 65536, ptr @__idris_prog_name, i64 " ++ show nameLen ++ " }, align 8"
       , ""
       , flagsLine ] ++ map (\(i, body) => "!" ++ show i ++ " = " ++ body) flagDefs

record RustStack where
  constructor MkRustStack
  depth, largest : Nat

covering
reactorFrames : ToolchainPaths -> List RustPackage -> Build RustStack
reactorFrames tc packages =
  if not (any (.usesReactor) packages) then pure (MkRustStack 0 0) else do
    text <- onFile ReadReactorStack (readFile (tc.runtimeDir ++ "/reactor-stack"))
    let [Just depth, Just frame] = map parseDecNat (lines (trim text)) | _ => throwE BadReactorStack
    if depth >= frame && frame > 0 then pure (MkRustStack depth frame) else throwE BadReactorStack

export
data BuildInputs : Type where
  Admitted : (env : Environment) -> (leaves : RustRegistry) -> (0 exact : rustLeaves env.imports = Right leaves) -> BuildInputs

export
(.command) : BuildInputs -> CompileCli
(.command) (Admitted env _ _) = Command env.cli

export
(.options) : BuildInputs -> SourceOptions
(.options) (Admitted env _ _) = env.options

export
(.profile) : BuildInputs -> TargetProfile
(.profile) (Admitted env _ _) = env.profile

export
(.leaves) : BuildInputs -> RustRegistry
(.leaves) (Admitted _ leaves _) = leaves

export
(.imports) : BuildInputs -> List RustPackage
(.imports) (Admitted env _ _) = env.imports

export
(.bindings) : BuildInputs -> Maybe NativeBindings
(.bindings) (Admitted env _ _) = env.bindings

export
namedOutput : String -> BuildInputs -> BuildInputs
namedOutput out (Admitted (Located cli cfg tp tc cache rtPkg native budget) leaves exact) =
  Admitted (Located ({ outputPath := out } cli) cfg tp tc cache rtPkg native budget) leaves exact

baseName : String -> String
baseName "-" = "a.out"
baseName p = case lastSegment p of
  "" => "a.out"
  name => name

export
execution : (i : BuildInputs) -> Execution i.profile.hw i.leaves
execution inputs@(Admitted env _ _) = let c = env.cli in
  Requested c.cguCount env.budget c.checkedRuntime c.optimize c.debugInfo c.enableLto
            (map (.digest) env.imports) c.emit (baseName c.outputPath) c.delivery (BoundInputs inputs)

data Artifact : BackendKind -> EmitKind -> Maybe ProcessBudget -> Type where
  LlvmText : Artifact backend EmitLlvm Nothing
  NativeAsm : Artifact BackendCpu EmitAsm Nothing
  NativeObj : Artifact BackendCpu EmitObj Nothing
  WebLibrary : Artifact BackendWasm64 EmitExe Nothing
  WebAsm : Artifact BackendWasm64 EmitAsm Nothing
  WebObj : Artifact BackendWasm64 EmitObj Nothing
  LinkNative : (grant : ProcessBudget) -> (0 issued : budget = Just grant) -> Artifact BackendCpu EmitExe budget

checkUnits : Artifact backend emit budget -> Nat -> Build ()
checkUnits (LinkNative _ _) _ = pure ()
checkUnits _ n = unless (n == 1) (throwE WrongUnits)

record Stage {0 src : SourceGraph hw imports} {0 image : Image src cg}
             (0 work : Distribution cg image) (0 emit : EmitKind) where
  constructor Staging
  env : Environment
  0 providers : rustLeaves env.imports = Right imports
  0 exact : src.intent ~=~ execution (Admitted env imports providers)
  action : Artifact (hwBackend env.profile.hw) emit env.budget
  name : String
  tracer : TimeTracer
  dir : String
  0 written : (stageLlvm cg image work dir).fst
  reactor : RustStack

productPath : Stage work emit -> String
productPath job = job.dir ++ "/module.image"

llvmTargetArgs : TargetProfile -> List String
llvmTargetArgs tp = ["-mtriple=" ++ targetTriple tp.targetId, "-mcpu=" ++ targetCpuFlag tp.targetId]
  ++ (if tp.features == "" then [] else ["-mattr=" ++ tp.features])

data OptOutput = IRText | IRBitcode | ThinSummary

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

emitObjArgs : ToolchainPaths -> TargetProfile -> Bool -> String -> String -> List String
emitObjArgs tc tp optimize inPath outObj =
  [ tc.llvmDir ++ "/clang", "--target=" ++ targetTriple tp.targetId, "-Wno-override-module", "-c", "-fPIE"
  , "-fstack-size-section", "-Rpass-analysis=prolog-epilog", cpuFlagsForTarget tp, if optimize then "-O3" else "-O0" ]
  ++ tp.mitigationFlags ++ (if tp.isDarwin then [] else ["-ffunction-sections", "-fdata-sections"]) ++ [inPath, "-o", outObj]

readStackSizesArgs : ToolchainPaths -> String -> List String
readStackSizesArgs tc objPath = [tc.llvmDir ++ "/llvm-readobj", "--stack-sizes", objPath]

thinLtoCachePolicy : String
thinLtoCachePolicy = "cache_size_bytes=536870912:prune_after=86400s:prune_interval=3600s"

thinLtoScratchPolicy : String
thinLtoScratchPolicy = "cache_size_bytes=2147483648:prune_after=86400s:prune_interval=3600s"

thinLtoCacheArgs : TargetProfile -> String -> FileName -> List String
thinLtoCacheArgs tp policy dir =
  [ if tp.isDarwin then "-Wl,-cache_path_lto," ++ dir.text else "-Wl,--thinlto-cache-dir=" ++ dir.text
  , "-Wl,--thinlto-cache-policy=" ++ policy ]

data LinkMode = Direct | ThinLto (Maybe (FileName, String)) String

linkCommand : (work : Distribution cg image) -> (opts : Stage work EmitExe) ->
              (budget : ProcessBudget) -> LinkMode -> List String -> RuntimeLink -> List String
linkCommand work opts budget mode rustArchives rtLinks =
  let tc = opts.env.tools
      tp = opts.env.profile
      dir = opts.dir
      ltoLvl = if opts.env.cli.optimize then "2" else "0"
      linkFlags = case mode of
        Direct => []
        ThinLto mCache objs =>
          let cacheFlags = maybe [] (\(cDir, pol) => thinLtoCacheArgs tp pol cDir) mCache
              objFlags = "-Wl,-mllvm,-pass-remarks-analysis=prolog-epilog" ::
                (if tp.isDarwin then ["-Wl,-object_path_lto," ++ objs] else ["-Wl,-mllvm,-stack-size-section", "-Wl,--lto-obj-path=" ++ objs ++ "/unit"])
          in ("-O" ++ ltoLvl) :: thinLtoFlags ltoLvl ++ cacheFlags ++ objFlags
  in [tc.llvmDir ++ "/clang", "--target=" ++ targetTriple tp.targetId, "-Wno-override-module", "-fuse-ld=lld", "-Wl,--threads=" ++ show (budgetProcesses budget)]
     ++ linkFlags ++ (if tp.isDarwin then ["-Wl,-oso_prefix," ++ dir ++ "/"] else []) ++ tp.mitigationFlags
     ++ [cpuFlagsForTarget tp] ++ maybe [] (\(path, _) => [path]) rtLinks.bitcode
     ++ map (\sh => unitPath dir sh ".o") (codeUnits (partitionPlan work))
     ++ [dir ++ "/module.built.o"] ++ rustArchives ++ rtLinks.libraries ++ executableLayoutArgs tp ++ ["-o", productPath opts]

parentDir : String -> Maybe FileName
parentDir p = if isInfixOf "/" p then fileName (parentDirOf p) else Nothing

covering
ensureDirExists : HasIO io => String -> io ()
ensureDirExists dir = unless !(exists dir) $ do
  whenJust (parentDir dir) $ \up => when (up.text /= dir) (ensureDirExists up.text)
  ignore (createDir dir)

toolCall : IO (Either ToolFailure a) -> Build a
toolCall = MkEitherT . map (mapFst ToolFailed)

runStep : String -> List String -> Build String
runStep label = toolCall . runCommand label ""

traceBuild : TimeTracer -> String -> String -> List (String, String) -> Build a -> Build a
traceBuild TracerOff _ _ _ act = act
traceBuild tr name cat detail act = MkEitherT (traceLazyIO tr name cat detail (runEitherT act))

traceCgus : TimeTracer -> List (CguShard m lays) -> List (String, String)
traceCgus TracerOff _ = []
traceCgus (TracerOn {}) units = [("cgus", show (length units))]

traceSites : TimeTracer -> UIRModule -> PipelineStats -> IO ()
traceSites TracerOff _ _ = pure ()
traceSites (TracerOn tr) m stats = do
  t0 <- nowMicros
  let (shared, fresh, writers) = foldl (\acc, f => foldl countSite acc f.nodes) (0, 0, 0) m.fns
      (tailCount, recCount) = writerCounts stats
  t1 <- nowMicros
  recordSpanUs tr "trace.output_graph" "trace" t0 t1
    [("staticCafSites", show shared), ("ioRefSites", show fresh), ("builderSites", show writers), ("tailWriters", show tailCount), ("recursiveWriters", show recCount)]
  where
    countSite : (Nat, Nat, Nat) -> UOpNode -> (Nat, Nat, Nat)
    countSite (a, b, c) n = case n.instr of
      InstAlloc AllocCaf => (S a, b, c)
      InstAlloc AllocIORef => (a, S b, c)
      InstAlloc AllocBuilder => (a, b, S c)
      _ => (a, b, c)

buildCguJob : Stage work EmitExe -> CguShard m lays -> ParallelJob
buildCguJob opts sh =
  let env = opts.env
      tc = env.tools
      tp = env.profile
      ir = unitPath opts.dir sh ".ll"
      obj = unitPath opts.dir sh ".o"
      job = MkParallelJob ("cgu " ++ show sh.shardIdx) (ir ++ ".log")
      sizes = if tp.isDarwin then [] else [Invoke (readStackSizesArgs tc obj) (SaveStdout (unitPath opts.dir sh ".ro.log"))]
  in if env.cli.enableLto then job (Invoke (optArgs env ThinSummary ir obj) Together) []
     else job (Invoke (emitObjArgs tc tp env.cli.optimize ir obj) (SaveStderr (unitPath opts.dir sh ".warn.log"))) sizes

covering
collectCguStackFrames : Bool -> List ParallelJob -> Build (List FrameCapture)
collectCguStackFrames expectDirect = foldlM capture [] . concatMap (\j => j.first :: j.rest)
  where
    capture : List FrameCapture -> Concurrent.Process.Invocation -> Build (List FrameCapture)
    capture acc step = case step.capture of
      Together => if expectDirect then throwE (MissingFrameReceipt (unwords step.args)) else pure acc
      SaveStderr path => do
        txt <- onFile (ReadFrames path) (readFile path)
        cap <- liftEither (captureCodegen txt)
        pure (cap :: acc)
      SaveStdout path => do
        txt <- onFile (ReadFrames path) (readFile path)
        cap <- liftEither (captureElfReadObj path txt)
        pure (cap :: acc)

sha256File : String -> Build String
sha256File path = do
  out <- runStep "sha256" ["sh", "-c", "if [ \"$(uname -s)\" = Darwin ]; then if [ -x /opt/local/bin/gsha256sum ]; then /opt/local/bin/gsha256sum \"$1\"; elif command -v gsha256sum >/dev/null 2>&1; then gsha256sum \"$1\"; else shasum -a 256 \"$1\"; fi; else sha256sum \"$1\"; fi", "_", path]
  let (digest :: _) = words out | [] => throwE (BadArchive path "empty sha256 output")
  pure digest

stageVerified : String -> String -> String -> Build ()
stageVerified source dst expectedSha = do
  ignore (runStep "stage link input" ["/bin/cp", "--", source, dst])
  actualSha <- sha256File dst
  unless (actualSha == expectedSha) (throwE (BadArchive source "digest mismatch after verify"))

readRuntimeManifest : Environment -> Build String
readRuntimeManifest env = do
  let manifest = env.tools.runtimeDir ++ "/runtime-manifest.sha256"
  bytes <- readArtifact manifest Nothing
  getString bytes 0 !(rawSize bytes)

stageManifestFile : Environment -> String -> String -> String -> Build (String, String)
stageManifestFile env manifestText dst name = do
  let manifest = env.tools.runtimeDir ++ "/runtime-manifest.sha256"
      src = env.tools.runtimeDir ++ "/" ++ name
      digestFor : List String -> List String
      digestFor [d, file] = if file == name then [d] else []
      digestFor _ = []
  [sha] <- pure (concatMap (digestFor . words) (lines manifestText))
    | _ => throwE (BadArchive manifest ("missing or duplicate digest for " ++ name))
  stageVerified src dst sha
  pure (dst, sha)

-- Pin every runtime input to `runtime-manifest.sha256` across release, checked, and direct links.
stageRuntime : Environment -> String -> Build RuntimeLink
stageRuntime env dir = do
  let rt = \f => env.tools.runtimeDir ++ "/" ++ f
      lib = if env.cli.checkedRuntime then "libidris_rt_checked.a" else "libidris_rt.a"
  unless !(exists (rt lib)) (throwE (MissingArtifact (rt lib)))
  manifestText <- readRuntimeManifest env
  (archive, _) <- stageManifestFile env manifestText (dir ++ "/" ++ lib) lib
  if not env.cli.checkedRuntime && env.cli.enableLto then do
    thin <- stageManifestFile env manifestText (dir ++ "/idris_rt.thin.o") "idris_rt.thin.o"
    pure (Linking (Just thin) [archive])
   else pure (Linking Nothing [archive])

stageWasmRuntime : Environment -> String -> Build String
stageWasmRuntime env dir = do
  let name = "wasm64-unknown-unknown/libidris_rt.a"
      wasm = env.tools.runtimeDir ++ "/" ++ name
  unless !(exists wasm) (throwE (MissingArtifact wasm))
  manifestText <- readRuntimeManifest env
  (staged, _) <- stageManifestFile env manifestText (dir ++ "/libidris_rt_wasm.a") name
  pure staged

stageRustArchives : Environment -> String -> Build (List String)
stageRustArchives env dir = case env.bindings of
  Nothing => pure []
  Just nb => do
    unless (length nb.providers == length nb.archiveDigests) (throwE BadRustReceipt)
    go 0 (zip nb.providers nb.archiveDigests)
  where
    go : Nat -> List (RustPackage, (String, String)) -> Build (List String)
    go _ [] = pure []
    go i ((pkg, (archPath, expectedSha)) :: rest) = do
      unless (pkg.archive == archPath) (throwE (BadArchive pkg.archive "archive binding mismatch"))
      let dst = dir ++ "/rust-lib-" ++ show i ++ ".a"
      stageVerified pkg.archive dst expectedSha
      (dst ::) <$> go (S i) rest

record CacheDirs where
  constructor MkCacheDirs
  lldDir, receiptDir : FileName
  policy : String

covering
openThinCacheDirs : String -> FileName -> Build CacheDirs
openThinCacheDirs policy root = do
  let lldPath = root.text ++ "/lld-cache-v4"
      peiPath = root.text ++ "/pei-receipts-v4"
      touchDir : String -> Build ()
      touchDir p = do
        ensureDirExists p
        Right h <- openDir p | Left err => throwE (FileFailed (WriteScratch p) err)
        closeDir h
  touchDir lldPath >> touchDir peiPath
  case (fileName lldPath, fileName peiPath) of
    (Just l, Just r) => pure (MkCacheDirs l r policy)
    _ => throwE BadCache

objectMeasurements : ObjectOwner -> Maybe FileName -> String -> MachineRows -> List String -> Build (FrameCapture, Maybe (String, String))
objectMeasurements owner Nothing _ fresh names = do
  cap <- liftEither (captureFreshObject owner fresh names)
  pure (cap, Nothing)
objectMeasurements owner (Just receiptDir) path fresh names = do
  (_, objectKey) <- streamHashFile (ReadFrames path) path
  let key = case owner of
        ProgramTask => objectKey
        RuntimeTask digest => digest ++ "-" ++ objectKey
      recordPath = receiptDir.text ++ "/pei-" ++ key
      checksum : String -> Build String
      checksum text = do
        let payload = key ++ text
            n = stringByteLength payload
        Just buf <- newBuffer n | Nothing => throwE (NoSpace n)
        liftIO (setString buf 0 payload)
        Right (_, d) <- liftIO (hashBufferSlice buf 0 n) | Left err => throwE (FileFailed (ReadFrames path) err)
        pure d
  case sizesFor fresh names of
    Right text => do
      stamp <- checksum text
      cap <- liftEither (captureFreshObject owner fresh names)
      pure (cap, Just (recordPath, stamp ++ "\n" ++ text))
    Left _ => do
      receipt <- readArtifact recordPath Nothing
      stored <- getString receipt 0 !(rawSize receipt)
      let (stamp, rest) = break (== '\n') (unpack stored)
      (_ :: body) <- pure rest | _ => throwE (CutFrames recordPath)
      let text = pack body
      unless (pack stamp == !(checksum text)) (throwE (UnreadFrames recordPath "object mismatch"))
      cap <- liftEither (captureLinkedObject owner names text)
      pure (cap, Nothing)

covering
linkedFrames : RuntimeLink -> Environment -> StackPlan -> Maybe FileName -> String -> String -> Build (List FrameCapture, List (String, String))
linkedFrames runtime env plan receiptDir dir log = do
  fresh <- liftEither (machineRows log)
  files <- onFile (ReadFrames dir) (listDir dir)
  -- LLD reserves task zero for regular LTO. The first Thin input keeps
  -- task one even if the backend schedules it last or uses its cache.
  let arch = pack (takeWhile (/= '-') (unpack (targetTriple env.profile.targetId)))
      task : Nat -> String
      task i = if env.profile.isDarwin then show i ++ "." ++ arch ++ ".lto.o" else "unit" ++ show i
      count = maybe env.cli.cguCount (const (S env.cli.cguCount)) runtime.bitcode
      seen = foldl (\m, f => smInsert f () m) smEmpty files
  for_ [1..count] $ \i =>
    unless (isJust (smLookup (task i) seen)) (throwE (MissingFrameReceipt (task i)))
  results <- for files $ \file => do
    let obj = dir ++ "/" ++ file
        owner = case runtime.bitcode of
          Just (_, digest) => if file == task 1 then RuntimeTask digest else ProgramTask
          Nothing => ProgramTask
    nonempty <- if env.profile.isDarwin then pure True else
      onFile (ReadFrames obj) $ withFile obj Read pure $ \h => map (map (> 0)) (fileSize h)
    if not nonempty && file == "unit" then pure Nothing else do
      report <- runStep "llvm-nm" [env.tools.llvmDir ++ "/llvm-nm", "--defined-only", "-P", "--no-sort", obj]
      case classifyObjectSymbols owner env.imports plan report of
        UnownedSymbols bad => throwE (UnownedObjectSymbols obj bad)
        AllOwned [] => case owner of
          RuntimeTask _ => throwE (MissingFrameReceipt obj)
          ProgramTask => pure Nothing
        AllOwned names =>
          if env.profile.isDarwin then Just <$> objectMeasurements owner receiptDir obj fresh names
          else do
            txt <- runStep "llvm-readobj" (readStackSizesArgs env.tools obj)
            cap <- liftEither (captureElfObject owner obj txt names)
            pure (Just (cap, Nothing))
  let present = catMaybes results
  pure (map Builtin.fst present, catMaybes (map Builtin.snd present))

stackAccount : (work : Distribution cg image) -> Stage work emit -> Measured (stackPlan work) -> Either CompileError StackReport
stackAccount work opts observed = do
  base <- computeMaxStackBytes (stackPlan work) observed
  extra <- foldlM chargePackage opts.reactor opts.env.imports
  pure (MkStackReport (maxOf extra.largest base.maxFrameBytes) (base.maxStackBytes + extra.depth))
  where
    charge : RustStack -> (String, Nat) -> RustStack
    charge acc (name, bound) =
      let size = maybe bound (maxOf bound) (smLookup name (frameSizes observed)) + returnSlot opts.env.profile
      in MkRustStack (acc.depth + size) (maxOf size acc.largest)
    chargeLeaf : RustStack -> RustLeaf -> Either CompileError RustStack
    chargeLeaf acc leaf = do
      let used = charge acc (leaf.symbol, leaf.frameBytes)
      inArea <- mapFst (BrokenGraph . ErrAdmitVerify) (rustIncomingArea opts.env.profile leaf.result (rustParams leaf))
      Right ({ depth := used.depth + inArea } used)
    chargePackage : RustStack -> RustPackage -> Either CompileError RustStack
    chargePackage acc pkg = foldlM chargeLeaf (foldl charge acc pkg.helpers) pkg.leaves

record Charge {0 work : Distribution cg image} (0 job : Stage work emit) where
  constructor Charged
  report : StackReport
  0 evidence : Measured (stackPlan work)
  0 exact : stackAccount work job evidence = Right report

chargeFrames : (work : Distribution cg image) -> (job : Stage work emit) -> List FrameCapture -> Either CompileError (Charge job)
chargeFrames work job captures = claimBackendFrames job.env.imports (stackPlan work) captures >>= check
  where
    check : Measured (stackPlan work) -> Either CompileError (Charge job)
    check sizes with (stackAccount work job sizes) proof priced
      _ | Left err = Left err
      _ | Right report = Right (Charged report sizes priced)

data Account : {0 work : Distribution cg image} -> {0 emit : EmitKind} -> Stage work emit -> Type where
  Printed : {0 job : Stage work EmitLlvm} -> Account job
  Sized : Charge job -> Account job

discardTemp : String -> Build ()
discardTemp path = liftIO (ignore (removeFile path))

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
      raw : {0 m : UIRModule} -> {0 lays : LayoutTable} -> CguShard m lays -> String
      raw sh = unitPath dir sh ".ll"
      priced : List FrameCapture -> String -> Build (Charge opts)
      priced = \extra, log => liftEither (captureCodegen log >>= \cap => chargeFrames work opts (cap :: extra))
      assembly : {0 m : UIRModule} -> {0 lays : LayoutTable} -> CguShard m lays -> List String -> String -> Build (Charge opts)
      assembly = \sh, flags, obj => do
        ignore (traceBuild opts.tracer "driver.opt" "driver" [] (runStep "opt" (optArgs opts.env IRBitcode (raw sh) bc)))
        sizes <- traceBuild opts.tracer "driver.llc" "driver" [] (runStep "llc" (llcArgs opts.env flags bc obj))
        discardTemp (raw sh)
        discardTemp bc
        priced [] sizes
  case (action, works) of
    (LlvmText, [sh]) => do
      -- opt prints its input name as ModuleID. Keep the private scratch path out of the artifact.
      ignore (traceBuild opts.tracer "driver.opt" "driver" [] (toolCall (runCommand "opt" (raw sh) (optArgs opts.env IRText "-" outPath))))
      discardTemp (raw sh) >> pure Printed
    (NativeAsm, [sh]) => Sized <$> assembly sh ["-filetype=asm", "-relocation-model=pic"] outPath
    (NativeObj, [sh]) => do
      log <- traceBuild opts.tracer "driver.clang_obj" "driver" [] (runStep "clang(obj)" (emitObjArgs tc tp opts.env.cli.optimize (raw sh) outPath))
      discardTemp (raw sh)
      section <- if tp.isDarwin then pure [] else do
        txt <- traceBuild opts.tracer "driver.readobj" "driver" [] (runStep "llvm-readobj" (readStackSizesArgs tc outPath))
        cap <- liftEither (captureElfReadObj outPath txt)
        pure [cap]
      Sized <$> priced section log
    (WebObj, [sh]) => Sized <$> assembly sh ["-filetype=obj"] outPath
    (WebAsm, [sh]) => Sized <$> assembly sh ["-filetype=asm"] outPath
    (WebLibrary, [sh]) => do
      let obj = baseTmp ++ ".o"
      account <- assembly sh ["-filetype=obj"] obj
      wasm <- stageWasmRuntime opts.env opts.dir
      let (stackBytes, _) = builtStackPlan tp account.report.maxStackBytes account.report.maxFrameBytes
      ignore $ traceBuild opts.tracer "driver.wasm_ld" "driver" [] $
        runStep "wasm-ld" ([tc.llvmDir ++ "/wasm-ld", "-mwasm64", "--threads=1", "--no-entry", "--export-memory", "--stack-first",
          "-z", "stack-size=" ++ show stackBytes, "--fatal-warnings", "--gc-sections", "--strip-debug"]
          ++ map ("--export=" ++) ["begin", "input", "run", "output", "length", "end"] ++ [obj, wasm, "-o", outPath])
      discardTemp obj >> pure (Sized account)
    (LinkNative budget _, _ :: _) => Sized <$> link opts budget
    _ => throwE WrongUnits
  where
    link : (opts : Stage work EmitExe) -> (grant : ProcessBudget) -> Build (Charge opts)
    link opts grant = do
      let tc = opts.env.tools
          tp = opts.env.profile
          base = opts.dir ++ "/module.built"
          units = codeUnits (partitionPlan work)
          object = emitObjArgs tc tp False (base ++ ".ll") (base ++ ".o")
          jobs = map (buildCguJob opts) units
          counts = traceCgus opts.tracer units
          metadata = \r => onFile (WriteScratch (base ++ ".ll")) (writeFile (base ++ ".ll") (emitProgramBuiltIR tp opts.name r.maxStackBytes r.maxFrameBytes))
          bounds = \r => builtStackPlan tp r.maxStackBytes r.maxFrameBytes
          compile : List ParallelJob -> Build ()
          compile tasks = traceBuild opts.tracer "driver.compile_cgus" "driver" counts $ case opts.tracer of
            TracerOff => toolCall (runJobs grant tasks)
            TracerOn tr => toolCall (runJobsTraced grant tasks) >>= liftIO . ingestProcessReceipts tr 2 "cgu"
          unlinkIr : Build ()
          unlinkIr = traverse_ (\sh => discardTemp (unitPath opts.dir sh ".ll")) units
          account : String -> Build (List FrameCapture, List (String, String)) -> Build (Charge opts)
          account phase collect = traceBuild opts.tracer "driver.stack_account" "driver" [("image", phase)] $ do
            (captures, pending) <- collect
            charge <- liftEither (chargeFrames work opts captures)
            traverse_ (\(recPath, body) =>
              case !(liftIO (atomicWriteRaw ".idris-pei" recPath body)) of
                Right () => pure ()
                Left err => ignore (fPutStrLn stderr ("idris-llvm: warning: cannot write PEI receipt '" ++ recPath ++ "': " ++ show err))) pending
            pure charge
      rtPaths <- stageRuntime opts.env opts.dir
      rustArchives <- stageRustArchives opts.env opts.dir
      let command : LinkMode -> List String
          command mode = linkCommand work opts grant mode rustArchives rtPaths
          runTracedLink : String -> String -> List String -> Build String
          runTracedLink phase label cmd = case opts.tracer of
            TracerOff => runStep label cmd
            TracerOn tr => traceBuild opts.tracer phase "driver" counts $ do
              (out, mRec) <- toolCall (runCommandTraced label "" cmd)
              whenJust mRec (\r => liftIO (ingestProcessReceipts tr 2 phase [r]))
              pure out
          relink : String -> Charge opts -> List String -> Build String
          relink = \phase, c, cmd => discardTemp (productPath opts) >> metadata c.report >> ignore (runStep "clang(built.o)" object) >> runTracedLink phase "clang(lld)" cmd
      case opts.env.cli.enableLto of
        False => do
          compile jobs
          charge <- account "direct" $ do
            captures <- collectCguStackFrames True jobs
            unlinkIr
            pure (captures, [])
          charge <$ relink "driver.direct_link" charge (command Direct)
        True => do
          let initial = MkStackReport 0 0
          metadata initial
          compile (jobs ++ [MkParallelJob "built.o" (base ++ ".err.log") (Invoke object Together) []])
          unlinkIr
          mCache <- case opts.env.cache of
            Just root => Just <$> openThinCacheDirs thinLtoCachePolicy root
            Nothing => maybe (pure Nothing) (\d => Just <$> openThinCacheDirs thinLtoScratchPolicy d)
                         (fileName (opts.dir ++ "/relink-cache"))
          let lldDir = map (\c => (c.lldDir, c.policy)) mCache
              objects = opts.dir ++ "/lto_objs"
              measure = linkedFrames rtPaths opts.env (stackPlan work) (map (.receiptDir) mCache)
          onFile (WriteScratch objects) (createDir objects)
          log <- runTracedLink "driver.thinlto_link" "clang(thinlto+lld)" (command (ThinLto lldDir objects))
          charge <- account "initial" (measure objects log)
          if bounds charge.report == bounds initial then pure charge else do
            let finalObjects = opts.dir ++ "/lto_final"
            onFile (WriteScratch finalObjects) (createDir finalObjects)
            finalLog <- relink "driver.thinlto_relink" charge (command (ThinLto lldDir finalObjects))
            actual <- account "final" (measure finalObjects finalLog)
            if bounds actual.report == bounds charge.report then pure actual else throwE StackMoved

taggedEntitlements : String
taggedEntitlements =
  "<plist version=\"1.0\"><dict>"
  ++ "<key>com.apple.security.hardened-process</key><true/>"
  ++ "<key>com.apple.security.hardened-process.enhanced-security-version-string</key><string>1</string>"
  ++ "<key>com.apple.security.hardened-process.checked-allocations</key><true/>"
  ++ "<key>com.apple.security.hardened-process.checked-allocations.enable-pure-data</key><true/>"
  ++ "</dict></plist>"

covering
withScratch : Maybe FileName -> (String -> Build ()) -> Build ()
withScratch output build = do
  Just cwd <- currentDir | Nothing => throwE (NoPlace StartDirectory)
  let args = case output of
        Nothing => []
        Just file => let parent = maybe cwd (.text) (parentDir file.text)
                     in [(if isPrefixOf "/" parent then parent else cwd ++ "/" ++ parent) ++ "/.idris-llvm.XXXXXXXX"]
  dir <- trim <$> runStep "compiler working directory" (["mktemp", "-d", "--"] ++ args)
  result <- tryError (build dir)
  removeDirTree dir
  liftEither result
  where
    removeDirTree : String -> Build ()
    removeDirTree sub = do
      Right names <- listDir sub | Left _ => pure ()
      traverse_ (\f => when (f /= "." && f /= "..") $ do
        let p = sub ++ "/" ++ f
        case !(liftIO (removeFile p)) of
          Right () => pure ()
          Left _ => removeDirTree p) names
      removeDir sub

%default covering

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
  _ => MainProgram

requireToolchain : Maybe FileName -> Maybe FileName -> Maybe FileName -> Build ToolchainPaths
requireToolchain mLlvm mGmp mRt = do
  let checkAbs : String -> String -> Build String
      checkAbs = \key, dir => if isPrefixOf "/" dir then pure dir else throwE (MissingBinding key)
      fromEnv : String -> Build String
      fromEnv = \key => getEnv key >>= maybe (throwE (MissingBinding key)) (checkAbs key)
  llvmDir <- maybe ((\r => r ++ "/.toolchain/llvm/bin") <$> fromEnv "IDRIS_LLVM_ROOT") (checkAbs "llvm-bin" . (.text)) mLlvm
  gmpPath <- maybe ((\r => r ++ "/.toolchain/sysroot/usr/lib/libgmp.a") <$> fromEnv "IDRIS_LLVM_ROOT") (checkAbs "gmp" . (.text)) mGmp
  rtDir <- maybe (fromEnv "IDRIS_LLVM_RUNTIME_DIR") (checkAbs "runtime-dir" . (.text)) mRt
  pure (MkToolchainPaths llvmDir rtDir gmpPath)

readHostTarget : ToolchainPaths -> Build ConcreteTarget
readHostTarget tc = do
  let path = tc.runtimeDir ++ "/rust-target"
  txt <- trim <$> onFile (ReadHostTarget path) (readFile path)
  maybe (throwE (UnknownHost path txt)) pure (parseRuntimeHostTarget txt)

data TargetUse = ProfileOnly | InstalledRuntime

resolveTarget : ToolchainPaths -> TargetUse -> TargetSpec -> Build TargetProfile
resolveTarget tc _ SpecHost = targetProfileFor <$> readHostTarget tc
resolveTarget _ ProfileOnly (SpecConcrete tid) = pure (targetProfileFor tid)
resolveTarget tc InstalledRuntime (SpecConcrete tid) = case targetBackend tid of
  BackendWasm64 => let wasm = tc.runtimeDir ++ "/wasm64-unknown-unknown/libidris_rt.a" in
    exists wasm >>= \ok => if ok then pure (targetProfileFor tid) else throwE (MissingArtifact wasm)
  _ => readHostTarget tc >>= \got => if got == tid then pure (targetProfileFor tid) else throwE (RuntimeTargetMismatch tid got)

export
runQuery : QueryKind -> TargetSpec -> Build ()
runQuery QueryHelp _ = putStr usageText
runQuery query spec = do
  tc <- requireToolchain Nothing Nothing Nothing
  let use = case query of
              QueryLinkFlags _ => InstalledRuntime
              _ => ProfileOnly
  tp <- resolveTarget tc use spec
  case query of
    QueryCpuFlags => putStrLn (cpuFlagsForTarget tp)
    QueryTargetTriple => putStrLn (targetTriple tp.targetId)
    QueryLinkFlags request => do
      flags <- liftEither (linkFlagsForTarget tp request)
      putStrLn flags
    QueryHelp => putStr usageText

stripSlash : String -> String
stripSlash s = case reverse (dropWhile (== '/') (reverse (unpack (trim s)))) of
  [] => "/"
  cs => pack cs

resolveLtoCacheDir : Maybe FileName -> Maybe FileName
resolveLtoCacheDir m = m >>= \dir => fileName (stripSlash dir.text)

parseDigestPairs : List String -> Maybe (List (String, String))
parseDigestPairs [] = Just []
parseDigestPairs (d :: a :: rest) = ((d, a) ::) <$> parseDigestPairs rest
parseDigestPairs [_] = Nothing

loadRust : HwTarget -> ToolchainPaths -> List String -> Build NativeBindings
loadRust hw tc paths = do
  Just cwd <- currentDir | Nothing => throwE (NoPlace RustDirectory)
  let dirs = map (\p => if isPrefixOf "/" p then p else cwd ++ "/" ++ p) paths
  ids <- runStep "Rust package verification"
    (["env", "IDRIS_LLVM_RUNTIME_DIR=" ++ tc.runtimeDir, "rust2idris", "verify", "--native-bindings", show (hwPageBytes hw)] ++ dirs)
  let (key :: rest) = words ids | [] => throwE BadRustReceipt
  Just pairs <- pure (parseDigestPairs rest) | Nothing => throwE BadRustReceipt
  unless (length key == 64 && all isHexDigit (unpack key) && length dirs == length pairs) $ throwE BadRustReceipt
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
  let use = case (budget, cli.rustPackages) of
        (Nothing, []) => case (cli.delivery, cli.emit, targetBackend (resolveHost cli.targetSpec)) of
          (GenerateCode _, EmitExe, BackendWasm64) => InstalledRuntime
          _ => ProfileOnly
        _ => InstalledRuntime
  tp <- resolveTarget tc use cli.targetSpec
  rtPkg <- case hwBackend tp.hw of
    BackendCpu => do
      let path = tc.runtimeDir ++ "/idris_rt.r2i"
      bs <- bufferData' !(readArtifact path Nothing)
      let check = case use of { ProfileOnly => MatchCpuProfile; InstalledRuntime => MatchExactTarget }
      Just <$> liftEither (mapFst BadRustPackage (decodeRustPackageFor check tp.hw tc.runtimeDir bs))
    BackendWasm64 => do
      let path = tc.runtimeDir ++ "/wasm64-unknown-unknown/idris_rt.r2i"
      bs <- bufferData' !(readArtifact path Nothing)
      Just <$> liftEither (mapFst BadRustPackage (decodeRustPackage tp.hw tc.runtimeDir bs))
    _ => pure Nothing
  native <- if isNil cli.rustPackages then pure Nothing else Just <$> loadRust tp.hw tc cli.rustPackages
  bind (Located cli cfg tp tc (resolveLtoCacheDir cli.ltoCache) rtPkg native budget)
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

distinctFiles : Parsed -> Maybe FileName -> List String -> Build ()
distinctFiles cli output sources = do
  let req = case cli.delivery of
              GenerateCode (Just (_, p)) => Just p
              _ => Nothing
      notes = case cli.optNotes of
                OptNotesFile p _ => Just p
                _ => Nothing
      files = catMaybes [map (.text) output, req, notes, map (.text) cli.timeTrace]
      dirs = catMaybes [map (\o => o.text ++ ".dSYM") output, map (\o => o.text ++ ".idris-build") output]
  for_ files $ \p => do
    different cli.inputPath p
    preflightPath "output path must not be a symlink" p
    when !(exists p) (traverse_ (apart p) sources)
  for_ dirs $ \d => do
    different cli.inputPath d
    ignore (runStep "output directory must not be a symlink" ["/bin/test", "!", "-L", d])
    when !(exists d) (traverse_ (apart d) sources)
    traverse_ (different d) files
  disjoint files
  where
    apart : String -> String -> Build ()
    apart x y = ignore (runStep "overlapping compiler paths" ["/bin/test", "!", x, "-ef", y])
    different : String -> String -> Build ()
    different x y = apart x y >> when (toLower (baseName x) == toLower (baseName y))
      (apart (maybe "." (.text) (parentDir x)) (maybe "." (.text) (parentDir y)))
    disjoint : List String -> Build ()
    disjoint [] = pure ()
    disjoint (p :: ps) = traverse_ (different p) ps *> disjoint ps

export
inspectOutputs : CompileCli -> List String -> Build ()
inspectOutputs (Command cli) sources = when (isJust cli.timeTrace) (distinctFiles cli Nothing sources)

export
data Outputs : BuildInputs -> Type where
  Distinct : Outputs i

export
distinctOutputs : (i : BuildInputs) -> List String -> Build (Outputs i)
distinctOutputs (Admitted env _ _) sources = Distinct <$ distinctFiles env.cli (outputFile env) sources

verifyArtifactFile : String -> Build (Int, String)
verifyArtifactFile path = do
  (sz, digest) <- streamHashFile ReadCopy path
  unless (sz > 0) (throwE (ArtifactWriteFailed path))
  pure (sz, digest)

linksNative : Artifact backend emit budget -> Bool
linksNative (LinkNative _ _) = True
linksNative _ = False

isImageArtifact : Artifact backend emit budget -> Bool
isImageArtifact (LinkNative _ _) = True
isImageArtifact WebLibrary = True
isImageArtifact _ = False

deliver : (work : Distribution cg image) -> (job : Stage work emit) -> List PublishSpec -> Build ()
deliver work job optNotesSpecs = do
  approved <- compileShards work job job.action Refl Refl
  let cli = job.env.cli
      tp = job.env.profile
      path = productPath job
  when (isImageArtifact job.action) (verifyArtifactHeader tp.targetId path)
  hasDsym <- case linksNative job.action of
    True => do
      when (cli.debugInfo && tp.isDarwin) $ ignore $ traceBuild job.tracer "driver.dsymutil" "driver" []
        (runStep "dsymutil" ["/usr/bin/dsymutil", "--oso-prepend-path", job.dir, path, "-o", path ++ ".dSYM"])
      when (isTaggedMacTarget tp.targetId) $ do
        let plist = job.dir ++ "/module.plist"
        onFile (WriteScratch plist) (writeFile plist taggedEntitlements)
        ignore $ traceBuild job.tracer "driver.codesign" "driver" []
          (runStep "sign tagged executable" ["/usr/bin/codesign", "--force", "--sign", "-", "--timestamp=none", "--options", "runtime", "--entitlements", plist, path])
        ignore $ traceBuild job.tracer "driver.codesign_verify" "driver" []
          (runStep "verify tagged executable" ["/usr/bin/codesign", "--verify", "--strict", path])
      pure (cli.debugInfo && tp.isDarwin)
    _ => pure False
  when cli.showStats $ onFile WriteStdout $ fPutStr stderr
    (describeTargetProfile tp ++ "llvm: cpus=" ++ maybe "none" (show . budgetProcesses) job.env.budget
     ++ " cgu=" ++ show cli.cguCount
     ++ (case approved of
           Printed => ""
           Sized charge => " " ++ show charge.report)
     ++ " ext-opt=" ++ externalOptSummary job.env ++ "\n")
  expected <- verifyArtifactFile path
  case outputFile job.env of
    Nothing => publishAfter (streamFileToStdout ReadCopy path) optNotesSpecs
    Just destName => do
      let dest = destName.text
          dsymSpecs = if hasDsym then [MoveDir "dSYM" (path ++ ".dSYM") (dest ++ ".dSYM")] else []
      publishBatch (optNotesSpecs ++ dsymSpecs ++ [MoveFile "artifact" path dest expected])

public export 0
Translation : (0 i : BuildInputs) -> CheckedWorld -> Type
Translation i w = AdmittedSource i.profile.hw i.leaves (execution i) w

export
runModuleTraced : TimeTracer -> (i : BuildInputs) -> (0 paths : Outputs i) -> Exists (Translation i) -> Build ()
runModuleTraced tracer (Admitted env imports providers) _ (Evidence world (Element src agreement)) = do
  let 0 exact = Builtin.fst agreement
  delivery <- traceBuild tracer "driver.authorize_output" "driver" [] (authorizeOutput env.profile.hw env.cli.outputPath src)
  when env.options.dumpUir $ putStr (printModuleAscii src.input.mod)
  True <- pure delivery | False => pure ()
  let cli = env.cli
      opts = optNotesConfigOf cli.optNotes
  dest <- liftEither (destination (hwBackend env.profile.hw) src.product env.cli.emit env.budget)
  inline <- stage "middle.defunc" (sizeOfModule src.input.mod) (\() => prepareFunctions opts env.profile.hw imports (subjectOf src))
  arrays <- stage "middle.inline_transitions_columns" [] inline
  scheduled <- stage "middle.arrays" [] arrays
  suspend <- stage "middle.rewrite_caf_writers" (sizeOfModule (arrayModule scheduled)) (\() => finishProgram (subjectOf src) scheduled (\_, result => result))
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
  let optNotesSpecs : List PublishSpec
      optNotesSpecs = case cli.optNotes of
        OptNotesFile path _ =>
          [stageText "opt-notes path" ".idris-notes" (WriteOptNotes path) path (renderOptNotesReport (pipelineOptNotes planned))]
        _ => []
  case cli.optNotes of
    OptNotesStderr _ => ignore (fPutStr stderr (renderOptNotesReport (pipelineOptNotes planned)))
    _ => pure ()
  case dest of
    InspectGraph _ _ => do
      let txt = printModuleAscii mod
      if cli.outputPath == "" || cli.outputPath == "-"
        then publishAfter (onFile WriteStdout (fPutStr stdout txt) >> liftIO (fflush stdout)) optNotesSpecs
        else publishBatch (optNotesSpecs ++ [stageText "output path" ".idris-out" (WriteOutput cli.outputPath) cli.outputPath txt])
    Submit permit physical action => do
      checkUnits action cli.cguCount
      image <- liftEither (sealImage imports src env.profile planned Refl permit (rewrite exact in physical))
      work <- liftEither =<< traceLazyPure tracer "llvm.partition_stack" "llvm" (sizeOfModule mod) (\() => distribute src (llvmOptions src env.profile imports planned) image)
      reactor <- reactorFrames env.tools env.imports
      withScratch (outputFile env) $ \dir => do
        Because written <- traceBuild tracer "llvm.emit_write_shards" "llvm" (traceCgus tracer (codeUnits (partitionPlan work)))
          (stageLlvm (llvmOptions src env.profile imports planned) image work dir).snd
        deliver work (Staging env providers exact action src.intent.programName tracer dir written reactor) optNotesSpecs
  where
    sizeOfModule : UIRModule -> List (String, String)
    sizeOfModule input = case tracer of
      TracerOff => []
      _ => [("fns", show (length input.fns))]
    stage : String -> List (String, String) -> (() -> Either PipelineError a) -> Build a
    stage name detail run = liftEither . mapFst MiddleEnd =<< traceLazyPure tracer name "middle" detail run
