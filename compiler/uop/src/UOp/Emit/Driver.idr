-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris native LLVM 24 pipeline driver, hardware target descriptors,
||| CLI schema, compile-time acyclic stack-depth verification, and parallel
||| sharded CGU + ThinLTO + lld linking across all four first-class targets.
module UOp.Emit.Driver

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import Linear.String.Iterator as StrIter
import System
import System.Directory
import System.File
import UOp.Arena
import UOp.Bits
import UOp.Emit.LLVM.Shard
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Emit.TimeTrace
import UOp.Pass.Ordered
import UOp.Pass.Pipeline
import UOp.Op
import UOp.Pass.STTables
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Rust
import public UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide StrIter.unpack
%hide StrIter.foldl
%default total

-- 1. Hardware Target Profiles (single source of truth from UOp.TargetProofs)

public export
record TargetProfile where
  constructor MkTargetProfile
  targetId        : ConcreteTarget
  hw              : HwTarget
  features        : String
  dataLayout      : String
  redZoneBytes    : Nat
  isDarwin        : Bool
  prefer256BitVec : Bool
  mitigationFlags : List String

arm64Mitigations : List String
arm64Mitigations = ["-mbranch-protection=standard"]

x86LinuxMitigations : List String
x86LinuxMitigations = ["-fcf-protection=full"]

public export
targetProfileFor : ConcreteTarget -> TargetProfile
targetProfileFor tid =
  let redZone : Nat = case tid of
        TgtMac _ => 128
        TgtIos _ => 128
        TgtX86 _ => 128
        _        => 0
      prefer256 = case tid of
        TgtX86 Zen3 => True
        _           => False
      mits = case tid of
        TgtMac _        => arm64Mitigations
        TgtIos _        => arm64Mitigations
        TgtArm64Linux _ => arm64Mitigations
        TgtX86 _        => x86LinuxMitigations
        _               => []
  in MkTargetProfile tid (targetHardware tid) (targetFeatures tid) (targetDataLayout tid)
       redZone (isDarwinTarget tid) prefer256 mits

public export
hostTargetProfile : TargetProfile
hostTargetProfile = targetProfileFor defaultHostTarget

public export
resolveTargetProfile : TargetSpec -> TargetProfile
resolveTargetProfile = targetProfileFor . resolveHost

public export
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
      policy = case hwBackend tp.hw of
                 BackendCpu => if tp.isDarwin then ["-Wl,-pie"] else elf
                 _          => []
      collect = if tp.isDarwin then "-Wl,-dead_strip" else "-Wl,--gc-sections"
  in policy ++ [collect, "-Wl,--icf=all"]

||| Default link flags across all CPU targets: single-pass ThinLTO O3 + lld everywhere (never mold).
public export
linkFlagsForTarget : TargetProfile -> CpuGrant -> String
linkFlagsForTarget tp grant =
  "--target=" ++ targetTriple tp.targetId ++ case hwBackend tp.hw of
    BackendWasm64 => " -nostdlib -Wl,--no-entry -Wl,--export-memory"
    _ => " -flto=thin -fuse-ld=lld -Wl,--lto-O3 -Wl,--lto-CGO3 -Wl,--threads=" ++ show (processors grant) ++ " "
         ++ joinBy " " (executableLayoutArgs tp)

public export
describeTargetProfile : TargetProfile -> String
describeTargetProfile tp =
  let tid       = tp.targetId
      h         = tp.hw
      featsLine = if tp.features == "" then "" else "  features: " ++ tp.features ++ "\n"
      mitLine   = case tp.mitigationFlags of
                    [] => ""
                    ms => "  mitigations: " ++ joinBy " " ms ++ "\n"
      fmtMma    = \m => case m of
                          Just g  => ", mma: " ++ show g.m ++ "x" ++ show g.n ++ "x" ++ show g.k
                          Nothing => ""
      geomLine  = case hwCaps h of
        CapsCpu c =>
          "  page: " ++ show (pageSizeBytes c.pageSize) ++ "B, cache-line: "
          ++ show c.cacheLineBytes ++ "B, vector: " ++ show c.vectorBits ++ "b" ++ fmtMma c.mma ++ "\n"
        CapsWasm64 =>
          "  page: 65536B, vector: 128b\n"
        CapsMetal g =>
          "  page: " ++ show (pageSizeBytes g.pageSize) ++ "B, cache-line: "
          ++ show g.cacheLineBytes ++ "B, vector: " ++ show g.vectorBits ++ "b, warp: "
          ++ show g.warpWidth ++ ", shared-mem: " ++ show g.sharedMemBytes ++ "B" ++ fmtMma g.mma ++ "\n"
        CapsPtx g =>
          "  page: " ++ show (pageSizeBytes g.pageSize) ++ "B, cache-line: "
          ++ show g.cacheLineBytes ++ "B, vector: " ++ show g.vectorBits ++ "b, warp: "
          ++ show g.warpWidth ++ ", shared-mem: " ++ show g.sharedMemBytes ++ "B" ++ fmtMma g.mma ++ "\n"
        CapsTpu t =>
          "  vmem/core: " ++ show t.vmemPerCoreMiB ++ "MiB, mxu: " ++ show t.mxuDim ++ "x" ++ show t.mxuDim
          ++ ", vreg: " ++ show t.vregSublanes ++ "x" ++ show t.vregLanes
          ++ ", tc: " ++ show t.tensorCores ++ ", sc: " ++ show t.sparseCores ++ "\n"
      flagsStr  =
           (if hwHasDmp h           then " dmp"           else "")
        ++ (if hwHasFastBmi2 h      then " fast-bmi2"     else "")
        ++ (if hwHasFma h           then " fma"           else "")
        ++ (if hwHasUnifiedMemory h then " unified-mem"   else "")
        ++ (if hwHasAsyncCopy h     then " async-copy"    else "")
        ++ (if tp.isDarwin          then " darwin"        else "")
        ++ (if tp.prefer256BitVec   then " prefer-256b-vec" else "")
  in "target: " ++ targetName tid ++ " (backend=" ++ backendName (hwBackend h) ++ ")\n"
  ++ "  triple: " ++ targetTriple tid ++ ", cpu: " ++ targetCpuFlag tid ++ "\n"
  ++ featsLine
  ++ mitLine
  ++ geomLine
  ++ "  flags:" ++ flagsStr ++ "\n"

-- 2. Driver CLI Schema (representation-first: queries and builds are disjoint)

public export
data EmitKind = EmitExe | EmitObj | EmitLlvm | EmitAsm | EmitUir | EmitMetal | EmitPtx

public export
Eq EmitKind where
  EmitExe   == EmitExe   = True
  EmitObj   == EmitObj   = True
  EmitLlvm  == EmitLlvm  = True
  EmitAsm   == EmitAsm   = True
  EmitUir   == EmitUir   = True
  EmitMetal == EmitMetal = True
  EmitPtx   == EmitPtx   = True
  _         == _         = False

public export
parseEmitKind : String -> Maybe EmitKind
parseEmitKind "exe"   = Just EmitExe
parseEmitKind "obj"   = Just EmitObj
parseEmitKind "llvm"  = Just EmitLlvm
parseEmitKind "asm"   = Just EmitAsm
parseEmitKind "uir"   = Just EmitUir
parseEmitKind "metal" = Just EmitMetal
parseEmitKind "ptx"   = Just EmitPtx
parseEmitKind _       = Nothing

public export
data QueryKind = QueryHelp | QueryCpuFlags | QueryTargetTriple | QueryLinkFlags

public export
Eq QueryKind where
  QueryHelp         == QueryHelp         = True
  QueryCpuFlags     == QueryCpuFlags     = True
  QueryTargetTriple == QueryTargetTriple = True
  QueryLinkFlags    == QueryLinkFlags    = True
  _                 == _                 = False

||| ThinLTO incremental disk cache policy parsed once at the CLI boundary.
||| Eliminates sentinel empty strings and contradictory flag combinations.
public export
data LtoCachePolicy
  = LtoCacheDefault
  | LtoCacheDir String
  | LtoCacheDisabled

public export
Eq LtoCachePolicy where
  LtoCacheDefault  == LtoCacheDefault  = True
  LtoCacheDir a    == LtoCacheDir b    = a == b
  LtoCacheDisabled == LtoCacheDisabled = True
  _                == _                = False

||| Static placement is independent of compilation parallelism. A domain
||| receiving one CPU at startup still has the admission protocol.
public export
data ShardPolicy = SingleShard | AdmittedShards

public export
record CompileCli where
  constructor MkCompileCli
  inputPath      : String
  outputPath     : String
  targetSpec     : TargetSpec
  emit           : EmitKind
  cguPolicy      : CguPolicy
  placement      : ShardPolicy
  checkedRuntime : Bool
  showStats      : Bool
  dumpLayout     : Bool
  optNotes       : OptNotesTarget
  profilePath    : Maybe String
  optimize       : Bool
  enableLto      : Bool
  ltoCache       : LtoCachePolicy
  debugInfo      : Bool
  timeTrace      : Maybe String
  rustPackages   : List String
  hostPackages   : List String

public export
record SourceOptions where
  constructor MkSourceOptions
  sourceDir, prefixDir : Maybe String
  pkgPaths, packages : List String
  noPrelude, dumpUir, totalDefault, traceLower : Bool

public export
data PackageAction = BuildPackage | InstallPackage

public export
data SourceProduct = MainProgram | PublicLibrary

public export
data Delivery = RequestOnly | GenerateCode (Maybe String)

public export
data SourceCommand = CheckDraft | DescribeAPI | Lower SourceProduct Delivery

public export
data CliAction
  = ActQuery QueryKind TargetSpec
  | ActPackage SourceOptions PackageAction CompileCli
  | ActSource SourceOptions SourceCommand CompileCli
  | ActReplay CompileCli

data Selection = SelectLibrary | SelectCheck | SelectInterface | SelectPkg PackageAction String

data OutputSelection = ByTarget | RequestFile | OutputKind EmitKind

record RawCli where
  constructor MkRawCli
  query          : Maybe QueryKind
  inputPath      : Maybe String
  outputPath     : String
  targetSpec     : TargetSpec
  output         : OutputSelection
  saveRequest    : Maybe String
  selection      : Maybe Selection
  source         : SourceOptions
  cguPolicy      : CguPolicy
  placement      : ShardPolicy
  checkedRuntime : Bool
  showStats      : Bool
  dumpLayout     : Bool
  optNotes       : OptNotesTarget
  profilePath    : Maybe String
  optimize       : Bool
  enableLto      : Bool
  ltoCache       : LtoCachePolicy
  debugInfo      : Bool
  timeTrace      : Maybe String
  rustPackages   : List String
  hostPackages   : List String

emptyRawCli : RawCli
emptyRawCli = MkRawCli Nothing Nothing "" SpecHost ByTarget Nothing Nothing
  (MkSourceOptions Nothing Nothing [] [] False False False False)
  CguAuto AdmittedShards False False False OptNotesNone Nothing True True LtoCacheDefault False Nothing [] []

stripPrefixStr : String -> String -> Maybe String
stripPrefixStr pfx s =
  if isPrefixOf pfx s
    then Just (substr (length pfx) (length s) s)
    else Nothing

public export
usageText : String
usageText =
  "Usage: idris-llvm [options] <input.idr|request.uir>\n\nOptions:\n"
  ++ "  --check, -c                   Check the source without lowering\n"
  ++ "  --interface                   Read a draft from stdin and write IDRC\n"
  ++ "  --library                     Lower public operations for Wasm64\n"
  ++ "  --install-pkg, --build-pkg    Build a package and its declared native executable\n"
  ++ "  --prefix, --package-path      Set the package prefix or search path\n"
  ++ "  --source-dir <path>           Set the root of the source namespace\n"
  ++ "  -p, --package <name>          Import a package\n"
  ++ "  --no-prelude, --total         Suppress the Prelude or require totality\n"
  ++ "  --trace, --dump-uir           Trace lowering or print the source graph\n"
  ++ "  --emit=request -o <path>      Write the canonical request and stop\n"
  ++ "  --save-request=<path>         Save the canonical request and continue\n"
  ++ "  --target=<host|apple-m1..m6|apple-ipad|apple-iphone18-pro|aarch64-linux-4k|aarch64-linux-16k|zen3|zen4|zen5|metal-m1..m6|ptx-sm86|ptx-sm100a|ptx-sm120a|tpu-v6e|tpu-v7|wasm64-unknown-unknown>\n"
  ++ "  --emit=<exe|obj|llvm|asm|uir|metal|ptx>\n"
  ++ "  --emit-llvm, --emit-ir        Alias for --emit=llvm (single-module dump)\n"
  ++ "  --cgu=<auto|N>                Codegen unit shards (default: auto; 0=auto, 1=single)\n"
  ++ "  --shards=1                    Run explicit requests on the owner alone\n"
  ++ "  -o <path>                     Output file path\n"
  ++ "  --checked                     Link libidris_rt_checked.a (leak/UAF checks)\n"
  ++ "  --no-opt                      Disable LLVM O3 optimization\n"
  ++ "  --rust-package <dir>          Verify and link a Rust2Idris native package\n"
  ++ "  --host-package <dir>          Verify and link a separately verified native host component\n"
  ++ "  --no-lto                      Disable ThinLTO (still links with lld)\n"
  ++ "  --lto-cache=<dir>             ThinLTO incremental cache directory (default: $TMPDIR/idris-llvm-lto-cache)\n"
  ++ "  --no-lto-cache                Disable incremental ThinLTO cache\n"
  ++ "  -g, --debug                   Emit DWARF v4 line/inline debug info (and .dSYM on macOS)\n"
  ++ "  --time-trace=<path.json>      Write Chrome/Perfetto/Tracy JSON phase trace\n"
  ++ "  --stats                       Print target, CGU, layout, and stack-size stats\n"
  ++ "  --dump-layout                 Print DMP pointer-first and niche ADT layouts\n"
  ++ "  --opt-notes[=<path>]          Emit structured optimization notes (stderr or file)\n"
  ++ "  --opt-notes-filter=<substr>   Filter optimization notes by function name substring\n"
  ++ "  --profile <path>              Load untrusted sampling profile hints for inlining/LLVM\n"
  ++ "  --print-cpu-flags             Print target clang CPU flags and exit\n"
  ++ "  --print-target-triple         Print target LLVM triple and exit\n"
  ++ "  --print-link-flags            Print target ThinLTO+lld linker flags and exit\n"
  ++ "  --help                        Show this help message\n"

public export
parseCli : List String -> Either String CliAction
parseCli args = go args emptyRawCli
  where
    delivery : RawCli -> Either String Delivery
    delivery r = case (r.output, r.saveRequest) of
      (RequestFile, Just _) => Left "--save-request and --emit=request are mutually exclusive"
      (RequestFile, Nothing) => if r.outputPath == "" || r.outputPath == "-"
                                  then Left "--emit=request requires -o <path>"
                                  else Right RequestOnly
      (_, Just path) => if path == r.outputPath || trim path == "" || path == "-"
                            then Left "--save-request requires a distinct file path"
                            else Right (GenerateCode (Just path))
      _ => Right (GenerateCode Nothing)

    sourceAction : SourceProduct -> RawCli -> CompileCli -> Either String CliAction
    sourceAction product r cli = do
      dest <- delivery r
      pure (ActSource r.source (Lower product dest) cli)

    finishInput : RawCli -> String -> Either String CliAction
    finishInput r inp =
      let bk = targetBackend (resolveHost r.targetSpec)
          em = case r.output of
                 OutputKind kind => kind
                 _ => case bk of
                        BackendMetal  => EmitMetal
                        BackendPTX    => EmitPtx
                        BackendCpu    => EmitExe
                        BackendWasm64 => EmitExe
                        BackendTPU    => EmitExe
          placement = case bk of
                        BackendCpu => r.placement
                        _          => SingleShard
          cli = MkCompileCli inp r.outputPath r.targetSpec em r.cguPolicy placement
                    r.checkedRuntime r.showStats r.dumpLayout r.optNotes r.profilePath
                    r.optimize r.enableLto r.ltoCache r.debugInfo r.timeTrace r.rustPackages r.hostPackages
          inspect = \cmd => case (r.output, r.saveRequest, r.outputPath) of
                  (ByTarget, Nothing, "") => Right (ActSource r.source cmd cli)
                  _ => Left "checking and interface queries do not write output files"
      in case r.selection of
          Just (SelectPkg cmd _) => case (r.output, r.saveRequest, r.outputPath) of
            (ByTarget, Nothing, "") =>
              if em == EmitExe && bk == BackendCpu
                then Right (ActPackage r.source cmd cli)
                else Left "package executables require a native CPU target"
            _ => Left "a package action takes only a package file"
          Just SelectCheck => inspect CheckDraft
          Just SelectInterface => inspect DescribeAPI
          Just SelectLibrary => sourceAction PublicLibrary r cli
          Nothing => if isSuffixOf ".idr" inp || isSuffixOf ".lidr" inp
                       then sourceAction MainProgram r cli
                       else case (r.output, r.saveRequest) of
                              (RequestFile, _) => Left "--emit=request expects an Idris source"
                              (_, Just _) => Left "--save-request expects an Idris source"
                              _ => Right (ActReplay cli)

    finish : RawCli -> Either String CliAction
    finish r = case (r.query, r.inputPath, r.selection) of
      (Just q, _, _) => Right (ActQuery q r.targetSpec)
      (_, Nothing, Just (SelectPkg _ path)) => finishInput r path
      (_, Just _, Just (SelectPkg _ _)) => Left "a package action takes only a package file"
      (_, Nothing, _) => Left "expected an Idris source or a binary request (try --help)"
      (_, Just inp, _) => finishInput r inp

    select : Selection -> RawCli -> Either String RawCli
    select cmd r = case r.selection of
      Nothing => Right ({selection := Just cmd} r)
      _ => Left "select exactly one checking, compilation or package action"

    setOutput : String -> RawCli -> Either String RawCli
    setOutput "request" r = Right ({output := RequestFile} r)
    setOutput name r = case parseEmitKind name of
      Just kind => Right ({output := OutputKind kind} r)
      Nothing => Left ("unknown emit kind: " ++ name)

    optFilter : OptNotesTarget -> Maybe String
    optFilter OptNotesNone       = Nothing
    optFilter (OptNotesStderr f) = f
    optFilter (OptNotesFile _ f) = f

    setOptFilter : String -> OptNotesTarget -> OptNotesTarget
    setOptFilter pat OptNotesNone       = OptNotesStderr (Just pat)
    setOptFilter pat (OptNotesStderr _) = OptNotesStderr (Just pat)
    setOptFilter pat (OptNotesFile p _) = OptNotesFile p (Just pat)

    go : List String -> RawCli -> Either String CliAction
    go [] r = finish r
    go ("--help" :: _) r = Right (ActQuery QueryHelp r.targetSpec)
    go ("-h" :: _) r     = Right (ActQuery QueryHelp r.targetSpec)
    go ("--interface" :: rest) r          = select SelectInterface r >>= go rest
    go ("--check" :: rest) r              = select SelectCheck r >>= go rest
    go ("-c" :: rest) r                   = select SelectCheck r >>= go rest
    go ("--library" :: rest) r            = select SelectLibrary r >>= go rest
    go ("--install-pkg" :: p :: rest) r   = select (SelectPkg InstallPackage p) r >>= go rest
    go ("--build-pkg" :: p :: rest) r     = select (SelectPkg BuildPackage p) r >>= go rest
    go ("--prefix" :: p :: rest) r        = go rest ({ source->prefixDir := Just p } r)
    go ("--source-dir" :: d :: rest) r    = go rest ({ source->sourceDir := Just d } r)
    go ("--package-path" :: d :: rest) r  = go rest ({ source->pkgPaths $= (++ [d]) } r)
    go ("--package" :: p :: rest) r       = go rest ({ source->packages $= (++ [p]) } r)
    go ("-p" :: p :: rest) r              = go rest ({ source->packages $= (++ [p]) } r)
    go ("--total" :: rest) r              = go rest ({ source->totalDefault := True } r)
    go ("--no-prelude" :: rest) r         = go rest ({ source->noPrelude := True } r)
    go ("--dump-uir" :: rest) r           = go rest ({ source->dumpUir := True } r)
    go ("--trace" :: rest) r              = go rest ({ source->traceLower := True } r)
    go ("--save-request" :: p :: rest) r  = go rest ({ saveRequest := Just p } r)
    go ("--print-cpu-flags" :: rest) r     = go rest ({ query := Just QueryCpuFlags } r)
    go ("--print-target-triple" :: rest) r = go rest ({ query := Just QueryTargetTriple } r)
    go ("--print-link-flags" :: rest) r    = go rest ({ query := Just QueryLinkFlags } r)
    go ("--checked" :: rest) r             = go rest ({ checkedRuntime := True } r)
    go ("--shards=1" :: rest) r            = go rest ({ placement := SingleShard } r)
    go ("--rust-package" :: d :: rest) r   = go rest ({ rustPackages $= (++ [d]) } r)
    go ("--host-package" :: d :: rest) r   = go rest ({ hostPackages $= (++ [d]) } r)
    go ("--stats" :: rest) r               = go rest ({ showStats := True } r)
    go ("--debug" :: rest) r               = go rest ({ debugInfo := True } r)
    go ("-g" :: rest) r                    = go rest ({ debugInfo := True } r)
    go ("--time-trace" :: p :: rest) r     = if trim p == ""
                                               then Left "empty path after --time-trace"
                                               else go rest ({ timeTrace := Just p } r)
    go ("--time-trace" :: []) _            = Left "missing argument after --time-trace"
    go ("--dump-layout" :: rest) r         = go rest ({ dumpLayout := True } r)
    go ("--opt-notes" :: rest) r           = go rest ({ optNotes := OptNotesStderr (optFilter r.optNotes) } r)
    go ("--opt-notes-filter" :: p :: rest) r = go rest ({ optNotes := setOptFilter p r.optNotes } r)
    go ("--opt-notes-filter" :: []) _      = Left "missing argument after --opt-notes-filter"
    go ("--profile" :: p :: rest) r        = if trim p == ""
                                               then Left "empty path after --profile"
                                               else go rest ({ profilePath := Just p } r)
    go ("--profile" :: []) _               = Left "missing argument after --profile"
    go ("--no-opt" :: rest) r              = go rest ({ optimize := False } r)
    go ("--no-lto" :: rest) r              = go rest ({ enableLto := False } r)
    go ("--no-lto-cache" :: rest) r        = go rest ({ ltoCache := LtoCacheDisabled } r)
    go ("--lto-cache" :: d :: rest) r      = if trim d == ""
                                               then Left "empty path after --lto-cache"
                                               else go rest ({ ltoCache := LtoCacheDir d } r)
    go ("--lto-cache" :: []) _             = Left "missing argument after --lto-cache"
    go ("--emit-llvm" :: rest) r           = setOutput "llvm" r >>= go rest
    go ("-emit-llvm" :: rest) r            = setOutput "llvm" r >>= go rest
    go ("--emit-ir" :: rest) r             = setOutput "llvm" r >>= go rest
    go ("--cgu" :: c :: rest) r            = case parseCguPolicy c of
                                               Right pol => go rest ({ cguPolicy := pol } r)
                                               Left err  => Left err
    go ("--cgu" :: []) _                   = Left "missing argument after --cgu"
    go ("--target" :: t :: rest) r         = case parseTargetSpec t of
                                               Just spec => go rest ({ targetSpec := spec } r)
                                               Nothing   => Left ("unknown target: " ++ t)
    go ("--target" :: []) _                = Left "missing argument after --target"
    go ("--emit" :: e :: rest) r           = setOutput e r >>= go rest
    go ("--emit" :: []) _                  = Left "missing argument after --emit"
    go ("-o" :: p :: rest) r               = go rest ({ outputPath := p } r)
    go ("-o" :: []) _                      = Left "missing argument after -o"
    go (arg :: rest) r =
      case stripPrefixStr "--target=" arg of
        Just t =>
          case parseTargetSpec t of
            Just spec => go rest ({ targetSpec := spec } r)
            Nothing   => Left ("unknown target: " ++ t)
        Nothing =>
          case stripPrefixStr "--emit=" arg of
            Just e => setOutput e r >>= go rest
            Nothing =>
              case stripPrefixStr "--cgu=" arg of
                Just c =>
                  case parseCguPolicy c of
                    Right pol => go rest ({ cguPolicy := pol } r)
                    Left err  => Left err
                Nothing =>
                  case stripPrefixStr "--lto-cache=" arg of
                    Just d =>
                      if trim d == ""
                        then Left "empty path for --lto-cache="
                        else go rest ({ ltoCache := LtoCacheDir d } r)
                    Nothing =>
                      case stripPrefixStr "--save-request=" arg of
                        Just path => go rest ({ saveRequest := Just path } r)
                        Nothing =>
                          case stripPrefixStr "--time-trace=" arg of
                            Just path =>
                              if trim path == ""
                                then Left "empty path for --time-trace="
                                else go rest ({ timeTrace := Just path } r)
                            Nothing =>
                              case stripPrefixStr "--opt-notes=" arg of
                                Just p => if trim p == ""
                                            then Left "empty path for --opt-notes="
                                            else go rest ({ optNotes := OptNotesFile p (optFilter r.optNotes) } r)
                                Nothing =>
                                  case stripPrefixStr "--opt-notes-filter=" arg of
                                    Just pat => go rest ({ optNotes := setOptFilter pat r.optNotes } r)
                                    Nothing =>
                                      case stripPrefixStr "--profile=" arg of
                                        Just p => if trim p == ""
                                                    then Left "empty path for --profile="
                                                    else go rest ({ profilePath := Just p } r)
                                        Nothing => if isPrefixOf "-" arg then Left ("unknown option: " ++ arg)
                                          else case r.inputPath of
                                                 Nothing => go rest ({ inputPath := Just arg } r)
                                                 Just _  => Left "multiple input files specified"

-- 3. Pure Stack-Size Parsers & Compile-Time Acyclic Stack-Depth Verification

digitValDec : Char -> Maybe Nat
digitValDec c =
  if c >= '0' && c <= '9' then Just (cast (ord c - ord '0')) else Nothing

digitValHex : Char -> Maybe Nat
digitValHex c =
  if c >= '0' && c <= '9' then Just (cast (ord c - ord '0'))
  else if c >= 'a' && c <= 'f' then Just (10 + cast (ord c - ord 'a'))
  else if c >= 'A' && c <= 'F' then Just (10 + cast (ord c - ord 'A'))
  else Nothing

public export
parseDecNat : String -> Maybe Nat
parseDecNat s =
  case unpack (trim s) of
    [] => Nothing
    cs => go 0 cs
  where
    go : Nat -> List Char -> Maybe Nat
    go acc []        = Just acc
    go acc (c :: cs) = case digitValDec c of
                         Just d  => go (acc * 10 + d) cs
                         Nothing => Nothing

public export
parseHexNat : String -> Maybe Nat
parseHexNat s =
  let t = trim s
      body = fromMaybe t (stripPrefixStr "0x" t <|> stripPrefixStr "0X" t)
  in case unpack body of
       [] => Nothing
       cs => go 0 cs
  where
    go : Nat -> List Char -> Maybe Nat
    go acc []        = Just acc
    go acc (c :: cs) = case digitValHex c of
                         Just d  => go (acc * 16 + d) cs
                         Nothing => Nothing

insertMaxStr : String -> Nat -> StrMap Nat -> StrMap Nat
insertMaxStr k v m =
  case smLookup k m of
    Just old => smInsert k (maxOf old v) m
    Nothing  => smInsert k v m

-- ThinLTO promotes local names across code units. Keep each exact row
-- and charge the original symbol for the largest of its promoted copies.
recordFrame : String -> Nat -> StrMap Nat -> StrMap Nat
recordFrame name bytes rows =
  let exact = insertMaxStr name bytes rows
      len : Nat = length name
  in if len <= 7 then exact
     else
       let lastCh = StrIter.strCharAt name (cast (minus len 1))
       in if not (lastCh >= '0' && lastCh <= '9') then exact
          else case scanBackDigits len len of
                 Nothing => exact
                 Just dotPos =>
                   if dotPos >= 6
                      && StrIter.strCharAt name (cast (minus dotPos 5)) == '.'
                      && StrIter.strCharAt name (cast (minus dotPos 4)) == 'l'
                      && StrIter.strCharAt name (cast (minus dotPos 3)) == 'l'
                      && StrIter.strCharAt name (cast (minus dotPos 2)) == 'v'
                      && StrIter.strCharAt name (cast (minus dotPos 1)) == 'm'
                      && StrIter.strCharAt name (cast dotPos) == '.'
                     then insertMaxStr (substr 0 (minus dotPos 5) name) bytes exact
                     else exact
  where
    scanBackDigits : Nat -> Nat -> Maybe Nat
    scanBackDigits Z _ = Nothing
    scanBackDigits (S fuel) pos =
      let p = minus pos 1
          c = StrIter.strCharAt name (cast p)
      in if c >= '0' && c <= '9' then scanBackDigits fuel p
         else if c == '.' then Just p
         else Nothing

smEntries : StrMap v -> List (String, v)
smEntries m = go m []
  where
    go : StrMap v -> List (String, v) -> List (String, v)
    go SME acc = acc
    go (SMT _ l _ k v r) acc = go l ((k, v) :: go r acc)

public export
mergeFrameSizes : StrMap Nat -> StrMap Nat -> StrMap Nat
mergeFrameSizes a b = foldl (\acc, (k, v) => insertMaxStr k v acc) a (smEntries b)

splitOnComma : String -> List String
splitOnComma s = go (unpack s) [] []
  where
    go : List Char -> List Char -> List String -> List String
    go [] cur acc = reverse (pack (reverse cur) :: acc)
    go (',' :: rest) cur acc = go rest [] (pack (reverse cur) :: acc)
    go (c :: rest) cur acc = go rest (c :: cur) acc

stripMachOPrefix : String -> String
stripMachOPrefix s =
  let t = trim s
  in case unpack t of
       ('_' :: rest) => pack rest
       _             => t

||| Parse `llvm-readobj --stack-sizes` output (`Functions: [f]` + `Size: 0xN`).
public export
parseReadobjStackSizes : String -> StrMap Nat
parseReadobjStackSizes txt = fst (foldl step (smEmpty, []) (lines txt))
  where
    extractBracket : String -> List String
    extractBracket s =
      case break (== '[') (unpack s) of
        (_, '[' :: rest) =>
          let inside = pack (fst (break (== ']') rest))
          in filter (/= "") (map trim (splitOnComma inside))
        _ => []

    step : (StrMap Nat, List String) -> String -> (StrMap Nat, List String)
    step (acc, curFns) ln =
      let t = trim ln
      in if isPrefixOf "Functions:" t
           then (acc, extractBracket t)
         else case stripPrefixStr "Size:" t of
           Just rhs =>
             case parseHexNat rhs <|> parseDecNat rhs of
               Just sz =>
                 let acc' = foldl (\m, fn => recordFrame fn sz (recordFrame (stripMachOPrefix fn) sz m)) acc curFns
                 in (acc', [])
               Nothing => (acc, [])
           Nothing => (acc, curFns)

matchStrAt : String -> Nat -> String -> Nat -> Nat -> Bool
matchStrAt hay hi pat pi Z = True
matchStrAt hay hi pat pi (S rem) =
  StrIter.strCharAt hay (cast hi) == StrIter.strCharAt pat (cast pi)
  && matchStrAt hay (S hi) pat (S pi) rem

findStrInRange : String -> String -> Nat -> Nat -> Nat -> Maybe Nat
findStrInRange hay pat pos end pLen =
  if pLen == 0 then Just pos
  else if pos + pLen > end then Nothing
  else go (S (minus end (pos + pLen))) pos
  where
    go : Nat -> Nat -> Maybe Nat
    go Z _ = Nothing
    go (S fuel) i =
      if StrIter.strCharAt hay (cast i) == StrIter.strCharAt pat 0 && matchStrAt hay i pat 0 pLen
        then Just (i + pLen)
        else go fuel (S i)

scanLineEnd : String -> Nat -> Nat -> Nat
scanLineEnd s pos len = go (minus len pos) pos
  where
    go : Nat -> Nat -> Nat
    go Z i = i
    go (S fuel) i =
      if StrIter.strCharAt s (cast i) == '\n' then i else go fuel (S i)

parseDecUntilChar : String -> Char -> Nat -> Nat -> Maybe (Nat, Nat)
parseDecUntilChar s stop pos end = go (minus end pos) pos 0 False
  where
    go : Nat -> Nat -> Nat -> Bool -> Maybe (Nat, Nat)
    go Z _ _ _ = Nothing
    go (S fuel) i acc seen =
      let c = StrIter.strCharAt s (cast i)
      in if c == stop then (if seen then Just (acc, S i) else Nothing)
         else if c >= '0' && c <= '9'
           then go fuel (S i) (acc * 10 + cast (ord c - ord '0')) True
         else Nothing

scanUntilChar : String -> Char -> Nat -> Nat -> Maybe Nat
scanUntilChar s stop pos end = go (minus end pos) pos
  where
    go : Nat -> Nat -> Maybe Nat
    go Z _ = Nothing
    go (S fuel) i =
      if StrIter.strCharAt s (cast i) == stop then Just i else go fuel (S i)

||| Parse LLVM `warn-stack-size="0"` diagnostics from `clang`/`llc` stderr:
||| `stack frame size (64) exceeds limit (0) in function 'foo'`.
public export
parseWarnStackSizes : String -> StrMap Nat
parseWarnStackSizes txt =
  let len = length txt
  in go (S len) 0 len smEmpty
  where
    szPat : String
    szPat = "stack frame size ("
    szPatLen : Nat
    szPatLen = 18
    fnPat : String
    fnPat = "in function '"
    fnPatLen : Nat
    fnPatLen = 13

    go : Nat -> Nat -> Nat -> StrMap Nat -> StrMap Nat
    go Z _ _ acc = acc
    go (S fuel) pos len acc =
      if pos >= len then acc
      else
        let lineEnd = scanLineEnd txt pos len
            nextPos = if lineEnd < len then S lineEnd else len
            acc' = case findStrInRange txt szPat pos lineEnd szPatLen of
                     Nothing => acc
                     Just afterSz =>
                       case parseDecUntilChar txt ')' afterSz lineEnd of
                         Nothing => acc
                         Just (sz, afterParen) =>
                           case findStrInRange txt fnPat afterParen lineEnd fnPatLen of
                             Nothing => acc
                             Just fnStart =>
                               case scanUntilChar txt '\'' fnStart lineEnd of
                                 Nothing => acc
                                 Just fnEnd =>
                                   if fnEnd <= fnStart then acc
                                   else recordFrame (substr fnStart (minus fnEnd fnStart) txt) sz acc
        in go fuel nextPos len acc'

public export
record StackReport where
  constructor MkStackReport
  maxFrameBytes, maxStackBytes : Nat

public export
Eq StackReport where
  a == b = a.maxFrameBytes == b.maxFrameBytes && a.maxStackBytes == b.maxStackBytes

public export
Show StackReport where
  show r = "maxFrame=" ++ show r.maxFrameBytes ++ "B maxStack=" ++ show r.maxStackBytes ++ "B"

-- tailcc moves the argument area on a replacement. The anchor is just
-- above the incoming arguments, including padding. The saved PC on x86
-- is charged by the ordinary caller and stays constant on a replacement.
returnSlot : TargetProfile -> Nat
returnSlot tp = if isX86Target tp.targetId then wordBytes else 0

-- Both scalar register banks cover this prefix. After the first aggregate
-- a bank may have been exhausted by a consecutive group. Allow every
-- remaining value on the stack. A builder is four machine words.
scalarArg : Maybe LayoutTable -> Ty -> Bool
scalarArg _ (TProd (_ :: _)) = False
scalarArg _ TBuilder = False
scalarArg _ (TVec _ _) = False
scalarArg (Just lays) (TSum sid) =
  maybe True (\si => not (sumIsInlineAggregate si.repr)) (findSum sid lays)
scalarArg _ _ = True

-- A fixed vector can be split, widened or scalarized. Allow each lane
-- one native vector slot and up to another slot of alignment padding.
mutual
  argumentBytes : Maybe LayoutTable -> Nat -> Ty -> Nat
  argumentBytes ml v (TProd (t :: ts)) = argumentBytes ml v t + fieldBytes ml v ts
  argumentBytes _  v (TVec n _) = n * (v + v)
  argumentBytes _  _ TBuilder = builderBytes
  argumentBytes (Just lays) _ (TSum sid) = case findSum sid lays of
    Just si => case si.repr of
      SLInlineProd _ sa         => max wordBytes (alignUp sa.byteSize A8)
      SLInlineOption _ _ _ sa   => max wordBytes (alignUp sa.byteSize A8)
      SLInlineEither _ _ _ _ sa => max wordBytes (alignUp sa.byteSize A8)
      _ => wordBytes
    Nothing => wordBytes
  argumentBytes _  _ _ = wordBytes

  fieldBytes : Maybe LayoutTable -> Nat -> List Ty -> Nat
  fieldBytes _  _ [] = 0
  fieldBytes ml v (t :: ts) = argumentBytes ml v t + fieldBytes ml v ts

-- Reserve ordinary arguments too. A caller may adjust its stack at
-- the call site instead of reserving a fixed outgoing area at entry.
incomingArea : Maybe LayoutTable -> TargetProfile -> CallConv -> Ty -> List (Ty, a) -> Nat
incomingArea ml tp cc result args =
  let registers : Nat = if isArm64Target tp.targetId then 8
                        else if isX86Target tp.targetId then 6
                        else 0
      slot = if cc == CCTail then returnSlot tp else 0
      simd = if isX86Target tp.targetId then divNatNZ (hwVectorBits tp.hw) 8 ItIsSucc else 16
      raw = if scalarArg ml result then spilled simd registers args
            else wordBytes + spilled simd 0 args
  in if registers == 0 then 0 else minus (16 * divNatNZ (raw + slot + 15) 16 ItIsSucc) slot
  where
    spilled : Nat -> Nat -> List (Ty, a) -> Nat
    spilled v k [] = 0
    spilled v (S k) ((t,_) :: rest) =
      if scalarArg ml t then spilled v k rest else argumentBytes ml v t + spilled v 0 rest
    spilled v Z ((t,_) :: rest) = argumentBytes ml v t + spilled v 0 rest

record StackActivation where
  constructor Calls
  symbol : String
  incoming : Nat
  edges : List (Nat, Transfer)

-- A release SCC already has a single depth. Keep each member's retained
-- calls paired with its own frame. The member with the largest frame need
-- not be the one with the deepest callee.
Vertices : Type -> Type
Vertices s = STVec s (List StackActivation)

record Component where
  constructor TogetherAt
  indices : List Nat
  frames : List StackActivation
  depthBound : Nat

export
data StackPlan = Components TargetProfile Nat (List Component)

-- Verify that every intra-component RetainFrame edge strictly decrements a
-- trailing unsigned 32-bit countdown parameter checked for zero at entry, and
-- that every external caller supplies a constant upper bound on that parameter.
verifyBoundedCycleST : STVec s FnGraph -> Nat -> StrMap (Nat, Ty) -> STBitSet s ->
                       STIdTable s (List Nat) -> List Nat -> STBitSet s -> ST s (Maybe Nat)
verifyBoundedCycleST fnVec fnCount slots tailCC callersOf part inside = do
  okRef <- newSTRef True
  budgetRef <- newSTRef (the Nat 0)
  forEachST part (\i => whenST !(readSTRef okRef) $ do
    ifST (i >= fnCount) (writeSTRef okRef False) $ do
      Just fg <- readSTVec fnVec i | Nothing => writeSTRef okRef False
      ifST (any (isValueSubRgnKind . (.kind)) fg.regions) (writeSTRef okRef False) $ do
        Just root <- pure (fastRootRegion fg) | Nothing => writeSTRef okRef False
        Just (MkBlockArg bId (TInt W32 Unsigned) _) <- pure (last' root.args)
          | _ => writeSTRef okRef False
        ns <- loadNodeTblST fg.nodes
        Just sw <- lookupST ns root.term | Nothing => writeSTRef okRef False
        (InstSwitch [(0, rSlow)] rBody, [sc]) <- pure (sw.instr, sw.src)
          | _ => writeSTRef okRef False
        ifST (sc /= bId || rSlow == rBody) (writeSTRef okRef False) $ do
          rgnMap <- loadRgnTblST fg.regions
          slowRgns <- computeDescRgnsST rgnMap fg.regions (regionCapacity fg) rSlow
          setBitST slowRgns root.rgnId
          callerTail <- testBitST tailCC i
          let isSubOne : UOpId -> ST s Bool
              isSubOne u = do
                Just n <- lookupST ns u | Nothing => pure False
                (InstAlu AluSub, [x, y]) <- pure (n.instr, n.src) | _ => pure False
                ifST (x /= bId) (pure False) $ do
                  Just k <- lookupST ns y | Nothing => pure False
                  case k.instr of
                    InstConst (CBits W32 Unsigned raw) => pure (maskBits W32 raw == 1)
                    _ => pure False
          forEachST fg.nodes (\nd => whenST !(readSTRef okRef) $ case directCall nd of
            Nothing => pure ()
            Just ct => whenJustST (smLookup ct.callee slots) (\(v, ty) => whenST !(testBitST inside v) $ do
              inSlow <- testBitST slowRgns nd.home
              ifST inSlow (writeSTRef okRef False) $ do
                Just arg <- pure (last' nd.src) | Nothing => writeSTRef okRef False
                isRetain <- case nd.instr of
                  InstCall _ => pure True
                  InstTailCall _ => do
                    calleeTail <- testBitST tailCC v
                    pure (case tailTransfer (returnSite True) (if callerTail then CCTail else CCC)
                                 (if calleeTail then CCTail else CCC) fg.retTy ty of
                            RetainFrame => True
                            ReplaceFrame => False)
                  _ => pure True
                valid <- ifST isRetain (isSubOne arg)
                           (ifST (arg == bId) (pure True) (isSubOne arg))
                unlessST valid (writeSTRef okRef False))))
  -- Verify every external caller supplies a constant u32 budget.
  forEachST part (\v => whenST !(readSTRef okRef) $ do
    callers <- readIdTableOr callersOf v []
    forEachST callers (\u => whenST !(readSTRef okRef) $ do
      inPart <- testBitST inside u
      unlessST inPart $ do
        ifST (u >= fnCount) (writeSTRef okRef False) $ do
          Just callerFg <- readSTVec fnVec u | Nothing => writeSTRef okRef False
          cns <- loadNodeTblST callerFg.nodes
          forEachST callerFg.nodes (\nd => whenST !(readSTRef okRef) $ case directCall nd of
            Nothing => pure ()
            Just ct => case smLookup ct.callee slots of
              Just (target, _) => whenST (target == v) $ do
                Just arg <- pure (last' nd.src) | Nothing => writeSTRef okRef False
                Just cNd <- lookupST cns arg | Nothing => writeSTRef okRef False
                case cNd.instr of
                  InstConst (CBits W32 Unsigned raw) =>
                    modifySTRef budgetRef (maxOf (cast (maskBits W32 raw)))
                  _ => writeSTRef okRef False
              Nothing => pure ())))
  ok <- readSTRef okRef
  k <- readSTRef budgetRef
  pure (if ok then Just (max 1 k) else Nothing)

-- Only entry-reachable components can contribute to the bound. All
-- successors precede their callers in Tarjan order.
sealStackST : TargetProfile -> Nat -> STVec s FnGraph -> Nat -> StrMap (Nat, Ty) ->
              STBitSet s -> Vertices s -> ST s (Either String StackPlan)
sealStackST tp roots fnVec fnCount slots tailCC rows = do
  n <- lenSTVec rows
  adj <- newSTIdTable n (the (List Nat) [])
  callersOf <- newSTIdTable n (the (List Nat) [])
  forRangeST 0 n (\i => do
    Just members <- readSTVec rows i | Nothing => pure ()
    let es = foldr (\row, rest => foldr ((::) . fst) rest row.edges) [] members
    writeIdTable adj i es
    forEachST es (\v => modifyIdTable callersOf v (i ::)))
  parts <- strongComponentsST adj
  inside <- newSTBitSet n
  reached <- newSTBitSet n
  err <- newSTRef (the (Maybe String) Nothing)
  groups <- newSTRef (the (List Component) [])
  forEachST (reverse parts) (\part => do
    active <- anyListST (\i => if i < roots then pure True else testBitST reached i) part
    whenST active $ do
      forEachST part (setBitST inside)
      cyclicSym <- newSTRef (the (Maybe String) Nothing)
      members <- foldListST (\acc, i => do
        Just frames <- readSTVec rows i
          | Nothing => do writeSTRef err (Just "missing stack vertex")
                          pure acc
        forEachST frames (\row => forEachST row.edges (\(v,t) => do
          whenST (v >= roots) (setBitST reached v)
          case t of
            ReplaceFrame => pure ()
            RetainFrame => do
              cyclic <- testBitST inside v
              whenST cyclic (modifySTRef cyclicSym (\cur => cur <|> Just row.symbol))))
        pure (frames ++ acc)) [] part
      bound <- case !(readSTRef cyclicSym) of
        Nothing => pure (the Nat 0)
        Just sym => do
          mb <- verifyBoundedCycleST fnVec fnCount slots tailCC callersOf part inside
          case mb of
            Just k => pure k
            Nothing => do
              writeSTRef err (Just ("unbounded native stack cycle through " ++ sym))
              pure 0
      forEachST part (clearBitST inside)
      modifySTRef groups (TogetherAt part members bound ::))
  Nothing <- readSTRef err | Just msg => pure (Left msg)
  Right . Components tp n <$> readSTRef groups

record Disposal where
  constructor Release
  full, children : Nat
  kind : ReleaseKind

record StackGraph (0 s : Type) where
  constructor Graph
  rows : Vertices s
  finalizer : Maybe Nat
  sums : SumTable s Disposal
  failed : STRef s (Maybe String)

connect : StackGraph s -> Nat -> Nat -> Transfer -> ST s ()
connect g i j how = do
  Just (caller :: rest) <- readSTVec g.rows i
    | _ => writeSTRef g.failed (Just "missing stack caller")
  _ <- replaceSTVec g.rows i ({ edges := (j,how) :: caller.edges } caller :: rest)
  pure ()

dropValue : StackGraph s -> Nat -> Ty -> ST s ()
dropValue g i ty = forEachST (releaseTargets (sumTableLayouts g.sums) ty) (\sid => do
  Just dest <- lookupSumEntry g.sums sid | Nothing => pure ()
  connect g i dest.full RetainFrame)

-- Each full-release group is already maximal under musttail or an iterative
-- spine loop. A reset retains the child helper even when it calls back into
-- that group.
releaseGraph : Nat -> StackGraph s -> List ReleaseGroup -> ST s ()
releaseGraph tailBase g groups = do
  let lays = sumTableLayouts g.sums
  forEachST groups (\group => do
    full <- pushSTVec g.rows (if needsSharedPop group then [Calls sccPopName tailBase []] else [])
    forEachST group.members (\si => do
      children <- pushSTVec g.rows [Calls (sumReleaseChildName si.sumId) 0 []]
      putSumEntry g.sums si.sumId (Release full children group.releaseKind)))
  forEachST groups (\group => forEachST group.members (\si => do
    Just node <- lookupSumEntry g.sums si.sumId | Nothing => writeSTRef g.failed (Just "missing release entry")
    Just peers <- readSTVec g.rows node.full | Nothing => writeSTRef g.failed (Just "missing release group")
    _ <- replaceSTVec g.rows node.full (Calls (sumReleaseName si.sumId) (if isSteppedKind node.kind then tailBase else 0) [] :: peers)
    eachReleaseTarget lays si (\sid => do
      Just dest <- lookupSumEntry g.sums sid | Nothing => pure ()
      connect g node.children dest.full RetainFrame
      unlessST (sameReleaseCycle node.kind dest.kind)
               (connect g node.full dest.full RetainFrame))))

-- Only subtrees of a value-producing region return into a continuation.
-- The same parent walk classifies these sites during tail lowering.
callsST : StackGraph s -> StrMap (Nat, Ty) -> STBitSet s -> Nat -> FnGraph -> ST s ()
callsST g slots tailCC i f = do
  scopes <- ifST (any (isValueSubRgnKind . (.kind)) f.regions) (do
    let cap = regionCapacity f
    regions <- newSTNatMap cap
    forEachST f.regions (\r => insertNatMap regions r.rgnId r)
    Just <$> computeFnRetRgnsST regions f.regions cap) (pure Nothing)
  caller <- testBitST tailCC i
  defs <- newSTRef (the (Maybe (STNatMap s Definition)) Nothing)
  forEachST f.nodes (\nd => do
    let call = \name, isTail => case smLookup name slots of
          Nothing => writeSTRef g.failed (Just ("unresolved stack callee " ++ name))
          Just (j, ty) => do
            transfer <- ifST isTail (do
              callee <- testBitST tailCC j
              outer <- case scopes of
                Nothing => pure True
                Just bits => testBitST bits nd.home
              pure (tailTransfer (returnSite outer)
                     (if caller then CCTail else CCC) (if callee then CCTail else CCC)
                     f.retTy ty)) (pure RetainFrame)
            connect g i j transfer
    let release = \x => do
          seen <- readSTRef defs
          table <- case seen of
            Just d => pure d
            Nothing => do
              d <- definitionTableST f
              writeSTRef defs (Just d)
              pure d
          Just arg <- lookupNatMap table x | Nothing => writeSTRef g.failed (Just "missing drop source")
          case (nd.instr, defTy arg) of
            -- Fused unpack bypasses the helper, but its children fit the
            -- same entry bound (fusedDropBound).
            (InstReset ReleaseFields, TSum id) => do
              Just route <- lookupSumEntry g.sums id | Nothing => pure ()
              connect g i route.children RetainFrame
            (_, ty) => dropValue g i ty
    case nd.instr of
      InstCall name => call name False
      InstTailCall name => call name True
      InstAlloc AllocCaf => whenJustST g.finalizer (\j => dropValue g j nd.ty)
      InstDrop DropFull => forEachST nd.src release
      InstDrop DropUniqueDeep => forEachST nd.src release
      InstReset ReleaseFields => whenJustST (head' nd.src) release
      InstStore => whenJustST (head' (reverse nd.src)) release
      _ => pure ())

-- The initiating caller drains synchronously. A pthread starts at worker
-- instead. Both use the same pull switch and the same allocated stack size.
orderedRootsST : LayoutTable -> TargetProfile -> Vertices s -> List WorkerABI -> ST s ()
orderedRootsST _ _ _ [] = pure ()
orderedRootsST lays tp rows jobs = do
  pull <- pushSTVec rows [Calls pullName 0 []]
  _ <- pushSTVec rows [Calls workerName 0 [(pull, RetainFrame)]]
  targets <- mapListST (\abi => do
    dest <- case abi.invocation of
      OnList _ _ _ _ (IntoCell selector body _ _) => do
        let area = incomingArea (Just lays) tp CCC body.retTy [(selector.ty, ()), (body.retTy, ())]
        pushSTVec rows [Calls (scanName abi.mapId) area []]
      OnList _ _ _ _ ByValue => pure abi.workerId
      OnHome _ => pure abi.workerId
    pure (dest, RetainFrame)) jobs
  _ <- replaceSTVec rows pull [Calls pullName 0 targets]
  pure ()

export
planStack : {lays : LayoutTable} -> TargetProfile -> Bool -> (m : UIRModule) -> ShardPlan m lays ->
            Either String StackPlan
planStack {lays} tp checked m plan = runST (\s => do
  let slots = linkedSlots m.fns
      isWasm = hwBackend tp.hw == BackendWasm64
      isPtx  = hwBackend tp.hw == BackendPTX
      jobs = if isWasm then [] else map workerABI (workers (planJobs plan))
      n = length m.fns
  tailCC <- if isPtx then newSTBitSet {s} n else markTailST slots m
  wrappers <- newSTBitSet n
  forEachST jobs (\abi => setBitST wrappers abi.mapId)
  rows <- newSTVec (n + length jobs + 3)
  forEachST m.fns (\f => do
    i <- lenSTVec rows
    tail <- testBitST tailCC i
    let incoming = incomingArea (Just lays) tp (if tail then CCTail else CCC) f.retTy f.params
    _ <- pushSTVec rows [Calls f.fnName incoming []]
    pure ())
  orderedRootsST lays tp rows jobs
  let groups = concatMap (.releases) (codeUnits plan)
  let entry = if isWasm || isPtx || m.entryName == ""
                 then Nothing else smLookup m.entryName slots
  root <- case entry of
    Nothing => pure Nothing
    Just (i,ty) => do
      body <- pushSTVec rows [Calls bodyName 0 [(i, RetainFrame)]]
      pure (Just (body,ty))
  finalizer <- ifST checked
    (Just <$> pushSTVec rows [Calls "__idris_release_cells" 0 []]) (pure Nothing)
  roots <- lenSTVec rows
  g <- Graph rows finalizer <$> newSumTable lays <*> newSTRef Nothing
  releaseGraph (returnSlot tp) g groups
  whenJustST root (\(body,ty) => dropValue g body ty)
  forEachST jobs $ \abi => do
    -- Admission returns before the wrapper pulls work. Charge its
    -- scalar argument area on this edge, independently of worker depth.
    let launch = launchFor abi.invocation
        word = TInt W64 Unsigned
        area = incomingArea Nothing tp CCC word (replicate (launchWords launch) (word, ()))
    admission <- pushSTVec rows [Calls ("idris_rt_" ++ launchName launch) area []]
    connect g abi.mapId admission RetainFrame
    connect g abi.mapId n RetainFrame
    let release = \mode, ty => whenST (mode /= Borrow) (dropValue g abi.mapId ty)
    case abi.invocation of
      OnHome env => release env abi.captures
      OnList src _ env xs _ => do
        release xs (TSum src.sid)
        whenJustST env (\mode => release mode abi.captures)
  position <- newSTRef (the Nat 0)
  forEachST m.fns (\f => do
    i <- readSTRef position
    writeSTRef position (S i)
    wrap <- testBitST wrappers i
    unlessST wrap (callsST g slots tailCC i f))
  fnVec <- fromListSTVec m.fns
  Nothing <- readSTRef g.failed | Just msg => pure (Left msg)
  sealStackST tp roots fnVec n slots tailCC rows)

-- One edge contributes its own retained bytes in addition to the depth
-- reached below it. A replacement contributes no bytes across the call.
edgeDemand : Transfer -> Nat -> Nat -> Nat -> Nat
edgeDemand RetainFrame frame slot k = frame + slot + k
edgeDemand ReplaceFrame _ _ k = k

-- The update retains the witness for every already-seen caller and
-- establishes the new obligation for any successor's eventual demand.
0 coversBoth : (a,b : Nat) -> (LTE a (maxOf a b), LTE b (maxOf a b))
coversBoth Z Z = (LTEZero, LTEZero)
coversBoth Z (S b) = (LTEZero, reflexive)
coversBoth (S a) Z = (reflexive, LTEZero)
coversBoth (S a) (S b) with (coversBoth a b)
  _ | (x,y) with (a <= b)
    _ | True = (LTESucc x, LTESucc y)
    _ | False = (LTESucc x, LTESucc y)

0 underCall : (t : Transfer) -> (f, slot : Nat) -> LTE a b ->
              LTE (edgeDemand t f slot a) (edgeDemand t f slot b)
underCall ReplaceFrame _ _ le = le
underCall RetainFrame _ _ le = plusLteMonotone reflexive le

export
0 coversEdge : {0 actual : Nat} -> (t : Transfer) -> (f, slot, best, k : Nat) -> LTE actual k ->
               let bound = maxOf (edgeDemand t f slot k) best in
               (LTE best bound, LTE (edgeDemand t f slot actual) bound)
coversEdge t f slot best k ok =
  let (next, old) = coversBoth (edgeDemand t f slot k) best
  in (old, transitive (underCall t f slot ok) next)

-- A point reached after any finite sequence of transfers. The anchor
-- precedes incoming arguments. Only an ordinary call advances it.
data StackPoint : Nat -> Nat -> Nat -> Type where
  InFrame : LTE a area -> LTE l localCap -> LTE (area + localCap) k ->
            StackPoint p k (p + (a + l))
  Retarget : LTE (edgeDemand ReplaceFrame 0 0 kNext) k ->
             StackPoint p kNext h -> StackPoint p k h
  Descend : LTE a area -> LTE l localCap -> LTE s slotCap ->
            LTE (edgeDemand RetainFrame (area + localCap) slotCap kNext) k ->
            StackPoint (p + (a + l + s)) kNext h -> StackPoint p k h

0 coversPoint : StackPoint p k h -> LTE h (p + k)
coversPoint (InFrame args local row) =
  plusLteMonotone reflexive (transitive (plusLteMonotone args local) row)
coversPoint (Retarget edge rest) =
  transitive (coversPoint rest) (plusLteMonotone reflexive edge)
coversPoint {p} (Descend {a,l,s,kNext} args local ret edge rest) =
  let charged = plusLteMonotone (plusLteMonotone args local) ret
      below = transitive (plusLteMonotone charged reflexive) edge
  in transitive (coversPoint rest)
       (rewrite sym (plusAssociative p (a + l + s) kNext) in plusLteMonotone reflexive below)

-- Fusing an unpack can call a child directly. In a stepped component
-- the child already has its parent's depth. Across components the full
-- entry pays at least that much, including the retained return slot.
0 fusedDropBound : (t : Transfer) -> (caller, parent, slot, child, best : Nat) ->
    LTE (edgeDemand RetainFrame caller slot child)
        (edgeDemand RetainFrame caller slot (maxOf (edgeDemand t parent slot child) best))
fusedDropBound t caller parent slot child best =
  underCall RetainFrame caller slot
    (transitive (dominates t parent slot child) (fst (coversBoth (edgeDemand t parent slot child) best)))
  where
    0 dominates : (how : Transfer) -> (parent, slot, child : Nat) -> LTE child (edgeDemand how parent slot child)
    dominates ReplaceFrame _ _ _ = reflexive
    dominates RetainFrame parent slot child =
      rewrite plusCommutative (parent + slot) child in lteAddRight child

export
computeMaxStackBytes : StackPlan -> StrMap Nat -> StackReport
computeMaxStackBytes (Components tp n parts) frames = runST (\s => do
  let maxFrame = foldl (\mx, (_, sz) => maxOf mx sz) 0 (smEntries frames)
  depths <- newSTIdTable {s} n (the Nat 0)
  peak <- newSTRef maxFrame
  forEachST parts (\group => do
    ifST (group.depthBound == 0)
      (do best <- newSTRef (the Nat 0)
          forEachST group.frames (\row => do
            let size = row.incoming + fromMaybe 0 (smLookup row.symbol frames)
            modifySTRef best (maxOf size)
            forEachST row.edges (\(v, transfer) => do
              downstream <- readIdTableOr depths v 0
              modifySTRef best (maxOf (edgeDemand transfer size (returnSlot tp) downstream))))
          depth <- readSTRef best
          forEachST group.indices (\i => writeIdTable depths i depth)
          modifySTRef peak (maxOf depth))
      (do inGroup <- newSTBitSet n
          forEachST group.indices (setBitST inGroup)
          maxSelfRef <- newSTRef (the Nat 0)
          maxOutRef <- newSTRef (the Nat 0)
          forEachST group.frames (\row => do
            let size = row.incoming + fromMaybe 0 (smLookup row.symbol frames)
            modifySTRef maxSelfRef (maxOf (size + returnSlot tp))
            forEachST row.edges (\(v, transfer) => do
              intra <- testBitST inGroup v
              unlessST intra $ do
                downstream <- readIdTableOr depths v 0
                modifySTRef maxOutRef (maxOf (edgeDemand transfer size (returnSlot tp) downstream))))
          maxSelf <- readSTRef maxSelfRef
          maxOut <- readSTRef maxOutRef
          let depth = group.depthBound * maxSelf + maxOf maxSelf maxOut
          forEachST group.indices (\i => writeIdTable depths i depth)
          modifySTRef peak (maxOf depth)))
  depth <- readSTRef peak
  -- A Wasm export enters through run and exactly one generated invoke.
  -- The application graph is independent of the export table, so bound
  -- that one adapter by the largest reported frame.
  let boundary = if hwBackend tp.hw == BackendWasm64
                    then fromMaybe 0 (smLookup "run" frames) + maxFrame
                    else returnSlot tp
  pure (MkStackReport maxFrame (depth + boundary + tp.redZoneBytes)))

-- 4. Pure `idris_rt_program_built` LLVM IR Emitter

hexDigit : Nat -> Char
hexDigit n =
  if n < 10 then chr (ord '0' + cast n)
  else chr (ord 'A' + cast (minus n 10))

escapeLlvmBytes : String -> String
escapeLlvmBytes s = concatMap escChar (unpack s)
  where
    escChar : Char -> String
    escChar c =
      let code : Nat = cast (ord c)
      in if code >= 32 && code < 127 && c /= '"' && c /= '\\'
           then singleton c
           else
             let hi = (code `div` 16) `mod` 16
                 lo = code `mod` 16
             in "\\" ++ pack [hexDigit hi, hexDigit lo]

||| Compute `(stackBytes, frameBytes)` embedded in `idris_rt_program_built`.
||| Uses a 128 KiB stack floor (64 KiB margin + up to 64 KiB acyclic frames)
||| and 4 KiB guard floor so virtually all programs link in one ThinLTO pass.
public export
builtStackPlan : TargetProfile -> Nat -> Nat -> (Nat, Nat)
builtStackPlan tp maxStackBytes maxFrameBytes =
  ( maxOf (maxStackBytes + 65536) 131072
  , maxOf maxFrameBytes 4096
  )

||| Canonical LLVM 24 IR for `idris_rt_program_built` carrying the compile-time
||| stack bound, guard frame margin, signal stack margin, and program name.
public export
emitProgramBuiltIR : TargetProfile -> String -> Nat -> Nat -> String
emitProgramBuiltIR tp rawName maxStackBytes maxFrameBytes =
  let progName   = if rawName == "" then "a.out" else rawName
      nameLen    = length (unpack progName)
      (stackBytes, frameBytes) = builtStackPlan tp maxStackBytes maxFrameBytes
      sigBytes   : Nat = 65536
      arrInit    = if nameLen == 0 then "zeroinitializer"
                   else "c\"" ++ escapeLlvmBytes progName ++ "\""
  in unlines
       [ "source_filename = \"idris_rt_program_built\""
       , "target datalayout = \"" ++ tp.dataLayout ++ "\""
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

-- All native, checked and Wasm64 artifacts come from one runtime build.
public export
record ToolchainPaths where
  constructor MkToolchainPaths
  llvmDir    : String
  runtimeDir : String
  gmpArchive : Maybe String
  grant : CpuGrant

public export
record RustStack where
  constructor MkRustStack
  depth : Nat
  largest : Nat

export covering
reactorFrames : ToolchainPaths -> List RustPackage -> IO (Either String RustStack)
reactorFrames tc packages =
  if any (.usesReactor) packages then do
    Right text <- readFile (tc.runtimeDir ++ "/reactor-stack") | Left err => pure (Left ("missing reactor stack report: " ++ show err))
    pure $ case map parseDecNat (lines (trim text)) of
      [Just depth, Just frame] =>
        if depth >= frame && frame > 0 then Right (MkRustStack depth frame)
        else Left "inconsistent reactor stack report"
      _ => Left "invalid reactor stack report"
  else pure (Right (MkRustStack 0 0))

public export
record DriverOptions where
  constructor MkDriverOptions
  target         : TargetProfile
  emit           : EmitKind
  optimize       : Bool
  checkedRuntime : Bool
  enableLto      : Bool
  ltoCacheDir    : Maybe String
  debugInfo      : Bool
  tracer         : TimeTracer
  programName    : String
  outputPath     : String
  toolchain      : ToolchainPaths
  keepTemps      : Bool
  imports        : List RustPackage
  reactor        : RustStack

targetAttrArg : TargetProfile -> List String
targetAttrArg tp = if tp.features == "" then [] else ["-mattr=" ++ tp.features]

||| Stage 1 (raw `opt`): `opt -O3` (or `-passes=verify` under `--no-opt`).
public export
optO3Args : ToolchainPaths -> TargetProfile -> Bool -> Bool -> String -> String -> List String
optO3Args tc tp optimize emitText inPath outPath =
  [ tc.llvmDir ++ "/opt"
  , if optimize then "-passes=default<O3>" else "-passes=verify"
  , "-mtriple=" ++ targetTriple tp.targetId
  , "-mcpu=" ++ targetCpuFlag tp.targetId
  ]
  ++ targetAttrArg tp
  ++ (if emitText then ["-S"] else [])
  ++ [inPath, "-o", outPath]

||| Stage 1 (per-CGU ThinLTO bitcode): `opt -passes=verify --thinlto-bc` emits
||| ThinLTO summary bitcode directly to `.o` so `clang -flto=thin` passes every
||| shard straight to `lld` with zero `clang -cc1` subprocesses and defers all
||| O3 optimization, cross-CGU importing, and codegen into `lld`'s single
||| multi-threaded ThinLTO pool.
public export
optThinBcArgs : ToolchainPaths -> TargetProfile -> String -> String -> List String
optThinBcArgs tc tp inLl outObj =
  [ tc.llvmDir ++ "/opt"
  , "-passes=verify"
  , "--thinlto-bc"
  , "-mtriple=" ++ targetTriple tp.targetId
  , "-mcpu=" ++ targetCpuFlag tp.targetId
  ]
  ++ targetAttrArg tp
  ++ [inLl, "-o", outObj]

||| Stage 3a: Emit target assembly with `llc`.
public export
emitAsmArgs : ToolchainPaths -> TargetProfile -> Bool -> String -> String -> List String
emitAsmArgs tc tp optimize inBc outAsm =
  [ tc.llvmDir ++ "/llc"
  , "-filetype=asm"
  , "-mtriple=" ++ targetTriple tp.targetId
  , "-mcpu=" ++ targetCpuFlag tp.targetId
  , "-relocation-model=pic"
  , if optimize then "-O3" else "-O0"
  ]
  ++ targetAttrArg tp
  ++ [inBc, "-o", outAsm]

||| Stage 3b: Emit native `.o` with `-fstack-size-section`, PIE, and CPU mitigations.
public export
emitObjArgs : ToolchainPaths -> TargetProfile -> Bool -> String -> String -> List String
emitObjArgs tc tp optimize inPath outObj =
  [ tc.llvmDir ++ "/clang"
  , "--target=" ++ targetTriple tp.targetId
  , "-Wno-override-module"
  , "-c"
  , "-fPIE"
  , "-fstack-size-section"
  , cpuFlagsForTarget tp
  , if optimize then "-O3" else "-O0"
  ]
  ++ tp.mitigationFlags
  ++ (if tp.isDarwin then [] else ["-ffunction-sections", "-fdata-sections"])
  ++ [inPath, "-o", outObj]

||| Stage 4: Read `.stack_sizes` section via `llvm-readobj --stack-sizes`.
public export
readStackSizesArgs : ToolchainPaths -> String -> List String
readStackSizesArgs tc objPath =
  [tc.llvmDir ++ "/llvm-readobj", "--stack-sizes", objPath]

||| Bounded 512 MiB ThinLTO disk cache policy (24h expiry, 1h prune interval).
public export
thinLtoCachePolicy : String
thinLtoCachePolicy = "cache_size_bytes=536870912:prune_after=86400s:prune_interval=3600s"

||| Target-specific `lld` incremental ThinLTO cache flags (Darwin Mach-O vs ELF).
public export
thinLtoCacheArgs : TargetProfile -> Maybe String -> List String
thinLtoCacheArgs _ Nothing = []
thinLtoCacheArgs tp (Just dir) =
  if dir == "" then []
  else if tp.isDarwin
    then ["-Wl,-cache_path_lto," ++ dir, "-Wl,--thinlto-cache-policy=" ++ thinLtoCachePolicy]
    else ["-Wl,--thinlto-cache-dir=" ++ dir, "-Wl,--thinlto-cache-policy=" ++ thinLtoCachePolicy]

-- Give the linker one definition of the Rust primitives before it searches
-- the archive for the entry point, dependencies and optional shard pool.
-- All CGUs can import small operations without copying the allocator state.
runtimeImport : DriverOptions -> Maybe String
runtimeImport opts =
  if opts.enableLto && opts.optimize && not opts.checkedRuntime
     then Just (opts.toolchain.runtimeDir ++ "/idris_rt.thin.o")
     else Nothing

linkInputs : DriverOptions -> List String
linkInputs opts =
  let lib = if opts.checkedRuntime then "/libidris_rt_checked.a" else "/libidris_rt.a"
  in map (.archive) opts.imports ++ maybe [] pure (runtimeImport opts)
     ++ [opts.toolchain.runtimeDir ++ lib] ++ maybe [] (\g => if g == "" then [] else [g]) opts.toolchain.gmpArchive

linkExeArgsWithLtoObj : DriverOptions -> Maybe String -> List String -> String -> List String
linkExeArgsWithLtoObj opts ltoObjDir progInputs builtInput =
  let tc     = opts.toolchain
      tp     = opts.target
      ltoLvl = if opts.optimize then "3" else "0"
      objArg = case ltoObjDir of
                 Just d  => if tp.isDarwin then ["-Wl,-object_path_lto," ++ d] else []
                 Nothing => []
      ltoArg = if opts.enableLto
                 then [ "-flto=thin"
                      , "-O" ++ ltoLvl
                      , "-Wl,--lto-O" ++ ltoLvl
                      , "-Wl,--lto-CGO" ++ ltoLvl
                      ]
                      ++ thinLtoCacheArgs tp opts.ltoCacheDir
                      ++ objArg
                 else []
  in [ tc.llvmDir ++ "/clang"
     , "--target=" ++ targetTriple tp.targetId
     , "-Wno-override-module"
     , "-fuse-ld=lld"
     , "-Wl,--threads=" ++ show (processors tc.grant)
     ]
     ++ ltoArg
     ++ tp.mitigationFlags
     ++ [cpuFlagsForTarget tp]
     ++ progInputs
     ++ [builtInput]
     ++ linkInputs opts
     ++ executableLayoutArgs tp
     ++ ["-o", opts.outputPath]

||| Stage 5: Link executable with single-pass parallel ThinLTO O3 + bounded
||| incremental cache + lld everywhere (never mold).
public export
linkExeArgs : DriverOptions -> List String -> String -> List String
linkExeArgs opts = linkExeArgsWithLtoObj opts Nothing

-- 6. Stack-Report Sidecar Codecs & Unboxed 128-Bit Cache Fingerprinting

public export
record EmittedShard where
  constructor MkEmittedShard
  shardIdx : Nat
  llvmIr   : String

hexNibble32 : Bits32 -> Char
hexNibble32 n =
  let d = n .&. 15
  in if d < 10 then chr (ord '0' + cast d)
     else chr (ord 'a' + cast (d - 10))

hexBits32 : Bits32 -> String
hexBits32 w =
  pack
    [ hexNibble32 (shiftR w 28), hexNibble32 (shiftR w 24)
    , hexNibble32 (shiftR w 20), hexNibble32 (shiftR w 16)
    , hexNibble32 (shiftR w 12), hexNibble32 (shiftR w 8)
    , hexNibble32 (shiftR w 4),  hexNibble32 w
    ]

record Hash128 where
  constructor MkHash128
  h0 : Bits32
  h1 : Bits32
  h2 : Bits32
  h3 : Bits32

initHash128 : Hash128
initHash128 = MkHash128 0x811c9dc5 0x9e3779b9 0x85ebca6b 0xc2b2ae35

mixWord128 : Hash128 -> Bits32 -> Hash128
mixWord128 (MkHash128 a b c d) w =
  let a' = (a `xor` w) * 2654435761
      b' = (b `xor` (w + a')) * 2246822519
      c' = (c `xor` shiftR a' 13) * 3266489917
      d' = (d `xor` shiftR b' 17) * 668265263
  in MkHash128 (a' `xor` shiftR d' 11) (b' `xor` shiftR c' 7) (c' `xor` shiftR b' 5) (d' `xor` shiftR a' 15)

mixStr128 : Hash128 -> String -> Hash128
mixStr128 h s = foldl (\acc, ch => mixWord128 acc (cast (ord ch))) (mixWord128 h (cast (length s))) (unpack s)

hash128Hex : Hash128 -> String
hash128Hex (MkHash128 a b c d) = hexBits32 a ++ hexBits32 b ++ hexBits32 c ++ hexBits32 d

-- Frame sizes are evidence about a complete backend invocation.
-- Changes to a callee can change the frame in an unchanged importer.
public export
formatFrameMapSidecar : List (String, Nat) -> String
formatFrameMapSidecar entries =
  fastConcat ("v1\n" :: map (\(nm, sz) => nm ++ " " ++ show sz ++ "\n") entries ++ ["end\n"])

public export
parseFrameMapSidecar : String -> Maybe (StrMap Nat)
parseFrameMapSidecar txt =
  case lines txt of
    ("v1" :: rest) => go rest smEmpty
    _              => Nothing
  where
    go : List String -> StrMap Nat -> Maybe (StrMap Nat)
    go [] _ = Nothing
    go (ln :: rs) acc =
      let t = trim ln
      in if t == "end" then (if isNil rs then Just acc else Nothing)
         else case words t of
           [nm, szStr] => case parseDecNat szStr of
                            Just sz => go rs (insertMaxStr nm sz acc)
                            Nothing => Nothing
           _ => Nothing

-- 7. IO Pipeline Execution (cleanly isolated at boundary)

public export
record DriverResult where
  constructor MkDriverResult
  outputPath  : String
  stackReport : StackReport

basenameOf : String -> String
basenameOf p =
  case reverse (unpack p) of
    [] => "a.out"
    cs => pack (reverse (fst (break (== '/') cs)))

parentDirOf : String -> Maybe String
parentDirOf p =
  let rev = dropWhile (== '/') (reverse (unpack p))
  in case break (== '/') rev of
       (_, [])        => Nothing
       (_, _ :: rest) =>
         let up = pack (reverse rest)
         in Just (if up == "" then "/" else up)

covering
ensureDirExists : String -> IO ()
ensureDirExists "" = pure ()
ensureDirExists "/" = pure ()
ensureDirExists dir = do
  ok <- exists dir
  if ok
    then pure ()
    else do
      case parentDirOf dir of
        Just up => if up /= dir then ensureDirExists up else pure ()
        Nothing => pure ()
      ignore (createDir dir)

runStep : String -> List String -> IO (Either String String)
runStep label = runCommand label Nothing

record CguWork where
  constructor MkCguWork
  shardIdx  : Nat
  rawLl     : String
  activeOut : String
  warnLog   : String
  roLog     : String

mkCguWork : String -> EmittedShard -> CguWork
mkCguWork baseTmp sh =
  let pfx = baseTmp ++ ".cgu" ++ show sh.shardIdx
  in MkCguWork sh.shardIdx
       (pfx ++ ".ll")
       (pfx ++ ".o")
       (pfx ++ ".warn.log")
       (pfx ++ ".ro.log")

fingerprint : DriverOptions -> Bool
fingerprint opts = opts.enableLto && maybe False (/= "") opts.ltoCacheDir

buildCguJob : DriverOptions -> CguWork -> ParallelJob
buildCguJob opts w =
  let tc = opts.toolchain
      tp = opts.target
      job = MkParallelJob ("cgu " ++ show w.shardIdx) (w.rawLl ++ ".log")
                (if fingerprint opts then Just w.activeOut else Nothing)
      sizes = if tp.isDarwin then [] else [Invoke (readStackSizesArgs tc w.activeOut) (SaveStdout w.roLog)]
  in if opts.enableLto
        then job (Invoke (optThinBcArgs tc tp w.rawLl w.activeOut) Together) []
        else job (Invoke (emitObjArgs tc tp opts.optimize w.rawLl w.activeOut) (SaveStderr w.warnLog)) sizes

writeAllShards : List (CguWork, String) -> IO (Either String ())
writeAllShards [] = pure (Right ())
writeAllShards ((w, ir) :: rest) = do
  Right () <- writeFile w.rawLl ir
    | Left err => pure (Left ("cannot write temporary IR " ++ w.rawLl ++ ": " ++ show err))
  writeAllShards rest

runParallelJobs : DriverOptions -> List ParallelJob -> IO (Either String (List String))
runParallelJobs opts = runJobs opts.toolchain.grant Nothing environment
  where
    environment : Fingerprints
    environment =
      if fingerprint opts then
        let tp = opts.target
            h0 = mixStr128 (mixStr128 initHash128 "native-stack-v6") (targetTriple tp.targetId)
            h1 = mixStr128 h0 (targetCpuFlag tp.targetId)
            h2 = mixStr128 h1 tp.features
            h3 = mixWord128 h2 ((if opts.optimize then 1 else 0)
                              + (if opts.checkedRuntime then 2 else 0)
                              + (if tp.isDarwin then 4 else 0)
                              + (if opts.debugInfo then 8 else 0))
            base = mixWord128 h3 (cast tp.redZoneBytes)
            seed = if isNil opts.imports then base else
                     mixWord128 (mixWord128 base (cast opts.reactor.depth)) (cast opts.reactor.largest)
            inputs = (opts.toolchain.llvmDir ++ "/../provenance.json") :: linkInputs opts
        in FromSeed (hash128Hex seed) inputs
      else NoFingerprints

-- A warning stream can legitimately be empty. ELF readobj prints a
-- StackSizes section even when it contains no entries.
objectFrames : String -> String -> Either String (StrMap Nat)
objectFrames path txt =
  let report = dropWhile (/= "StackSizes [") (lines txt)
  in if any (== "]") report
        then Right (parseReadobjStackSizes txt)
        else Left ("missing or incomplete stack-size report for " ++ path)

-- Consume exactly the captures requested by the executed commands.
covering
collectCguStackFrames : List ParallelJob -> IO (Either String (StrMap Nat))
collectCguStackFrames jobs = go smEmpty (concatMap (\j => j.first :: j.rest) jobs)
  where
    go : StrMap Nat -> List Concurrent.Process.Invocation -> IO (Either String (StrMap Nat))
    go acc [] = pure (Right acc)
    go acc (step :: steps) = case step.capture of
      Together => go acc steps
      SaveStderr path => do
        Right txt <- readFile path
          | Left err => pure (Left ("cannot read " ++ path ++ ": " ++ show err))
        go (mergeFrameSizes acc (parseWarnStackSizes txt)) steps
      SaveStdout path => do
        Right txt <- readFile path
          | Left err => pure (Left ("cannot read " ++ path ++ ": " ++ show err))
        Right frames <- pure (objectFrames path txt)
          | Left err => pure (Left err)
        go (mergeFrameSizes acc frames) steps

-- A cold ThinLTO backend reports frames, a hit is silent. One snapshot
-- contains the backend objects and the map measured for the whole link.
-- Each reader extracts one inode into its own working directory. Publishing
-- a successor never changes the snapshot held by an earlier reader.
record LinkCache where
  constructor Evidence
  archive : String
  receipt : String
  measured : Maybe (StrMap Nat)

private
backendFiles : String -> IO (Either FileError (List String))
backendFiles dir = map (map (filter (isPrefixOf "llvmcache-"))) (listDir dir)

covering
prepareLinkCache : DriverOptions -> String -> List CguWork -> List String -> IO (Either String (Maybe LinkCache))
prepareLinkCache opts dir works keys = case (opts.ltoCacheDir, keys) of
  (Nothing, []) => pure (Right Nothing)
  (Just "", []) => pure (Right Nothing)
  (Just root, seed :: key :: hashes) => do
    True <- pure (root /= "" && length works == length hashes && all valid keys)
      | False => pure (Left "invalid or incomplete codegen fingerprints")
    let file = root ++ "/idris-" ++ targetTriple opts.target.targetId ++
               (if opts.checkedRuntime then "-checked" else "") ++
               (if opts.debugInfo then "-debug" else "") ++ ".a"
        ticket = "llvmcache-idris-" ++ key
        cold = Right (Just (Evidence file ticket Nothing))
    ensureDirExists root
    True <- exists file | False => pure cold
    loaded <- runStep "read linker cache" [opts.toolchain.llvmDir ++ "/llvm-ar", "x", "--output=" ++ dir, file]
    evidence <- readFile (dir ++ "/" ++ ticket)
    case (loaded, either (const Nothing) parseFrameMapSidecar evidence) of
      (Right _, Just frames) => pure (Right (Just (Evidence file ticket (Just frames))))
      _ => do
        -- No object from a partial extraction may suppress a measurement.
        Right names <- backendFiles dir | Left _ => pure (Right Nothing)
        results <- traverse (\f => removeFile (dir ++ "/" ++ f)) names
        pure (if all removed results then cold else Right Nothing)
  _ => pure (Left "unexpected compiler job result")
  where
    removed : Either FileError () -> Bool
    removed (Right ()) = True
    removed _ = False
    valid : String -> Bool
    valid value = length value == 32 && all (\c => isDigit c || (c >= 'a' && c <= 'f')) (unpack value)

covering
publishFrames : ToolchainPaths -> String -> LinkCache -> StrMap Nat -> IO ()
publishFrames tc dir cache frames = do
  Right () <- writeFile (dir ++ "/" ++ cache.receipt) (formatFrameMapSidecar (smEntries frames))
    | Left _ => pure ()
  Right names <- backendFiles dir | Left _ => pure ()
  Right work <- runStep "stage linker cache" ["mktemp", "-d", cache.archive ++ ".XXXXXXXX"]
    | Left _ => pure ()
  let tmp = trim work ++ "/snapshot.a"
  packed <- runStep "store linker cache" ([tc.llvmDir ++ "/llvm-ar", "--format=gnu", "qcSD", tmp] ++ map (\nm => dir ++ "/" ++ nm) names)
  case packed of
    Left _ => pure ()
    Right _ => ignore (runStep "publish linker cache" ["/bin/mv", "-f", "--", tmp, cache.archive])
  ignore (removeFile tmp)
  removeDir (trim work)

-- Object and assembly output have the same import obligations as a linked
-- executable. A wait can poll a child in another package. Closed, acyclic
-- Rust call graphs allow us to charge each frame once across all packages.
nativeStack : DriverOptions -> StackPlan -> StrMap Nat -> StackReport
nativeStack opts plan frames =
  let base = computeMaxStackBytes plan frames
      extra = foldl chargePackage opts.reactor opts.imports
  in MkStackReport (maxOf extra.largest base.maxFrameBytes) (base.maxStackBytes + extra.depth)
  where
    charge : RustStack -> (String, Nat) -> RustStack
    charge acc (name, bound) =
      let size = maxOf bound (fromMaybe 0 (smLookup name frames))
               + returnSlot opts.target
      in MkRustStack (acc.depth + size) (maxOf size acc.largest)

    -- A slice occupies a pointer and a length at the call. Charge the
    -- flattened arguments outside the maximum of the two frame observations.
    chargeLeaf : RustStack -> RustLeaf -> RustStack
    chargeLeaf acc leaf =
      let used = charge acc (leaf.symbol, leaf.frameBytes)
          area = incomingArea Nothing opts.target CCC leaf.result (rustParams leaf)
      in { depth := used.depth + area } used

    chargePackage : RustStack -> RustPackage -> RustStack
    chargePackage acc pkg = foldl chargeLeaf (foldl charge acc pkg.helpers) pkg.leaves

covering
runSingleArtifactPipeline : StackPlan -> String -> DriverOptions -> String -> String -> IO (Either String DriverResult)
runSingleArtifactPipeline plan llvmIrText opts outPath baseTmp = do
  let tc       = opts.toolchain
      tp       = opts.target
      rawLl    = baseTmp ++ ".raw.ll"
      postBc   = baseTmp ++ ".post.bc"
  if opts.emit == EmitLlvm && not opts.optimize
    then do
      Right () <- writeFile outPath llvmIrText
        | Left err => pure (Left ("cannot write " ++ outPath ++ ": " ++ show err))
      pure (Right (MkDriverResult outPath (MkStackReport 0 0)))
    else do
      Right () <- writeFile rawLl llvmIrText
        | Left err => pure (Left ("cannot write temporary IR " ++ rawLl ++ ": " ++ show err))
      -- LLVM copies its input path into ModuleID. Read from stdin so that
      -- temporary names never leak into the emitted text.
      let emitText = opts.emit == EmitLlvm
          dest = if emitText then outPath else postBc
          args = optO3Args tc tp opts.optimize emitText "-" dest
      Right _ <- runCommand "opt" (Just rawLl) args
        | Left err => pure (Left err)
      if emitText
        then pure (Right (MkDriverResult outPath (MkStackReport 0 0)))
        else if opts.emit == EmitAsm
          then do
            Right diagOut <- runStep "llc(asm)" (emitAsmArgs tc tp opts.optimize dest outPath)
              | Left err => pure (Left err)
            let report = nativeStack opts plan (parseWarnStackSizes diagOut)
            pure (Right (MkDriverResult outPath report))
          else do
            Right objDiag <- runStep "clang(obj)" (emitObjArgs tc tp opts.optimize dest outPath)
              | Left err => pure (Left err)
            sizes <- if tp.isDarwin then pure (Right smEmpty) else do
              Right txt <- runStep "llvm-readobj" (readStackSizesArgs tc outPath)
                | Left err => pure (Left err)
              pure (objectFrames outPath txt)
            Right section <- pure sizes
              | Left err => pure (Left err)
            let frames = mergeFrameSizes (parseWarnStackSizes objDiag) section
                report = nativeStack opts plan frames
            pure (Right (MkDriverResult outPath report))

-- No host startup, sysroot, hidden imports or native stack probes are
-- legal in a freestanding library. Its closed runtime links with wasm-ld.
covering
compileWasm : StackPlan -> String -> DriverOptions -> String -> String -> IO (Either String DriverResult)
compileWasm plan ir opts out tmp = do
  let tc = opts.toolchain
      tp = opts.target
      src = tmp ++ ".ll"
      bc = tmp ++ ".bc"
      obj = if opts.emit == EmitExe then tmp ++ ".o" else out
  Right () <- writeFile src ir | Left err => pure (Left ("cannot write " ++ src ++ ": " ++ show err))
  Right _ <- runStep "opt(wasm64)" (optO3Args tc tp opts.optimize False src bc)
    | Left err => pure (Left err)
  let codegen = [tc.llvmDir ++ "/llc", if opts.emit == EmitAsm then "-filetype=asm" else "-filetype=obj",
                 "-mtriple=" ++ targetTriple tp.targetId, "-mcpu=" ++ targetCpuFlag tp.targetId,
                 if opts.optimize then "-O3" else "-O0"] ++ targetAttrArg tp ++ [bc, "-o", obj]
  Right sizes <- runStep "llc(wasm64)" codegen | Left err => pure (Left err)
  let report = MkDriverResult out (computeMaxStackBytes plan (parseWarnStackSizes sizes))
  if opts.emit /= EmitExe then pure (Right report) else do
    let exports = map ("--export=" ++) ["begin", "input", "run", "output", "length", "end"]
        (stackBytes, _) = builtStackPlan tp report.stackReport.maxStackBytes report.stackReport.maxFrameBytes
    linked <- runStep "wasm-ld" ([tc.llvmDir ++ "/wasm-ld", "-mwasm64", "--no-entry", "--export-memory", "--stack-first",
                  "-z", "stack-size=" ++ show stackBytes,
                  "--fatal-warnings", "--gc-sections", "--strip-debug"] ++ exports ++ [obj, tc.runtimeDir ++ "/wasm64-unknown-unknown/libidris_rt.a", "-o", out])
    pure (report <$ linked)

covering
compileShards : StackPlan -> List EmittedShard -> DriverOptions -> String -> IO (Either String DriverResult)
compileShards plan shards opts dir = do
  let baseTmp  = dir ++ "/module"
      tc       = opts.toolchain
      tp       = opts.target
      outPath  = if opts.outputPath == ""
                   then case opts.emit of
                          EmitObj  => "a.o"
                          EmitAsm  => "a.s"
                          EmitLlvm => "a.ll"
                          EmitExe  => if hwBackend tp.hw == BackendWasm64 then "a.wasm" else "a.out"
                          _        => "a.out"
                   else opts.outputPath
      progName = if opts.programName == "" then basenameOf outPath else opts.programName
  case (hwBackend tp.hw, opts.emit, shards) of
    (BackendWasm64, EmitLlvm, [sh]) => runSingleArtifactPipeline plan sh.llvmIr opts outPath baseTmp
    (BackendWasm64, _, [sh]) => compileWasm plan sh.llvmIr opts outPath baseTmp
    (BackendWasm64, _, _) => pure (Left "wasm64 expects one library module")
    (_, EmitExe, _ :: _) => do
      let workPairs   = map (\sh => (mkCguWork baseTmp sh, sh.llvmIr)) shards
          works       = map Builtin.fst workPairs
          builtLl     = baseTmp ++ ".built.ll"
          builtObj    = baseTmp ++ ".built.o"
          builtErr    = baseTmp ++ ".built.err.log"
      Right () <- traceIO opts.tracer "driver.write_shards" "driver"
                    [("cgus", show (length shards))] (writeAllShards workPairs)
        | Left err => pure (Left err)
      let opts'   = { outputPath := outPath, programName := progName } opts
          cguOuts = map (.activeOut) works
          runDsym : IO (Either String ())
          runDsym =
            if opts.debugInfo && tp.isDarwin
              then map (const ()) <$> traceIO opts.tracer "driver.dsymutil" "driver" []
                     (runStep "dsymutil" ["/usr/bin/dsymutil", outPath, "-o", outPath ++ ".dSYM"])
              else pure (Right ())
      if opts.enableLto
        then do
          let built = \r => emitProgramBuiltIR tp progName r.maxStackBytes r.maxFrameBytes
              bounds = \r => builtStackPlan tp r.maxStackBytes r.maxFrameBytes
              object = emitObjArgs tc tp False builtLl builtObj
              update = \r => do
                Right () <- writeFile builtLl (built r)
                  | Left err => pure (Left ("cannot write " ++ builtLl ++ ": " ++ show err))
                runStep "clang(built.o)" object
          let initial = nativeStack opts plan smEmpty
          Right () <- writeFile builtLl (built initial)
            | Left err => pure (Left ("cannot write " ++ builtLl ++ ": " ++ show err))
          ltoObjDir <- if opts.debugInfo && tp.isDarwin
                         then let d = dir ++ "/lto_objs" in do ignore (createDir d); pure (Just d)
                         else pure Nothing
          let jobs = map (buildCguJob opts') works ++
                     [MkParallelJob "built.o" builtErr Nothing (Invoke object Together) []]
          Right keys <- traceIO opts.tracer "driver.opt_cgus" "driver"
                          [("cgus", show (length works))] (runParallelJobs opts' jobs)
            | Left err => pure (Left err)
          Right cache <- traceIO opts.tracer "driver.lto_cache" "driver" []
                           (prepareLinkCache opts' dir works keys)
            | Left err => pure (Left err)
          let prior = cache >>= (.measured)
              before = maybe initial (nativeStack opts plan) prior
          -- Always give `lld` a scratch ThinLTO cache inside `dir` when no
          -- persistent cache is active so a stack-bound `built.o` relink reuses
          -- 100% of compiled CGU objects instead of re-running ThinLTO O3.
          relinkPaths <- case cache of
            Just _  => pure (Just dir)
            Nothing => let d = dir ++ "/lto_relink" in do ignore (createDir d); pure (Just d)
          let link = linkExeArgsWithLtoObj ({ ltoCacheDir := relinkPaths } opts') ltoObjDir cguOuts builtObj
          Right _ <- (if bounds before == bounds initial then pure (Right "") else update before)
            | Left err => pure (Left err)
          Right log <- traceIO opts.tracer "driver.thinlto_link" "driver"
                         [("cgus", show (length works)), ("debug", if opts.debugInfo then "1" else "0")]
                         (runStep "clang(thinlto+lld)" link)
            | Left err => pure (Left err)
          let fresh = parseWarnStackSizes log
              frames = mergeFrameSizes (fromMaybe smEmpty prior) fresh
              final = nativeStack opts plan frames
              relink = bounds before /= bounds final
          Right (sizes, report) <- (if not relink then pure (Right (frames, final)) else do
                       Right _ <- update final | Left err => pure (Left err)
                       Right again <- traceIO opts.tracer "driver.thinlto_relink" "driver" []
                                        (runStep "clang(thinlto+lld)" link)
                         | Left err => pure (Left err)
                       let allFrames = mergeFrameSizes frames (parseWarnStackSizes again)
                           actual = nativeStack opts plan allFrames
                       pure (if bounds actual == bounds final then Right (allFrames, actual)
                             else Left "stack plan changed while linking"))
            | Left err => pure (Left err)
          case cache of
            Just c => when (isNothing prior || relink || not (isNil (smEntries fresh))) $
                        traceIO opts.tracer "driver.publish_cache" "driver" [] (publishFrames tc dir c sizes)
            Nothing => pure ()
          Right () <- runDsym | Left err => pure (Left err)
          pure (Right (MkDriverResult outPath report))
        else do
          let jobs = map (buildCguJob opts') works
          Right [] <- traceIO opts.tracer "driver.compile_cgus" "driver"
                        [("cgus", show (length works))] (runParallelJobs opts' jobs)
            | Left err => pure (Left err)
            | Right _ => pure (Left "unexpected fingerprints for object jobs")
          Right frames <- collectCguStackFrames jobs
            | Left err => pure (Left err)
          let report  = nativeStack opts plan frames
              builtIr = emitProgramBuiltIR tp progName report.maxStackBytes report.maxFrameBytes
          Right () <- writeFile builtLl builtIr
            | Left err => pure (Left ("cannot write " ++ builtLl ++ ": " ++ show err))
          Right _ <- runStep "clang(built.o)" (emitObjArgs tc tp False builtLl builtObj)
            | Left err => pure (Left err)
          linkRes <- traceIO opts.tracer "driver.lld_link" "driver" []
                       (runStep "clang(lld)" (linkExeArgs opts' cguOuts builtObj))
          case linkRes of
            Left err => pure (Left err)
            Right _ => do
              Right () <- runDsym | Left err => pure (Left err)
              pure (Right (MkDriverResult outPath report))
    (_, _, sh0 :: _) =>
      runSingleArtifactPipeline plan sh0.llvmIr opts outPath baseTmp
    (_, _, []) =>
      pure (Left "empty CGU shard list")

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

covering
taggedExecutable : StackPlan -> List EmittedShard -> DriverOptions -> String -> IO (Either String DriverResult)
taggedExecutable plan shards opts dir = do
  let dest = if opts.outputPath == "" then "a.out" else opts.outputPath
      name = if opts.programName == "" then basenameOf dest else opts.programName
      image = dir ++ "/module.image"
      plist = dir ++ "/module.plist"
      staged = { outputPath := image, programName := name } opts
  Left _ <- openDir dest
    | Right dir => do closeDir dir
                      pure (Left ("output is a directory: " ++ dest))
  Right result <- compileShards plan shards staged dir | Left err => pure (Left err)
  Right () <- writeFile plist taggedEntitlements | Left err => pure (Left (show err))
  Right _ <- runStep "sign tagged executable" ["/usr/bin/codesign", "--force", "--sign", "-",
                 "--timestamp=none", "--options", "runtime", "--entitlements", plist, image]
    | Left err => pure (Left err)
  Right _ <- runStep "verify tagged executable" ["/usr/bin/codesign", "--verify", "--strict", image]
    | Left err => pure (Left err)
  Right _ <- runStep "publish tagged executable" ["/bin/mv", "-f", "--", image, dest]
    | Left err => pure (Left err)
  when (opts.debugInfo && opts.target.isDarwin) $ do
    ignore (runStep "clean old dSYM" ["/bin/rm", "-rf", "--", dest ++ ".dSYM"])
    ignore (runStep "publish dSYM" ["/bin/mv", "-f", "--", image ++ ".dSYM", dest ++ ".dSYM"])
  pure (Right ({ outputPath := dest } result))

-- Intermediate files belong to this invocation. Names beside the requested
-- output can already belong to the caller, even on a failed compilation.
public export
covering
runLlvmPipeline : {lays : LayoutTable} -> (mod : UIRModule) -> ShardPlan mod lays ->
                  List EmittedShard -> DriverOptions -> IO (Either String DriverResult)
runLlvmPipeline {lays} mod jobs shards opts = do
  Right plan <- tracePure opts.tracer "driver.plan_stack" "driver" []
                  (\() => planStack {lays} opts.target opts.checkedRuntime mod jobs)
    | Left err => pure (Left err)
  Right path <- runStep "compiler working directory" ["mktemp", "-d"]
    | _ => pure (Left "cannot create compiler working directory")
  let dir = trim path
  result <- if opts.emit == EmitExe && isTaggedMacTarget opts.target.targetId
               then taggedExecutable plan shards opts dir
               else compileShards plan shards opts dir
  unless opts.keepTemps $ do
    let cleanSubdir : String -> IO ()
        cleanSubdir sub = case !(listDir sub) of
          Left _ => pure ()
          Right fs => do
            traverse_ (\f => ignore (removeFile (sub ++ "/" ++ f))) fs
            removeDir sub
    cleanSubdir (dir ++ "/lto_objs")
    cleanSubdir (dir ++ "/lto_relink")
    Right files <- listDir dir
      | Left _ => pure ()
    traverse_ (\f => ignore (removeFile (dir ++ "/" ++ f))) files
    removeDir dir
  pure result
