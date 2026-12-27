-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris native LLVM 24 pipeline driver, hardware target descriptors,
||| CLI schema, compile-time acyclic stack-depth verification, and parallel
||| sharded CGU + ThinLTO + lld linking across all four first-class targets.
module UOp.Emit.Driver

import Data.Bits
import Data.Buffer
import Decidable.Equality
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import Linear.String.Iterator as StrIter
import System
import System.Directory
import System.File
import System.File.Buffer
import UOp.Arena
import UOp.Codec
import UOp.Emit.Analysis
import UOp.ExtSym
import UOp.Refusal
import UOp.Bits
import public UOp.Emit.Error
import public Concurrent.Process
import UOp.Emit.LLVM.Shard
import Front
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Module
import public UOp.Emit.Stack
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Emit.TimeTrace
import UOp.Pass.Pipeline
import UOp.Op
import UOp.Pass.STTables
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Rust
import public UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide StrIter.unpack
%hide StrIter.foldl
%default total

(.mitigationFlags) : TargetProfile -> List String
(.mitigationFlags) tp = case tp.targetId of
  TgtX86 _ => ["-fcf-protection=full"]
  t => if isArm64Target t then ["-mbranch-protection=standard"] else []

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
linkFlagsForTarget : TargetProfile -> Maybe ProcessRequest -> Either CompileError String
linkFlagsForTarget tp request =
  let triple = "--target=" ++ targetTriple tp.targetId in
  case (hwBackend tp.hw, request) of
    (BackendWasm64, Nothing) => Right (triple ++ " -nostdlib -Wl,--no-entry -Wl,--export-memory")
    (BackendCpu, Just n) => Right (triple ++ " -flto=thin -fuse-ld=lld -Wl,--lto-O3 -Wl,--lto-CGO3 -Wl,--threads="
                               ++ show (requestedProcesses n) ++ " " ++ joinBy " " (executableLayoutArgs tp))
    (BackendCpu, Nothing) => Left NoLinkBudget
    _ => Left NoLinkFlags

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
data QueryKind = QueryHelp | QueryCpuFlags | QueryTargetTriple | QueryLinkFlags (Maybe ProcessRequest)

||| ThinLTO incremental disk cache policy parsed once at the CLI boundary.
||| Eliminates sentinel empty strings and contradictory flag combinations.
public export
data LtoCachePolicy
  = LtoCacheDefault
  | LtoCacheDir FileName
  | LtoCacheDisabled

public export
record CompileCli where
  constructor MkCompileCli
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
data RequestUse = Save | Revalidate

public export
data Delivery = RequestOnly | GenerateCode (Maybe (RequestUse, FileName))

public export
data SourceCommand = CheckDraft | DescribeAPI | Lower SourceProduct Delivery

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
  config         : CompileCli

emptyRawCli : RawCli
emptyRawCli = MkRawCli Nothing Nothing ByTarget Nothing Nothing
  (MkSourceOptions Nothing Nothing [] [] [] False False False False)
  (MkCompileCli "" "" SpecHost EmitExe 1 Nothing False False False
                OptNotesNone True True LtoCacheDefault False Nothing [])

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
  ++ "  --target=<host|apple-m1..m6|apple-ipad|apple-iphone18-pro|aarch64-linux-4k|aarch64-linux-16k|zen3|zen4|zen5|" ++ joinBy "|" (map show allGpuProfiles) ++ "|wasm64-unknown-unknown>\n"
  ++ "  --emit=<exe|obj|llvm|asm|uir|metal|ptx>\n"
  ++ "  --emit-llvm, --emit-ir        Alias for --emit=llvm (single-module dump)\n"
  ++ "  --tool-processes=N            Positive tool budget for native links and link flags\n"
  ++ "  --cgu=N                       Exact number of nonempty codegen units (default: 1)\n"
  ++ "  -o <path>                     Output file path\n"
  ++ "  --checked                     Link libidris_rt_checked.a (leak/UAF checks)\n"
  ++ "  --no-opt                      Disable LLVM O3 optimization\n"
  ++ "  --rust-package <dir>          Verify and link a Rust2Idris native package\n"
  ++ "  --no-lto                      Disable ThinLTO (still links with lld)\n"
  ++ "  --lto-cache=<dir>             ThinLTO incremental cache directory (default: $TMPDIR/idris-llvm-lto-cache)\n"
  ++ "  --no-lto-cache                Disable incremental ThinLTO cache\n"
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

public export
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
                            else Right (GenerateCode (Just (use, path)))
      _ => Right (GenerateCode Nothing)

    sourceAction : SourceProduct -> RawCli -> CompileCli -> Either UsageError CliAction
    sourceAction product r cli = do
      dest <- delivery r
      pure (ActSource r.source (Lower product dest) cli)

    finishInput : RawCli -> String -> Either UsageError CliAction
    finishInput r inp =
      let bk = targetBackend (resolveHost r.config.targetSpec)
          em = case r.output of
                 OutputKind kind => kind
                 _ => case bk of
                        BackendMetal  => EmitMetal
                        BackendPTX    => EmitPtx
                        BackendCpu    => EmitExe
                        BackendWasm64 => EmitExe
          cli = {inputPath := inp, emit := em} r.config
          noLink = case (r.selection, r.output) of
                     (Just SelectCheck, _) => True
                     (Just SelectInterface, _) => True
                     (_, RequestFile) => True
                     _ => bk /= BackendCpu || em /= EmitExe
          inspect = \cmd => case (r.output, r.saveRequest, r.config.outputPath) of
                  (ByTarget, Nothing, "") => Right (ActSource r.source cmd cli)
                  _ => Left InspectionOutput
      in if noLink && isJust cli.toolProcesses then Left ProcessesUnused
         else case r.selection of
          Just (SelectPkg cmd _) => case (r.output, r.saveRequest, r.config.outputPath) of
            (ByTarget, Nothing, "") =>
              if em == EmitExe && bk == BackendCpu
                then Right (ActPackage r.source cmd cli)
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

    acceptsValue : String -> Bool
    acceptsValue k = elem k (the (List String) ["--target", "--emit", "--cgu", "--lto-cache", "--save-request",
                             "--replay-request", "--time-trace", "--opt-notes-filter", "--rewrite-rule"])

    named : ValuePlace -> String -> Either UsageError FileName
    named place = maybe (Left (EmptyPath place)) Right . fileName

    option : String -> String -> ValuePlace -> RawCli -> Either UsageError RawCli
    option k v place r =
      let path = named place v
          request = \mode => case r.saveRequest of
            Just _ => Left SaveAndRequest
            Nothing => path >>= \d => Right ({ saveRequest := Just (mode, d) } r)
      in case k of
        "--tool-processes" => case r.config.toolProcesses of
          Just _ => Left RepeatedProcesses
          Nothing => mapFst BadProcesses (parseProcessRequest v) >>= \n => Right ({ config->toolProcesses := Just n } r)
        "--target" => case parseTargetSpec v of
          Just t => Right ({ config->targetSpec := t } r)
          Nothing => Left (UnknownTarget v)
        "--emit" => setOutput v r
        "--cgu" => bimap (const (BadUnits v)) (\c => { config->cguCount := requestedProcesses c } r) (parseProcessRequest v)
        "--lto-cache" => path >>= \d => Right ({ config->ltoCache := LtoCacheDir d } r)
        "--save-request" => request Save
        "--replay-request" => request Revalidate
        "--time-trace" => path >>= \d => Right ({ config->timeTrace := Just d } r)
        "--opt-notes" => path >>= \d => Right ({ config->optNotes := OptNotesFile d.text (optFilter r.config.optNotes) } r)
        "--opt-notes-filter" => Right ({ config->optNotes := setOptFilter v r.config.optNotes } r)
        "--rewrite-rule" => if trim v == "" then Left (EmptyName place)
                            else Right ({ source->rewriteRules $= (++ [trim v]) } r)
        _ => Left (UnknownOption (k ++ "=" ++ v))

    go : List String -> RawCli -> Either UsageError CliAction
    go [] r = finish r
    go ("--help" :: _) r = Right (ActQuery QueryHelp r.config.targetSpec)
    go ("-h" :: _) r     = Right (ActQuery QueryHelp r.config.targetSpec)
    go ("--interface" :: rest) r          = select SelectInterface r >>= go rest
    go ("--check" :: rest) r              = select SelectCheck r >>= go rest
    go ("-c" :: rest) r                   = select SelectCheck r >>= go rest
    go ("--library" :: rest) r            = select SelectLibrary r >>= go rest
    go ("--install-pkg" :: p :: rest) r   = select (SelectPkg InstallPackage p) r >>= go rest
    go ("--build-pkg" :: p :: rest) r     = select (SelectPkg BuildPackage p) r >>= go rest
    go ("--prefix" :: p :: rest) r        = named (After "--prefix") p >>= \d => go rest ({ source->prefixDir := Just d } r)
    go ("--source-dir" :: p :: rest) r    = named (After "--source-dir") p >>= \d => go rest ({ source->sourceDir := Just d } r)
    go ("--package-path" :: d :: rest) r  = go rest ({ source->pkgPaths $= (++ [d]) } r)
    go ("--package" :: p :: rest) r       = go rest ({ source->packages $= (++ [p]) } r)
    go ("-p" :: p :: rest) r              = go rest ({ source->packages $= (++ [p]) } r)
    go ("--total" :: rest) r              = go rest ({ source->totalDefault := True } r)
    go ("--no-prelude" :: rest) r         = go rest ({ source->noPrelude := True } r)
    go ("--dump-uir" :: rest) r           = go rest ({ source->dumpUir := True } r)
    go ("--trace" :: rest) r              = go rest ({ source->traceLower := True } r)
    go ("--print-cpu-flags" :: rest) r     = go rest ({ query := Just QueryCpuFlags } r)
    go ("--print-target-triple" :: rest) r = go rest ({ query := Just QueryTargetTriple } r)
    go ("--print-link-flags" :: rest) r    = go rest ({ query := Just (QueryLinkFlags Nothing) } r)
    go ("--checked" :: rest) r             = go rest ({ config->checkedRuntime := True } r)
    go ("--rust-package" :: d :: rest) r   = go rest ({ config->rustPackages $= (++ [d]) } r)
    go ("--stats" :: rest) r               = go rest ({ config->showStats := True } r)
    go ("--debug" :: rest) r               = go rest ({ config->debugInfo := True } r)
    go ("-g" :: rest) r                    = go rest ({ config->debugInfo := True } r)
    go ("--dump-layout" :: rest) r         = go rest ({ config->dumpLayout := True } r)
    go ("--opt-notes" :: rest) r           = go rest ({ config->optNotes := OptNotesStderr (optFilter r.config.optNotes) } r)
    go ("--no-opt" :: rest) r              = go rest ({ config->optimize := False } r)
    go ("--no-lto" :: rest) r              = go rest ({ config->enableLto := False } r)
    go ("--no-lto-cache" :: rest) r        = go rest ({ config->ltoCache := LtoCacheDisabled } r)
    go ("--emit-llvm" :: rest) r           = setOutput "llvm" r >>= go rest
    go ("-emit-llvm" :: rest) r            = setOutput "llvm" r >>= go rest
    go ("--emit-ir" :: rest) r             = setOutput "llvm" r >>= go rest
    go ("-o" :: p :: rest) r               = go rest ({ config->outputPath := p } r)
    go ("-o" :: []) _                      = Left (MissingValue "-o")
    go (arg :: rest) r =
      if acceptsValue arg then case rest of
        v :: more => option arg v (After arg) r >>= go more
        [] => Left (if arg == "--rewrite-rule" then MissingRule else MissingValue arg)
      else if isPrefixOf "-" arg then
        case break (== '=') (unpack arg) of
          (k, '=' :: cs) => option (pack k) (pack cs) (Beside (pack k)) r >>= go rest
          _ => Left (UnknownOption arg)
      else case r.inputPath of
        Nothing => go rest ({ inputPath := fileName arg } r)
        Just _ => Left ManyInputs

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
      body = if isPrefixOf "0x" t || isPrefixOf "0X" t then substr 2 (length t) t else t
  in case unpack body of
       [] => Nothing
       cs => go 0 cs
  where
    go : Nat -> List Char -> Maybe Nat
    go acc []        = Just acc
    go acc (c :: cs) = case digitValHex c of
                         Just d  => go (acc * 16 + d) cs
                         Nothing => Nothing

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

||| The frames in LLVM's `warn-stack-size` diagnostics, each as
||| `stack frame size (64) exceeds limit (0) in function 'foo'`.
||| LLVM prints a row after frame layout for every function with our
||| attribute whose frame is larger than 0, so no row means 0, because every
||| function we emit has the attribute (`defineFn`) and none is `naked` or
||| `minsize`. A row that cannot be read is an error.
export
parseWarnStackSizes : String -> Either CompileError (StrMap Nat)
parseWarnStackSizes txt = go (S len) 0 smEmpty
  where
    len : Nat
    len = length txt

    row : Nat -> Nat -> Maybe (String, Nat, Nat)
    row at stop = do
      (size, next) <- parseDecUntilChar txt ')' at stop
      name <- findStrInRange txt " exceeds limit (0) in function '" next (min stop (next + 32)) 32
      close <- scanUntilChar txt '\'' name stop
      if close == name then Nothing else Just (substr name (minus close name) txt, size, close)

    go : Nat -> Nat -> StrMap Nat -> Either CompileError (StrMap Nat)
    go Z _ acc = Right acc
    go (S fuel) pos acc = case findStrInRange txt "stack frame size (" pos len 18 of
      Nothing => Right acc
      Just at => let stop = fromMaybe len (scanUntilChar txt '\n' at len) in case row at stop of
        Just (name, size, next) => go fuel next (insertMaxStr name size acc)
        Nothing => Left (UnreadReport (substr at (minus stop at) txt))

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

-- All native, checked and Wasm64 artifacts come from one runtime build.
public export
record ToolchainPaths where
  constructor MkToolchainPaths
  llvmDir    : String
  runtimeDir : String
  gmpArchive : Maybe FileName

public export
record RustStack where
  constructor MkRustStack
  depth : Nat
  largest : Nat

export covering
reactorFrames : ToolchainPaths -> List RustPackage -> Build RustStack
reactorFrames tc packages =
  if not (any (.usesReactor) packages) then pure (MkRustStack 0 0) else do
    text <- onFile ReadReactorStack (readFile (tc.runtimeDir ++ "/reactor-stack"))
    let [Just depth, Just frame] = map parseDecNat (lines (trim text)) | _ => throwE BadReactorStack
    if depth >= frame && frame > 0 then pure (MkRustStack depth frame) else throwE BadReactorStack

record DriverOptions where
  constructor MkDriverOptions
  target         : TargetProfile
  emit           : EmitKind
  optimize       : Bool
  checkedRuntime : Bool
  enableLto      : Bool
  ltoCacheDir    : Maybe FileName
  debugInfo      : Bool
  tracer         : TimeTracer
  programName    : String
  outputPath     : String
  toolchain      : ToolchainPaths
  budget         : Maybe ProcessBudget
  imports        : List RustPackage
  reactor        : RustStack

targetAttrArg : TargetProfile -> List String
targetAttrArg tp = if tp.features == "" then [] else ["-mattr=" ++ tp.features]

||| Stage 1 (raw `opt`): `opt -O3` (or `-passes=verify` under `--no-opt`).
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
readStackSizesArgs : ToolchainPaths -> String -> List String
readStackSizesArgs tc objPath =
  [tc.llvmDir ++ "/llvm-readobj", "--stack-sizes", objPath]

||| Bounded 512 MiB ThinLTO disk cache policy (24h expiry, 1h prune interval).
public export
thinLtoCachePolicy : String
thinLtoCachePolicy = "cache_size_bytes=536870912:prune_after=86400s:prune_interval=3600s"

||| Target-specific `lld` incremental ThinLTO cache flags (Darwin Mach-O vs ELF).
thinLtoCacheArgs : TargetProfile -> Maybe FileName -> List String
thinLtoCacheArgs _ Nothing = []
thinLtoCacheArgs tp (Just dir) =
  if tp.isDarwin
    then ["-Wl,-cache_path_lto," ++ dir.text, "-Wl,--thinlto-cache-policy=" ++ thinLtoCachePolicy]
    else ["-Wl,--thinlto-cache-dir=" ++ dir.text, "-Wl,--thinlto-cache-policy=" ++ thinLtoCachePolicy]

-- Give the linker one definition of the Rust primitives before it searches
-- the archive for the entry point, dependencies and optional shard pool.
-- All CGUs can import small operations without copying the allocator state.
runtimeImport : DriverOptions -> List String
runtimeImport opts =
  if opts.enableLto && opts.optimize && not opts.checkedRuntime
     then [opts.toolchain.runtimeDir ++ "/idris_rt.thin.o"]
     else []

linkInputs : DriverOptions -> List String
linkInputs opts =
  let lib = if opts.checkedRuntime then "/libidris_rt_checked.a" else "/libidris_rt.a"
  in map (.archive) opts.imports ++ runtimeImport opts
     ++ [opts.toolchain.runtimeDir ++ lib] ++ maybe [] (\archive => [archive.text]) opts.toolchain.gmpArchive

linkExeArgsWithLtoObj : ProcessBudget -> DriverOptions -> String -> Maybe FileName -> List String -> String -> List String
linkExeArgsWithLtoObj budget opts dir ltoObjDir progInputs builtInput =
  let tc     = opts.toolchain
      tp     = opts.target
      ltoLvl = if opts.optimize then "3" else "0"
      objArg = case ltoObjDir of
                 Just d  => ["-Wl,-object_path_lto," ++ d.text]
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
     , "-Wl,--threads=" ++ show (budgetProcesses budget)
     ]
     ++ ltoArg
     ++ (if opts.debugInfo && tp.isDarwin then ["-Wl,-oso_prefix," ++ dir ++ "/"] else [])
     ++ tp.mitigationFlags
     ++ [cpuFlagsForTarget tp]
     ++ progInputs
     ++ [builtInput]
     ++ linkInputs opts
     ++ executableLayoutArgs tp
     ++ ["-o", opts.outputPath]

-- 6. Stack-Report Sidecar Codecs & Unboxed 128-Bit Cache Fingerprinting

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

record DriverResult where
  constructor MkDriverResult
  outputPath  : String
  stackReport : StackReport

export
baseName : String -> String
baseName p = case pack (reverse (fst (break (== '/') (reverse (unpack p))))) of
  "" => "a.out"
  name => name

export
parentDir : String -> Maybe FileName
parentDir p = case break (== '/') (dropWhile (== '/') (reverse (unpack p))) of
  (_, []) => Nothing
  (_, _ :: rest) => fileName (if isNil rest then "/" else pack (reverse rest))

covering
ensureDirExists : HasIO io => String -> io ()
ensureDirExists dir = unless !(exists dir) $ do
  whenJust (parentDir dir) $ \up => when (up.text /= dir) (ensureDirExists up.text)
  ignore (createDir dir)

runInput : String -> (stdin : String) -> List String -> Build String
runInput label input = MkEitherT . map (mapFst ToolFailed) . runCommand label input

runStep : String -> List String -> Build String
runStep label = runInput label ""

-- A step that only serves a cache or a debugger cannot fail a build.
optional : Build a -> IO ()
optional = ignore . runEitherT

-- Every file of a unit is named here, from the unit alone.
unitPath : String -> CguShard -> String -> String
unitPath dir sh suffix = dir ++ "/module.cgu" ++ show sh.shardIdx ++ suffix

unitIr : DriverOptions -> String -> CguShard -> String
unitIr opts dir sh =
  if opts.emit == EmitLlvm && not opts.optimize then opts.outputPath
  else if hwBackend opts.target.hw == BackendWasm64 && opts.emit /= EmitLlvm then dir ++ "/module.ll"
  else if opts.emit == EmitExe then unitPath dir sh ".ll" else dir ++ "/module.raw.ll"

fingerprint : DriverOptions -> Bool
fingerprint opts = opts.enableLto && isJust opts.ltoCacheDir

buildCguJob : DriverOptions -> String -> CguShard -> ParallelJob
buildCguJob opts dir sh =
  let tc = opts.toolchain
      tp = opts.target
      ir = unitIr opts dir sh
      obj = unitPath dir sh ".o"
      job = MkParallelJob ("cgu " ++ show sh.shardIdx) (ir ++ ".log") (if fingerprint opts then Just obj else Nothing)
      sizes = if tp.isDarwin then [] else [Invoke (readStackSizesArgs tc obj) (SaveStdout (unitPath dir sh ".ro.log"))]
  in if opts.enableLto
        then job (Invoke (optThinBcArgs tc tp ir obj) Together) []
        else job (Invoke (emitObjArgs tc tp opts.optimize ir obj) (SaveStderr (unitPath dir sh ".warn.log"))) sizes

putIr : File -> List String -> IO (Either FileError ())
putIr file [] = pure (Right ())
putIr file (chunk :: rest) = do
  Right () <- fPutStr file chunk | Left err => pure (Left err)
  putIr file rest

writeIr : String -> List String -> IO (Either FileError ())
writeIr path ir = withFile path WriteTruncate pure (\file => putIr file ir)

runParallelJobs : ProcessBudget -> DriverOptions -> List ParallelJob -> Build (List String)
runParallelJobs budget opts = MkEitherT . map (mapFst ToolFailed) . runJobs budget environment
  where
    environment : Fingerprints
    environment =
      if fingerprint opts then
        let tp = opts.target
            h0 = mixStr128 (mixStr128 initHash128 "native-stack-v7") (targetTriple tp.targetId)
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

-- ELF readobj prints a StackSizes section even when it has no entries.
objectFrames : String -> String -> Either CompileError (StrMap Nat)
objectFrames path txt = entries smEmpty (drop 1 (dropWhile (/= "StackSizes [") (map trim (lines txt))))
  where
    entries : StrMap Nat -> List String -> Either CompileError (StrMap Nat)
    entries acc ("]" :: _) = Right acc
    entries acc ("Entry {" :: names :: size :: "}" :: rest) =
      if not (isPrefixOf "Functions: [" names && isSuffixOf "]" names) then Left (UnreadFrames path names) else
      case (if isPrefixOf "Size:" size then parseHexNat (substr 5 (length size) size) else Nothing) of
        Nothing => Left (UnreadFrames path size)
        Just bytes => entries (foldl (\m, fn => insertMaxStr (trim fn) bytes m) acc
                                     (forget (split (== ',') (substr 12 (minus (length names) 13) names)))) rest
    entries _ (line :: _) = Left (UnreadFrames path line)
    entries _ [] = Left (CutFrames path)

-- Consume exactly the captures requested by the executed commands.
covering
collectCguStackFrames : List ParallelJob -> Build (StrMap Nat)
collectCguStackFrames = foldlM capture smEmpty . concatMap (\j => j.first :: j.rest)
  where
    capture : StrMap Nat -> Concurrent.Process.Invocation -> Build (StrMap Nat)
    capture acc step = case step.capture of
      Together => pure acc
      SaveStderr path => add path parseWarnStackSizes
      SaveStdout path => add path (objectFrames path)
      where
        add : String -> (String -> Either CompileError (StrMap Nat)) -> Build (StrMap Nat)
        add path parse = do
          txt <- onFile (ReadFrames path) (readFile path)
          mergeFrameSizes acc <$> liftEither (parse txt)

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
backendFiles : HasIO io => String -> io (Either FileError (List String))
backendFiles dir = map (map (filter (isPrefixOf "llvmcache-"))) (listDir dir)

covering
prepareLinkCache : DriverOptions -> String -> List CguShard -> List String -> Build (Maybe LinkCache)
prepareLinkCache opts dir works keys = case (opts.ltoCacheDir, keys) of
  (Nothing, []) => pure Nothing
  (Just root, seed :: key :: hashes) => do
    let True = length works == length hashes && all valid keys | False => throwE BadFingerprints
    let archive = root.text ++ "/idris-" ++ targetTriple opts.target.targetId ++
                  (if opts.checkedRuntime then "-checked" else "") ++
                  (if opts.debugInfo then "-debug" else "") ++ ".a"
        ticket = "llvmcache-idris-" ++ key
        cold = Just (Evidence archive ticket Nothing)
    ensureDirExists root.text
    True <- exists archive | False => pure cold
    loaded <- tryError (runStep "read linker cache" [opts.toolchain.llvmDir ++ "/llvm-ar", "x", "--output=" ++ dir, archive])
    evidence <- readFile (dir ++ "/" ++ ticket)
    case (loaded, either (const Nothing) parseFrameMapSidecar evidence) of
      (Right _, Just frames) => pure (Just (Evidence archive ticket (Just frames)))
      _ => do
        -- No object from a partial extraction may suppress a measurement.
        Right names <- backendFiles dir | Left _ => pure Nothing
        results <- traverse (\f => removeFile (dir ++ "/" ++ f)) names
        pure (if all removed results then cold else Nothing)
  _ => throwE BadFingerprints
  where
    removed : Either FileError () -> Bool
    removed (Right ()) = True
    removed (Left _) = False
    valid : String -> Bool
    valid value = length value == 32 && all (\c => isDigit c || (c >= 'a' && c <= 'f')) (unpack value)

covering
publishFrames : ToolchainPaths -> String -> LinkCache -> StrMap Nat -> IO ()
publishFrames tc dir cache frames = do
  Right () <- writeFile (dir ++ "/" ++ cache.receipt) (formatFrameMapSidecar (smEntries frames))
    | Left _ => pure ()
  Right names <- backendFiles dir | Left _ => pure ()
  Right work <- runEitherT (runStep "stage linker cache" ["mktemp", "-d", cache.archive ++ ".XXXXXXXX"])
    | Left _ => pure ()
  let tmp = trim work ++ "/snapshot.a"
  optional $ do
    ignore (runStep "store linker cache" ([tc.llvmDir ++ "/llvm-ar", "--format=gnu", "qcSD", tmp] ++ map (\nm => dir ++ "/" ++ nm) names))
    runStep "publish linker cache" ["/bin/mv", "-f", "--", tmp, cache.archive]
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
runSingleArtifactPipeline : StackPlan -> String -> DriverOptions -> String -> String -> Build DriverResult
runSingleArtifactPipeline plan rawLl opts outPath baseTmp = case (opts.emit, opts.optimize) of
  (EmitLlvm, False) => pure text
  (EmitLlvm, True) => text <$ optimized True outPath
  (EmitAsm, _) => do
    ignore (optimized False postBc)
    runStep "llc(asm)" (emitAsmArgs tc tp opts.optimize postBc outPath) >>= measured smEmpty
  _ => do
    ignore (optimized False postBc)
    diagnostics <- runStep "clang(obj)" (emitObjArgs tc tp opts.optimize postBc outPath)
    section <- if tp.isDarwin then pure smEmpty else
                 runStep "llvm-readobj" (readStackSizesArgs tc outPath) >>= liftEither . objectFrames outPath
    measured section diagnostics
  where
    tc : ToolchainPaths
    tc = opts.toolchain
    tp : TargetProfile
    tp = opts.target
    postBc : String
    postBc = baseTmp ++ ".post.bc"
    text : DriverResult
    text = MkDriverResult outPath (MkStackReport 0 0)
    measured : StrMap Nat -> String -> Build DriverResult
    measured section diagnostics = liftEither $ MkDriverResult outPath . nativeStack opts plan <$>
      (parseWarnStackSizes diagnostics >>= claimFrames opts.imports plan smEmpty . mergeFrameSizes section)
    -- LLVM copies its input path into ModuleID. Read from stdin so that
    -- temporary names never leak into the emitted text.
    optimized : Bool -> String -> Build String
    optimized emitText dest = runInput "opt" rawLl (optO3Args tc tp opts.optimize emitText "-" dest)

-- No host startup, sysroot, hidden imports or native stack probes are
-- legal in a freestanding library. Its closed runtime links with wasm-ld.
covering
compileWasm : StackPlan -> String -> DriverOptions -> String -> String -> Build DriverResult
compileWasm plan src opts out tmp = do
  let tc = opts.toolchain
      tp = opts.target
      bc = tmp ++ ".bc"
      obj = if opts.emit == EmitExe then tmp ++ ".o" else out
  ignore (runStep "opt(wasm64)" (optO3Args tc tp opts.optimize False src bc))
  let codegen = [tc.llvmDir ++ "/llc", if opts.emit == EmitAsm then "-filetype=asm" else "-filetype=obj",
                 "-mtriple=" ++ targetTriple tp.targetId, "-mcpu=" ++ targetCpuFlag tp.targetId,
                 if opts.optimize then "-O3" else "-O0"] ++ targetAttrArg tp ++ [bc, "-o", obj]
  sizes <- runStep "llc(wasm64)" codegen
  frames <- liftEither (parseWarnStackSizes sizes >>= claimFrames opts.imports plan smEmpty)
  let report = MkDriverResult out (computeMaxStackBytes plan frames)
  if opts.emit /= EmitExe then pure report else do
    let exports = map ("--export=" ++) ["begin", "input", "run", "output", "length", "end"]
        (stackBytes, _) = builtStackPlan tp report.stackReport.maxStackBytes report.stackReport.maxFrameBytes
    report <$ runStep "wasm-ld" ([tc.llvmDir ++ "/wasm-ld", "-mwasm64", "--no-entry", "--export-memory", "--stack-first",
                  "-z", "stack-size=" ++ show stackBytes,
                  "--fatal-warnings", "--gc-sections", "--strip-debug"] ++ exports ++ [obj, tc.runtimeDir ++ "/wasm64-unknown-unknown/libidris_rt.a", "-o", out])

covering
compileShards : StackPlan -> List CguShard -> DriverOptions -> String -> Build DriverResult
compileShards plan works opts dir = do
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
      progName = if opts.programName == "" then baseName outPath else opts.programName
  case (hwBackend tp.hw, opts.emit, works) of
    (BackendWasm64, EmitLlvm, [sh]) => runSingleArtifactPipeline plan (unitIr opts dir sh) opts outPath baseTmp
    (BackendWasm64, _, [sh]) => compileWasm plan (unitIr opts dir sh) opts outPath baseTmp
    (BackendWasm64, _, _) => throwE WrongUnits
    (BackendCpu, EmitExe, _ :: _) => do
      Just budget <- pure opts.budget | Nothing => throwE NoBudget
      let builtLl     = baseTmp ++ ".built.ll"
          builtObj    = baseTmp ++ ".built.o"
          builtErr    = baseTmp ++ ".built.err.log"
      let opts'   = { outputPath := outPath, programName := progName } opts
          cguOuts = map (\sh => unitPath dir sh ".o") works
          dsym : Build ()
          dsym = when (opts.debugInfo && tp.isDarwin) $
            ignore $ traceIO opts.tracer "driver.dsymutil" "driver" []
                       (runStep "dsymutil" ["/usr/bin/dsymutil", "--oso-prepend-path", dir, outPath, "-o", outPath ++ ".dSYM"])
          made : String -> Build (Maybe FileName)
          made sub = do ignore (createDir (dir ++ sub)); pure (fileName (dir ++ sub))
          built : StackReport -> Build ()
          built r = onFile (WriteScratch builtLl)
            (writeFile builtLl (emitProgramBuiltIR tp progName r.maxStackBytes r.maxFrameBytes))
      if opts.enableLto
        then do
          let bounds = \r => builtStackPlan tp r.maxStackBytes r.maxFrameBytes
              object = emitObjArgs tc tp False builtLl builtObj
              update = \r => do built r; ignore (runStep "clang(built.o)" object)
              initial = nativeStack opts plan smEmpty
          built initial
          ltoObjDir <- if opts.debugInfo && tp.isDarwin then made "/lto_objs" else pure Nothing
          let jobs = map (buildCguJob opts' dir) works ++
                     [MkParallelJob "built.o" builtErr Nothing (Invoke object Together) []]
          keys <- traceIO opts.tracer "driver.opt_cgus" "driver"
                    [("cgus", show (length works))] (runParallelJobs budget opts' jobs)
          cache <- traceIO opts.tracer "driver.lto_cache" "driver" [] (prepareLinkCache opts' dir works keys)
          let claimed = claimFrames opts.imports plan
          prior <- liftEither (traverse (claimed smEmpty) (cache >>= (.measured)))
          let before = maybe initial (nativeStack opts plan) prior
          -- Always give `lld` a scratch ThinLTO cache inside `dir` when no
          -- persistent cache is active so a stack-bound `built.o` relink reuses
          -- 100% of compiled CGU objects instead of re-running ThinLTO O3.
          relinkPaths <- if isJust cache then pure (fileName dir) else made "/lto_relink"
          let link = linkExeArgsWithLtoObj budget ({ ltoCacheDir := relinkPaths } opts') dir ltoObjDir cguOuts builtObj
          unless (bounds before == bounds initial) (update before)
          log <- traceIO opts.tracer "driver.thinlto_link" "driver"
                   [("cgus", show (length works)), ("debug", if opts.debugInfo then "1" else "0")]
                   (runStep "clang(thinlto+lld)" link)
          fresh <- liftEither (parseWarnStackSizes log)
          frames <- liftEither (claimed (fromMaybe smEmpty prior) fresh)
          let final = nativeStack opts plan frames
              relink = bounds before /= bounds final
          (sizes, report) <- if not relink then pure (frames, final) else do
            update final
            again <- traceIO opts.tracer "driver.thinlto_relink" "driver" [] (runStep "clang(thinlto+lld)" link)
            allFrames <- liftEither (parseWarnStackSizes again >>= claimed frames)
            let actual = nativeStack opts plan allFrames
            if bounds actual == bounds final then pure (allFrames, actual) else throwE StackMoved
          whenJust cache $ \c => when (isNothing prior || relink || not (isNil (smEntries fresh))) $
            liftIO (traceIO opts.tracer "driver.publish_cache" "driver" [] (publishFrames tc dir c sizes))
          MkDriverResult outPath report <$ dsym
        else do
          let jobs = map (buildCguJob opts' dir) works
          [] <- traceIO opts.tracer "driver.compile_cgus" "driver"
                  [("cgus", show (length works))] (runParallelJobs budget opts' jobs)
            | _ => throwE BadFingerprints
          report <- nativeStack opts plan <$> (collectCguStackFrames jobs >>= liftEither . claimFrames opts.imports plan smEmpty)
          built report
          ignore (runStep "clang(built.o)" (emitObjArgs tc tp False builtLl builtObj))
          ignore $ traceIO opts.tracer "driver.lld_link" "driver" []
                     (runStep "clang(lld)" (linkExeArgsWithLtoObj budget opts' dir Nothing cguOuts builtObj))
          MkDriverResult outPath report <$ dsym
    (BackendCpu, _, [sh]) => runSingleArtifactPipeline plan (unitIr opts dir sh) opts outPath baseTmp
    _ => throwE WrongUnits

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
taggedExecutable : StackPlan -> List CguShard -> DriverOptions -> String -> Build DriverResult
taggedExecutable plan shards opts dir = do
  let dest = if opts.outputPath == "" then "a.out" else opts.outputPath
      name = if opts.programName == "" then baseName dest else opts.programName
      image = dir ++ "/module.image"
      plist = dir ++ "/module.plist"
      staged = { outputPath := image, programName := name } opts
  Left _ <- openDir dest | Right found => do closeDir found; throwE (OutputIsDirectory dest)
  result <- compileShards plan shards staged dir
  onFile (WriteScratch plist) (writeFile plist taggedEntitlements)
  ignore (runStep "sign tagged executable" ["/usr/bin/codesign", "--force", "--sign", "-",
            "--timestamp=none", "--options", "runtime", "--entitlements", plist, image])
  ignore (runStep "verify tagged executable" ["/usr/bin/codesign", "--verify", "--strict", image])
  ignore (runStep "publish tagged executable" ["/bin/mv", "-f", "--", image, dest])
  when (opts.debugInfo && opts.target.isDarwin) $ liftIO $ do
    optional (runStep "clean old dSYM" ["/bin/rm", "-rf", "--", dest ++ ".dSYM"])
    optional (runStep "publish dSYM" ["/bin/mv", "-f", "--", image ++ ".dSYM", dest ++ ".dSYM"])
  pure ({ outputPath := dest } result)

-- Staging consumes the very split and stack plan approved for the image.
covering
runStagedPipeline : (kind : ImageKind) -> (cg : LlvmEmitOptions) -> (image : Image src kind cg) ->
                    Distribution cg image -> (opts : DriverOptions) ->
                    (0 providers : rustLeaves opts.imports = Right cg.rustImports) ->
                    (0 exact : (opts.target, opts.checkedRuntime, opts.optimize, opts.debugInfo,
                                opts.programName, opts.budget, opts.enableLto, map (.digest) opts.imports) =
                               (cg.target, cg.checkedRuntime, cg.optimize, cg.debugInfo,
                                cg.programName, src.intent.tools, src.intent.thin, src.intent.providers)) ->
                    Build DriverResult
runStagedPipeline kind cg image work opts providers exact = do
  let plan = stackPlan work
      jobs = partitionPlan work
  dir <- trim <$> runStep "compiler working directory" ["mktemp", "-d"]
  result <- tryError $ do
    traceIO opts.tracer "llvm.emit_write_shards" "llvm" [("cgus", show (length (codeUnits jobs)))] $
      consumeLlvmShards kind cg image work $ \sh, ir =>
        let path = unitIr opts dir sh in onFile (WriteScratch path) (writeIr path ir)
    if opts.emit == EmitExe && isTaggedMacTarget opts.target.targetId
       then taggedExecutable plan (codeUnits jobs) opts dir
       else compileShards plan (codeUnits jobs) opts dir
  traverse_ removeAll [dir ++ "/lto_objs", dir ++ "/lto_relink", dir]
  liftEither result
  where
    removeAll : String -> Build ()
    removeAll sub = do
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

export
data BuildInputs : Type where
  Admitted : (tp : TargetProfile) -> (leaves : RustRegistry) -> (bindings : Maybe NativeBindings) ->
             Maybe ProcessBudget -> (0 exact : rustLeaves (maybe [] (.providers) bindings) = Right leaves) ->
             BuildInputs

export (.profile) : BuildInputs -> TargetProfile
(.profile) (Admitted tp _ _ _ _) = tp
export (.leaves) : BuildInputs -> RustRegistry
(.leaves) (Admitted _ imports _ _ _) = imports
export (.bindings) : BuildInputs -> Maybe NativeBindings
(.bindings) (Admitted _ _ bindings _ _) = bindings

export
execution : CompileCli -> SourceOptions -> BuildInputs -> Execution
execution cli cfg (Admitted _ _ bindings budget _) =
  Requested cli.cguCount budget cli.checkedRuntime cli.optimize cli.debugInfo cli.enableLto
            cfg.rewriteRules (map (.digest) (maybe [] (.providers) bindings))

bindInputs : TargetProfile -> Maybe ProcessBudget -> Maybe NativeBindings -> Build BuildInputs
bindInputs tp budget native with (rustLeaves (maybe [] (.providers) native)) proof checked
  _ | Left err = throwE (RustConflict err)
  _ | Right imports = pure (Admitted tp imports native budget checked)

export
loadInputs : CompileCli -> Build BuildInputs
loadInputs cli = do
  budget <- traverse (MkEitherT . map (mapFst BadBudget) . admitProcessBudget) cli.toolProcesses
  case (cli.targetSpec, cli.rustPackages) of
    (SpecConcrete tid, []) => bindInputs (targetProfileFor tid) budget Nothing
    (target, dirs) => do
      tc <- liftIO discoverToolchain
      tp <- resolveRuntimeTarget tc target
      bindings <- if isNil dirs then pure Nothing else Just <$> loadRust tp.hw tc dirs
      bindInputs tp budget bindings

emitOptNotesOutput : OptNotesTarget -> List OptNote -> Build ()
emitOptNotesOutput OptNotesNone _ = pure ()
emitOptNotesOutput (OptNotesStderr _) notes = ignore (fPutStr stderr (renderOptNotesReport notes))
emitOptNotesOutput (OptNotesFile path _) notes =
  onFile (WriteOptNotes path) (writeFile path (renderOptNotesReport notes))

managed : (backend : BackendKind) -> (kind : ImageKind) -> Either CompileError (Managed backend kind)
managed BackendCpu ProgramImage = Right NativeImage
managed BackendWasm64 (LibraryImage _) = Right PortableImage
managed BackendMetal _ = Left MetalElsewhere
managed BackendPTX _ = Left PtxElsewhere
managed _ _ = Left WrongImage

emitProgram : TimeTracer -> CompileCli -> (inputs : BuildInputs) -> (src : SourceGraph inputs.profile.hw inputs.leaves) ->
              PipelineResult inputs.leaves inputs.profile.hw src -> Build ()
emitProgram tracer cli (Admitted tp imports bindings _ providers) src planned = do
  let product = src.product
      packages = maybe [] (.providers) bindings
      mod = emissionModule planned
      run = src.intent
      budget = run.tools
  when cli.showStats $ ignore (fPutStrLn stderr (show (pipelineStats planned)))
  when cli.dumpLayout $ ignore (fPutStr stderr (dumpLayoutTable (emissionLayouts planned)))
  emitOptNotesOutput cli.optNotes (pipelineOptNotes planned)
  case cli.emit of
    EmitUir => writeTextOrStdout cli.outputPath (printModuleAscii mod)
    EmitMetal => throwE MetalElsewhere
    EmitPtx => throwE PtxElsewhere
    _ => do
      permit <- liftEither (managed (hwBackend tp.hw) product)
      Yes same <- pure (decEq (map (.digest) packages) run.providers) | No _ => throwE BadRustReceipt
      let isWasm = hwBackend tp.hw == BackendWasm64
      when (cli.emit == EmitExe && not isWasm && isNothing budget) (throwE NoBudget)
      when (cli.emit /= EmitExe && run.units /= 1) $ throwE WrongUnits
      let wantStdout = (cli.emit == EmitLlvm || cli.emit == EmitAsm) && (cli.outputPath == "" || cli.outputPath == "-")
          progName = if wantStdout then "a.out" else baseName cli.outputPath
          emitOpts = MkLlvmEmitOptions tp run.checked run.improve run.debug progName imports (emissionRoles planned)
          image = the (Image src product emitOpts) (Rendering planned Refl Refl Refl Refl permit Refl)
      plan <- liftEither =<< tracePure tracer "llvm.partition_stack" "llvm"
                [("fns", show (length mod.fns))] (\() => distribute src emitOpts image)
      tc <- maybe (liftIO discoverToolchain) (pure . (.tools)) bindings
      reactor <- reactorFrames tc packages
      cacheDir <- resolveLtoCacheDir cli.ltoCache
      actualOut <- if wantStdout then stdoutTemp else pure cli.outputPath
      let drvOpts = MkDriverOptions tp cli.emit run.improve run.checked run.thin cacheDir run.debug
                                   tracer progName actualOut tc budget packages reactor
      result <- tryError $ runStagedPipeline product emitOpts image plan drvOpts providers (rewrite same in Refl)
      Right res <- pure result | Left err => do
        when wantStdout (ignore (removeFile actualOut))
        throwE err
      when cli.showStats $
        ignore (fPutStr stderr (describeTargetProfile tp
                 ++ "llvm: cpus=" ++ maybe "none" (show . budgetProcesses) budget ++ " cgu=" ++ show run.units
                 ++ (if isWasm then "" else " " ++ show res.stackReport) ++ "\n"))
      when wantStdout $ putStr =<< onFile ReadCopy (readFile actualOut <* removeFile actualOut)

export
runModuleTraced : TimeTracer -> CompileCli -> (inputs : BuildInputs) -> SourceGraph inputs.profile.hw inputs.leaves -> Build ()
runModuleTraced tracer cli inputs source = do
  let opts = optNotesConfigOf cli.optNotes
      nFns = [("fns", show (length source.input.mod.fns))]
  scheduled <- stage "middle.defunc_inline_arrays" nFns
                 (\() => prepareArrays opts inputs.profile.hw inputs.leaves source)
  rewritten <- stage "middle.rewrite_caf_str_susp" [("fns", show (length (arrayModule scheduled).fns))]
                 (\() => rewriteArrays inputs.leaves scheduled)
  prepared <- stage "middle.layout_perceus_reuse" [] (\() => prepareMemory source rewritten)
  planned <- stage "middle.tail_frames_verify" [] (\() => planFrames prepared)
  emitProgram tracer cli inputs source planned
  where
    stage : String -> List (String, String) -> (() -> Either PipelineError a) -> Build a
    stage name detail run = liftEither . mapFst MiddleEnd =<< tracePure tracer name "middle" detail run
