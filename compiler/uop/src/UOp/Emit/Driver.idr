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
import System
import System.Directory
import System.File
import UOp.Arena
import UOp.Bits
import UOp.Emit.LLVM.Shard
import UOp.Emit.LLVM.PieceLayout
import UOp.Emit.LLVM.Release
import UOp.Pass.Ordered
import UOp.Pass.InlineGraph
import UOp.Pass.Pipeline
import UOp.Op
import UOp.Pass.STTables
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Rust
import public UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

-- 1. Hardware Target Profiles (single source of truth across LLVM, Metal, PTX, TPU)

public export
data CpuArch = ArchArm64 | ArchX86_64 | ArchMetal | ArchPTX | ArchTPU | ArchWasm64

public export
Eq CpuArch where
  ArchArm64  == ArchArm64  = True
  ArchX86_64 == ArchX86_64 = True
  ArchMetal  == ArchMetal  = True
  ArchPTX    == ArchPTX    = True
  ArchTPU    == ArchTPU    = True
  ArchWasm64 == ArchWasm64 = True
  _          == _          = False

public export
record TargetProfile where
  constructor MkTargetProfile
  targetId        : TargetId
  arch            : CpuArch
  hw              : HwTarget
  features        : String
  dataLayout      : String
  redZoneBytes    : Nat
  isDarwin        : Bool
  prefer256BitVec : Bool
  mitigationFlags : List String

public export
darwinArm64DataLayout : String
darwinArm64DataLayout =
  "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"

public export
x8664LinuxDataLayout : String
x8664LinuxDataLayout =
  "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

public export
aarch64LinuxDataLayout : String
aarch64LinuxDataLayout =
  "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"

public export
nvptx64DataLayout : String
nvptx64DataLayout =
  "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-i128:128:128-"
  ++ "f32:32:32-f64:64:64-v16:16:16-v32:32:32-v64:64:64-v128:128:128-n16:32:64"

arm64Mitigations : List String
arm64Mitigations = ["-mbranch-protection=standard"]

x86LinuxMitigations : List String
x86LinuxMitigations = ["-fcf-protection=full"]

appleBaseFeats : String
appleBaseFeats = "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2"

appleSmeFeats : String
appleSmeFeats = appleBaseFeats ++ ",+cssc,+faminmax,+sme,+sme2"

profile : TargetId -> CpuArch -> String -> String -> Nat -> Bool -> Bool -> List String -> TargetProfile
profile tid arch = MkTargetProfile tid arch (targetHardware tid)

-- Ask the system allocator to tag eligible allocations. Cells managed by
-- snmalloc keep their shared heap and have no per-cell hardware tags.
taggedMac : TargetId -> Bool
taggedMac TgtAppleM5 = True
taggedMac TgtAppleM6 = True
taggedMac _ = False

mkAppleProfile : TargetId -> String -> TargetProfile
mkAppleProfile tid feats =
  let isa = if taggedMac tid then feats ++ ",+mte" else feats
  in profile tid ArchArm64 isa darwinArm64DataLayout 128 True False arm64Mitigations

mkMetalProfile : TargetId -> TargetProfile
mkMetalProfile tid = profile tid ArchMetal "" darwinArm64DataLayout 0 True False []

public export
profileAppleHost : TargetProfile
profileAppleHost =
  mkAppleProfile TgtHost (appleBaseFeats ++ ",-ssbs")

public export
profileAppleM1 : TargetProfile
profileAppleM1 = mkAppleProfile TgtAppleM1 appleBaseFeats

public export
profileAppleM2 : TargetProfile
profileAppleM2 = mkAppleProfile TgtAppleM2 (appleBaseFeats ++ ",+bf16,+i8mm")

public export
profileAppleM3 : TargetProfile
profileAppleM3 = mkAppleProfile TgtAppleM3 (appleBaseFeats ++ ",+bf16,+i8mm")

public export
profileAppleM4 : TargetProfile
profileAppleM4 = mkAppleProfile TgtAppleM4 appleSmeFeats

public export
profileAppleM5 : TargetProfile
profileAppleM5 = mkAppleProfile TgtAppleM5 appleSmeFeats

public export
profileAppleM6 : TargetProfile
profileAppleM6 = mkAppleProfile TgtAppleM6 appleSmeFeats

public export
profileAppleIPad : TargetProfile
profileAppleIPad = mkAppleProfile TgtAppleIPad appleSmeFeats

public export
profileAppleIPhone18Pro : TargetProfile
profileAppleIPhone18Pro = mkAppleProfile TgtAppleIPhone18Pro appleSmeFeats

public export
profileZen3 : TargetProfile
profileZen3 = profile TgtZen3 ArchX86_64
  "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,-avx512f"
  x8664LinuxDataLayout 128 False True x86LinuxMitigations

public export
profileZen4 : TargetProfile
profileZen4 = profile TgtZen4 ArchX86_64
  "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,+avx512f,+avx512vl,+avx512bw,+avx512dq,+avx512vnni,+avx512bf16"
  x8664LinuxDataLayout 128 False False x86LinuxMitigations

public export
profileZen5 : TargetProfile
profileZen5 = profile TgtZen5 ArchX86_64
  "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,+avx512f,+avx512vl,+avx512bw,+avx512dq,+avx512vnni,+avx512bf16,+avx512vbmi,+avx512vbmi2"
  x8664LinuxDataLayout 128 False False x86LinuxMitigations

public export
profileMetalM1 : TargetProfile
profileMetalM1 = mkMetalProfile TgtMetalM1

public export
profileMetalM2 : TargetProfile
profileMetalM2 = mkMetalProfile TgtMetalM2

public export
profileMetalM3 : TargetProfile
profileMetalM3 = mkMetalProfile TgtMetalM3

public export
profileMetalM4 : TargetProfile
profileMetalM4 = mkMetalProfile TgtMetalM4

public export
profileMetalM5 : TargetProfile
profileMetalM5 = mkMetalProfile TgtMetalM5

public export
profileMetalM6 : TargetProfile
profileMetalM6 = mkMetalProfile TgtMetalM6

public export
profilePtxSm86 : TargetProfile
profilePtxSm86 = profile TgtPtxSm86 ArchPTX "+ptx80,+sm_86" nvptx64DataLayout 0 False False []

public export
profilePtxSm100a : TargetProfile
profilePtxSm100a = profile TgtPtxSm100a ArchPTX
  "+ptx86,+sm_100a" nvptx64DataLayout 0 False False []

public export
profilePtxSm120a : TargetProfile
profilePtxSm120a = profile TgtPtxSm120a ArchPTX
  "+ptx87,+sm_120a" nvptx64DataLayout 0 False False []

public export
profileTpuV6e : TargetProfile
profileTpuV6e = profile TgtTpuV6e ArchTPU "" "" 0 False False []

public export
profileTpuV7 : TargetProfile
profileTpuV7 = profile TgtTpuV7 ArchTPU "" "" 0 False False []

public export
profileWasm64 : TargetProfile
profileWasm64 = profile TgtWasm64 ArchWasm64 "+simd128,+bulk-memory,+tail-call"
  "e-m:e-p:64:64-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20"
  0 False False []

public export
profileArm64Linux16K : TargetProfile
profileArm64Linux16K = profile TgtArm64Linux16K ArchArm64
  "+fp-armv8,+neon,+crc,+dotprod,+lse,+rcpc"
  aarch64LinuxDataLayout 0 False False arm64Mitigations

public export
profileArm64Linux4K : TargetProfile
profileArm64Linux4K = profile TgtArm64Linux4K ArchArm64
  "+fp-armv8,+neon"
  aarch64LinuxDataLayout 0 False False arm64Mitigations

public export
targetProfileFor : TargetId -> TargetProfile
targetProfileFor TgtHost             = profileAppleHost
targetProfileFor TgtAppleM1          = profileAppleM1
targetProfileFor TgtAppleM2          = profileAppleM2
targetProfileFor TgtAppleM3          = profileAppleM3
targetProfileFor TgtAppleM4          = profileAppleM4
targetProfileFor TgtAppleM5          = profileAppleM5
targetProfileFor TgtAppleM6          = profileAppleM6
targetProfileFor TgtAppleIPad        = profileAppleIPad
targetProfileFor TgtAppleIPhone18Pro = profileAppleIPhone18Pro
targetProfileFor TgtArm64Linux4K     = profileArm64Linux4K
targetProfileFor TgtArm64Linux16K    = profileArm64Linux16K
targetProfileFor TgtZen3             = profileZen3
targetProfileFor TgtZen4             = profileZen4
targetProfileFor TgtZen5             = profileZen5
targetProfileFor TgtMetalM1          = profileMetalM1
targetProfileFor TgtMetalM2          = profileMetalM2
targetProfileFor TgtMetalM3          = profileMetalM3
targetProfileFor TgtMetalM4          = profileMetalM4
targetProfileFor TgtMetalM5          = profileMetalM5
targetProfileFor TgtMetalM6          = profileMetalM6
targetProfileFor TgtPtxSm86          = profilePtxSm86
targetProfileFor TgtPtxSm100a        = profilePtxSm100a
targetProfileFor TgtPtxSm120a        = profilePtxSm120a
targetProfileFor TgtTpuV6e           = profileTpuV6e
targetProfileFor TgtTpuV7            = profileTpuV7
targetProfileFor TgtWasm64           = profileWasm64

public export
hostTargetProfile : TargetProfile
hostTargetProfile = targetProfileFor (resolveHost TgtHost)

public export
resolveTargetProfile : TargetId -> TargetProfile
resolveTargetProfile = targetProfileFor . resolveHost

public export
parseTargetId : String -> Maybe TargetId
parseTargetId "metal-m1"             = Just TgtMetalM1
parseTargetId "metal-m2"             = Just TgtMetalM2
parseTargetId "metal-m3"             = Just TgtMetalM3
parseTargetId "metal-m4"             = Just TgtMetalM4
parseTargetId "metal-m5"             = Just TgtMetalM5
parseTargetId "metal-m6"             = Just TgtMetalM6
parseTargetId "metal"                = Just TgtMetalM6
parseTargetId "ptx-sm86"             = Just TgtPtxSm86
parseTargetId "sm86"                 = Just TgtPtxSm86
parseTargetId "ptx"                  = Just TgtPtxSm86
parseTargetId "rtx3090"              = Just TgtPtxSm86
parseTargetId "ptx-sm100a"           = Just TgtPtxSm100a
parseTargetId "sm100a"               = Just TgtPtxSm100a
parseTargetId "b200"                 = Just TgtPtxSm100a
parseTargetId "ptx-sm120a"           = Just TgtPtxSm120a
parseTargetId "sm120a"               = Just TgtPtxSm120a
parseTargetId "rtx5090"              = Just TgtPtxSm120a
parseTargetId "tpu-v6e"              = Just TgtTpuV6e
parseTargetId "v6e"                  = Just TgtTpuV6e
parseTargetId "tpu-v7"               = Just TgtTpuV7
parseTargetId "v7"                   = Just TgtTpuV7
parseTargetId name                   = parseCpuTargetId name

public export
cpuFlagsForTarget : TargetProfile -> String
cpuFlagsForTarget tp = case (tp.targetId, tp.arch) of
  (TgtHost, _)    => "-mcpu=apple-m1+nossbs"
  (_, ArchX86_64) => "-march=" ++ tp.hw.cpuOrArch
  (_, ArchWasm64) => "-msimd128 -mbulk-memory -mtail-call"
  _               => "-mcpu=" ++ tp.hw.cpuOrArch ++ if taggedMac tp.targetId then "+memtag" else ""

||| Use the same executable layout when linking and when reporting flags.
||| Mach-O already separates executable text and gives the stack no execute
||| permission. ELF resolves relocations before protecting their pages. Match
||| the RELRO boundary and text isolation to the target's actual page size.
executableLayoutArgs : TargetProfile -> List String
executableLayoutArgs tp =
  let page = show tp.hw.pageBytes
      -- LLVM can lower floating primitives to libm calls on Linux.
      elf = ["-Wl,--push-state,--as-needed,-lm,--pop-state",
             "-pie", "-Wl,-z,relro,-z,now,-z,noexecstack,-z,separate-code",
             "-Wl,-z,max-page-size=" ++ page ++ ",-z,common-page-size=" ++ page]
      policy = case tp.arch of
                 ArchArm64  => if tp.isDarwin then ["-Wl,-pie"] else elf
                 ArchX86_64 => elf
                 _          => []
      collect = if tp.isDarwin then "-Wl,-dead_strip" else "-Wl,--gc-sections"
  in policy ++ [collect, "-Wl,--icf=all"]

||| Default link flags across all CPU targets: single-pass ThinLTO O3 + lld everywhere (never mold).
public export
linkFlagsForTarget : TargetProfile -> CpuGrant -> String
linkFlagsForTarget tp grant =
  "--target=" ++ tp.hw.triple ++ case tp.arch of
    ArchWasm64 => " -nostdlib -Wl,--no-entry -Wl,--export-memory"
    _ => " -flto=thin -fuse-ld=lld -Wl,--lto-O3 -Wl,--lto-CGO3 -Wl,--threads=" ++ show (processors grant) ++ " "
         ++ joinBy " " (executableLayoutArgs tp)

backendKindLabel : CpuArch -> BackendKind -> String
backendKindLabel ArchTPU _            = "tpu"
backendKindLabel _       BackendLLVM  = "llvm"
backendKindLabel _       BackendMetal = "metal"
backendKindLabel _       BackendPTX   = "ptx"

public export
describeTargetProfile : TargetProfile -> String
describeTargetProfile tp =
  let h = tp.hw
      featsLine = if tp.features == "" then "" else "  features: " ++ tp.features ++ "\n"
      mitLine   = case tp.mitigationFlags of
                    [] => ""
                    ms => "  mitigations: " ++ joinBy " " ms ++ "\n"
      warpPart  = if h.warpWidth > 1 then ", warp: " ++ show h.warpWidth else ""
      shPart    = if h.sharedMemBytes > 0 then ", shared-mem: " ++ show h.sharedMemBytes ++ "B" else ""
      mmaPart   = if h.mmaM > 0 then ", mma: " ++ show h.mmaM ++ "x" ++ show h.mmaN ++ "x" ++ show h.mmaK else ""
      flagsStr  =
           (if h.hasDmp           then " dmp"           else "")
        ++ (if h.hasFastBmi2      then " fast-bmi2"     else "")
        ++ (if h.hasFma           then " fma"           else "")
        ++ (if h.hasUnifiedMemory then " unified-mem"   else "")
        ++ (if h.hasAsyncCopy     then " async-copy"    else "")
        ++ (if tp.isDarwin        then " darwin"        else "")
        ++ (if tp.prefer256BitVec then " prefer-256b-vec" else "")
  in "target: " ++ h.name ++ " (backend=" ++ backendKindLabel tp.arch h.backend ++ ")\n"
  ++ "  triple: " ++ h.triple ++ ", cpu: " ++ h.cpuOrArch ++ "\n"
  ++ featsLine
  ++ mitLine
  ++ "  page: " ++ show h.pageBytes ++ "B, cache-line: " ++ show h.cacheLineBytes
  ++ "B, vector: " ++ show h.vectorBits ++ "b" ++ warpPart ++ shPart ++ mmaPart ++ "\n"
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
  targetId       : TargetId
  emit           : EmitKind
  cguPolicy      : CguPolicy
  placement      : ShardPolicy
  checkedRuntime : Bool
  showStats      : Bool
  dumpLayout     : Bool
  optimize       : Bool
  enableLto      : Bool
  ltoCache       : LtoCachePolicy
  rustPackages   : List String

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
  = ActQuery QueryKind TargetId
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
  targetId       : TargetId
  output         : OutputSelection
  saveRequest    : Maybe String
  selection      : Maybe Selection
  source         : SourceOptions
  cguPolicy      : CguPolicy
  placement      : ShardPolicy
  checkedRuntime : Bool
  showStats      : Bool
  dumpLayout     : Bool
  optimize       : Bool
  enableLto      : Bool
  ltoCache       : LtoCachePolicy
  rustPackages   : List String

emptyRawCli : RawCli
emptyRawCli = MkRawCli Nothing Nothing "" TgtHost ByTarget Nothing Nothing
  (MkSourceOptions Nothing Nothing [] [] False False False False)
  CguAuto AdmittedShards False False False True True LtoCacheDefault []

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
  ++ "  --shards=<auto|1>             Admit native workers or specialize to one shard\n"
  ++ "  -o <path>                     Output file path\n"
  ++ "  --checked                     Link libidris_rt_checked.a (leak/UAF checks)\n"
  ++ "  --no-opt                      Disable LLVM O3 optimization\n"
  ++ "  --rust-package <dir>          Verify and link a Rust2Idris native package\n"
  ++ "  --no-lto                      Disable ThinLTO (still links with lld)\n"
  ++ "  --lto-cache=<dir>             ThinLTO incremental cache directory (default: $TMPDIR/idris-llvm-lto-cache)\n"
  ++ "  --no-lto-cache                Disable incremental ThinLTO cache\n"
  ++ "  --stats                       Print target, CGU, layout, and stack-size stats\n"
  ++ "  --dump-layout                 Print DMP pointer-first and niche ADT layouts\n"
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
      let tp = resolveTargetProfile r.targetId
          em = case r.output of
                 OutputKind kind => kind
                 _ => case tp.hw.backend of
                        BackendMetal => EmitMetal
                        BackendPTX   => EmitPtx
                        BackendLLVM  => EmitExe
          placement = case tp.arch of
                        ArchArm64 => r.placement
                        ArchX86_64 => r.placement
                        _ => SingleShard
          cli = MkCompileCli inp r.outputPath r.targetId em r.cguPolicy placement
                    r.checkedRuntime r.showStats r.dumpLayout r.optimize r.enableLto r.ltoCache r.rustPackages
          inspect = \cmd => case (r.output, r.saveRequest, r.outputPath) of
                  (ByTarget, Nothing, "") => Right (ActSource r.source cmd cli)
                  _ => Left "checking and interface queries do not write output files"
      in case r.selection of
          Just (SelectPkg cmd _) => case (r.output, r.saveRequest, r.outputPath) of
            (ByTarget, Nothing, "") =>
              if em == EmitExe && tp.arch /= ArchWasm64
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
      (Just q, _, _) => Right (ActQuery q r.targetId)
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

    go : List String -> RawCli -> Either String CliAction
    go [] r = finish r
    go ("--help" :: _) r = Right (ActQuery QueryHelp r.targetId)
    go ("-h" :: _) r     = Right (ActQuery QueryHelp r.targetId)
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
    go ("--shards=auto" :: rest) r         = go rest ({ placement := AdmittedShards } r)
    go ("--rust-package" :: d :: rest) r   = go rest ({ rustPackages $= (++ [d]) } r)
    go ("--stats" :: rest) r               = go rest ({ showStats := True } r)
    go ("--dump-layout" :: rest) r         = go rest ({ dumpLayout := True } r)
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
    go ("--target" :: t :: rest) r         = case parseTargetId t of
                                               Just tid => go rest ({ targetId := tid } r)
                                               Nothing  => Left ("unknown target: " ++ t)
    go ("--target" :: []) _                = Left "missing argument after --target"
    go ("--emit" :: e :: rest) r           = setOutput e r >>= go rest
    go ("--emit" :: []) _                  = Left "missing argument after --emit"
    go ("-o" :: p :: rest) r               = go rest ({ outputPath := p } r)
    go ("-o" :: []) _                      = Left "missing argument after -o"
    go (arg :: rest) r =
      case stripPrefixStr "--target=" arg of
        Just t =>
          case parseTargetId t of
            Just tid => go rest ({ targetId := tid } r)
            Nothing  => Left ("unknown target: " ++ t)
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

smEntries : StrMap v -> List (String, v)
smEntries m = go m []
  where
    go : StrMap v -> List (String, v) -> List (String, v)
    go SME acc = acc
    go (SMT _ l k v r) acc = go l ((k, v) :: go r acc)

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
                 let acc' = foldl (\m, fn => insertMaxStr fn sz (insertMaxStr (stripMachOPrefix fn) sz m)) acc curFns
                 in (acc', [])
               Nothing => (acc, [])
           Nothing => (acc, curFns)

findSubstrAfter : List Char -> List Char -> Maybe (List Char)
findSubstrAfter [] hay = Just hay
findSubstrAfter _  []  = Nothing
findSubstrAfter pat hay@(_ :: rest) =
  if isPrefixOf pat hay
    then Just (drop (length pat) hay)
    else findSubstrAfter pat rest

||| Parse LLVM `warn-stack-size="0"` diagnostics from `clang`/`llc` stderr:
||| `stack frame size (64) exceeds limit (0) in function 'foo'`.
public export
parseWarnStackSizes : String -> StrMap Nat
parseWarnStackSizes txt = foldl step smEmpty (lines txt)
  where
    szMarker : List Char
    szMarker = unpack "stack frame size ("

    fnMarker : List Char
    fnMarker = unpack "in function '"

    step : StrMap Nat -> String -> StrMap Nat
    step acc ln =
      let cs = unpack ln
      in case findSubstrAfter szMarker cs of
           Nothing => acc
           Just afterSz =>
             let (szDigits, rest1) = break (== ')') afterSz
             in case parseDecNat (pack szDigits) of
                  Nothing => acc
                  Just sz =>
                    case findSubstrAfter fnMarker rest1 of
                      Nothing => acc
                      Just afterFn =>
                        let fnNm = pack (fst (break (== '\'') afterFn))
                        in if fnNm == "" then acc
                           else insertMaxStr fnNm sz (insertMaxStr (stripMachOPrefix fnNm) sz acc)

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

record StackActivation where
  constructor Calls
  symbol : String
  edges : List (Nat, Transfer)

-- A component contains only frame replacements. Its successors precede
-- it in Tarjan order, so the summary needs one visit per edge.
export
data StackPlan = Components TargetProfile Nat (List (List (Nat, StackActivation)))

-- Application entries and explicit thread entries precede private
-- callbacks. Propagate reachability from them, then fold in reverse.
-- An unforced and already discarded thunk cannot spend an eval frame.
sealStackST : TargetProfile -> Nat -> STVec s StackActivation -> ST s (Either String StackPlan)
sealStackST tp roots rows = do
  n <- lenSTVec rows
  adj <- newSTIdTable n (the (List Nat) [])
  forRangeST 0 n (\i => do
    Just row <- readSTVec rows i | Nothing => pure ()
    writeIdTable adj i (map fst row.edges))
  parts <- strongComponentsST adj
  inside <- newSTBitSet n
  reached <- newSTBitSet n
  err <- newSTRef (the (Maybe String) Nothing)
  groups <- newSTRef (the (List (List (Nat, StackActivation))) [])
  forEachST (reverse parts) (\part => do
    active <- anyListST (\i => if i < roots then pure True else testBitST reached i) part
    whenST active $ do
      forEachST part (setBitST inside)
      members <- mapListST (\i => do
        Just row <- readSTVec rows i
          | Nothing => do writeSTRef err (Just "missing stack vertex")
                          pure (i, Calls "" [])
        forEachST row.edges (\(v,t) => do
          whenST (v >= roots) (setBitST reached v)
          case t of
            ReplaceFrame => pure ()
            RetainFrame => do
              cyclic <- testBitST inside v
              whenST cyclic (writeSTRef err (Just ("unbounded native stack cycle through " ++ row.symbol))))
        pure (i, row)) part
      forEachST part (clearBitST inside)
      modifySTRef groups (members ::))
  Nothing <- readSTRef err | Just msg => pure (Left msg)
  Right . Components tp n <$> readSTRef groups

-- The same memo drop callback has mutually exclusive states. A pending
-- thunk owns its captures, a cached thunk owns the result. Within a sum
-- component, cached recursive children bypass this callback altogether.
record Callbacks where
  constructor Thunk
  evaluate, pending, cached : Nat

record Disposal where
  constructor Release
  full, children : Nat
  step : Maybe (Nat, Nat)

record MemoTrace where
  constructor Tracing
  finalizer, track, untrack : Nat

record StackGraph (0 s : Type) where
  constructor Graph
  rows : STVec s StackActivation
  trace : Maybe MemoTrace
  indirect : STRef s (StrMap Callbacks)
  sums : STNatMap s Disposal
  failed : STRef s (Maybe String)

connect : StackGraph s -> Nat -> Nat -> Transfer -> ST s ()
connect g i j how = do
  Just caller <- readSTVec g.rows i
    | Nothing => writeSTRef g.failed (Just "missing stack caller")
  _ <- replaceSTVec g.rows i (Calls caller.symbol ((j,how) :: caller.edges))
  pure ()

vertex : StackGraph s -> String -> ST s Nat
vertex g sym = pushSTVec g.rows (Calls sym [])

-- Only escaping thunks participate in indirect calls, grouped by their
-- result type. A direct force or drop knows the exact allocation site.
memoHub : StackGraph s -> Ty -> ST s Callbacks
memoHub g ty = do
  table <- readSTRef g.indirect
  let key = show ty
  Nothing <- pure (smLookup key table) | Just i => pure i
  i <- Thunk <$> vertex g "" <*> vertex g "" <*> vertex g ""
  writeSTRef g.indirect (smInsert key i table)
  pure i

dropThunk : StackGraph s -> Nat -> Callbacks -> ST s ()
dropThunk g i cb = do
  connect g i cb.pending RetainFrame
  connect g i cb.cached RetainFrame

mutual
  dropValue : StackGraph s -> Nat -> Ty -> ST s ()
  dropValue g i (TSum sid) = do
    Just dest <- lookupNatMap g.sums sid | Nothing => pure ()
    connect g i dest.full RetainFrame
  dropValue g i (TMemo t) = memoHub g t >>= dropThunk g i
  dropValue g i (TProd ts) = dropFields g i ts
  dropValue g i (TIORef t) = dropValue g i t
  dropValue g i (TIOArray t) = dropValue g i t
  dropValue g i (TArray _ t) = dropValue g i t
  dropValue g i (TLArray _ t) = dropValue g i t
  dropValue _ _ _ = pure ()

  dropFields : StackGraph s -> Nat -> List Ty -> ST s ()
  dropFields _ _ [] = pure ()
  dropFields g i (t :: rest) = do
    dropValue g i t
    dropFields g i rest

-- Pop is shared by mutual components, but a stored continuation always
-- returns to its own component. Joining every pop would invent cycles.
releaseGraph : StackGraph s -> List ReleaseGroup -> ST s ()
releaseGraph g groups = do
  forEachST groups (\group => do
    pop <- case (group.stepGroup, group.members) of
      (Just _, _ :: _ :: _) => Just <$> vertex g sccPopName
      _ => pure Nothing
    forEachST group.members (\si => do
      full <- vertex g (sumReleaseName si.sumId)
      children <- vertex g (sumReleaseChildName si.sumId)
      step <- case group.stepGroup of
        Nothing => pure Nothing
        Just c => do
          body <- vertex g (sumSccStepName si.sumId)
          connect g full body RetainFrame
          whenJustST pop (\p => do connect g body p ReplaceFrame; connect g p body ReplaceFrame)
          pure (Just (c,body))
      insertNatMap g.sums si.sumId (Release full children step)))
  forEachST groups (\group => forEachST group.members (\si => do
    Just node <- lookupNatMap g.sums si.sumId | Nothing => pure ()
    forEachST si.ctors (\ctor => forEachST (ctorFields ctor) (\slot =>
      whenST (managedSlot slot) $ do
        dropValue g node.children slot.ty
        case node.step of
          Nothing => dropValue g node.full slot.ty
          Just (owner, body) => do
            Just edge <- pure (releaseEdge slot.ty) | Nothing => dropValue g body slot.ty
            Just (Release _ _ (Just (other, next))) <- lookupNatMap g.sums (targetSum edge)
              | _ => dropValue g body slot.ty
            True <- pure (owner == other) | False => dropValue g body slot.ty
            connect g body next ReplaceFrame
            case edge of
              DirectChild _ => pure ()
              MemoChild sid => do
                cb <- memoHub g (TSum sid)
                whenJustST g.trace (\c => connect g body c.untrack RetainFrame)
                connect g body cb.pending RetainFrame))))

record Scopes (0 s : Type) where
  constructor Owners
  origin : STNatMap s Callbacks
  home : STNatMap s (Nat, ReturnMode)

scopesST : StackGraph s -> Nat -> FnGraph -> ST s (Maybe (Scopes s))
scopesST g fn f =
  if not (any (isValueSubRgnKind . (.kind)) f.regions) then pure Nothing else do
    regions <- loadRgnTblST f.regions
    origin <- newSTNatMap (definitionCapacity f)
    home <- newSTNatMap (regionCapacity f)
    escapes <- newSTBitSet (definitionCapacity f)
    forEachST f.nodes (\nd => case nd.instr of
      InstMemoForce _ _ => pure ()
      InstDup => pure ()
      InstDrop _ => pure ()
      _ => forEachST nd.src (setBitST escapes))
    forEachST f.nodes (\nd => case (nd.instr, nd.ty) of
      (InstMemoDelay _ r, TMemo t) => do
        Just root <- lookupNatMap regions r | Nothing => writeSTRef g.failed (Just "missing memo body")
        let drop = memoDropName f.fnName nd.nodeId
        cb <- Thunk <$> vertex g (memoEvalName f.fnName nd.nodeId) <*> vertex g drop <*> vertex g drop
        whenJustST g.trace (\c => do
          connect g c.finalizer cb.cached RetainFrame
          connect g cb.pending c.untrack RetainFrame
          connect g cb.cached c.untrack RetainFrame)
        insertNatMap origin nd.nodeId cb
        insertNatMap home r (cb.evaluate, RMInlineExit)
        forEachST root.args (\a => dropValue g cb.pending a.argTy)
        dropValue g cb.cached t
        leaves <- testBitST escapes nd.nodeId
        whenST leaves $ do
          hub <- memoHub g t
          connect g hub.evaluate cb.evaluate ReplaceFrame
          connect g hub.pending cb.pending ReplaceFrame
          connect g hub.cached cb.cached ReplaceFrame
      _ => pure ())
    -- Visit the linked region tree once. Only a memo creates a new LLVM
    -- function. Other value bodies just change their return continuation.
    children <- buildChildRgnTblST False f.regions
    todo <- newSTVec 8
    insertNatMap home f.root (fn, RMFnReturn)
    _ <- pushSTVec todo f.root
    whileFuelST (length f.regions) $ do
      Just r <- popSTVec todo | Nothing => pure False
      Just (i, mode) <- lookupNatMap home r | Nothing => pure False
      kids <- lookupNatMapOr children r []
      forEachST kids (\c => do
        Just rn <- lookupNatMap regions c | Nothing => pure ()
        unlessST (rn.kind == RgnMemo) $
          insertNatMap home c (i, if isValueSubRgnKind rn.kind then RMInlineExit else mode)
        _ <- pushSTVec todo c
        pure ())
      pure True
    pure (Just (Owners origin home))

callsST : StackGraph s -> StrMap (Nat, Ty) -> STBitSet s -> (Ty -> Ty -> Bool) ->
          Nat -> FnGraph -> ST s ()
callsST g slots tailCC sameResult i f = do
  scopes <- scopesST g i f
  caller <- testBitST tailCC i
  defs <- newSTRef (the (Maybe (STNatMap s Definition)) Nothing)
  forEachST f.nodes (\nd => do
    let atSite : ST s (Nat, ReturnMode)
        atSite = case scopes of
          Nothing => pure (i, RMFnReturn)
          Just sc => do
            Just here <- lookupNatMap sc.home (UOp.Arena.UOpNode.home nd)
              | Nothing => do writeSTRef g.failed (Just ("missing stack owner in " ++ f.fnName))
                              pure (i, RMInlineExit)
            pure here
    let call = \name, isTail => case smLookup name slots of
          Nothing => writeSTRef g.failed (Just ("unresolved stack callee " ++ name))
          Just (j, ty) => do
            (u, mode) <- atSite
            transfer <- ifST isTail (do
              callee <- testBitST tailCC j
              pure (tailTransfer nd.flags mode (if caller then CCTail else CCC)
                     (if callee then CCTail else CCC) (sameResult f.retTy ty))) (pure RetainFrame)
            connect g u j transfer
    let origin = \x => case scopes of
          Just sc => lookupNatMap sc.origin x
          Nothing => pure Nothing
    let release = \x => do
          (u, _) <- atSite
          Nothing <- origin x | Just cb => dropThunk g u cb
          seen <- readSTRef defs
          table <- case seen of
            Just d => pure d
            Nothing => do
              d <- definitionTableST f
              writeSTRef defs (Just d)
              pure d
          Just arg <- lookupNatMap table x | Nothing => writeSTRef g.failed (Just "missing drop source")
          case (nd.instr, defTy arg) of
            (op, TSum id) => do
              Just route <- lookupNatMap g.sums id | Nothing => pure ()
              -- An unpack can release fields inline instead of going
              -- through the parent's stepped release.
              connect g u route.children RetainFrame
              unlessST (op == InstReset) (connect g u route.full RetainFrame)
            (_, ty) => dropValue g u ty
    case nd.instr of
      InstCall _ name => call name False
      InstTailCall _ name => call name True
      InstMemoDelay _ _ => whenJustST g.trace (\c => do
        (u, _) <- atSite
        connect g u c.track RetainFrame)
      InstMemoForce _ _ => do
        (u, _) <- atSite
        [x] <- pure nd.src | _ => writeSTRef g.failed (Just "invalid force")
        exact <- origin x
        cb <- maybe (memoHub g nd.ty) pure exact
        connect g u cb.evaluate RetainFrame
      InstDrop DropFull => forEachST nd.src release
      InstDrop DropUniqueDeep => forEachST nd.src release
      InstReset => forEachST nd.src release
      InstStore _ => whenJustST (head' (reverse nd.src)) release
      _ => pure ())

-- The initiating caller drains synchronously. A pthread starts at worker
-- instead. Both use the same pull switch and the same allocated stack size.
orderedRootsST : STVec s StackActivation -> List WorkerABI -> ST s ()
orderedRootsST _ [] = pure ()
orderedRootsST rows jobs = do
  pull <- pushSTVec rows (Calls pullName [])
  _ <- pushSTVec rows (Calls workerName [(pull, RetainFrame)])
  targets <- mapListST (\abi => do
    dest <- case abi.invocation of
      OnList _ _ _ _ (IntoCell _ _ _ _) => pushSTVec rows (Calls (scanName abi.mapId) [])
      OnList _ _ _ _ ByValue => pure abi.workerId
      OnHome _ => pure abi.workerId
    pure (dest, RetainFrame)) jobs
  _ <- replaceSTVec rows pull (Calls pullName targets)
  pure ()

export
planStack : TargetProfile -> Bool -> (m : UIRModule) -> ShardPlan m lays -> (Ty -> Ty -> Bool) ->
            Either String StackPlan
planStack tp checked m plan sameResult = runST (\s => do
  let slots = linkedSlots m.fns
      jobs = if tp.arch == ArchWasm64 then [] else map workerABI (workers (planJobs plan))
      n = length m.fns
  tailCC <- if tp.hw.backend == BackendPTX then newSTBitSet {s} n else markTailST slots m
  wrappers <- newSTBitSet n
  forEachST jobs (\abi => setBitST wrappers abi.mapId)
  rows <- newSTVec (n + length jobs + 3)
  forEachST m.fns (\f => do _ <- pushSTVec rows (Calls f.fnName []); pure ())
  orderedRootsST rows jobs
  let groups = concatMap (.releases) (codeUnits plan)
  let entry = if tp.arch == ArchWasm64 || tp.hw.backend == BackendPTX || m.entryName == ""
                 then Nothing else smLookup m.entryName slots
  root <- case entry of
    Nothing => pure Nothing
    Just (i,ty) => do
      body <- pushSTVec rows (Calls bodyName [(i, RetainFrame)])
      pure (Just (body,ty))
  let helper = \name => pushSTVec rows (Calls name [])
  trace <- ifST checked (Just <$> (Tracing <$> helper "__idris_release_cells" <*>
             helper "__idris_memo_track" <*> helper "__idris_memo_untrack")) (pure Nothing)
  roots <- lenSTVec rows
  g <- Graph rows trace <$> newSTRef smEmpty <*> newSTNatMap (length m.sums) <*> newSTRef Nothing
  releaseGraph g groups
  whenJustST root (\(body,ty) => dropValue g body ty)
  forEachST jobs (\abi => case abi.invocation of
    OnHome mode => whenST (mode /= Borrow) (dropValue g abi.mapId abi.captures)
    OnList src _ env mode _ => do
      whenST (mode /= Borrow) (dropValue g abi.mapId (TSum src.sid))
      whenST (env /= Borrow) (dropValue g abi.mapId abi.captures))
  position <- newSTRef (the Nat 0)
  forEachST m.fns (\f => do
    i <- readSTRef position
    writeSTRef position (S i)
    wrap <- testBitST wrappers i
    ifST wrap (connect g i n RetainFrame) (callsST g slots tailCC sameResult i f))
  Nothing <- readSTRef g.failed | Just msg => pure (Left msg)
  sealStackST tp roots rows)

-- At an ordinary call the caller stays live. At a replacement the caller
-- has already unwound, so either frame can set the peak, never their sum.
returnSlot : TargetProfile -> Nat
returnSlot tp = if tp.arch == ArchX86_64 then 8 else 0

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
underCall RetainFrame f slot le = under (f + slot) le
  where
    0 under : (n : Nat) -> LTE x y -> LTE (n+x) (n+y)
    under Z ok = ok
    under (S n) ok = LTESucc (under n ok)

export
0 coversEdge : {0 actual : Nat} -> (t : Transfer) -> (f, slot, best, k : Nat) -> LTE actual k ->
               let bound = maxOf (edgeDemand t f slot k) best in
               (LTE best bound, LTE (edgeDemand t f slot actual) bound)
coversEdge t f slot best k ok =
  let (next, old) = coversBoth (edgeDemand t f slot k) best
  in (old, transitive (underCall t f slot ok) next)

export
computeMaxStackBytes : StackPlan -> StrMap Nat -> StackReport
computeMaxStackBytes (Components tp n parts) frames = runST (\s => do
  let maxFrame = foldl (\mx, (_, sz) => maxOf mx sz) 0 (smEntries frames)
  depths <- newSTIdTable {s} n (the Nat 0)
  peak <- newSTRef maxFrame
  forEachST parts (\group => do
    best <- newSTRef (the Nat 0)
    forEachST group (\(_, row) => do
      let size = fromMaybe 0 (smLookup row.symbol frames)
      modifySTRef best (maxOf size)
      forEachST row.edges (\(v, transfer) => do
        downstream <- readIdTableOr depths v 0
        modifySTRef best (maxOf (edgeDemand transfer size (returnSlot tp) downstream))))
    depth <- readSTRef best
    forEachST group (\(i, _) => writeIdTable depths i depth)
    modifySTRef peak (maxOf depth))
  depth <- readSTRef peak
  -- A Wasm export enters through run and exactly one generated invoke.
  -- The application graph is independent of the export table, so bound
  -- that one adapter by the largest reported frame.
  let boundary = if tp.arch == ArchWasm64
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
       , "target triple = \"" ++ tp.hw.triple ++ "\""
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
  , "-mtriple=" ++ tp.hw.triple
  , "-mcpu=" ++ tp.hw.cpuOrArch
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
  , "-mtriple=" ++ tp.hw.triple
  , "-mcpu=" ++ tp.hw.cpuOrArch
  ]
  ++ targetAttrArg tp
  ++ [inLl, "-o", outObj]

||| Stage 3a: Emit target assembly with `llc`.
public export
emitAsmArgs : ToolchainPaths -> TargetProfile -> Bool -> String -> String -> List String
emitAsmArgs tc tp optimize inBc outAsm =
  [ tc.llvmDir ++ "/llc"
  , "-filetype=asm"
  , "-mtriple=" ++ tp.hw.triple
  , "-mcpu=" ++ tp.hw.cpuOrArch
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
  , "--target=" ++ tp.hw.triple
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

||| Stage 5: Link executable with single-pass parallel ThinLTO O3 + bounded
||| incremental cache + lld everywhere (never mold).
public export
linkExeArgs : DriverOptions -> List String -> String -> List String
linkExeArgs opts progInputs builtInput =
  let tc     = opts.toolchain
      tp     = opts.target
      rtLib  = tc.runtimeDir ++ (if opts.checkedRuntime then "/libidris_rt_checked.a" else "/libidris_rt.a")
      gmpArg = maybe [] (\g => if g == "" then [] else [g]) tc.gmpArchive
      ltoLvl = if opts.optimize then "3" else "0"
      ltoArg = if opts.enableLto
                 then [ "-flto=thin"
                      , "-O" ++ ltoLvl
                      , "-Wl,--lto-O" ++ ltoLvl
                      , "-Wl,--lto-CGO" ++ ltoLvl
                      ]
                      ++ thinLtoCacheArgs tp opts.ltoCacheDir
                 else []
  in [ tc.llvmDir ++ "/clang"
     , "--target=" ++ tp.hw.triple
     , "-Wno-override-module"
     , "-fuse-ld=lld"
     , "-Wl,--threads=" ++ show (processors tc.grant)
     ]
     ++ ltoArg
     ++ tp.mitigationFlags
     ++ [cpuFlagsForTarget tp]
     ++ progInputs
     ++ [builtInput]
     ++ map (.archive) opts.imports
     ++ maybe [] pure (runtimeImport opts)
     ++ [rtLib]
     ++ gmpArg
     ++ executableLayoutArgs tp
     ++ ["-o", opts.outputPath]

-- 6. Stack-Report Sidecar Codecs & Unboxed 128-Bit Cache Fingerprinting

public export
record EmittedShard where
  constructor MkEmittedShard
  shardIdx : Nat
  fnNames  : List String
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

||| Serialize a `StackReport` with explicit start/end framing so a concurrent
||| partial write can never be misread as valid cached metadata.
public export
formatStackSidecar : StackReport -> String
formatStackSidecar r =
  "v2 " ++ show r.maxFrameBytes ++ " " ++ show r.maxStackBytes ++ " end\n"

public export
parseStackSidecar : String -> Maybe StackReport
parseStackSidecar txt =
  case words (trim txt) of
    ["v2", mfStr, msStr, "end"] => MkStackReport <$> parseDecNat mfStr <*> parseDecNat msStr
    _ => Nothing

||| Serialize per-CGU function frame sizes with explicit `v1`/`end` framing.
public export
formatFrameMapSidecar : List (String, Nat) -> String
formatFrameMapSidecar entries =
  unlines ("v1" :: map (\(nm, sz) => nm ++ " " ++ show sz) entries ++ ["end"])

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
      in if t == "end" then Just acc
         else case words t of
           [nm, szStr] => case parseDecNat szStr of
                            Just sz => go rs (insertMaxStr nm sz acc)
                            Nothing => Nothing
           _ => Nothing

mergeAbsentFrames : StrMap Nat -> StrMap Nat -> StrMap Nat
mergeAbsentFrames fresh cached =
  foldl (\acc, (k, v) =>
           case smLookup k acc of
             Just _  => acc
             Nothing => smInsert k v acc)
        fresh (smEntries cached)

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

export covering
verifyRustPackage : String -> IO (Either String String)
verifyRustPackage dir = runStep "Rust package verification" ["rust2idris", "verify", "--out", dir]

record CguWork where
  constructor MkCguWork
  shardIdx  : Nat
  fnNames   : List String
  rawLl     : String
  activeOut : String
  warnLog   : String
  roLog     : String

mkCguWork : String -> EmittedShard -> CguWork
mkCguWork baseTmp sh =
  let pfx = baseTmp ++ ".cgu" ++ show sh.shardIdx
  in MkCguWork sh.shardIdx sh.fnNames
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
            h0 = mixStr128 (mixStr128 initHash128 "native-stack-v2") tp.hw.triple
            h1 = mixStr128 h0 tp.hw.cpuOrArch
            h2 = mixStr128 h1 tp.features
            h3 = mixWord128 h2 ((if opts.optimize then 1 else 0)
                              + (if opts.checkedRuntime then 2 else 0)
                              + (if tp.isDarwin then 4 else 0))
            base = mixWord128 h3 (cast tp.redZoneBytes)
            seed = if isNil opts.imports then base else
                     mixWord128 (mixWord128 base (cast opts.reactor.depth)) (cast opts.reactor.largest)
            inputs = map (.archive) opts.imports ++ maybe [] pure (runtimeImport opts)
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

covering
loadStackSidecar : String -> String -> IO (Maybe StackReport)
loadStackSidecar cacheDir wholeHex = do
  let path = cacheDir ++ "/idris-stack-" ++ wholeHex ++ ".txt"
  Right txt <- readFile path | Left _ => pure Nothing
  pure (parseStackSidecar txt)

-- A ThinLTO hit produces no frame diagnostics. Both links and the stack
-- reports therefore share one directory per target and imported runtime.
record LinkCache where
  constructor MkLinkCache
  directory : String
  wholeHex : String
  cguHashes : List (CguWork, String)
  report : Maybe StackReport

covering
prepareLinkCache : DriverOptions -> List CguWork -> List String -> IO (Either String (Maybe LinkCache))
prepareLinkCache opts works keys = case (opts.ltoCacheDir, keys) of
  (Nothing, []) => pure (Right Nothing)
  (Just "", []) => pure (Right Nothing)
  (Just root, seed :: key :: hashes) => do
    True <- pure (root /= "" && length works == length hashes && all valid keys)
      | False => pure (Left "invalid or incomplete codegen fingerprints")
    let dir = root ++ "/" ++ seed
    ensureDirExists dir
    cached <- loadStackSidecar dir key
    pure (Right (Just (MkLinkCache dir key (zip works hashes) cached)))
  _ => pure (Left "unexpected compiler job result")
  where
    valid : String -> Bool
    valid value = length value == 32 && all (\c => isDigit c || (c >= 'a' && c <= 'f')) (unpack value)

covering
saveStackSidecar : String -> String -> StackReport -> IO ()
saveStackSidecar cacheDir wholeHex report = do
  let path = cacheDir ++ "/idris-stack-" ++ wholeHex ++ ".txt"
  already <- exists path
  if already
    then pure ()
    else ignore (writeFile path (formatStackSidecar report))

covering
mergeCachedCguFrames : String -> List (CguWork, String) -> StrMap Nat -> IO (StrMap Nat)
mergeCachedCguFrames _ [] acc = pure acc
mergeCachedCguFrames cacheDir ((_, cguHex) :: rest) acc = do
  let path = cacheDir ++ "/idris-cgu-" ++ cguHex ++ ".txt"
  Right txt <- readFile path | Left _ => mergeCachedCguFrames cacheDir rest acc
  let acc' = case parseFrameMapSidecar txt of
               Just cached => mergeAbsentFrames acc cached
               Nothing     => acc
  mergeCachedCguFrames cacheDir rest acc'

buildLeafShardOwnerMap : List CguWork -> StrMap Nat
buildLeafShardOwnerMap ws =
  foldl (\m, w =>
           if w.shardIdx == 0 then m
           else foldl (\m', nm => smInsert nm w.shardIdx m') m w.fnNames)
        smEmpty ws

covering
saveCguFrameSidecars : String -> List (CguWork, String) -> StrMap Nat -> IO ()
saveCguFrameSidecars cacheDir pairs freshFrames =
  let entries = smEntries freshFrames
  in if isNil entries then pure ()
     else
       let leafOwner = buildLeafShardOwnerMap (map Builtin.fst pairs)
       in go leafOwner entries pairs
  where
    shardEntriesFor : StrMap Nat -> Nat -> List (String, Nat) -> List (String, Nat)
    shardEntriesFor leafOwner sid es =
      filter (\(nm, _) => fromMaybe 0 (smLookup nm leafOwner) == sid) es

    covering
    go : StrMap Nat -> List (String, Nat) -> List (CguWork, String) -> IO ()
    go _ _ [] = pure ()
    go leafOwner es ((w, cguHex) :: rest) = do
      let mine = shardEntriesFor leafOwner w.shardIdx es
      if isNil mine
        then go leafOwner es rest
        else do
          let path = cacheDir ++ "/idris-cgu-" ++ cguHex ++ ".txt"
          already <- exists path
          if already
            then pure ()
            else ignore (writeFile path (formatFrameMapSidecar mine))
          go leafOwner es rest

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

    chargePackage : RustStack -> RustPackage -> RustStack
    chargePackage acc pkg =
      foldl (\st, leaf => charge st (leaf.symbol, leaf.frameBytes)) (foldl charge acc pkg.helpers) pkg.leaves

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
                 "-mtriple=" ++ tp.hw.triple, "-mcpu=" ++ tp.hw.cpuOrArch,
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
compileShards plan shards opts baseTmp = do
  let tc       = opts.toolchain
      tp       = opts.target
      outPath  = if opts.outputPath == ""
                   then case opts.emit of
                          EmitObj  => "a.o"
                          EmitAsm  => "a.s"
                          EmitLlvm => "a.ll"
                          EmitExe  => if tp.arch == ArchWasm64 then "a.wasm" else "a.out"
                          _        => "a.out"
                   else opts.outputPath
      progName = if opts.programName == "" then basenameOf outPath else opts.programName
  case (tp.arch, opts.emit, shards) of
    (ArchWasm64, EmitLlvm, [sh]) => runSingleArtifactPipeline plan sh.llvmIr opts outPath baseTmp
    (ArchWasm64, _, [sh]) => compileWasm plan sh.llvmIr opts outPath baseTmp
    (ArchWasm64, _, _) => pure (Left "wasm64 expects one library module")
    (_, EmitExe, _ :: _) => do
      let workPairs   = map (\sh => (mkCguWork baseTmp sh, sh.llvmIr)) shards
          works       = map Builtin.fst workPairs
          builtLl     = baseTmp ++ ".built.ll"
          builtObj    = baseTmp ++ ".built.o"
          builtErr    = baseTmp ++ ".built.err.log"
      Right () <- writeAllShards workPairs
        | Left err => pure (Left err)
      let opts'   = { outputPath := outPath, programName := progName } opts
          cguOuts = map (.activeOut) works
      if opts.enableLto
        then do
          -- Start with target call slots and imported frame contracts. LLVM
          -- supplies local frame sizes when the native objects are written.
          let staticReport = nativeStack opts plan smEmpty
              staticPlan   = builtStackPlan tp staticReport.maxStackBytes staticReport.maxFrameBytes
              initBuiltIr  = emitProgramBuiltIR tp progName staticReport.maxStackBytes staticReport.maxFrameBytes
          Right () <- writeFile builtLl initBuiltIr
            | Left err => pure (Left ("cannot write " ++ builtLl ++ ": " ++ show err))
          let builtJob = MkParallelJob "built.o" builtErr Nothing
                           (Invoke (optThinBcArgs tc tp builtLl builtObj) Together) []
              jobs     = map (buildCguJob opts') works ++ [builtJob]
          Right keys <- runParallelJobs opts' jobs
            | Left err => pure (Left err)
          -- Optional bounded incremental ThinLTO cache + stack-report sidecar.
          Right cache <- prepareLinkCache opts' works keys | Left err => pure (Left err)
          let linkOpts = { ltoCacheDir := map (.directory) cache } opts'
              link = linkExeArgs linkOpts cguOuts builtObj
              cached = cache >>= (.report)
          -- If a cached stack report already knows a larger stack/frame bound
          -- than the initial floor, update `built.o` before the single link.
          let preReport = fromMaybe staticReport cached
              prePlan   = builtStackPlan tp preReport.maxStackBytes preReport.maxFrameBytes
          preBuiltRes <-
            if prePlan /= staticPlan
              then do
                let preBuiltIr = emitProgramBuiltIR tp progName preReport.maxStackBytes preReport.maxFrameBytes
                Right () <- writeFile builtLl preBuiltIr
                  | Left err => pure (Left ("cannot write " ++ builtLl ++ ": " ++ show err))
                runStep "opt(built.o)" (optThinBcArgs tc tp builtLl builtObj)
              else pure (Right "")
          Right _ <- pure preBuiltRes
            | Left err => pure (Left err)
          -- Single-pass parallel ThinLTO link; `lld` emits exact post-ThinLTO
          -- `warn-stack-size` diagnostics straight to stderr for every compiled CGU.
          Right linkOut <- runStep "clang(thinlto+lld)" link
            | Left err => pure (Left err)
          finalReport <- case cached of
            Just cachedRep => pure cachedRep
            _ => do
              let freshFrames = parseWarnStackSizes linkOut
              mergedFrames <- case cache of
                Just c => mergeCachedCguFrames c.directory c.cguHashes freshFrames
                _ => pure freshFrames
              let rep = nativeStack opts plan mergedFrames
              case cache of
                Just c => do
                  saveStackSidecar c.directory c.wholeHex rep
                  saveCguFrameSidecars c.directory c.cguHashes freshFrames
                _ => pure ()
              pure rep
          let finalPlan = builtStackPlan tp finalReport.maxStackBytes finalReport.maxFrameBytes
          relinkRes <-
            if finalPlan /= prePlan
              then do
                let finalBuiltIr = emitProgramBuiltIR tp progName finalReport.maxStackBytes finalReport.maxFrameBytes
                Right () <- writeFile builtLl finalBuiltIr
                  | Left err => pure (Left ("cannot write " ++ builtLl ++ ": " ++ show err))
                Right _ <- runStep "opt(built.o)" (optThinBcArgs tc tp builtLl builtObj)
                  | Left err => pure (Left err)
                -- Re-link hits 100% of CGU entries in `lld`'s ThinLTO cache.
                runStep "clang(thinlto+lld)" link
              else pure (Right "")
          pure (MkDriverResult outPath finalReport <$ relinkRes)
        else do
          let jobs = map (buildCguJob opts') works
          Right [] <- runParallelJobs opts' jobs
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
          linkRes <- runStep "clang(lld)" (linkExeArgs opts' cguOuts builtObj)
          pure (MkDriverResult outPath report <$ linkRes)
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
taggedExecutable plan shards opts tmp = do
  let dest = if opts.outputPath == "" then "a.out" else opts.outputPath
      name = if opts.programName == "" then basenameOf dest else opts.programName
      image = tmp ++ ".image"
      plist = tmp ++ ".plist"
      staged = { outputPath := image, programName := name } opts
  Left _ <- openDir dest
    | Right dir => do closeDir dir
                      pure (Left ("output is a directory: " ++ dest))
  Right result <- compileShards plan shards staged tmp | Left err => pure (Left err)
  Right () <- writeFile plist taggedEntitlements | Left err => pure (Left (show err))
  Right _ <- runStep "sign tagged executable" ["/usr/bin/codesign", "--force", "--sign", "-",
                 "--timestamp=none", "--options", "runtime", "--entitlements", plist, image]
    | Left err => pure (Left err)
  Right _ <- runStep "verify tagged executable" ["/usr/bin/codesign", "--verify", "--strict", image]
    | Left err => pure (Left err)
  Right _ <- runStep "publish tagged executable" ["/bin/mv", "-f", "--", image, dest]
    | Left err => pure (Left err)
  pure (Right ({ outputPath := dest } result))

-- Intermediate files belong to this invocation. Names beside the requested
-- output can already belong to the caller, even on a failed compilation.
public export
covering
runLlvmPipeline : (mod : UIRModule) -> ShardPlan mod lays -> (Ty -> Ty -> Bool) ->
                  List EmittedShard -> DriverOptions -> IO (Either String DriverResult)
runLlvmPipeline mod jobs sameResult shards opts = do
  Right plan <- pure (planStack opts.target opts.checkedRuntime mod jobs sameResult) | Left err => pure (Left err)
  Right path <- runStep "compiler working directory" ["mktemp", "-d"]
    | _ => pure (Left "cannot create compiler working directory")
  let dir = trim path
  let tmp = dir ++ "/module"
  result <- if opts.emit == EmitExe && taggedMac opts.target.targetId
               then taggedExecutable plan shards opts tmp
               else compileShards plan shards opts tmp
  unless opts.keepTemps $ do
    Right files <- listDir dir
      | Left _ => pure ()
    traverse_ (\f => ignore (removeFile (dir ++ "/" ++ f))) files
    removeDir dir
  pure result
