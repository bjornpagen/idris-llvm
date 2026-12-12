-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris native LLVM 24 pipeline driver, hardware target descriptors,
||| CLI schema, compile-time acyclic stack-depth verification, and parallel
||| sharded CGU + ThinLTO + lld linking across all four first-class targets.
module UOp.Emit.Driver

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import Linear.ST
import System
import System.Escape
import System.File
import System.Info
import UOp.Arena
import UOp.Bits
import UOp.Emit.LLVM.Shard
import UOp.Op
import UOp.Pass.FrameTransform
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

-- 1. Hardware Target Profiles (single source of truth across LLVM, Metal, PTX, TPU)

public export
data CpuArch = ArchArm64 | ArchX86_64 | ArchMetal | ArchPTX | ArchTPU

public export
Eq CpuArch where
  ArchArm64  == ArchArm64  = True
  ArchX86_64 == ArchX86_64 = True
  ArchMetal  == ArchMetal  = True
  ArchPTX    == ArchPTX    = True
  ArchTPU    == ArchTPU    = True
  _          == _          = False

public export
data TargetId
  = TgtHost
  | TgtAppleM1
  | TgtAppleM2
  | TgtAppleM3
  | TgtAppleM4
  | TgtAppleM5
  | TgtAppleM6
  | TgtAppleIPad
  | TgtAppleIPhone18Pro
  | TgtArm64Linux4K
  | TgtArm64Linux16K
  | TgtZen3
  | TgtZen4
  | TgtZen5
  | TgtMetalM1
  | TgtMetalM2
  | TgtMetalM3
  | TgtMetalM4
  | TgtMetalM5
  | TgtMetalM6
  | TgtPtxSm86
  | TgtPtxSm100a
  | TgtPtxSm120a
  | TgtTpuV6e
  | TgtTpuV7

public export
targetIdCode : TargetId -> Nat
targetIdCode TgtHost             = 0
targetIdCode TgtAppleM1          = 1
targetIdCode TgtAppleM2          = 2
targetIdCode TgtAppleM3          = 3
targetIdCode TgtAppleM4          = 4
targetIdCode TgtAppleM5          = 5
targetIdCode TgtAppleM6          = 6
targetIdCode TgtAppleIPad        = 7
targetIdCode TgtAppleIPhone18Pro = 8
targetIdCode TgtArm64Linux4K     = 9
targetIdCode TgtArm64Linux16K    = 10
targetIdCode TgtZen3             = 11
targetIdCode TgtZen4             = 12
targetIdCode TgtZen5             = 13
targetIdCode TgtMetalM1          = 14
targetIdCode TgtMetalM2          = 15
targetIdCode TgtMetalM3          = 16
targetIdCode TgtMetalM4          = 17
targetIdCode TgtMetalM5          = 18
targetIdCode TgtMetalM6          = 19
targetIdCode TgtPtxSm86          = 20
targetIdCode TgtPtxSm100a        = 21
targetIdCode TgtPtxSm120a        = 22
targetIdCode TgtTpuV6e           = 23
targetIdCode TgtTpuV7            = 24

public export
Eq TargetId where
  a == b = targetIdCode a == targetIdCode b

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

mkAppleMacProfile : TargetId -> String -> String -> Nat -> Nat -> String -> TargetProfile
mkAppleMacProfile tid nm cpu vecBits mmaDim feats = MkTargetProfile
  tid ArchArm64
  (MkHwTarget nm BackendLLVM "arm64-apple-macosx14.0" cpu
    16384 128 vecBits 1 0 mmaDim mmaDim mmaDim True False True True False)
  feats darwinArm64DataLayout 128 True False arm64Mitigations

mkAppleIosProfile : TargetId -> String -> String -> Nat -> Nat -> String -> TargetProfile
mkAppleIosProfile tid nm cpu vecBits mmaDim feats = MkTargetProfile
  tid ArchArm64
  (MkHwTarget nm BackendLLVM "arm64-apple-ios" cpu
    16384 128 vecBits 1 0 mmaDim mmaDim mmaDim True False True True False)
  feats darwinArm64DataLayout 128 True False arm64Mitigations

mkMetalProfile : TargetId -> String -> String -> Nat -> TargetProfile
mkMetalProfile tid nm mslVer shMem = MkTargetProfile
  tid ArchMetal
  (MkHwTarget nm BackendMetal "air64-apple-macos" mslVer
    16384 128 1024 32 shMem 8 8 8 False False True True False)
  "" darwinArm64DataLayout 0 True False []

public export
profileAppleHost : TargetProfile
profileAppleHost =
  mkAppleMacProfile TgtHost "apple-host" "apple-m1" 128 0 (appleBaseFeats ++ ",-ssbs")

public export
profileAppleM1 : TargetProfile
profileAppleM1 = mkAppleMacProfile TgtAppleM1 "apple-m1" "apple-m1" 128 0 appleBaseFeats

public export
profileAppleM2 : TargetProfile
profileAppleM2 = mkAppleMacProfile TgtAppleM2 "apple-m2" "apple-m2" 128 0 (appleBaseFeats ++ ",+bf16,+i8mm")

public export
profileAppleM3 : TargetProfile
profileAppleM3 = mkAppleMacProfile TgtAppleM3 "apple-m3" "apple-m3" 128 0 (appleBaseFeats ++ ",+bf16,+i8mm")

public export
profileAppleM4 : TargetProfile
profileAppleM4 = mkAppleMacProfile TgtAppleM4 "apple-m4" "apple-m4" 512 16 appleSmeFeats

public export
profileAppleM5 : TargetProfile
profileAppleM5 = mkAppleMacProfile TgtAppleM5 "apple-m5" "apple-m5" 512 16 appleSmeFeats

public export
profileAppleM6 : TargetProfile
profileAppleM6 = mkAppleMacProfile TgtAppleM6 "apple-m6" "apple-m6" 512 16 appleSmeFeats

public export
profileAppleIPad : TargetProfile
profileAppleIPad = mkAppleIosProfile TgtAppleIPad "apple-ipad" "apple-m4" 512 16 appleSmeFeats

public export
profileAppleIPhone18Pro : TargetProfile
profileAppleIPhone18Pro = mkAppleIosProfile TgtAppleIPhone18Pro "apple-iphone18-pro" "apple-a20" 512 16 appleSmeFeats

public export
profileZen3 : TargetProfile
profileZen3 = MkTargetProfile
  TgtZen3 ArchX86_64
  (MkHwTarget "zen3" BackendLLVM "x86_64-unknown-linux-gnu" "znver3"
    4096 64 256 1 0 0 0 0 False True True False False)
  "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,-avx512f"
  x8664LinuxDataLayout 128 False True x86LinuxMitigations

public export
profileZen4 : TargetProfile
profileZen4 = MkTargetProfile
  TgtZen4 ArchX86_64
  (MkHwTarget "zen4" BackendLLVM "x86_64-unknown-linux-gnu" "znver4"
    4096 64 512 1 0 0 0 0 False True True False False)
  "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,+avx512f,+avx512vl,+avx512bw,+avx512dq,+avx512vnni,+avx512bf16"
  x8664LinuxDataLayout 128 False False x86LinuxMitigations

public export
profileZen5 : TargetProfile
profileZen5 = MkTargetProfile
  TgtZen5 ArchX86_64
  (MkHwTarget "zen5" BackendLLVM "x86_64-unknown-linux-gnu" "znver5"
    4096 64 512 1 0 0 0 0 False True True False False)
  "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,+avx512f,+avx512vl,+avx512bw,+avx512dq,+avx512vnni,+avx512bf16,+avx512vbmi,+avx512vbmi2"
  x8664LinuxDataLayout 128 False False x86LinuxMitigations

public export
profileMetalM1 : TargetProfile
profileMetalM1 = mkMetalProfile TgtMetalM1 "metal-m1" "metal3.0" 32768

public export
profileMetalM2 : TargetProfile
profileMetalM2 = mkMetalProfile TgtMetalM2 "metal-m2" "metal3.1" 32768

public export
profileMetalM3 : TargetProfile
profileMetalM3 = mkMetalProfile TgtMetalM3 "metal-m3" "metal3.1" 32768

public export
profileMetalM4 : TargetProfile
profileMetalM4 = mkMetalProfile TgtMetalM4 "metal-m4" "metal3.2" 32768

public export
profileMetalM5 : TargetProfile
profileMetalM5 = mkMetalProfile TgtMetalM5 "metal-m5" "metal3.2" 32768

public export
profileMetalM6 : TargetProfile
profileMetalM6 = MkTargetProfile
  TgtMetalM6 ArchMetal targetMetalM6 "" darwinArm64DataLayout 0 True False []

public export
profilePtxSm86 : TargetProfile
profilePtxSm86 = MkTargetProfile
  TgtPtxSm86 ArchPTX targetPtxSm86 "+ptx80,+sm_86" nvptx64DataLayout 0 False False []

public export
profilePtxSm100a : TargetProfile
profilePtxSm100a = MkTargetProfile
  TgtPtxSm100a ArchPTX
  (MkHwTarget "ptx-sm100a" BackendPTX "nvptx64-nvidia-cuda" "sm_100a"
    4096 128 1024 32 233472 16 16 32 False False True False True)
  "+ptx86,+sm_100a" nvptx64DataLayout 0 False False []

public export
profilePtxSm120a : TargetProfile
profilePtxSm120a = MkTargetProfile
  TgtPtxSm120a ArchPTX
  (MkHwTarget "ptx-sm120a" BackendPTX "nvptx64-nvidia-cuda" "sm_120a"
    4096 128 1024 32 102400 16 16 32 False False True False True)
  "+ptx87,+sm_120a" nvptx64DataLayout 0 False False []

public export
profileTpuV6e : TargetProfile
profileTpuV6e = MkTargetProfile
  TgtTpuV6e ArchTPU
  (MkHwTarget "tpu-v6e" BackendLLVM "tpu-google-v6e" "tpu-v6e"
    4096 128 8192 128 33554432 256 256 128 False False True False True)
  "" "" 0 False False []

public export
profileTpuV7 : TargetProfile
profileTpuV7 = MkTargetProfile
  TgtTpuV7 ArchTPU
  (MkHwTarget "tpu-v7" BackendLLVM "tpu-google-v7" "tpu-v7"
    4096 128 8192 128 67108864 256 256 128 False False True False True)
  "" "" 0 False False []

public export
profileArm64Linux16K : TargetProfile
profileArm64Linux16K = MkTargetProfile
  TgtArm64Linux16K ArchArm64
  (MkHwTarget "aarch64-linux-16k" BackendLLVM "aarch64-unknown-linux-gnu" "cortex-a76"
    16384 64 128 1 0 0 0 0 False False True False False)
  "+fp-armv8,+neon,+crc,+dotprod,+lse,+rcpc"
  aarch64LinuxDataLayout 0 False False arm64Mitigations

public export
profileArm64Linux4K : TargetProfile
profileArm64Linux4K = MkTargetProfile
  TgtArm64Linux4K ArchArm64
  (MkHwTarget "aarch64-linux-4k" BackendLLVM "aarch64-unknown-linux-gnu" "generic"
    4096 64 128 1 0 0 0 0 False False True False False)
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

public export
hostTargetProfile : TargetProfile
hostTargetProfile =
  if System.Info.os == "darwin" then profileAppleHost else profileZen3

public export
resolveTargetProfile : TargetId -> TargetProfile
resolveTargetProfile TgtHost = hostTargetProfile
resolveTargetProfile tid     = targetProfileFor tid

public export
parseTargetId : String -> Maybe TargetId
parseTargetId "host"                 = Just TgtHost
parseTargetId "apple-host"           = Just TgtHost
parseTargetId "native"               = Just TgtHost
parseTargetId "arm64-apple-darwin"   = Just TgtHost
parseTargetId "aarch64-apple-darwin" = Just TgtHost
parseTargetId "apple-m1"             = Just TgtAppleM1
parseTargetId "m1"                   = Just TgtAppleM1
parseTargetId "apple-m2"             = Just TgtAppleM2
parseTargetId "m2"                   = Just TgtAppleM2
parseTargetId "apple-m3"             = Just TgtAppleM3
parseTargetId "m3"                   = Just TgtAppleM3
parseTargetId "apple-m4"             = Just TgtAppleM4
parseTargetId "m4"                   = Just TgtAppleM4
parseTargetId "apple-m5"             = Just TgtAppleM5
parseTargetId "m5"                   = Just TgtAppleM5
parseTargetId "apple-m6"             = Just TgtAppleM6
parseTargetId "m6"                   = Just TgtAppleM6
parseTargetId "apple-ipad"           = Just TgtAppleIPad
parseTargetId "ipad"                 = Just TgtAppleIPad
parseTargetId "apple-iphone18-pro"   = Just TgtAppleIPhone18Pro
parseTargetId "iphone18-pro"         = Just TgtAppleIPhone18Pro
parseTargetId "aarch64-linux-4k"     = Just TgtArm64Linux4K
parseTargetId "arm64-linux-4k"       = Just TgtArm64Linux4K
parseTargetId "aarch64-linux-16k"    = Just TgtArm64Linux16K
parseTargetId "arm64-linux-16k"      = Just TgtArm64Linux16K
parseTargetId "zen3"                 = Just TgtZen3
parseTargetId "amd-zen3"             = Just TgtZen3
parseTargetId "x86_64-linux"         = Just TgtZen3
parseTargetId "x86_64-linux-4k"      = Just TgtZen3
parseTargetId "zen4"                 = Just TgtZen4
parseTargetId "amd-zen4"             = Just TgtZen4
parseTargetId "zen5"                 = Just TgtZen5
parseTargetId "amd-zen5"             = Just TgtZen5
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
parseTargetId _                      = Nothing

public export
cpuFlagsForTarget : TargetProfile -> String
cpuFlagsForTarget tp =
  if tp.targetId == TgtHost && tp.isDarwin then "-mcpu=apple-m1+nossbs"
  else case tp.arch of
    ArchX86_64 => "-march=" ++ tp.hw.cpuOrArch
    _          => "-mcpu=" ++ tp.hw.cpuOrArch

||| Default link flags across all CPU targets: ThinLTO + lld everywhere (never mold).
public export
linkFlagsForTarget : TargetProfile -> String
linkFlagsForTarget tp =
  "--target=" ++ tp.hw.triple ++ " -flto=thin -fuse-ld=lld "
  ++ (if tp.isDarwin then "-Wl,-dead_strip -Wl,--icf=all" else "-Wl,--gc-sections -Wl,--icf=all")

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

public export
record CompileCli where
  constructor MkCompileCli
  inputPath      : String
  outputPath     : String
  targetId       : TargetId
  emit           : EmitKind
  cguPolicy      : CguPolicy
  checkedRuntime : Bool
  verifyInput    : Bool
  showStats      : Bool
  dumpLayout     : Bool
  optimize       : Bool
  enableLto      : Bool

public export
data CliAction
  = ActQuery QueryKind TargetId
  | ActCompile CompileCli

record RawCli where
  constructor MkRawCli
  query          : Maybe QueryKind
  inputPath      : Maybe String
  outputPath     : String
  targetId       : TargetId
  emit           : EmitKind
  emitExplicit   : Bool
  cguPolicy      : CguPolicy
  checkedRuntime : Bool
  verifyInput    : Bool
  showStats      : Bool
  dumpLayout     : Bool
  optimize       : Bool
  enableLto      : Bool

emptyRawCli : RawCli
emptyRawCli = MkRawCli Nothing Nothing "" TgtHost EmitExe False CguAuto False False False False True True

stripPrefixStr : String -> String -> Maybe String
stripPrefixStr pfx s =
  if isPrefixOf pfx s
    then Just (substr (length pfx) (length s) s)
    else Nothing

public export
usageText : String
usageText =
  "Usage: idris-llvm [options] <input.uir>\n\nOptions:\n"
  ++ "  --target=<host|apple-m1..m6|apple-ipad|apple-iphone18-pro|aarch64-linux-4k|aarch64-linux-16k|zen3|zen4|zen5|metal-m1..m6|ptx-sm86|ptx-sm100a|ptx-sm120a|tpu-v6e|tpu-v7>\n"
  ++ "  --emit=<exe|obj|llvm|asm|uir|metal|ptx>\n"
  ++ "  --emit-llvm, --emit-ir        Alias for --emit=llvm (single-module dump)\n"
  ++ "  --cgu=<auto|N>                Codegen unit shards (default: auto; 0=auto, 1=single)\n"
  ++ "  -o <path>                     Output file path\n"
  ++ "  --checked                     Link libidris_rt_checked.a (leak/UAF checks)\n"
  ++ "  --verify                      Run UOp verifier on input UIRM module\n"
  ++ "  --no-opt                      Disable LLVM O3 optimization\n"
  ++ "  --no-lto                      Disable ThinLTO (still links with lld)\n"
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
    finish : RawCli -> Either String CliAction
    finish r =
      case r.query of
        Just q  => Right (ActQuery q r.targetId)
        Nothing =>
          case r.inputPath of
            Nothing  => Left "expected <file.uir> (try --help)"
            Just inp =>
              let tp = resolveTargetProfile r.targetId
                  em = if r.emitExplicit then r.emit
                       else case tp.hw.backend of
                              BackendMetal => EmitMetal
                              BackendPTX   => EmitPtx
                              BackendLLVM  => r.emit
              in Right (ActCompile (MkCompileCli inp r.outputPath r.targetId em r.cguPolicy
                                      r.checkedRuntime r.verifyInput r.showStats
                                      r.dumpLayout r.optimize r.enableLto))

    go : List String -> RawCli -> Either String CliAction
    go [] r = finish r
    go ("--help" :: _) r = Right (ActQuery QueryHelp r.targetId)
    go ("-h" :: _) r     = Right (ActQuery QueryHelp r.targetId)
    go ("--print-cpu-flags" :: rest) r     = go rest ({ query := Just QueryCpuFlags } r)
    go ("--print-target-triple" :: rest) r = go rest ({ query := Just QueryTargetTriple } r)
    go ("--print-link-flags" :: rest) r    = go rest ({ query := Just QueryLinkFlags } r)
    go ("--checked" :: rest) r             = go rest ({ checkedRuntime := True } r)
    go ("--verify" :: rest) r              = go rest ({ verifyInput := True } r)
    go ("--stats" :: rest) r               = go rest ({ showStats := True } r)
    go ("--dump-layout" :: rest) r         = go rest ({ dumpLayout := True } r)
    go ("--no-opt" :: rest) r              = go rest ({ optimize := False } r)
    go ("--no-lto" :: rest) r              = go rest ({ enableLto := False } r)
    go ("--emit-llvm" :: rest) r           = go rest ({ emit := EmitLlvm, emitExplicit := True } r)
    go ("-emit-llvm" :: rest) r            = go rest ({ emit := EmitLlvm, emitExplicit := True } r)
    go ("--emit-ir" :: rest) r             = go rest ({ emit := EmitLlvm, emitExplicit := True } r)
    go ("--cgu" :: c :: rest) r            = case parseCguPolicy c of
                                               Right pol => go rest ({ cguPolicy := pol } r)
                                               Left err  => Left err
    go ("--cgu" :: []) _                   = Left "missing argument after --cgu"
    go ("--target" :: t :: rest) r         = case parseTargetId t of
                                               Just tid => go rest ({ targetId := tid } r)
                                               Nothing  => Left ("unknown target: " ++ t)
    go ("--target" :: []) _                = Left "missing argument after --target"
    go ("--emit" :: e :: rest) r           = case parseEmitKind e of
                                               Just ek => go rest ({ emit := ek, emitExplicit := True } r)
                                               Nothing => Left ("unknown emit kind: " ++ e)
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
            Just e =>
              case parseEmitKind e of
                Just ek => go rest ({ emit := ek, emitExplicit := True } r)
                Nothing => Left ("unknown emit kind: " ++ e)
            Nothing =>
              case stripPrefixStr "--cgu=" arg of
                Just c =>
                  case parseCguPolicy c of
                    Right pol => go rest ({ cguPolicy := pol } r)
                    Left err  => Left err
                Nothing =>
                  if isPrefixOf "-" arg then Left ("unknown option: " ++ arg)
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
  maxFrameBytes   : Nat
  maxStackBytes   : Nat
  hasNonTailCycle : Bool

public export
Eq StackReport where
  a == b = a.maxFrameBytes == b.maxFrameBytes
        && a.maxStackBytes == b.maxStackBytes
        && a.hasNonTailCycle == b.hasNonTailCycle

public export
Show StackReport where
  show r = "maxFrame=" ++ show r.maxFrameBytes ++ "B maxStack=" ++ show r.maxStackBytes
        ++ "B nonTailCycle=" ++ show r.hasNonTailCycle

public export
moduleHasFrameStackCycle : UIRModule -> Bool
moduleHasFrameStackCycle mod =
  any (\fg => any (\nd => hasFlag nd.flags nfFrameStack) fg.nodes) mod.fns

||| Compute exact compile-time maximum native stack depth in flat O(V + E)
||| `Linear.ST`: Kahn topological peeling detects any non-tail cycle, and
||| acyclic call graphs relax exact per-function stack frame depths.
public export
computeMaxStackBytes : UIRModule -> StrMap Nat -> Nat -> StackReport
computeMaxStackBytes mod frames redZoneBytes =
  let maxFrame = foldl (\mx, (_, sz) => maxOf mx sz) 0 (smEntries frames)
      nFns     = length mod.fns
  in if nFns == 0
       then MkStackReport maxFrame redZoneBytes (moduleHasFrameStackCycle mod)
       else runST (\s => do
         retArr   <- newSTArray {s} nFns TUnit
         edgeArr  <- newSTArray {s} nFns (the (List (Nat, Bool)) [])
         inDeg    <- newSTArray {s} nFns (the Nat 0)
         nameIdxR <- newSTRef (the (StrMap Nat) smEmpty)
         idxR     <- newSTRef (the Nat 0)
         _ <- forEachST mod.fns (\fg => do
           i <- readSTRef idxR
           _ <- writeSTRef idxR (S i)
           _ <- writeSTArrayNat retArr i fg.retTy
           modifySTRef nameIdxR (smInsert fg.fnName i))
         nameIdx <- readSTRef nameIdxR
         _ <- writeSTRef idxR 0
         _ <- forEachST mod.fns (\fg => do
           i <- readSTRef idxR
           _ <- writeSTRef idxR (S i)
           eVec <- newSTVec {s} 8
           _ <- forEachST fg.nodes (\nd =>
             case (nd.op, nd.arg) of
               (OpCall, ArgCall idx nm) =>
                 let mTgt = smLookup nm nameIdx <|> Just idx
                 in whenJustST mTgt (\ci =>
                      whenST (ci < nFns) $ do
                        _ <- pushSTVec eVec (ci, False)
                        modifySTArrayNat inDeg ci S)
               (OpTailCall, ArgCall idx nm) =>
                 let mTgt = smLookup nm nameIdx <|> Just idx
                 in whenJustST mTgt (\ci =>
                      whenST (ci < nFns) $ do
                        mRet <- readSTArrayNat retArr ci
                        let isMt = hasFlag nd.flags nfMustTail && mRet == Just fg.retTy
                        _ <- pushSTVec eVec (ci, isMt)
                        unlessST isMt (modifySTArrayNat inDeg ci S))
               _ => pure ())
           es <- toListSTVec eVec
           writeSTArrayNat edgeArr i es)
         -- O(V + E) Kahn's topological peeling over non-musttail call edges.
         q <- newSTVec {s} nFns
         _ <- forRangeST 0 nFns (\u => do
           d <- fromMaybe 0 <$> readSTArrayNat inDeg u
           whenST (d == 0) (do _ <- pushSTVec q u; pure ()))
         qHead   <- newSTRef (the Nat 0)
         peeledR <- newSTRef (the Nat 0)
         _ <- whileFuelST nFns (do
           hi <- readSTRef qHead
           ql <- lenSTVec q
           ifST (hi < ql)
             (do _ <- writeSTRef qHead (S hi)
                 _ <- modifySTRef peeledR S
                 mu <- readSTVec q hi
                 _ <- whenJustST mu (\u => do
                   es <- fromMaybe [] <$> readSTArrayNat edgeArr u
                   forEachST es (\(v, isMt) =>
                     unlessST isMt $ do
                       d <- fromMaybe 0 <$> readSTArrayNat inDeg v
                       whenST (d > 0) $ do
                         let d1 = pred d
                         _ <- writeSTArrayNat inDeg v d1
                         whenST (d1 == 0) (do _ <- pushSTVec q v; pure ())))
                 pure True)
             (pure False))
         peeled <- readSTRef peeledR
         let hasCycle = moduleHasFrameStackCycle mod || peeled < nFns
         ifST hasCycle
           (pure (MkStackReport maxFrame (8 * 1024 * 1024) True))
           (do selfArr <- newSTArray {s} nFns (the Nat 0)
               depArr  <- newSTArray {s} nFns (the Nat 0)
               _ <- writeSTRef idxR 0
               _ <- forEachST mod.fns (\fg => do
                 i <- readSTRef idxR
                 _ <- writeSTRef idxR (S i)
                 let sz = fromMaybe 0 (smLookup fg.fnName frames)
                 _ <- writeSTArrayNat selfArr i sz
                 writeSTArrayNat depArr i sz)
               _ <- whileFuelST nFns (do
                 chgRef <- newSTRef False
                 _ <- forRangeST 0 nFns (\i => do
                   sf    <- fromMaybe 0 <$> readSTArrayNat selfArr i
                   curD  <- fromMaybe 0 <$> readSTArrayNat depArr i
                   es    <- fromMaybe [] <$> readSTArrayNat edgeArr i
                   bestR <- newSTRef curD
                   _ <- forEachST es (\(callee, isMt) => do
                     cd <- fromMaybe 0 <$> readSTArrayNat depArr callee
                     let cand = if isMt then cd else sf + cd
                     b <- readSTRef bestR
                     whenST (cand > b) (writeSTRef bestR cand))
                   best <- readSTRef bestR
                   whenST (best > curD) $ do
                     _ <- writeSTArrayNat depArr i best
                     writeSTRef chgRef True)
                 readSTRef chgRef)
               maxDep <- foldRangeST 0 nFns (the Nat 0) (\mx, i => do
                 d <- fromMaybe 0 <$> readSTArrayNat depArr i
                 pure (maxOf mx d))
               pure (MkStackReport maxFrame (maxDep + redZoneBytes) False)))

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

||| Canonical LLVM 24 IR for `idris_rt_program_built` carrying the compile-time
||| stack bound, guard frame margin, signal stack margin, and program name.
public export
emitProgramBuiltIR : TargetProfile -> String -> Nat -> Nat -> String
emitProgramBuiltIR tp rawName maxStackBytes maxFrameBytes =
  let progName   = if rawName == "" then "a.out" else rawName
      nameLen    = length (unpack progName)
      stackBytes = maxOf (maxStackBytes + tp.redZoneBytes + 65536) 65536
      frameBytes = maxOf maxFrameBytes 4096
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

-- 5. Pure Toolchain Command Builders (opt, llvm-link, llc, clang, lld, llvm-readobj)

public export
record ToolchainPaths where
  constructor MkToolchainPaths
  optBin                : String
  llcBin                : String
  llvmLinkBin           : String
  clangBin              : String
  llvmReadobjBin        : String
  llvmObjdumpBin        : String
  runtimeArchive        : String
  runtimeCheckedArchive : String
  runtimePostO3Bc       : Maybe String
  gmpArchive            : Maybe String

public export
defaultToolchainPaths : String -> ToolchainPaths
defaultToolchainPaths root =
  let bin = root ++ "/.toolchain/llvm/bin"
      rt  = root ++ "/build/dev/runtime"
  in MkToolchainPaths
       (bin ++ "/opt")
       (bin ++ "/llc")
       (bin ++ "/llvm-link")
       (bin ++ "/clang")
       (bin ++ "/llvm-readobj")
       (bin ++ "/llvm-objdump")
       (rt  ++ "/libidris_rt.a")
       (rt  ++ "/libidris_rt_checked.a")
       Nothing
       (Just (root ++ "/.toolchain/sysroot/usr/lib/libgmp.a"))

public export
record DriverOptions where
  constructor MkDriverOptions
  target         : TargetProfile
  emit           : EmitKind
  optimize       : Bool
  checkedRuntime : Bool
  enableLto      : Bool
  programName    : String
  outputPath     : String
  toolchain      : ToolchainPaths
  keepTemps      : Bool

targetAttrArg : TargetProfile -> List String
targetAttrArg tp = if tp.features == "" then [] else ["-mattr=" ++ tp.features]

||| Stage 1 (raw `opt`): `opt -O3` (or `-passes=verify` under `--no-opt`).
public export
optO3Args : ToolchainPaths -> TargetProfile -> Bool -> Bool -> String -> String -> List String
optO3Args tc tp optimize emitText inPath outPath =
  [ tc.optBin
  , if optimize then "-passes=default<O3>" else "-passes=verify"
  , "-mtriple=" ++ tp.hw.triple
  , "-mcpu=" ++ tp.hw.cpuOrArch
  ]
  ++ targetAttrArg tp
  ++ (if emitText then ["-S"] else [])
  ++ [inPath, "-o", outPath]

||| Stage 1 (per-CGU ThinLTO pre-link): `clang -flto=thin -c` with target CPU,
||| PIE, mitigations, and ThinLTO summary bitcode emission.
public export
compileThinCguArgs : ToolchainPaths -> TargetProfile -> Bool -> String -> String -> List String
compileThinCguArgs tc tp optimize inLl outBc =
  [ tc.clangBin
  , "--target=" ++ tp.hw.triple
  , "-Wno-override-module"
  , "-c"
  , "-fPIE"
  , "-flto=thin"
  , cpuFlagsForTarget tp
  , if optimize then "-O3" else "-O0"
  ]
  ++ tp.mitigationFlags
  ++ (if tp.isDarwin then [] else ["-ffunction-sections", "-fdata-sections"])
  ++ [inLl, "-o", outBc]

||| Stage 2a: Link post-O3 runtime allocator bitcode via `llvm-link`
||| (internalizing linked-in runtime definitions when sharded across CGUs).
public export
llvmLinkArgs : ToolchainPaths -> Bool -> String -> String -> String -> List String
llvmLinkArgs tc internalizeRt progBc rtAllocBc outBc =
  [tc.llvmLinkBin, progBc]
  ++ (if internalizeRt then ["-internalize"] else [])
  ++ [rtAllocBc, "-o", outBc]

||| Stage 2b: Force-inline linked runtime allocator fast paths post-O3 via `opt`.
public export
postO3InlineArgs : ToolchainPaths -> TargetProfile -> Bool -> Bool -> String -> String -> List String
postO3InlineArgs tc tp emitText emitThinBc inBc outPath =
  [ tc.optBin
  , "-passes=always-inline,instcombine,simplifycfg,gvn,dce"
  , "-mtriple=" ++ tp.hw.triple
  , "-mcpu=" ++ tp.hw.cpuOrArch
  ]
  ++ targetAttrArg tp
  ++ (if emitText then ["-S"] else if emitThinBc then ["--thinlto-bc"] else [])
  ++ [inBc, "-o", outPath]

||| Stage 3a: Emit target assembly with `llc`.
public export
emitAsmArgs : ToolchainPaths -> TargetProfile -> Bool -> String -> String -> List String
emitAsmArgs tc tp optimize inBc outAsm =
  [ tc.llcBin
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
  [ tc.clangBin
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

||| Stage 3c: Backend-only stack-frame sizing over already-optimized ThinLTO bitcode
||| (`-filetype=null` on Darwin where Mach-O has no `.stack_sizes`; `-filetype=obj
||| --stack-size-section` on ELF so both `warn-stack-size` and `.stack_sizes` run).
public export
llcStackCheckArgs : ToolchainPaths -> TargetProfile -> Bool -> String -> Maybe String -> List String
llcStackCheckArgs tc tp optimize inBc mOutObj =
  [ tc.llcBin
  , case mOutObj of Just _ => "-filetype=obj"; Nothing => "-filetype=null"
  , "-mtriple=" ++ tp.hw.triple
  , "-mcpu=" ++ tp.hw.cpuOrArch
  , "-relocation-model=pic"
  , if optimize then "-O3" else "-O0"
  ]
  ++ targetAttrArg tp
  ++ (case mOutObj of
        Just obj => ["--stack-size-section", inBc, "-o", obj]
        Nothing  => [inBc])

||| Stage 4: Read `.stack_sizes` section via `llvm-readobj --stack-sizes`.
public export
readStackSizesArgs : ToolchainPaths -> String -> List String
readStackSizesArgs tc objPath =
  [tc.llvmReadobjBin, "--stack-sizes", objPath]

||| Stage 5: Link executable with parallel ThinLTO + lld by default everywhere (never mold).
public export
linkExeArgs : DriverOptions -> List String -> String -> List String
linkExeArgs opts progInputs builtInput =
  let tc     = opts.toolchain
      tp     = opts.target
      rtLib  = if opts.checkedRuntime then tc.runtimeCheckedArchive else tc.runtimeArchive
      gmpArg = maybe [] (\g => if g == "" then [] else [g]) tc.gmpArchive
      gcArgs = if tp.isDarwin then ["-Wl,-dead_strip", "-Wl,--icf=all"]
               else ["-Wl,--gc-sections", "-Wl,--icf=all"]
      ltoArg = if opts.enableLto
                 then ["-flto=thin", if opts.optimize then "-O3" else "-O0", "-Wl,--thinlto-jobs=all"]
                 else []
  in [ tc.clangBin
     , "--target=" ++ tp.hw.triple
     , "-Wno-override-module"
     , "-fuse-ld=lld"
     ]
     ++ ltoArg
     ++ tp.mitigationFlags
     ++ [cpuFlagsForTarget tp]
     ++ progInputs
     ++ [builtInput, rtLib]
     ++ gmpArg
     ++ gcArgs
     ++ ["-o", opts.outputPath]

-- 6. IO Pipeline Execution (cleanly isolated at boundary)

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

covering
runCmdCaptured : List String -> IO (String, Int)
runCmdCaptured args = System.run (escapeCmd args ++ " 2>&1")

covering
runStep : String -> List String -> IO (Either String String)
runStep label args = do
  (out, rc) <- runCmdCaptured args
  if rc == 0
    then pure (Right out)
    else pure (Left (label ++ " failed (exit " ++ show rc ++ "): " ++ trim out))

removeQuiet : String -> IO ()
removeQuiet p = ignore (removeFile p)

covering
cleanupFiles : Bool -> List String -> IO ()
cleanupFiles True  _  = pure ()
cleanupFiles False ps = traverse_ removeQuiet ps

record CguWork where
  constructor MkCguWork
  shardIdx  : Nat
  rawLl     : String
  o3Bc      : String
  linkedBc  : String
  postBc    : String
  activeOut : String
  stkObj    : String
  warnLog   : String
  roLog     : String
  errLog    : String
  rcFile    : String

mkCguWork : String -> Bool -> Nat -> CguWork
mkCguWork baseTmp enableLto sid =
  let pfx = baseTmp ++ ".cgu" ++ show sid
  in MkCguWork sid
       (pfx ++ ".ll")
       (pfx ++ ".o3.bc")
       (pfx ++ ".linked.bc")
       (pfx ++ ".post.bc")
       (pfx ++ (if enableLto then ".bc" else ".o"))
       (pfx ++ ".stk.o")
       (pfx ++ ".warn.log")
       (pfx ++ ".ro.log")
       (pfx ++ ".err.log")
       (pfx ++ ".rc")

cguTempPaths : CguWork -> List String
cguTempPaths w =
  [w.rawLl, w.o3Bc, w.linkedBc, w.postBc, w.activeOut, w.stkObj, w.warnLog, w.roLog, w.errLog, w.rcFile]

buildCguShellCmd : DriverOptions -> Bool -> Maybe String -> CguWork -> String
buildCguShellCmd opts isMulti mPostO3Rt w =
  let tc = opts.toolchain
      tp = opts.target
  in if opts.enableLto
       then
         let compileCmd =
               case mPostO3Rt of
                 Just rtBc =>
                   escapeCmd (optO3Args tc tp True False w.rawLl w.o3Bc)
                   ++ " && " ++ escapeCmd (llvmLinkArgs tc isMulti w.o3Bc rtBc w.linkedBc)
                   ++ " && " ++ escapeCmd (postO3InlineArgs tc tp False True w.linkedBc w.activeOut)
                 Nothing =>
                   escapeCmd (compileThinCguArgs tc tp opts.optimize w.rawLl w.activeOut)
             stackCmd =
               if tp.isDarwin
                 then escapeCmd (llcStackCheckArgs tc tp opts.optimize w.activeOut Nothing)
                      ++ " 2>" ++ escapeArg w.warnLog
                 else escapeCmd (llcStackCheckArgs tc tp opts.optimize w.activeOut (Just w.stkObj))
                      ++ " 2>" ++ escapeArg w.warnLog
                      ++ " && " ++ escapeCmd (readStackSizesArgs tc w.stkObj)
                      ++ " >" ++ escapeArg w.roLog
         in compileCmd ++ " && " ++ stackCmd
       else
         let objCmd =
               case mPostO3Rt of
                 Just rtBc =>
                   escapeCmd (optO3Args tc tp True False w.rawLl w.o3Bc)
                   ++ " && " ++ escapeCmd (llvmLinkArgs tc isMulti w.o3Bc rtBc w.linkedBc)
                   ++ " && " ++ escapeCmd (postO3InlineArgs tc tp False False w.linkedBc w.postBc)
                   ++ " && " ++ escapeCmd (emitObjArgs tc tp opts.optimize w.postBc w.activeOut)
                   ++ " 2>" ++ escapeArg w.warnLog
                 Nothing =>
                   escapeCmd (emitObjArgs tc tp opts.optimize w.rawLl w.activeOut)
                   ++ " 2>" ++ escapeArg w.warnLog
         in if tp.isDarwin
              then objCmd
              else objCmd ++ " && " ++ escapeCmd (readStackSizesArgs tc w.activeOut) ++ " >" ++ escapeArg w.roLog

covering
readFileOrEmpty : String -> IO String
readFileOrEmpty p = do
  Right txt <- readFile p | Left _ => pure ""
  pure txt

writeAllShards : List (CguWork, String) -> IO (Either String ())
writeAllShards [] = pure (Right ())
writeAllShards ((w, ir) :: rest) = do
  Right () <- writeFile w.rawLl ir
    | Left err => pure (Left ("cannot write temporary IR " ++ w.rawLl ++ ": " ++ show err))
  writeAllShards rest

covering
collectFailedCguErrors : List CguWork -> IO String
collectFailedCguErrors ws = go ws []
  where
    covering
    go : List CguWork -> List String -> IO String
    go [] acc = pure (joinBy "\n" (reverse acc))
    go (w :: rest) acc = do
      rcTxt <- trim <$> readFileOrEmpty w.rcFile
      let isFail = rcTxt /= "" && rcTxt /= "0"
      if isFail
        then do
          e1 <- trim <$> readFileOrEmpty w.errLog
          e2 <- trim <$> readFileOrEmpty w.warnLog
          let detail = if e1 /= "" && e2 /= "" then e1 ++ "\n" ++ e2
                       else if e1 /= "" then e1 else e2
          go rest (("cgu " ++ show w.shardIdx ++ " failed (exit " ++ rcTxt ++ "): " ++ detail) :: acc)
        else go rest acc

covering
runCguWorkers : DriverOptions -> Maybe String -> List CguWork -> IO (Either String ())
runCguWorkers _ _ [] = pure (Left "empty CGU shard list")
runCguWorkers opts mPostO3Rt [w] = do
  let jobCmd = buildCguShellCmd opts False mPostO3Rt w
  (out, rc) <- System.run ("( " ++ jobCmd ++ " ) 2>&1")
  if rc == 0
    then pure (Right ())
    else do
      wLog <- trim <$> readFileOrEmpty w.warnLog
      let msg = trim out
          detail = if msg /= "" && wLog /= "" then msg ++ "\n" ++ wLog
                   else if msg /= "" then msg else wLog
      pure (Left ("cgu 0 compile failed (exit " ++ show rc ++ "): " ++ detail))
runCguWorkers opts mPostO3Rt ws = do
  let spawnLines = map (\w =>
        "( " ++ buildCguShellCmd opts True mPostO3Rt w ++ " ) >"
        ++ escapeArg w.errLog ++ " 2>&1 & p" ++ show w.shardIdx ++ "=$!") ws
      waitLines = map (\w =>
        let p = "p" ++ show w.shardIdx
            r = "r" ++ show w.shardIdx
        in "wait \"$" ++ p ++ "\"; " ++ r ++ "=$?; printf '%d\\n' \"$" ++ r ++ "\" >"
           ++ escapeArg w.rcFile ++ "; [ \"$" ++ r ++ "\" -ne 0 ] && rc=1") ws
      script = joinBy "\n" (spawnLines ++ ["rc=0"] ++ waitLines ++ ["exit \"$rc\""])
  (shOut, rc) <- System.run (script ++ " 2>&1")
  if rc == 0
    then pure (Right ())
    else do
      details <- collectFailedCguErrors ws
      let fallback = trim shOut
      pure (Left (if details /= "" then details else "parallel CGU compile failed (exit " ++ show rc ++ "): " ++ fallback))

covering
collectCguStackFrames : Bool -> List CguWork -> StrMap Nat -> IO (StrMap Nat)
collectCguStackFrames _ [] acc = pure acc
collectCguStackFrames isDarwin (w :: rest) acc = do
  wTxt <- readFileOrEmpty w.warnLog
  let acc1 = mergeFrameSizes acc (parseWarnStackSizes wTxt)
  acc2 <- if isDarwin
            then pure acc1
            else do
              roTxt <- readFileOrEmpty w.roLog
              pure (mergeFrameSizes acc1 (parseReadobjStackSizes roTxt))
  collectCguStackFrames isDarwin rest acc2

covering
runSingleArtifactPipeline : UIRModule -> String -> DriverOptions -> String -> String -> IO (Either String DriverResult)
runSingleArtifactPipeline mod llvmIrText opts outPath baseTmp = do
  let tc       = opts.toolchain
      tp       = opts.target
      rawLl    = baseTmp ++ ".raw.ll"
      o3Bc     = baseTmp ++ ".o3.bc"
      linkedBc = baseTmp ++ ".linked.bc"
      postBc   = baseTmp ++ ".post.bc"
      temps    = [rawLl, o3Bc, linkedBc, postBc]
  if opts.emit == EmitLlvm && not opts.optimize
    then do
      Right () <- writeFile outPath llvmIrText
        | Left err => pure (Left ("cannot write " ++ outPath ++ ": " ++ show err))
      pure (Right (MkDriverResult outPath (MkStackReport 0 0 (moduleHasFrameStackCycle mod))))
    else do
      Right () <- writeFile rawLl llvmIrText
        | Left err => pure (Left ("cannot write temporary IR " ++ rawLl ++ ": " ++ show err))
      let wantTextDirectly = opts.emit == EmitLlvm && (opts.checkedRuntime || isNothing tc.runtimePostO3Bc)
      Right _ <- runStep "opt" (optO3Args tc tp opts.optimize wantTextDirectly rawLl
                                  (if wantTextDirectly then outPath else o3Bc))
        | Left err => cleanupFiles opts.keepTemps temps >> pure (Left err)
      if wantTextDirectly
        then do
          cleanupFiles opts.keepTemps temps
          pure (Right (MkDriverResult outPath (MkStackReport 0 0 (moduleHasFrameStackCycle mod))))
        else do
          bcReady <- case (opts.optimize && not opts.checkedRuntime && tp.hw.backend /= BackendPTX, tc.runtimePostO3Bc) of
            (True, Just rtBc) => do
              hasLink <- exists tc.llvmLinkBin
              hasRtBc <- exists rtBc
              if hasLink && hasRtBc
                then do
                  Right _ <- runStep "llvm-link" (llvmLinkArgs tc False o3Bc rtBc linkedBc)
                    | Left err => pure (Left err)
                  let emitTxt = opts.emit == EmitLlvm
                  Right _ <- runStep "opt(post-O3)" (postO3InlineArgs tc tp emitTxt False linkedBc
                                                       (if emitTxt then outPath else postBc))
                    | Left err => pure (Left err)
                  pure (Right (if emitTxt then outPath else postBc))
                else pure (Right o3Bc)
            _ => pure (Right o3Bc)
          Right activeBc <- pure bcReady
            | Left err => cleanupFiles opts.keepTemps temps >> pure (Left err)
          if opts.emit == EmitLlvm
            then do
              when (activeBc /= outPath) $ do
                _ <- runStep "opt(-S)" [tc.optBin, "-S", activeBc, "-o", outPath]
                pure ()
              cleanupFiles opts.keepTemps temps
              pure (Right (MkDriverResult outPath (MkStackReport 0 0 (moduleHasFrameStackCycle mod))))
            else if opts.emit == EmitAsm
              then do
                Right diagOut <- runStep "llc(asm)" (emitAsmArgs tc tp opts.optimize activeBc outPath)
                  | Left err => cleanupFiles opts.keepTemps temps >> pure (Left err)
                let report = computeMaxStackBytes mod (parseWarnStackSizes diagOut) tp.redZoneBytes
                cleanupFiles opts.keepTemps temps
                pure (Right (MkDriverResult outPath report))
              else do
                Right objDiag <- runStep "clang(obj)" (emitObjArgs tc tp opts.optimize activeBc outPath)
                  | Left err => cleanupFiles opts.keepTemps temps >> pure (Left err)
                (roOut, _) <- runCmdCaptured (readStackSizesArgs tc outPath)
                let frames = mergeFrameSizes (parseWarnStackSizes objDiag) (parseReadobjStackSizes roOut)
                    report = computeMaxStackBytes mod frames tp.redZoneBytes
                cleanupFiles opts.keepTemps temps
                pure (Right (MkDriverResult outPath report))

||| End-to-end pure-Idris native compilation pipeline:
||| Sharded `cgu_0..cgu_{K-1}.ll` -> parallel per-CGU `clang -O3 -flto=thin -c`
||| (or `opt -O3` + post-O3 `llvm-link` + `always-inline`) + parallel per-CGU
||| stack-size verification -> `clang -flto=thin -fuse-ld=lld` linking all `K`
||| ThinLTO bitcode units + `libidris_rt.a`/`libidris_rt_checked.a` + `libgmp.a`.
public export
covering
runLlvmPipeline : UIRModule -> List (Nat, String) -> DriverOptions -> IO (Either String DriverResult)
runLlvmPipeline mod shards opts = do
  let tc       = opts.toolchain
      tp       = opts.target
      outPath  = if opts.outputPath == ""
                   then case opts.emit of
                          EmitObj  => "a.o"
                          EmitAsm  => "a.s"
                          EmitLlvm => "a.ll"
                          _        => "a.out"
                   else opts.outputPath
      progName = if opts.programName == "" then basenameOf outPath else opts.programName
      baseTmp  = outPath ++ ".idr_tmp"
  case (opts.emit, shards) of
    (EmitExe, _ :: _) => do
      let workPairs = map (\(sid, ir) => (mkCguWork baseTmp opts.enableLto sid, ir)) shards
          works     = map Builtin.fst workPairs
          builtLl   = baseTmp ++ ".built.ll"
          builtObj  = baseTmp ++ ".built.o"
          allTemps  = concatMap cguTempPaths works ++ [builtLl, builtObj]
      Right () <- writeAllShards workPairs
        | Left err => cleanupFiles opts.keepTemps allTemps >> pure (Left err)
      mPostO3Rt <- case (opts.optimize && not opts.checkedRuntime && tp.hw.backend /= BackendPTX, tc.runtimePostO3Bc) of
        (True, Just rtBc) => do
          hasLink <- exists tc.llvmLinkBin
          hasRtBc <- exists rtBc
          pure (if hasLink && hasRtBc then Just rtBc else Nothing)
        _ => pure Nothing
      Right () <- runCguWorkers opts mPostO3Rt works
        | Left err => cleanupFiles opts.keepTemps allTemps >> pure (Left err)
      frames <- collectCguStackFrames tp.isDarwin works smEmpty
      let report  = computeMaxStackBytes mod frames tp.redZoneBytes
          builtIr = emitProgramBuiltIR tp progName report.maxStackBytes report.maxFrameBytes
      Right () <- writeFile builtLl builtIr
        | Left err => cleanupFiles opts.keepTemps allTemps
                   >> pure (Left ("cannot write " ++ builtLl ++ ": " ++ show err))
      let opts'   = { outputPath := outPath, programName := progName } opts
          cguOuts = map (.activeOut) works
      linkRes <-
        if opts.enableLto
          then runStep "clang(thinlto+lld)" (linkExeArgs opts' cguOuts builtLl)
          else do
            Right _ <- runStep "clang(built.o)" (emitObjArgs tc tp False builtLl builtObj)
              | Left err => pure (Left err)
            runStep "clang(lld)" (linkExeArgs opts' cguOuts builtObj)
      cleanupFiles opts.keepTemps allTemps
      case linkRes of
        Left err => pure (Left err)
        Right _  => pure (Right (MkDriverResult outPath report))
    (_, (_, ir0) :: _) =>
      runSingleArtifactPipeline mod ir0 opts outPath baseTmp
    (_, []) =>
      pure (Left "empty CGU shard list")
