-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed target identities, host resolution and machine resource limits.
||| Selection has no dependency on opcode licensing or reduction proofs.
module UOp.Target

import public Array.Gpu
import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Decidable.Equality
import System.Info
import UOp.Bits
import UOp.Types

%default total

public export
data PageSize = Page4K | Page16K

public export
Eq PageSize where
  Page4K  == Page4K  = True
  Page16K == Page16K = True
  _       == _       = False

public export
pageKiB : PageSize -> Nat
pageKiB Page4K  = 4
pageKiB Page16K = 16

public export
pageSizeBytes : PageSize -> Nat
pageSizeBytes Page4K  = 4096
pageSizeBytes Page16K = 16384

public export
data BackendKind = BackendCpu | BackendWasm64 | BackendMetal | BackendPTX

backendTag : BackendKind -> Nat
backendTag BackendCpu = 0; backendTag BackendWasm64 = 1
backendTag BackendMetal = 2; backendTag BackendPTX = 3

public export
Eq BackendKind where a == b = backendTag a == backendTag b

public export
DecEq BackendKind where
  decEq a b with (decNat (backendTag a) (backendTag b))
    decEq a b | No neq = No (\eq => neq (cong backendTag eq))
    decEq BackendCpu BackendCpu | Yes _ = Yes Refl
    decEq BackendWasm64 BackendWasm64 | Yes _ = Yes Refl
    decEq BackendMetal BackendMetal | Yes _ = Yes Refl
    decEq BackendPTX BackendPTX | Yes _ = Yes Refl

public export
data MacTier = MacHost | MacM1 | MacM2 | MacM3 | MacM4 | MacM5 | MacM6

macTag : MacTier -> Nat
macTag MacHost = 0; macTag MacM1 = 1; macTag MacM2 = 2; macTag MacM3 = 3
macTag MacM4 = 4; macTag MacM5 = 5; macTag MacM6 = 6

public export
Eq MacTier where a == b = macTag a == macTag b

public export
DecEq MacTier where
  decEq a b with (decNat (macTag a) (macTag b))
    decEq a b | No neq = No (\eq => neq (cong macTag eq))
    decEq MacHost MacHost | Yes _ = Yes Refl
    decEq MacM1 MacM1 | Yes _ = Yes Refl
    decEq MacM2 MacM2 | Yes _ = Yes Refl
    decEq MacM3 MacM3 | Yes _ = Yes Refl
    decEq MacM4 MacM4 | Yes _ = Yes Refl
    decEq MacM5 MacM5 | Yes _ = Yes Refl
    decEq MacM6 MacM6 | Yes _ = Yes Refl

public export
data IosTier = IosIPad | IosIPhone18Pro

public export
Eq IosTier where
  IosIPad == IosIPad = True; IosIPhone18Pro == IosIPhone18Pro = True; _ == _ = False

public export
DecEq IosTier where
  decEq IosIPad IosIPad = Yes Refl
  decEq IosIPhone18Pro IosIPhone18Pro = Yes Refl
  decEq IosIPad IosIPhone18Pro = No (\case Refl impossible)
  decEq IosIPhone18Pro IosIPad = No (\case Refl impossible)

public export
data Arm64LinuxTier = Arm64Linux4K | Arm64Linux16K

public export
Eq Arm64LinuxTier where
  Arm64Linux4K == Arm64Linux4K = True; Arm64Linux16K == Arm64Linux16K = True; _ == _ = False

public export
DecEq Arm64LinuxTier where
  decEq Arm64Linux4K Arm64Linux4K = Yes Refl
  decEq Arm64Linux16K Arm64Linux16K = Yes Refl
  decEq Arm64Linux4K Arm64Linux16K = No (\case Refl impossible)
  decEq Arm64Linux16K Arm64Linux4K = No (\case Refl impossible)

public export
data X86Tier = Zen3 | Zen4 | Zen5

x86Tag : X86Tier -> Nat
x86Tag Zen3 = 0; x86Tag Zen4 = 1; x86Tag Zen5 = 2

public export
Eq X86Tier where a == b = x86Tag a == x86Tag b

public export
DecEq X86Tier where
  decEq a b with (decNat (x86Tag a) (x86Tag b))
    decEq a b | No neq = No (\eq => neq (cong x86Tag eq))
    decEq Zen3 Zen3 | Yes _ = Yes Refl
    decEq Zen4 Zen4 | Yes _ = Yes Refl
    decEq Zen5 Zen5 | Yes _ = Yes Refl

||| GPU callers supply the exact same profile as the array planner.
||| Unresolved host requests live in `TargetSpec` and can never reach passes or profiles.
public export
data ConcreteTarget
  = TgtMac MacTier
  | TgtIos IosTier
  | TgtArm64Linux Arm64LinuxTier
  | TgtX86 X86Tier
  | TgtWasm64
  | TgtGpu GpuProfileId

concreteFamilyTag : ConcreteTarget -> Nat
concreteFamilyTag (TgtMac _)        = 0
concreteFamilyTag (TgtIos _)        = 1
concreteFamilyTag (TgtArm64Linux _) = 2
concreteFamilyTag (TgtX86 _)        = 3
concreteFamilyTag TgtWasm64         = 4
concreteFamilyTag (TgtGpu _)        = 5

public export
concreteTargetCode : ConcreteTarget -> Bits8
concreteTargetCode (TgtMac MacHost)            = 0
concreteTargetCode (TgtMac MacM1)              = 1
concreteTargetCode (TgtMac MacM2)              = 2
concreteTargetCode (TgtMac MacM3)              = 3
concreteTargetCode (TgtMac MacM4)              = 4
concreteTargetCode (TgtMac MacM5)              = 5
concreteTargetCode (TgtMac MacM6)              = 6
concreteTargetCode (TgtIos IosIPad)            = 7
concreteTargetCode (TgtIos IosIPhone18Pro)     = 8
concreteTargetCode (TgtArm64Linux Arm64Linux4K)  = 9
concreteTargetCode (TgtArm64Linux Arm64Linux16K) = 10
concreteTargetCode (TgtX86 Zen3)               = 11
concreteTargetCode (TgtX86 Zen4)               = 12
concreteTargetCode (TgtX86 Zen5)               = 13
concreteTargetCode TgtWasm64                   = 14
concreteTargetCode (TgtGpu p)                  = gpuTargetCode p

public export
concreteTargetFromCode : Bits8 -> Maybe ConcreteTarget
concreteTargetFromCode 0  = Just (TgtMac MacHost)
concreteTargetFromCode 1  = Just (TgtMac MacM1)
concreteTargetFromCode 2  = Just (TgtMac MacM2)
concreteTargetFromCode 3  = Just (TgtMac MacM3)
concreteTargetFromCode 4  = Just (TgtMac MacM4)
concreteTargetFromCode 5  = Just (TgtMac MacM5)
concreteTargetFromCode 6  = Just (TgtMac MacM6)
concreteTargetFromCode 7  = Just (TgtIos IosIPad)
concreteTargetFromCode 8  = Just (TgtIos IosIPhone18Pro)
concreteTargetFromCode 9  = Just (TgtArm64Linux Arm64Linux4K)
concreteTargetFromCode 10 = Just (TgtArm64Linux Arm64Linux16K)
concreteTargetFromCode 11 = Just (TgtX86 Zen3)
concreteTargetFromCode 12 = Just (TgtX86 Zen4)
concreteTargetFromCode 13 = Just (TgtX86 Zen5)
concreteTargetFromCode 14 = Just TgtWasm64
concreteTargetFromCode 16 = Just (TgtGpu (ProfMetal MetalM2))
concreteTargetFromCode 21 = Just (TgtGpu (ProfPtx PtxSm86))
concreteTargetFromCode 22 = Just (TgtGpu (ProfPtx (PtxBlackwell Sm100a)))
concreteTargetFromCode 26 = Just (TgtGpu (ProfMetal (MetalFamily Apple10)))
concreteTargetFromCode 27 = Just (TgtGpu (ProfMetal (MetalFamily Apple11)))
concreteTargetFromCode 28 = Just (TgtGpu (ProfPtx (PtxBlackwell Sm103a)))
concreteTargetFromCode _  = Nothing

public export
Eq ConcreteTarget where
  a == b = concreteTargetCode a == concreteTargetCode b

decEqInj : DecEq a => (f : a -> b) -> (inj : {0 x, y : a} -> f x = f y -> x = y) ->
           (x, y : a) -> Dec (f x = f y)
decEqInj f inj x y = case decEq x y of
  Yes Refl => Yes Refl
  No neq   => No (\eq => neq (inj eq))

public export
DecEq ConcreteTarget where
  decEq a b with (decNat (concreteFamilyTag a) (concreteFamilyTag b))
    decEq a b | No neq = No (\eq => neq (cong concreteFamilyTag eq))
    decEq (TgtMac x) (TgtMac y) | Yes _ = decEqInj TgtMac (\case Refl => Refl) x y
    decEq (TgtIos x) (TgtIos y) | Yes _ = decEqInj TgtIos (\case Refl => Refl) x y
    decEq (TgtArm64Linux x) (TgtArm64Linux y) | Yes _ = decEqInj TgtArm64Linux (\case Refl => Refl) x y
    decEq (TgtX86 x) (TgtX86 y) | Yes _ = decEqInj TgtX86 (\case Refl => Refl) x y
    decEq TgtWasm64 TgtWasm64 | Yes _ = Yes Refl
    decEq (TgtGpu x) (TgtGpu y) | Yes _ = decEqInj TgtGpu (\case Refl => Refl) x y

||| CLI / user-level target selection separating unresolved host discovery from
||| concrete hardware targets.
public export
data TargetSpec
  = SpecHost
  | SpecConcrete ConcreteTarget

public export
Eq TargetSpec where
  SpecHost       == SpecHost       = True
  SpecConcrete a == SpecConcrete b = a == b
  _              == _              = False

public export
DecEq TargetSpec where
  decEq SpecHost         SpecHost         = Yes Refl
  decEq SpecHost         (SpecConcrete _) = No (\case Refl impossible)
  decEq (SpecConcrete _) SpecHost         = No (\case Refl impossible)
  decEq (SpecConcrete a) (SpecConcrete b) = decEqInj SpecConcrete (\case Refl => Refl) a b

public export
targetName : ConcreteTarget -> String
targetName (TgtMac MacHost)              = "apple-host"
targetName (TgtMac MacM1)                = "apple-m1"
targetName (TgtMac MacM2)                = "apple-m2"
targetName (TgtMac MacM3)                = "apple-m3"
targetName (TgtMac MacM4)                = "apple-m4"
targetName (TgtMac MacM5)                = "apple-m5"
targetName (TgtMac MacM6)                = "apple-m6"
targetName (TgtIos IosIPad)              = "apple-ipad"
targetName (TgtIos IosIPhone18Pro)       = "apple-iphone18-pro"
targetName (TgtArm64Linux Arm64Linux4K)  = "aarch64-linux-4k"
targetName (TgtArm64Linux Arm64Linux16K) = "aarch64-linux-16k"
targetName (TgtX86 Zen3)                 = "zen3"
targetName (TgtX86 Zen4)                 = "zen4"
targetName (TgtX86 Zen5)                 = "zen5"
targetName TgtWasm64                     = "wasm64"
targetName (TgtGpu p) = show p

-- Only CPU spellings come from this table. The Wasm selector is the
-- target triple, and device-profile spellings belong to Array.Gpu.
public export
cpuTargetSpecTable : List (String, TargetSpec)
cpuTargetSpecTable =
  [("host", SpecHost), ("native", SpecHost)] ++
  concatMap choices
    [ (TgtMac MacHost, ["arm64-apple-darwin", "aarch64-apple-darwin"])
    , (TgtMac MacM1, ["m1"]), (TgtMac MacM2, ["m2"]), (TgtMac MacM3, ["m3"])
    , (TgtMac MacM4, ["m4"]), (TgtMac MacM5, ["m5"]), (TgtMac MacM6, ["m6"])
    , (TgtIos IosIPad, ["ipad"]), (TgtIos IosIPhone18Pro, ["iphone18-pro"])
    , (TgtArm64Linux Arm64Linux4K, ["arm64-linux-4k"])
    , (TgtArm64Linux Arm64Linux16K, ["arm64-linux-16k"])
    , (TgtX86 Zen3, ["amd-zen3", "x86_64-linux", "x86_64-linux-4k"])
    , (TgtX86 Zen4, ["amd-zen4"]), (TgtX86 Zen5, ["amd-zen5"]) ] ++
  [("wasm64-unknown-unknown", SpecConcrete TgtWasm64)]
  where
    choices : (ConcreteTarget, List String) -> List (String, TargetSpec)
    choices (t, aliases) = map (, SpecConcrete t) (targetName t :: aliases)

public export
parseCpuTargetSpec : String -> Maybe TargetSpec
parseCpuTargetSpec name = lookup name cpuTargetSpecTable

public export
parseTargetSpec : String -> Maybe TargetSpec
parseTargetSpec name = case parseCpuTargetSpec name of
  Just cpu => Just cpu
  Nothing => SpecConcrete . TgtGpu <$> parseGpuProfile name

-- Parse the runtime's `rust-target` descriptor (`["<triple>",{"page_size_bytes":<n>,...}]`)
-- written by tools/runtime-rust.sh into its concrete host target.
public export
parseRuntimeHostTarget : String -> Maybe ConcreteTarget
parseRuntimeHostTarget txt =
  if isPrefixOf "[\"aarch64-apple-darwin\"," txt then Just (TgtMac MacHost)
  else if isPrefixOf "[\"aarch64-unknown-linux-gnu\",{\"page_size_bytes\":16384," txt
       || isPrefixOf "[\"aarch64-unknown-linux-gnu\",{\"page_size_bytes\":16384}" txt
    then Just (TgtArm64Linux Arm64Linux16K)
  else if isPrefixOf "[\"aarch64-unknown-linux-gnu\",{\"page_size_bytes\":4096," txt
       || isPrefixOf "[\"aarch64-unknown-linux-gnu\",{\"page_size_bytes\":4096}" txt
    then Just (TgtArm64Linux Arm64Linux4K)
  else if isPrefixOf "[\"x86_64-unknown-linux-gnu\"," txt then Just (TgtX86 Zen3)
  else Nothing

-- The stock host exposes its OS but not its architecture or page size.
-- Pure callers fall back here; the CLI resolves SpecHost from `rust-target`.
public export
defaultHostTarget : ConcreteTarget
defaultHostTarget = if System.Info.os == "darwin" then TgtMac MacHost else TgtX86 Zen3

public export
resolveTargetSpec : ConcreteTarget -> TargetSpec -> ConcreteTarget
resolveTargetSpec host SpecHost         = host
resolveTargetSpec _    (SpecConcrete t) = t

public export
resolveHost : TargetSpec -> ConcreteTarget
resolveHost = resolveTargetSpec defaultHostTarget

-- Target family predicates (replace string comparisons and redundant arch enums)

public export
isDarwinTarget : ConcreteTarget -> Bool
isDarwinTarget (TgtMac _)   = True
isDarwinTarget (TgtIos _)   = True
isDarwinTarget (TgtGpu (ProfMetal _)) = True
isDarwinTarget _            = False

public export
isMacTarget : ConcreteTarget -> Bool
isMacTarget (TgtMac _) = True
isMacTarget _          = False

public export
isX86Target : ConcreteTarget -> Bool
isX86Target (TgtX86 _) = True
isX86Target _          = False

public export
isArm64Target : ConcreteTarget -> Bool
isArm64Target (TgtMac _)        = True
isArm64Target (TgtIos _)        = True
isArm64Target (TgtArm64Linux _) = True
isArm64Target _                 = False

public export
isTaggedMacTarget : ConcreteTarget -> Bool
isTaggedMacTarget (TgtMac MacM5) = True
isTaggedMacTarget (TgtMac MacM6) = True
isTaggedMacTarget _              = False

-- Closed architectural enums & sentinel-free capability records

public export data Mxf4Mode     = Mxf4SwUnpack | Mxf4Tcgen05

public export
record GridLimits where
  constructor MkGridLimits
  maxGridX, maxGridY, maxGridZ : Nat
  maxGlobalCoord32             : Maybe Nat

public export
record GroupLimits where
  constructor MkGroupLimits
  maxBlockX, maxBlockY, maxBlockZ : Nat
  maxThreadsPerGroup              : Nat
  subgroupWidth                   : Nat
  maxLocalBytesPerThread          : Nat
  maxBufferSlots                  : Nat
  maxNamedBarriers                : Nat
  maxClusterBlocks                : Nat
  allowsCrossBlockSpin            : Bool

public export
data SharedLimits
  = ||| perSm, maxBlockOptIn, maxStatic, align, tmaAlign (bytes)
    PtxSharedLim Nat Nat Nat Nat Nat
  | ||| maxThreadgroup, align (bytes)
    MetalTgLim Nat Nat

public export
record SmLimits where
  constructor MkSmLimits
  maxThreadsPerSm  : Nat
  maxWarpsPerSm    : Nat
  regsPerSm        : Nat
  maxRegsPerThread : Nat
  regGranularity   : Nat
  subPartitions    : Nat

public export
record TmemLimits where
  constructor MkTmemLimits
  bytesPerSm : Nat
  maxCols    : Nat
  minCols    : Nat

public export
maxStaticSharedOf : SharedLimits -> Nat
maxStaticSharedOf (PtxSharedLim _ _ st _ _) = st
maxStaticSharedOf (MetalTgLim tg _)         = tg

public export
maxBlockSharedOf : SharedLimits -> Nat
maxBlockSharedOf (PtxSharedLim _ opt _ _ _) = opt
maxBlockSharedOf (MetalTgLim tg _)          = tg
