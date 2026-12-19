-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked hardware target model, geometry proofs, Rangeify tiling
||| bijections, GPU admissibility, and parallel reduction algebra.
|||
||| All proofs operate over the closed UOp IR and erase to zero runtime cost.
module UOp.TargetProofs

import Data.Bits
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.String
import Decidable.Equality
import System.Info
import UOp.Bits
import UOp.Op
import UOp.Types

%default total

-- 1. Unforgeable, Sentinel-Free, String-Free Target Model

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
data BackendKind
  = BackendCpu
  | BackendWasm64
  | BackendMetal
  | BackendPTX
  | BackendTPU

backendTag : BackendKind -> Nat
backendTag BackendCpu    = 0
backendTag BackendWasm64 = 1
backendTag BackendMetal  = 2
backendTag BackendPTX    = 3
backendTag BackendTPU    = 4

public export
Eq BackendKind where
  a == b = backendTag a == backendTag b

public export
DecEq BackendKind where
  decEq a b with (decNat (backendTag a) (backendTag b))
    decEq a b | No neq = No (\eq => neq (cong backendTag eq))
    decEq BackendCpu    BackendCpu    | Yes _ = Yes Refl
    decEq BackendWasm64 BackendWasm64 | Yes _ = Yes Refl
    decEq BackendMetal  BackendMetal  | Yes _ = Yes Refl
    decEq BackendPTX    BackendPTX    | Yes _ = Yes Refl
    decEq BackendTPU    BackendTPU    | Yes _ = Yes Refl

public export
data MacTier = MacHost | MacM1 | MacM2 | MacM3 | MacM4 | MacM5 | MacM6

macTag : MacTier -> Nat
macTag MacHost = 0
macTag MacM1   = 1
macTag MacM2   = 2
macTag MacM3   = 3
macTag MacM4   = 4
macTag MacM5   = 5
macTag MacM6   = 6

public export
Eq MacTier where
  a == b = macTag a == macTag b

public export
DecEq MacTier where
  decEq a b with (decNat (macTag a) (macTag b))
    decEq a b | No neq = No (\eq => neq (cong macTag eq))
    decEq MacHost MacHost | Yes _ = Yes Refl
    decEq MacM1   MacM1   | Yes _ = Yes Refl
    decEq MacM2   MacM2   | Yes _ = Yes Refl
    decEq MacM3   MacM3   | Yes _ = Yes Refl
    decEq MacM4   MacM4   | Yes _ = Yes Refl
    decEq MacM5   MacM5   | Yes _ = Yes Refl
    decEq MacM6   MacM6   | Yes _ = Yes Refl

public export
data IosTier = IosIPad | IosIPhone18Pro

public export
Eq IosTier where
  IosIPad        == IosIPad        = True
  IosIPhone18Pro == IosIPhone18Pro = True
  _              == _              = False

public export
DecEq IosTier where
  decEq IosIPad        IosIPad        = Yes Refl
  decEq IosIPhone18Pro IosIPhone18Pro = Yes Refl
  decEq IosIPad        IosIPhone18Pro = No (\case Refl impossible)
  decEq IosIPhone18Pro IosIPad        = No (\case Refl impossible)

public export
data Arm64LinuxTier = Arm64Linux4K | Arm64Linux16K

public export
Eq Arm64LinuxTier where
  Arm64Linux4K  == Arm64Linux4K  = True
  Arm64Linux16K == Arm64Linux16K = True
  _             == _             = False

public export
DecEq Arm64LinuxTier where
  decEq Arm64Linux4K  Arm64Linux4K  = Yes Refl
  decEq Arm64Linux16K Arm64Linux16K = Yes Refl
  decEq Arm64Linux4K  Arm64Linux16K = No (\case Refl impossible)
  decEq Arm64Linux16K Arm64Linux4K  = No (\case Refl impossible)

public export
data X86Tier = Zen3 | Zen4 | Zen5

public export
Eq X86Tier where
  Zen3 == Zen3 = True
  Zen4 == Zen4 = True
  Zen5 == Zen5 = True
  _    == _    = False

public export
DecEq X86Tier where
  decEq Zen3 Zen3 = Yes Refl
  decEq Zen4 Zen4 = Yes Refl
  decEq Zen5 Zen5 = Yes Refl
  decEq Zen3 Zen4 = No (\case Refl impossible)
  decEq Zen3 Zen5 = No (\case Refl impossible)
  decEq Zen4 Zen3 = No (\case Refl impossible)
  decEq Zen4 Zen5 = No (\case Refl impossible)
  decEq Zen5 Zen3 = No (\case Refl impossible)
  decEq Zen5 Zen4 = No (\case Refl impossible)

public export
data MetalTier = MetalM1 | MetalM2 | MetalM3 | MetalM4 | MetalM5 | MetalM6

metalTag : MetalTier -> Nat
metalTag MetalM1 = 0
metalTag MetalM2 = 1
metalTag MetalM3 = 2
metalTag MetalM4 = 3
metalTag MetalM5 = 4
metalTag MetalM6 = 5

public export
Eq MetalTier where
  a == b = metalTag a == metalTag b

public export
DecEq MetalTier where
  decEq a b with (decNat (metalTag a) (metalTag b))
    decEq a b | No neq = No (\eq => neq (cong metalTag eq))
    decEq MetalM1 MetalM1 | Yes _ = Yes Refl
    decEq MetalM2 MetalM2 | Yes _ = Yes Refl
    decEq MetalM3 MetalM3 | Yes _ = Yes Refl
    decEq MetalM4 MetalM4 | Yes _ = Yes Refl
    decEq MetalM5 MetalM5 | Yes _ = Yes Refl
    decEq MetalM6 MetalM6 | Yes _ = Yes Refl

public export
data PtxTier = PtxSm86 | PtxSm100a | PtxSm120a

public export
Eq PtxTier where
  PtxSm86   == PtxSm86   = True
  PtxSm100a == PtxSm100a = True
  PtxSm120a == PtxSm120a = True
  _         == _         = False

public export
DecEq PtxTier where
  decEq PtxSm86   PtxSm86   = Yes Refl
  decEq PtxSm100a PtxSm100a = Yes Refl
  decEq PtxSm120a PtxSm120a = Yes Refl
  decEq PtxSm86   PtxSm100a = No (\case Refl impossible)
  decEq PtxSm86   PtxSm120a = No (\case Refl impossible)
  decEq PtxSm100a PtxSm86   = No (\case Refl impossible)
  decEq PtxSm100a PtxSm120a = No (\case Refl impossible)
  decEq PtxSm120a PtxSm86   = No (\case Refl impossible)
  decEq PtxSm120a PtxSm100a = No (\case Refl impossible)

public export
data TpuTier = TpuTierV6e | TpuTierV7

public export
Eq TpuTier where
  TpuTierV6e == TpuTierV6e = True
  TpuTierV7  == TpuTierV7  = True
  _          == _          = False

public export
DecEq TpuTier where
  decEq TpuTierV6e TpuTierV6e = Yes Refl
  decEq TpuTierV7  TpuTierV7  = Yes Refl
  decEq TpuTierV6e TpuTierV7  = No (\case Refl impossible)
  decEq TpuTierV7  TpuTierV6e = No (\case Refl impossible)

||| Closed 26-variant sum of concrete compilation targets.
||| Unresolved host requests live in `TargetSpec` and can never reach passes or profiles.
public export
data ConcreteTarget
  = TgtMac MacTier
  | TgtIos IosTier
  | TgtArm64Linux Arm64LinuxTier
  | TgtX86 X86Tier
  | TgtWasm64
  | TgtMetal MetalTier
  | TgtPtx PtxTier
  | TgtTpu TpuTier

concreteFamilyTag : ConcreteTarget -> Nat
concreteFamilyTag (TgtMac _)        = 0
concreteFamilyTag (TgtIos _)        = 1
concreteFamilyTag (TgtArm64Linux _) = 2
concreteFamilyTag (TgtX86 _)        = 3
concreteFamilyTag TgtWasm64         = 4
concreteFamilyTag (TgtMetal _)      = 5
concreteFamilyTag (TgtPtx _)        = 6
concreteFamilyTag (TgtTpu _)        = 7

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
concreteTargetCode (TgtMetal MetalM1)          = 15
concreteTargetCode (TgtMetal MetalM2)          = 16
concreteTargetCode (TgtMetal MetalM3)          = 17
concreteTargetCode (TgtMetal MetalM4)          = 18
concreteTargetCode (TgtMetal MetalM5)          = 19
concreteTargetCode (TgtMetal MetalM6)          = 20
concreteTargetCode (TgtPtx PtxSm86)            = 21
concreteTargetCode (TgtPtx PtxSm100a)          = 22
concreteTargetCode (TgtPtx PtxSm120a)          = 23
concreteTargetCode (TgtTpu TpuTierV6e)         = 24
concreteTargetCode (TgtTpu TpuTierV7)          = 25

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
concreteTargetFromCode 15 = Just (TgtMetal MetalM1)
concreteTargetFromCode 16 = Just (TgtMetal MetalM2)
concreteTargetFromCode 17 = Just (TgtMetal MetalM3)
concreteTargetFromCode 18 = Just (TgtMetal MetalM4)
concreteTargetFromCode 19 = Just (TgtMetal MetalM5)
concreteTargetFromCode 20 = Just (TgtMetal MetalM6)
concreteTargetFromCode 21 = Just (TgtPtx PtxSm86)
concreteTargetFromCode 22 = Just (TgtPtx PtxSm100a)
concreteTargetFromCode 23 = Just (TgtPtx PtxSm120a)
concreteTargetFromCode 24 = Just (TgtTpu TpuTierV6e)
concreteTargetFromCode 25 = Just (TgtTpu TpuTierV7)
concreteTargetFromCode _  = Nothing

public export
Eq ConcreteTarget where
  a == b = concreteTargetCode a == concreteTargetCode b

public export
DecEq ConcreteTarget where
  decEq a b with (decNat (concreteFamilyTag a) (concreteFamilyTag b))
    decEq a b | No neq = No (\eq => neq (cong concreteFamilyTag eq))
    decEq (TgtMac x) (TgtMac y) | Yes _ = case decEq x y of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
    decEq (TgtIos x) (TgtIos y) | Yes _ = case decEq x y of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
    decEq (TgtArm64Linux x) (TgtArm64Linux y) | Yes _ = case decEq x y of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
    decEq (TgtX86 x) (TgtX86 y) | Yes _ = case decEq x y of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
    decEq TgtWasm64 TgtWasm64 | Yes _ = Yes Refl
    decEq (TgtMetal x) (TgtMetal y) | Yes _ = case decEq x y of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
    decEq (TgtPtx x) (TgtPtx y) | Yes _ = case decEq x y of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
    decEq (TgtTpu x) (TgtTpu y) | Yes _ = case decEq x y of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)

public export
allConcreteTargets : List ConcreteTarget
allConcreteTargets =
  [ TgtMac MacHost, TgtMac MacM1, TgtMac MacM2, TgtMac MacM3, TgtMac MacM4, TgtMac MacM5, TgtMac MacM6
  , TgtIos IosIPad, TgtIos IosIPhone18Pro
  , TgtArm64Linux Arm64Linux4K, TgtArm64Linux Arm64Linux16K
  , TgtX86 Zen3, TgtX86 Zen4, TgtX86 Zen5
  , TgtWasm64
  , TgtMetal MetalM1, TgtMetal MetalM2, TgtMetal MetalM3, TgtMetal MetalM4, TgtMetal MetalM5, TgtMetal MetalM6
  , TgtPtx PtxSm86, TgtPtx PtxSm100a, TgtPtx PtxSm120a
  , TgtTpu TpuTierV6e, TgtTpu TpuTierV7
  ]

public export
0 concreteTargetCount : length UOp.TargetProofs.allConcreteTargets = 26
concreteTargetCount = Refl

public export
0 concreteTargetCodeRoundtrip : (t : ConcreteTarget) -> concreteTargetFromCode (concreteTargetCode t) = Just t
concreteTargetCodeRoundtrip (TgtMac MacHost)              = Refl
concreteTargetCodeRoundtrip (TgtMac MacM1)                = Refl
concreteTargetCodeRoundtrip (TgtMac MacM2)                = Refl
concreteTargetCodeRoundtrip (TgtMac MacM3)                = Refl
concreteTargetCodeRoundtrip (TgtMac MacM4)                = Refl
concreteTargetCodeRoundtrip (TgtMac MacM5)                = Refl
concreteTargetCodeRoundtrip (TgtMac MacM6)                = Refl
concreteTargetCodeRoundtrip (TgtIos IosIPad)              = Refl
concreteTargetCodeRoundtrip (TgtIos IosIPhone18Pro)       = Refl
concreteTargetCodeRoundtrip (TgtArm64Linux Arm64Linux4K)  = Refl
concreteTargetCodeRoundtrip (TgtArm64Linux Arm64Linux16K) = Refl
concreteTargetCodeRoundtrip (TgtX86 Zen3)                 = Refl
concreteTargetCodeRoundtrip (TgtX86 Zen4)                 = Refl
concreteTargetCodeRoundtrip (TgtX86 Zen5)                 = Refl
concreteTargetCodeRoundtrip TgtWasm64                     = Refl
concreteTargetCodeRoundtrip (TgtMetal MetalM1)            = Refl
concreteTargetCodeRoundtrip (TgtMetal MetalM2)            = Refl
concreteTargetCodeRoundtrip (TgtMetal MetalM3)            = Refl
concreteTargetCodeRoundtrip (TgtMetal MetalM4)            = Refl
concreteTargetCodeRoundtrip (TgtMetal MetalM5)            = Refl
concreteTargetCodeRoundtrip (TgtMetal MetalM6)            = Refl
concreteTargetCodeRoundtrip (TgtPtx PtxSm86)              = Refl
concreteTargetCodeRoundtrip (TgtPtx PtxSm100a)            = Refl
concreteTargetCodeRoundtrip (TgtPtx PtxSm120a)            = Refl
concreteTargetCodeRoundtrip (TgtTpu TpuTierV6e)           = Refl
concreteTargetCodeRoundtrip (TgtTpu TpuTierV7)            = Refl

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
  decEq SpecHost       SpecHost       = Yes Refl
  decEq SpecHost       (SpecConcrete _) = No (\case Refl impossible)
  decEq (SpecConcrete _) SpecHost       = No (\case Refl impossible)
  decEq (SpecConcrete a) (SpecConcrete b) = case decEq a b of
    Yes Refl => Yes Refl
    No neq   => No (\case Refl => neq Refl)

public export
parseCpuTargetSpec : String -> Maybe TargetSpec
parseCpuTargetSpec "host"                   = Just SpecHost
parseCpuTargetSpec "native"                 = Just SpecHost
parseCpuTargetSpec "apple-host"             = Just (SpecConcrete (TgtMac MacHost))
parseCpuTargetSpec "arm64-apple-darwin"     = Just (SpecConcrete (TgtMac MacHost))
parseCpuTargetSpec "aarch64-apple-darwin"   = Just (SpecConcrete (TgtMac MacHost))
parseCpuTargetSpec "apple-m1"               = Just (SpecConcrete (TgtMac MacM1))
parseCpuTargetSpec "m1"                     = Just (SpecConcrete (TgtMac MacM1))
parseCpuTargetSpec "apple-m2"               = Just (SpecConcrete (TgtMac MacM2))
parseCpuTargetSpec "m2"                     = Just (SpecConcrete (TgtMac MacM2))
parseCpuTargetSpec "apple-m3"               = Just (SpecConcrete (TgtMac MacM3))
parseCpuTargetSpec "m3"                     = Just (SpecConcrete (TgtMac MacM3))
parseCpuTargetSpec "apple-m4"               = Just (SpecConcrete (TgtMac MacM4))
parseCpuTargetSpec "m4"                     = Just (SpecConcrete (TgtMac MacM4))
parseCpuTargetSpec "apple-m5"               = Just (SpecConcrete (TgtMac MacM5))
parseCpuTargetSpec "m5"                     = Just (SpecConcrete (TgtMac MacM5))
parseCpuTargetSpec "apple-m6"               = Just (SpecConcrete (TgtMac MacM6))
parseCpuTargetSpec "m6"                     = Just (SpecConcrete (TgtMac MacM6))
parseCpuTargetSpec "apple-ipad"             = Just (SpecConcrete (TgtIos IosIPad))
parseCpuTargetSpec "ipad"                   = Just (SpecConcrete (TgtIos IosIPad))
parseCpuTargetSpec "apple-iphone18-pro"     = Just (SpecConcrete (TgtIos IosIPhone18Pro))
parseCpuTargetSpec "iphone18-pro"           = Just (SpecConcrete (TgtIos IosIPhone18Pro))
parseCpuTargetSpec "aarch64-linux-4k"       = Just (SpecConcrete (TgtArm64Linux Arm64Linux4K))
parseCpuTargetSpec "arm64-linux-4k"         = Just (SpecConcrete (TgtArm64Linux Arm64Linux4K))
parseCpuTargetSpec "aarch64-linux-16k"      = Just (SpecConcrete (TgtArm64Linux Arm64Linux16K))
parseCpuTargetSpec "arm64-linux-16k"        = Just (SpecConcrete (TgtArm64Linux Arm64Linux16K))
parseCpuTargetSpec "zen3"                   = Just (SpecConcrete (TgtX86 Zen3))
parseCpuTargetSpec "amd-zen3"               = Just (SpecConcrete (TgtX86 Zen3))
parseCpuTargetSpec "x86_64-linux"           = Just (SpecConcrete (TgtX86 Zen3))
parseCpuTargetSpec "x86_64-linux-4k"        = Just (SpecConcrete (TgtX86 Zen3))
parseCpuTargetSpec "zen4"                   = Just (SpecConcrete (TgtX86 Zen4))
parseCpuTargetSpec "amd-zen4"               = Just (SpecConcrete (TgtX86 Zen4))
parseCpuTargetSpec "zen5"                   = Just (SpecConcrete (TgtX86 Zen5))
parseCpuTargetSpec "amd-zen5"               = Just (SpecConcrete (TgtX86 Zen5))
parseCpuTargetSpec "wasm64-unknown-unknown" = Just (SpecConcrete TgtWasm64)
parseCpuTargetSpec _                        = Nothing

public export
parseTargetSpec : String -> Maybe TargetSpec
parseTargetSpec "metal-m1"   = Just (SpecConcrete (TgtMetal MetalM1))
parseTargetSpec "metal-m2"   = Just (SpecConcrete (TgtMetal MetalM2))
parseTargetSpec "metal-m3"   = Just (SpecConcrete (TgtMetal MetalM3))
parseTargetSpec "metal-m4"   = Just (SpecConcrete (TgtMetal MetalM4))
parseTargetSpec "metal-m5"   = Just (SpecConcrete (TgtMetal MetalM5))
parseTargetSpec "metal-m6"   = Just (SpecConcrete (TgtMetal MetalM6))
parseTargetSpec "metal"      = Just (SpecConcrete (TgtMetal MetalM6))
parseTargetSpec "ptx-sm86"   = Just (SpecConcrete (TgtPtx PtxSm86))
parseTargetSpec "sm86"       = Just (SpecConcrete (TgtPtx PtxSm86))
parseTargetSpec "ptx"        = Just (SpecConcrete (TgtPtx PtxSm86))
parseTargetSpec "rtx3090"    = Just (SpecConcrete (TgtPtx PtxSm86))
parseTargetSpec "ptx-sm100a" = Just (SpecConcrete (TgtPtx PtxSm100a))
parseTargetSpec "sm100a"     = Just (SpecConcrete (TgtPtx PtxSm100a))
parseTargetSpec "b200"       = Just (SpecConcrete (TgtPtx PtxSm100a))
parseTargetSpec "ptx-sm120a" = Just (SpecConcrete (TgtPtx PtxSm120a))
parseTargetSpec "sm120a"     = Just (SpecConcrete (TgtPtx PtxSm120a))
parseTargetSpec "rtx5090"    = Just (SpecConcrete (TgtPtx PtxSm120a))
parseTargetSpec "tpu-v6e"    = Just (SpecConcrete (TgtTpu TpuTierV6e))
parseTargetSpec "v6e"        = Just (SpecConcrete (TgtTpu TpuTierV6e))
parseTargetSpec "tpu-v7"     = Just (SpecConcrete (TgtTpu TpuTierV7))
parseTargetSpec "v7"         = Just (SpecConcrete (TgtTpu TpuTierV7))
parseTargetSpec name         = parseCpuTargetSpec name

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
isDarwinTarget (TgtMetal _) = True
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

public export data Mxf4Mode     = Mxf4SwUnpack | Mxf4NativeSm120 | Mxf4Tcgen05Sm100
public export data NvlinkGen    = NvlinkNone | Nvlink3 | Nvlink5
public export data TpuPrecision = TpuBf16Int8 | TpuNativeFp8

public export
record MmaGeom where
  constructor MkMmaGeom
  m, n, k : Nat
  0 posM  : LTE 1 m
  0 posN  : LTE 1 n
  0 posK  : LTE 1 k

public export
record CpuCaps where
  constructor MkCpuCaps
  pageSize                   : PageSize
  cacheLineBytes, vectorBits : Nat
  mma                        : Maybe MmaGeom
  hasDmp                     : Bool
  hasFastBmi2                : Bool
  hasFma                     : Bool
  hasAvx512                  : Bool
  hasUnifiedMemory           : Bool
  hasPacBti                  : Bool
  hasEmte                    : Bool
  isTbiClean                 : Bool

public export
record GpuCaps where
  constructor MkGpuCaps
  pageSize                                       : PageSize
  cacheLineBytes, vectorBits, warpWidth, sharedMemBytes : Nat
  0 warpGt1                                      : LTE 2 warpWidth
  0 posShared                                    : LTE 1 sharedMemBytes
  mma                                            : Maybe MmaGeom
  hasUnifiedMemory                               : Bool
  hasAsyncCopy                                   : Bool

public export
record TpuCaps where
  constructor MkTpuCaps
  vmemPerCoreMiB, mxuDim, vregSublanes, vregLanes, tensorCores, sparseCores : Nat
  0 posVmem     : LTE 1 vmemPerCoreMiB
  0 posMxu      : LTE 1 mxuDim
  0 posSublanes : LTE 1 vregSublanes
  0 posLanes    : LTE 1 vregLanes
  precision     : TpuPrecision
  peakDenseTflops, iciBwGBs : Integer

public export
tpuVmemPerCoreBytes : TpuCaps -> Nat
tpuVmemPerCoreBytes t = t.vmemPerCoreMiB * 1048576

public export
data TargetCaps
  = CapsCpu CpuCaps
  | CapsWasm64
  | CapsMetal GpuCaps
  | CapsPtx GpuCaps
  | CapsTpu TpuCaps

public export
targetBackend : ConcreteTarget -> BackendKind
targetBackend (TgtMac _)        = BackendCpu
targetBackend (TgtIos _)        = BackendCpu
targetBackend (TgtArm64Linux _) = BackendCpu
targetBackend (TgtX86 _)        = BackendCpu
targetBackend TgtWasm64         = BackendWasm64
targetBackend (TgtMetal _)      = BackendMetal
targetBackend (TgtPtx _)        = BackendPTX
targetBackend (TgtTpu _)        = BackendTPU

public export
sme2Mma : MmaGeom
sme2Mma = MkMmaGeom 16 16 16 (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero)

public export
metalMma : MmaGeom
metalMma = MkMmaGeom 8 8 8 (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero)

public export
ptxAmpereMma : MmaGeom
ptxAmpereMma = MkMmaGeom 16 8 16 (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero)

public export
ptxBlackwellMma : MmaGeom
ptxBlackwellMma = MkMmaGeom 16 16 32 (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero)

public export
macCaps : MacTier -> CpuCaps
macCaps MacHost = MkCpuCaps Page16K 128 128 Nothing        True False True False True True False True
macCaps MacM1   = MkCpuCaps Page16K 128 128 Nothing        True False True False True True False True
macCaps MacM2   = MkCpuCaps Page16K 128 128 Nothing        True False True False True True False True
macCaps MacM3   = MkCpuCaps Page16K 128 128 Nothing        True False True False True True False True
macCaps MacM4   = MkCpuCaps Page16K 128 512 (Just sme2Mma) True False True False True True False True
macCaps MacM5   = MkCpuCaps Page16K 128 512 (Just sme2Mma) True False True False True True True  True
macCaps MacM6   = MkCpuCaps Page16K 128 512 (Just sme2Mma) True False True False True True True  True

public export
iosCaps : IosTier -> CpuCaps
iosCaps IosIPad        = MkCpuCaps Page16K 128 512 (Just sme2Mma) True False True False True True False True
iosCaps IosIPhone18Pro = MkCpuCaps Page16K 128 512 (Just sme2Mma) True False True False True True True  True

public export
arm64LinuxCaps : Arm64LinuxTier -> CpuCaps
arm64LinuxCaps Arm64Linux4K  = MkCpuCaps Page4K  64 128 Nothing False False True False False True False True
arm64LinuxCaps Arm64Linux16K = MkCpuCaps Page16K 64 128 Nothing False False True False False True False True

public export
x86Caps : X86Tier -> CpuCaps
x86Caps Zen3 = MkCpuCaps Page4K 64 256 Nothing False True True False False False False False
x86Caps Zen4 = MkCpuCaps Page4K 64 512 Nothing False True True True  False False False False
x86Caps Zen5 = MkCpuCaps Page4K 64 512 Nothing False True True True  False False False False

public export
metalCaps : MetalTier -> GpuCaps
metalCaps _ = MkGpuCaps Page16K 128 1024 32 32768 (LTESucc (LTESucc LTEZero)) (LTESucc LTEZero) (Just metalMma) True False

public export
ptxCaps : PtxTier -> GpuCaps
ptxCaps PtxSm86   = MkGpuCaps Page4K 128 1024 32 102400 (LTESucc (LTESucc LTEZero)) (LTESucc LTEZero) (Just ptxAmpereMma)    False True
ptxCaps PtxSm100a = MkGpuCaps Page4K 128 1024 32 232448 (LTESucc (LTESucc LTEZero)) (LTESucc LTEZero) (Just ptxBlackwellMma) False True
ptxCaps PtxSm120a = MkGpuCaps Page4K 128 1024 32 102400 (LTESucc (LTESucc LTEZero)) (LTESucc LTEZero) (Just ptxBlackwellMma) False True

public export
tpuCaps : TpuTier -> TpuCaps
tpuCaps TpuTierV6e = MkTpuCaps 32 256 8 128 1 0 (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero) TpuBf16Int8  918  400
tpuCaps TpuTierV7  = MkTpuCaps 64 256 8 128 2 4 (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero) (LTESucc LTEZero) TpuNativeFp8 4614 1200

public export
targetCaps : ConcreteTarget -> TargetCaps
targetCaps (TgtMac t)        = CapsCpu (macCaps t)
targetCaps (TgtIos t)        = CapsCpu (iosCaps t)
targetCaps (TgtArm64Linux t) = CapsCpu (arm64LinuxCaps t)
targetCaps (TgtX86 t)        = CapsCpu (x86Caps t)
targetCaps TgtWasm64         = CapsWasm64
targetCaps (TgtMetal t)      = CapsMetal (metalCaps t)
targetCaps (TgtPtx t)        = CapsPtx (ptxCaps t)
targetCaps (TgtTpu t)        = CapsTpu (tpuCaps t)

-- Backend-specific tier capabilities (never polluted across families)

public export
metalHasIcb : MetalTier -> Bool
metalHasIcb _ = True

public export
metalAllowsCrossTgSpin : MetalTier -> Bool
metalAllowsCrossTgSpin _ = False

public export
ptxHasTma : PtxTier -> Bool
ptxHasTma PtxSm86   = False
ptxHasTma PtxSm100a = True
ptxHasTma PtxSm120a = True

public export
ptxHasTmem : PtxTier -> Bool
ptxHasTmem PtxSm100a = True
ptxHasTmem _         = False

public export
ptxMxf4Mode : PtxTier -> Mxf4Mode
ptxMxf4Mode PtxSm86   = Mxf4SwUnpack
ptxMxf4Mode PtxSm120a = Mxf4NativeSm120
ptxMxf4Mode PtxSm100a = Mxf4Tcgen05Sm100

public export
ptxNvlink : PtxTier -> NvlinkGen
ptxNvlink PtxSm86   = Nvlink3
ptxNvlink PtxSm120a = NvlinkNone
ptxNvlink PtxSm100a = Nvlink5

-- Mechanized geometry soundness invariant proved across ALL 26 concrete targets

public export
GpuGeomValid : GpuCaps -> Type
GpuGeomValid g =
  ( g.warpWidth * 4 = g.cacheLineBytes
  , g.warpWidth * 32 = g.vectorBits
  , LTE 1 g.sharedMemBytes
  , (mma : MmaGeom ** (g.mma = Just mma, (e ** (LTE 1 e, mma.m * mma.n = g.warpWidth * e))))
  )

public export
TargetGeomValid : TargetCaps -> Type
TargetGeomValid (CapsCpu c) =
  ( (q ** (LTE 1 q, q * c.cacheLineBytes = 1024))
  , (l ** (LTE 1 l, l * 64 = c.vectorBits))
  , LTE 1 (pageKiB c.pageSize)
  )
TargetGeomValid CapsWasm64 = Unit
TargetGeomValid (CapsMetal g) = GpuGeomValid g
TargetGeomValid (CapsPtx g)   = GpuGeomValid g
TargetGeomValid (CapsTpu t)   =
  ( (s ** (LTE 1 s, s * t.vregSublanes = t.mxuDim))
  , (l ** (LTE 1 l, l * t.vregLanes = t.mxuDim))
  , LTE 1 t.vmemPerCoreMiB
  , LTE 1 t.tensorCores
  )

public export
0 targetGeomValid : (t : ConcreteTarget) -> TargetGeomValid (targetCaps t)
targetGeomValid (TgtMac MacHost)              = ((8 ** (LTESucc LTEZero, Refl)),  (2 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtMac MacM1)                = ((8 ** (LTESucc LTEZero, Refl)),  (2 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtMac MacM2)                = ((8 ** (LTESucc LTEZero, Refl)),  (2 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtMac MacM3)                = ((8 ** (LTESucc LTEZero, Refl)),  (2 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtMac MacM4)                = ((8 ** (LTESucc LTEZero, Refl)),  (8 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtMac MacM5)                = ((8 ** (LTESucc LTEZero, Refl)),  (8 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtMac MacM6)                = ((8 ** (LTESucc LTEZero, Refl)),  (8 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtIos IosIPad)              = ((8 ** (LTESucc LTEZero, Refl)),  (8 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtIos IosIPhone18Pro)       = ((8 ** (LTESucc LTEZero, Refl)),  (8 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtArm64Linux Arm64Linux4K)  = ((16 ** (LTESucc LTEZero, Refl)), (2 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtArm64Linux Arm64Linux16K) = ((16 ** (LTESucc LTEZero, Refl)), (2 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtX86 Zen3)                 = ((16 ** (LTESucc LTEZero, Refl)), (4 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtX86 Zen4)                 = ((16 ** (LTESucc LTEZero, Refl)), (8 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid (TgtX86 Zen5)                 = ((16 ** (LTESucc LTEZero, Refl)), (8 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero)
targetGeomValid TgtWasm64                     = ()
targetGeomValid (TgtMetal MetalM1)            = (Refl, Refl, LTESucc LTEZero, (metalMma ** (Refl, (2 ** (LTESucc LTEZero, Refl)))))
targetGeomValid (TgtMetal MetalM2)            = (Refl, Refl, LTESucc LTEZero, (metalMma ** (Refl, (2 ** (LTESucc LTEZero, Refl)))))
targetGeomValid (TgtMetal MetalM3)            = (Refl, Refl, LTESucc LTEZero, (metalMma ** (Refl, (2 ** (LTESucc LTEZero, Refl)))))
targetGeomValid (TgtMetal MetalM4)            = (Refl, Refl, LTESucc LTEZero, (metalMma ** (Refl, (2 ** (LTESucc LTEZero, Refl)))))
targetGeomValid (TgtMetal MetalM5)            = (Refl, Refl, LTESucc LTEZero, (metalMma ** (Refl, (2 ** (LTESucc LTEZero, Refl)))))
targetGeomValid (TgtMetal MetalM6)            = (Refl, Refl, LTESucc LTEZero, (metalMma ** (Refl, (2 ** (LTESucc LTEZero, Refl)))))
targetGeomValid (TgtPtx PtxSm86)              = (Refl, Refl, LTESucc LTEZero, (ptxAmpereMma ** (Refl, (4 ** (LTESucc LTEZero, Refl)))))
targetGeomValid (TgtPtx PtxSm100a)            = (Refl, Refl, LTESucc LTEZero, (ptxBlackwellMma ** (Refl, (8 ** (LTESucc LTEZero, Refl)))))
targetGeomValid (TgtPtx PtxSm120a)            = (Refl, Refl, LTESucc LTEZero, (ptxBlackwellMma ** (Refl, (8 ** (LTESucc LTEZero, Refl)))))
targetGeomValid (TgtTpu TpuTierV6e)           = ((32 ** (LTESucc LTEZero, Refl)), (2 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero, LTESucc LTEZero)
targetGeomValid (TgtTpu TpuTierV7)            = ((32 ** (LTESucc LTEZero, Refl)), (2 ** (LTESucc LTEZero, Refl)), LTESucc LTEZero, LTESucc LTEZero)

||| Sealed hardware descriptor. Constructible ONLY via `targetHardware`,
||| carrying zero text fields, zero sentinel numbers, and a machine-checked
||| geometry invariant for every concrete target.
export
record HwTarget where
  constructor MkHwTarget
  targetId : ConcreteTarget
  caps     : TargetCaps
  0 geomOk : TargetGeomValid caps

export
targetHardware : ConcreteTarget -> HwTarget
targetHardware tid = MkHwTarget tid (targetCaps tid) (targetGeomValid tid)

export
hwTargetId : HwTarget -> ConcreteTarget
hwTargetId hw = hw.targetId

export
hwCaps : HwTarget -> TargetCaps
hwCaps hw = hw.caps

export
0 hwGeomOk : (hw : HwTarget) -> TargetGeomValid (hwCaps hw)
hwGeomOk (MkHwTarget _ _ ok) = ok

export
0 hwTargetIdEq : (t : ConcreteTarget) -> hwTargetId (targetHardware t) = t
hwTargetIdEq _ = Refl

export
0 hwCapsEq : (t : ConcreteTarget) -> hwCaps (targetHardware t) = targetCaps t
hwCapsEq _ = Refl

export
Eq HwTarget where
  a == b = hwTargetId a == hwTargetId b

export
hwBackend : HwTarget -> BackendKind
hwBackend = targetBackend . hwTargetId

export
hwPageBytes : HwTarget -> Nat
hwPageBytes hw = case hwCaps hw of
  CapsCpu c   => pageSizeBytes c.pageSize
  CapsWasm64  => 65536
  CapsMetal g => pageSizeBytes g.pageSize
  CapsPtx g   => pageSizeBytes g.pageSize
  CapsTpu _   => 4096

export
hwCacheLineBytes : HwTarget -> Nat
hwCacheLineBytes hw = case hwCaps hw of
  CapsCpu c   => c.cacheLineBytes
  CapsWasm64  => 16
  CapsMetal g => g.cacheLineBytes
  CapsPtx g   => g.cacheLineBytes
  CapsTpu _   => 128

export
hwVectorBits : HwTarget -> Nat
hwVectorBits hw = case hwCaps hw of
  CapsCpu c   => c.vectorBits
  CapsWasm64  => 128
  CapsMetal g => g.vectorBits
  CapsPtx g   => g.vectorBits
  CapsTpu t   => t.vregSublanes * t.vregLanes * 32

export
hwWarpWidth : HwTarget -> Maybe Nat
hwWarpWidth hw = case hwCaps hw of
  CapsMetal g => Just g.warpWidth
  CapsPtx g   => Just g.warpWidth
  _           => Nothing

export
hwSharedMemBytes : HwTarget -> Maybe Nat
hwSharedMemBytes hw = case hwCaps hw of
  CapsMetal g => Just g.sharedMemBytes
  CapsPtx g   => Just g.sharedMemBytes
  _           => Nothing

export
hwMmaGeom : HwTarget -> Maybe MmaGeom
hwMmaGeom hw = case hwCaps hw of
  CapsCpu c   => c.mma
  CapsMetal g => g.mma
  CapsPtx g   => g.mma
  _           => Nothing

export
hwHasDmp : HwTarget -> Bool
hwHasDmp hw = case hwCaps hw of
  CapsCpu c => c.hasDmp
  _         => False

export
hwHasFastBmi2 : HwTarget -> Bool
hwHasFastBmi2 hw = case hwCaps hw of
  CapsCpu c => c.hasFastBmi2
  _         => False

export
hwHasFma : HwTarget -> Bool
hwHasFma hw = case hwCaps hw of
  CapsCpu c   => c.hasFma
  CapsWasm64  => False
  CapsMetal _ => True
  CapsPtx _   => True
  CapsTpu _   => True

export
hwHasUnifiedMemory : HwTarget -> Bool
hwHasUnifiedMemory hw = case hwCaps hw of
  CapsCpu c   => c.hasUnifiedMemory
  CapsMetal g => g.hasUnifiedMemory
  CapsPtx g   => g.hasUnifiedMemory
  _           => False

export
hwHasAsyncCopy : HwTarget -> Bool
hwHasAsyncCopy hw = case hwCaps hw of
  CapsMetal g => g.hasAsyncCopy
  CapsPtx g   => g.hasAsyncCopy
  CapsTpu _   => True
  _           => False

-- Named sealed hardware targets

export targetAppleHost : HwTarget
targetAppleHost = targetHardware (TgtMac MacHost)

export targetAppleM6 : HwTarget
targetAppleM6 = targetHardware (TgtMac MacM6)

export targetArm64Linux4K : HwTarget
targetArm64Linux4K = targetHardware (TgtArm64Linux Arm64Linux4K)

export targetArm64Linux16K : HwTarget
targetArm64Linux16K = targetHardware (TgtArm64Linux Arm64Linux16K)

export targetZen3 : HwTarget
targetZen3 = targetHardware (TgtX86 Zen3)

export targetWasm64 : HwTarget
targetWasm64 = targetHardware TgtWasm64

export targetMetalM6 : HwTarget
targetMetalM6 = targetHardware (TgtMetal MetalM6)

export targetPtxSm86 : HwTarget
targetPtxSm86 = targetHardware (TgtPtx PtxSm86)

export targetTpuV6e : HwTarget
targetTpuV6e = targetHardware (TgtTpu TpuTierV6e)

export targetTpuV7 : HwTarget
targetTpuV7 = targetHardware (TgtTpu TpuTierV7)

-- Total boundary display & LLVM descriptor functions (NEVER stored in HwTarget)

public export
backendName : BackendKind -> String
backendName BackendCpu    = "cpu"
backendName BackendWasm64 = "wasm64"
backendName BackendMetal  = "metal"
backendName BackendPTX    = "ptx"
backendName BackendTPU    = "tpu"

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
targetName (TgtMetal MetalM1)            = "metal-m1"
targetName (TgtMetal MetalM2)            = "metal-m2"
targetName (TgtMetal MetalM3)            = "metal-m3"
targetName (TgtMetal MetalM4)            = "metal-m4"
targetName (TgtMetal MetalM5)            = "metal-m5"
targetName (TgtMetal MetalM6)            = "metal-m6"
targetName (TgtPtx PtxSm86)              = "ptx-sm86"
targetName (TgtPtx PtxSm100a)            = "ptx-sm100a"
targetName (TgtPtx PtxSm120a)            = "ptx-sm120a"
targetName (TgtTpu TpuTierV6e)           = "tpu-v6e"
targetName (TgtTpu TpuTierV7)            = "tpu-v7"

public export
targetTriple : ConcreteTarget -> String
targetTriple (TgtMac _)        = "arm64-apple-macosx14.0"
targetTriple (TgtIos _)        = "arm64-apple-ios"
targetTriple (TgtArm64Linux _) = "aarch64-unknown-linux-gnu"
targetTriple (TgtX86 _)        = "x86_64-unknown-linux-gnu"
targetTriple TgtWasm64         = "wasm64-unknown-unknown"
targetTriple (TgtMetal _)      = "air64-apple-macos"
targetTriple (TgtPtx _)        = "nvptx64-nvidia-cuda"
targetTriple (TgtTpu TpuTierV6e) = "tpu-google-v6e"
targetTriple (TgtTpu TpuTierV7)  = "tpu-google-v7"

public export
targetCpuFlag : ConcreteTarget -> String
targetCpuFlag (TgtMac MacHost)              = "apple-m1"
targetCpuFlag (TgtMac MacM1)                = "apple-m1"
targetCpuFlag (TgtMac MacM2)                = "apple-m2"
targetCpuFlag (TgtMac MacM3)                = "apple-m3"
targetCpuFlag (TgtMac MacM4)                = "apple-m4"
targetCpuFlag (TgtMac MacM5)                = "apple-m5"
targetCpuFlag (TgtMac MacM6)                = "apple-m6"
targetCpuFlag (TgtIos IosIPad)              = "apple-m4"
targetCpuFlag (TgtIos IosIPhone18Pro)       = "apple-a20"
targetCpuFlag (TgtArm64Linux Arm64Linux4K)  = "generic"
targetCpuFlag (TgtArm64Linux Arm64Linux16K) = "cortex-a76"
targetCpuFlag (TgtX86 Zen3)                 = "znver3"
targetCpuFlag (TgtX86 Zen4)                 = "znver4"
targetCpuFlag (TgtX86 Zen5)                 = "znver5"
targetCpuFlag TgtWasm64                     = "generic"
targetCpuFlag (TgtMetal MetalM1)            = "metal3.0"
targetCpuFlag (TgtMetal MetalM2)            = "metal3.1"
targetCpuFlag (TgtMetal MetalM3)            = "metal3.1"
targetCpuFlag (TgtMetal MetalM4)            = "metal3.2"
targetCpuFlag (TgtMetal MetalM5)            = "metal3.2"
targetCpuFlag (TgtMetal MetalM6)            = "metal3.2"
targetCpuFlag (TgtPtx PtxSm86)              = "sm_86"
targetCpuFlag (TgtPtx PtxSm100a)            = "sm_100a"
targetCpuFlag (TgtPtx PtxSm120a)            = "sm_120a"
targetCpuFlag (TgtTpu TpuTierV6e)           = "tpu-v6e"
targetCpuFlag (TgtTpu TpuTierV7)            = "tpu-v7"

public export
targetFeatures : ConcreteTarget -> String
targetFeatures tid =
  let base = "+fp-armv8,+neon,+crc,+fullfp16,+dotprod,+rcpc,+lse,+lse2"
      sme  = base ++ ",+cssc,+faminmax,+sme,+sme2"
  in case tid of
       TgtMac MacHost              => base ++ ",-ssbs"
       TgtMac MacM1                => base
       TgtMac MacM2                => base ++ ",+bf16,+i8mm"
       TgtMac MacM3                => base ++ ",+bf16,+i8mm"
       TgtMac MacM4                => sme
       TgtMac MacM5                => sme ++ ",+mte"
       TgtMac MacM6                => sme ++ ",+mte"
       TgtIos IosIPad              => sme
       TgtIos IosIPhone18Pro       => sme
       TgtArm64Linux Arm64Linux4K  => "+v8a,+fp-armv8,+neon"
       TgtArm64Linux Arm64Linux16K => "+v8a,+fp-armv8,+neon,+crc,+dotprod,+lse,+rcpc"
       TgtX86 Zen3                 => "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,-avx512f"
       TgtX86 Zen4                 => "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,+avx512f,+avx512vl,+avx512bw,+avx512dq,+avx512vnni,+avx512bf16"
       TgtX86 Zen5                 => "+avx2,+fma,+bmi,+bmi2,+lzcnt,+popcnt,+movbe,+f16c,+cx16,+crc32,+adx,+avx512f,+avx512vl,+avx512bw,+avx512dq,+avx512vnni,+avx512bf16,+avx512vbmi,+avx512vbmi2"
       TgtWasm64                   => "+simd128,+bulk-memory,+tail-call"
       TgtMetal _                  => ""
       TgtPtx PtxSm86              => "+ptx80,+sm_86"
       TgtPtx PtxSm100a            => "+ptx86,+sm_100a"
       TgtPtx PtxSm120a            => "+ptx87,+sm_120a"
       TgtTpu _                    => ""

public export
targetDataLayout : ConcreteTarget -> String
targetDataLayout (TgtMac _)        = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
targetDataLayout (TgtIos _)        = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
targetDataLayout (TgtMetal _)      = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
targetDataLayout (TgtArm64Linux _) = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
targetDataLayout (TgtX86 _)        = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
targetDataLayout TgtWasm64         = "e-m:e-p:64:64-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20"
targetDataLayout (TgtPtx _)        = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-i128:128:128-f32:32:32-f64:64:64-v16:16:16-v32:32:32-v64:64:64-v128:128:128-n16:32:64"
targetDataLayout (TgtTpu _)        = ""

public export
0 hwTargetGeometrySound : (t : ConcreteTarget) -> TargetGeomValid (targetCaps t)
hwTargetGeometrySound = targetGeomValid

-- 2. Refined Rangeify 1D -> 2D Tile-Split Bijection & Non-Multiple Tail Guard

||| Refined Euclidean split of index `i` by tile width `S tm`:
||| `laneIdx` is bounded by `Fin (S tm)` and `exact` proves exact reconstruction.
public export
record TileSplit (tm, i : Nat) where
  constructor MkTileSplit
  blockIdx : Nat
  laneIdx  : Fin (S tm)
  0 exact  : blockIdx * S tm + finToNat laneIdx = i

data FinStep : (tm : Nat) -> Fin (S tm) -> Type where
  StepNext : (next : Fin (S tm)) -> (0 eq : finToNat next = S (finToNat r)) -> FinStep tm r
  StepWrap : (0 eq : S (finToNat r) = S tm) -> FinStep tm r

finStep : (tm : Nat) -> (r : Fin (S tm)) -> FinStep tm r
finStep Z     FZ     = StepWrap Refl
finStep (S _) FZ     = StepNext (FS FZ) Refl
finStep (S m) (FS r) = case finStep m r of
  StepNext next eq => StepNext (FS next) (cong S eq)
  StepWrap eq      => StepWrap (cong S eq)

0 plusSuccRight : (a, b : Nat) -> a + S b = S (a + b)
plusSuccRight Z     _ = Refl
plusSuccRight (S a) b = cong S (plusSuccRight a b)

0 plusZeroRight : (a : Nat) -> a + 0 = a
plusZeroRight Z     = Refl
plusZeroRight (S a) = cong S (plusZeroRight a)

0 plusCommNat : (a, b : Nat) -> a + b = b + a
plusCommNat Z     b = sym (plusZeroRight b)
plusCommNat (S a) b = rewrite plusCommNat a b in sym (plusSuccRight b a)

divModStep : (tm : Nat) -> TileSplit tm k -> TileSplit tm (S k)
divModStep tm (MkTileSplit q r eqk) = case finStep tm r of
  StepNext next eqNext =>
    MkTileSplit q next $
      rewrite eqNext in
      rewrite plusSuccRight (q * S tm) (finToNat r) in
      cong S eqk
  StepWrap eqWrap =>
    MkTileSplit (S q) FZ $
      trans (plusZeroRight (S tm + q * S tm))
        (trans (plusCommNat (S tm) (q * S tm))
          (trans (cong ((q * S tm) +) (sym eqWrap))
            (trans (plusSuccRight (q * S tm) (finToNat r)) (cong S eqk))))

||| Exact total Euclidean division by `S tm`, returning a refined `TileSplit`.
public export
divModTile : (tm, i : Nat) -> TileSplit tm i
divModTile _  Z     = MkTileSplit 0 FZ Refl
divModTile tm (S k) = divModStep tm (divModTile tm k)

0 ltNotLte : LTE (S a) b -> LTE b a -> Void
ltNotLte p q = succNotLTEpred (transitive p q)

0 plusCancelLeft : (c, a, b : Nat) -> c + a = c + b -> a = b
plusCancelLeft Z     _ _ eq = eq
plusCancelLeft (S c) a b eq = plusCancelLeft c a b (injective eq)

0 multAddLtSame : (tm, d, l1, l2 : Nat) -> LTE (S l1) (S tm) -> (S d) * S tm + l2 = l1 -> Void
multAddLtSame tm d l1 l2 lt1 eq =
  let ge1 : LTE (S tm) (S tm + (d * S tm + l2))
      ge1 = lteAddRight (S tm)
      eqAssoc : (S tm + (d * S tm + l2) = l1)
      eqAssoc = rewrite plusAssociative (S tm) (d * S tm) l2 in eq
  in ltNotLte lt1 (rewrite sym eqAssoc in ge1)

0 tileSplitInjectiveRaw : (tm, g1, l1, g2, l2 : Nat) ->
                          LTE (S l1) (S tm) -> LTE (S l2) (S tm) ->
                          g1 * S tm + l1 = g2 * S tm + l2 -> (g1 = g2, l1 = l2)
tileSplitInjectiveRaw _  Z      l1 Z      l2 _   _   eq = (Refl, eq)
tileSplitInjectiveRaw tm Z      l1 (S g)  l2 lt1 _   eq = void (multAddLtSame tm g l1 l2 lt1 (sym eq))
tileSplitInjectiveRaw tm (S g)  l1 Z      l2 _   lt2 eq = void (multAddLtSame tm g l2 l1 lt2 eq)
tileSplitInjectiveRaw tm (S g1) l1 (S g2) l2 lt1 lt2 eq =
  let eq' : (S tm + (g1 * S tm + l1) = S tm + (g2 * S tm + l2))
      eq' = rewrite plusAssociative (S tm) (g1 * S tm) l1 in
            rewrite plusAssociative (S tm) (g2 * S tm) l2 in eq
  in let (eg, el) = tileSplitInjectiveRaw tm g1 l1 g2 l2 lt1 lt2 (plusCancelLeft (S tm) _ _ eq')
     in (cong S eg, el)

0 finLtBound : (x : Fin n) -> LTE (S (finToNat x)) n
finLtBound FZ     = LTESucc LTEZero
finLtBound (FS x) = LTESucc (finLtBound x)

0 finEqFromNat : (x, y : Fin n) -> finToNat x = finToNat y -> x = y
finEqFromNat FZ     FZ     _  = Refl
finEqFromNat (FS x) (FS y) eq = cong FS (finEqFromNat x y (injective eq))

||| Distinct `(blockIdx, laneIdx)` pairs never collide on the same output slot.
public export
0 tileSplitInjective : (tm, g1, g2 : Nat) -> (l1, l2 : Fin (S tm)) ->
                       g1 * S tm + finToNat l1 = g2 * S tm + finToNat l2 ->
                       (g1 = g2, l1 = l2)
tileSplitInjective tm g1 g2 l1 l2 eq =
  let (eg, el) = tileSplitInjectiveRaw tm g1 (finToNat l1) g2 (finToNat l2)
                   (finLtBound l1) (finLtBound l2) eq
  in (eg, finEqFromNat l1 l2 el)

||| Converse round-trip: splitting `g * (S tm) + l` recovers `(g, l)` verbatim.
public export
0 tileSplitInverse : (tm, g : Nat) -> (l : Fin (S tm)) ->
                     ((divModTile tm (g * S tm + finToNat l)).blockIdx = g,
                      (divModTile tm (g * S tm + finToNat l)).laneIdx = l)
tileSplitInverse tm g l =
  tileSplitInjective tm
    (divModTile tm (g * S tm + finToNat l)).blockIdx g
    (divModTile tm (g * S tm + finToNat l)).laneIdx l
    (divModTile tm (g * S tm + finToNat l)).exact

||| Ceiling tile grid count for an arbitrary extent `n` and tile width `S tm`.
public export
ceilDivTile : (tm, n : Nat) -> Nat
ceilDivTile _  Z     = 0
ceilDivTile tm (S k) = S (divModTile tm k).blockIdx

0 divModStepMono : (tm : Nat) -> (s : TileSplit tm k) -> LTE s.blockIdx (divModStep tm s).blockIdx
divModStepMono tm (MkTileSplit q r eq) with (finStep tm r)
  _ | StepNext _ _ = reflexive {x = q}
  _ | StepWrap _   = lteSuccRight (reflexive {x = q})

0 blockIdxStepMono : (tm, k : Nat) -> LTE (divModTile tm k).blockIdx (divModTile tm (S k)).blockIdx
blockIdxStepMono tm k = divModStepMono tm (divModTile tm k)

0 blockIdxAddMono : (tm, i, d : Nat) -> LTE (divModTile tm i).blockIdx (divModTile tm (i + d)).blockIdx
blockIdxAddMono tm i Z     = rewrite plusZeroRight i in reflexive
blockIdxAddMono tm i (S d) =
  rewrite plusSuccRight i d in
  transitive (blockIdxAddMono tm i d) (blockIdxStepMono tm (i + d))

0 lteToAdd : LTE i j -> (d ** i + d = j)
lteToAdd LTEZero       = (_ ** Refl)
lteToAdd (LTESucc lte) = let (d ** eq) = lteToAdd lte in (d ** cong S eq)

0 divModBlockMono : (tm, i, j : Nat) -> LTE i j -> LTE (divModTile tm i).blockIdx (divModTile tm j).blockIdx
divModBlockMono tm i j lte =
  let (d ** eq) = lteToAdd lte
  in rewrite sym eq in blockIdxAddMono tm i d

||| Every in-bounds linear index `i < n` maps to a block strictly inside `ceilDivTile tm n`.
public export
0 tileGridCoversExtent : (tm, n, i : Nat) -> LTE (S i) n ->
                         LTE (S (divModTile tm i).blockIdx) (ceilDivTile tm n)
tileGridCoversExtent _  Z     _ lte         = absurd lte
tileGridCoversExtent tm (S k) i (LTESucc p) = LTESucc (divModBlockMono tm i k p)

0 finToNatNatToFinLT : (x, n : Nat) -> (0 lt : LTE (S x) n) -> finToNat (natToFinLT x {prf = lt}) = x
finToNatNatToFinLT _     Z     lt           = absurd lt
finToNatNatToFinLT Z     (S _) (LTESucc _)  = Refl
finToNatNatToFinLT (S x) (S n) (LTESucc lt) = cong S (finToNatNatToFinLT x n lt)

||| Non-multiple tail-guarded grid coverage: every `i < n` is hit by an in-grid `(g, l)`.
public export
0 tailGuardCoversAll : (tm, n, i : Nat) -> LTE (S i) n ->
                       (g : Fin (ceilDivTile tm n) **
                        (l : Fin (S tm) ** finToNat g * S tm + finToNat l = i))
tailGuardCoversAll tm n i lt =
  let gl = tileGridCoversExtent tm n i lt
  in (natToFinLT (divModTile tm i).blockIdx {prf = gl} **
      ((divModTile tm i).laneIdx **
       trans (cong (\x => x * S tm + finToNat (divModTile tm i).laneIdx)
                   (finToNatNatToFinLT (divModTile tm i).blockIdx (ceilDivTile tm n) gl))
             (divModTile tm i).exact))

||| Non-multiple tail-guarded injectivity: distinct active threads never write the same slot.
public export
0 tailGuardInjective : (tm, n, g1, g2 : Nat) -> (l1, l2 : Fin (S tm)) ->
                       LTE (S (g1 * S tm + finToNat l1)) n ->
                       LTE (S (g2 * S tm + finToNat l2)) n ->
                       g1 * S tm + finToNat l1 = g2 * S tm + finToNat l2 ->
                       (g1 = g2, l1 = l2)
tailGuardInjective tm _ g1 g2 l1 l2 _ _ = tileSplitInjective tm g1 g2 l1 l2

-- 3. IR-Connected GPU Admissibility & Memory-Safety Gate (Zero Wildcards)

||| Allocation kinds legal inside GPU kernels (local register scratch or shared SRAM).
public export
data GpuAllocKind : AllocKind -> Type where
  GpuAllocLocal  : GpuAllocKind AllocLocal
  GpuAllocShared : GpuAllocKind AllocShared

public export
decideGpuAllocKind : (a : AllocKind) -> Maybe (GpuAllocKind a)
decideGpuAllocKind AllocLocal         = Just GpuAllocLocal
decideGpuAllocKind AllocShared        = Just GpuAllocShared
decideGpuAllocKind AllocHeapUncounted = Nothing
decideGpuAllocKind AllocHeapObject    = Nothing
decideGpuAllocKind AllocBuffer        = Nothing
decideGpuAllocKind AllocIORef         = Nothing
decideGpuAllocKind AllocArena         = Nothing
decideGpuAllocKind AllocPeer          = Nothing
decideGpuAllocKind AllocBuilder       = Nothing
decideGpuAllocKind AllocCaf           = Nothing

public export
isGpuAllocKind : AllocKind -> Bool
isGpuAllocKind a = isJust (decideGpuAllocKind a)

||| Scalar element types legal inside Metal/PTX device kernels.
public export
data GpuScalarTy : Ty -> Type where
  GSUnit    : GpuScalarTy TUnit
  GSBool    : GpuScalarTy TBool
  GSInt     : (w : Width) -> (s : Signedness) -> GpuScalarTy (TInt w s)
  GSF64     : GpuScalarTy TF64
  GSF32     : GpuScalarTy TF32
  GSF16     : GpuScalarTy TF16
  GSBF16    : GpuScalarTy TBF16
  GSF8E4M3  : GpuScalarTy TF8E4M3
  GSF8E5M2  : GpuScalarTy TF8E5M2
  GSPacked4 : (k : Packed4Kind) -> GpuScalarTy (TPacked4 k)
  GSVec     : (n : Nat) -> GpuScalarTy a -> GpuScalarTy (TVec n a)

public export
decideGpuScalarTy : (t : Ty) -> Maybe (GpuScalarTy t)
decideGpuScalarTy TUnit         = Just GSUnit
decideGpuScalarTy TBool         = Just GSBool
decideGpuScalarTy (TInt w s)    = Just (GSInt w s)
decideGpuScalarTy TF64          = Just GSF64
decideGpuScalarTy TF32          = Just GSF32
decideGpuScalarTy TF16          = Just GSF16
decideGpuScalarTy TBF16         = Just GSBF16
decideGpuScalarTy TF8E4M3       = Just GSF8E4M3
decideGpuScalarTy TF8E5M2       = Just GSF8E5M2
decideGpuScalarTy (TPacked4 k)  = Just (GSPacked4 k)
decideGpuScalarTy (TVec n a)    = map (GSVec n) (decideGpuScalarTy a)
decideGpuScalarTy TChar         = Nothing
decideGpuScalarTy TBig          = Nothing
decideGpuScalarTy TStr          = Nothing
decideGpuScalarTy TBuilder      = Nothing
decideGpuScalarTy (TSum _)      = Nothing
decideGpuScalarTy (TProd _)     = Nothing
decideGpuScalarTy (TArray _ _)  = Nothing
decideGpuScalarTy (TLArray _ _) = Nothing
decideGpuScalarTy TBuffer       = Nothing
decideGpuScalarTy (TIORef _)    = Nothing
decideGpuScalarTy (TIOArray _)  = Nothing
decideGpuScalarTy (TClosure _)  = Nothing
decideGpuScalarTy (TMemo _)     = Nothing
decideGpuScalarTy (THolePtr _)  = Nothing
decideGpuScalarTy TReuseTok     = Nothing
decideGpuScalarTy (TFin _)      = Nothing

public export
isGpuScalarTy : Ty -> Bool
isGpuScalarTy t = isJust (decideGpuScalarTy t)

||| Parameter types legal at a Metal/PTX kernel boundary.
public export
data GpuParamTy : Ty -> Type where
  GpuParamScalar : GpuScalarTy t -> GpuParamTy t
  GpuParamArray  : (r : Nat) -> GpuScalarTy el -> GpuParamTy (TArray r el)
  GpuParamLArray : (r : Nat) -> GpuScalarTy el -> GpuParamTy (TLArray r el)

public export
decideGpuParamTy : (t : Ty) -> Maybe (GpuParamTy t)
decideGpuParamTy (TArray r el)  = map (GpuParamArray r) (decideGpuScalarTy el)
decideGpuParamTy (TLArray r el) = map (GpuParamLArray r) (decideGpuScalarTy el)
decideGpuParamTy TUnit          = Just (GpuParamScalar GSUnit)
decideGpuParamTy TBool          = Just (GpuParamScalar GSBool)
decideGpuParamTy (TInt w s)     = Just (GpuParamScalar (GSInt w s))
decideGpuParamTy TF64           = Just (GpuParamScalar GSF64)
decideGpuParamTy TF32           = Just (GpuParamScalar GSF32)
decideGpuParamTy TF16           = Just (GpuParamScalar GSF16)
decideGpuParamTy TBF16          = Just (GpuParamScalar GSBF16)
decideGpuParamTy TF8E4M3        = Just (GpuParamScalar GSF8E4M3)
decideGpuParamTy TF8E5M2        = Just (GpuParamScalar GSF8E5M2)
decideGpuParamTy (TPacked4 k)   = Just (GpuParamScalar (GSPacked4 k))
decideGpuParamTy (TVec n a)     = map (GpuParamScalar . GSVec n) (decideGpuScalarTy a)
decideGpuParamTy TChar          = Nothing
decideGpuParamTy TBig           = Nothing
decideGpuParamTy TStr           = Nothing
decideGpuParamTy TBuilder       = Nothing
decideGpuParamTy (TSum _)       = Nothing
decideGpuParamTy (TProd _)      = Nothing
decideGpuParamTy TBuffer        = Nothing
decideGpuParamTy (TIORef _)     = Nothing
decideGpuParamTy (TIOArray _)   = Nothing
decideGpuParamTy (TClosure _)   = Nothing
decideGpuParamTy (TMemo _)      = Nothing
decideGpuParamTy (THolePtr _)   = Nothing
decideGpuParamTy TReuseTok      = Nothing
decideGpuParamTy (TFin _)       = Nothing

public export
deviceElement : Ty -> Ty
deviceElement (TArray _ el)  = el
deviceElement (TLArray _ el) = el
deviceElement t              = t

public export
isGpuParamTy : Ty -> Bool
isGpuParamTy t = isJust (decideGpuParamTy t)

0 decideGpuScalarComplete : {t : Ty} -> GpuScalarTy t -> isJust (decideGpuScalarTy t) = True
decideGpuScalarComplete GSUnit        = Refl
decideGpuScalarComplete GSBool        = Refl
decideGpuScalarComplete (GSInt _ _)   = Refl
decideGpuScalarComplete GSF64         = Refl
decideGpuScalarComplete GSF32         = Refl
decideGpuScalarComplete GSF16         = Refl
decideGpuScalarComplete GSBF16        = Refl
decideGpuScalarComplete GSF8E4M3      = Refl
decideGpuScalarComplete GSF8E5M2      = Refl
decideGpuScalarComplete (GSPacked4 _) = Refl
decideGpuScalarComplete (GSVec n {a} g) with (decideGpuScalarTy a) proof eq
  _ | Just _  = Refl
  _ | Nothing = absurd (trans (sym (decideGpuScalarComplete g)) (cong isJust eq))

0 gpuScalarTyIsParam : GpuScalarTy t -> isGpuParamTy t = True
gpuScalarTyIsParam GSUnit        = Refl
gpuScalarTyIsParam GSBool        = Refl
gpuScalarTyIsParam (GSInt _ _)   = Refl
gpuScalarTyIsParam GSF64         = Refl
gpuScalarTyIsParam GSF32         = Refl
gpuScalarTyIsParam GSF16         = Refl
gpuScalarTyIsParam GSBF16        = Refl
gpuScalarTyIsParam GSF8E4M3      = Refl
gpuScalarTyIsParam GSF8E5M2      = Refl
gpuScalarTyIsParam (GSPacked4 _) = Refl
gpuScalarTyIsParam (GSVec _ {a} g') with (decideGpuScalarTy a) proof eq
  _ | Just _  = Refl
  _ | Nothing = absurd (trans (sym (decideGpuScalarComplete g')) (cong isJust eq))

public export
0 gpuScalarIsParamTy : (t : Ty) -> isGpuScalarTy t = True -> isGpuParamTy t = True
gpuScalarIsParamTy t ok with (decideGpuScalarTy t)
  _ | Nothing = absurd ok
  _ | Just g  = gpuScalarTyIsParam g

||| Exhaustive closed set of operations legal in Metal and PTX kernels.
||| `OpAlloc` additionally requires a `GpuAllocKind` (`AllocLocal` or `AllocShared`).
public export
gpuOpAllowed : Op -> Bool
gpuOpAllowed OpConst       = True
gpuOpAllowed OpAlu         = True
gpuOpAllowed OpCast        = True
gpuOpAllowed OpWhere       = True
gpuOpAllowed OpJump        = True
gpuOpAllowed OpSwitch      = True
gpuOpAllowed OpReturn      = True
gpuOpAllowed OpCall        = False
gpuOpAllowed OpTailCall    = False
gpuOpAllowed OpGuard       = False
gpuOpAllowed OpCrash       = False
gpuOpAllowed OpCon         = False
gpuOpAllowed OpField       = False
gpuOpAllowed OpTag         = False
gpuOpAllowed OpLambda      = False
gpuOpAllowed OpApply       = False
gpuOpAllowed OpMemoDelay   = False
gpuOpAllowed OpMemoForce   = False
gpuOpAllowed OpArrayBuild  = False
gpuOpAllowed OpArrayIndex  = True
gpuOpAllowed OpArrayView   = True
gpuOpAllowed OpRange       = True
gpuOpAllowed OpReduce      = True
gpuOpAllowed OpBarrier     = True
gpuOpAllowed OpAlloc       = True
gpuOpAllowed OpLoad        = True
gpuOpAllowed OpStore       = True
gpuOpAllowed OpExchange    = False
gpuOpAllowed OpArrayUpdate = False
gpuOpAllowed OpShuffle     = True
gpuOpAllowed OpDup         = False
gpuOpAllowed OpDrop        = False
gpuOpAllowed OpIsUnique    = False
gpuOpAllowed OpReset       = False
gpuOpAllowed OpReuse       = False
gpuOpAllowed OpHole        = False
gpuOpAllowed OpFrameOp     = False
gpuOpAllowed OpExtCall     = False

public export
0 gpuScalarTyStorage : (tenv : TypeEnv) -> GpuScalarTy t -> (isSendTy tenv t = True, isManagedTy t = False)
gpuScalarTyStorage _ GSUnit        = (Refl, Refl)
gpuScalarTyStorage _ GSBool        = (Refl, Refl)
gpuScalarTyStorage _ (GSInt _ _)   = (Refl, Refl)
gpuScalarTyStorage _ GSF64         = (Refl, Refl)
gpuScalarTyStorage _ GSF32         = (Refl, Refl)
gpuScalarTyStorage _ GSF16         = (Refl, Refl)
gpuScalarTyStorage _ GSBF16        = (Refl, Refl)
gpuScalarTyStorage _ GSF8E4M3      = (Refl, Refl)
gpuScalarTyStorage _ GSF8E5M2      = (Refl, Refl)
gpuScalarTyStorage _ (GSPacked4 _) = (Refl, Refl)
gpuScalarTyStorage e (GSVec _ g)   = gpuScalarTyStorage e g

public export
0 gpuScalarStorage : (tenv : TypeEnv) -> (t : Ty) ->
                     isGpuScalarTy t = True -> (isSendTy tenv t = True, isManagedTy t = False)
gpuScalarStorage tenv t ok with (decideGpuScalarTy t)
  _ | Just g  = gpuScalarTyStorage tenv g
  _ | Nothing = absurd ok

public export
0 gpuParamTyStorage : (tenv : TypeEnv) -> GpuParamTy t ->
                      (isSendTy tenv t = True, isManagedTy (deviceElement t) = False)
gpuParamTyStorage e (GpuParamScalar g) =
  let (s, m) = gpuScalarTyStorage e g
  in case g of
    GSUnit        => (s, m)
    GSBool        => (s, m)
    GSInt _ _     => (s, m)
    GSF64         => (s, m)
    GSF32         => (s, m)
    GSF16         => (s, m)
    GSBF16        => (s, m)
    GSF8E4M3      => (s, m)
    GSF8E5M2      => (s, m)
    GSPacked4 _   => (s, m)
    GSVec _ _     => (s, m)
gpuParamTyStorage e (GpuParamArray _ g)  = gpuScalarTyStorage e g
gpuParamTyStorage e (GpuParamLArray _ g) = gpuScalarTyStorage e g

public export
0 gpuParamStorage : (tenv : TypeEnv) -> (t : Ty) ->
                    isGpuParamTy t = True -> (isSendTy tenv t = True, isManagedTy (deviceElement t) = False)
gpuParamStorage tenv t ok with (decideGpuParamTy t)
  _ | Just p  = gpuParamTyStorage tenv p
  _ | Nothing = absurd ok

-- 4. Exhaustive Apple Silicon DMP Heap-Pointer Predicate (Zero Wildcard)

public export
isDmpPtrTy : Ty -> Bool
isDmpPtrTy TUnit         = False
isDmpPtrTy TBool         = False
isDmpPtrTy (TInt _ _)    = False
isDmpPtrTy TF64          = False
isDmpPtrTy TChar         = False
isDmpPtrTy TBig          = True
isDmpPtrTy TStr          = True
isDmpPtrTy TBuilder      = False
isDmpPtrTy (TSum _)      = True
isDmpPtrTy (TProd _)     = False
isDmpPtrTy (TArray _ _)  = True
isDmpPtrTy (TLArray _ _) = True
isDmpPtrTy TBuffer       = True
isDmpPtrTy (TIORef _)    = True
isDmpPtrTy (TIOArray _)  = True
isDmpPtrTy (TClosure _)  = True
isDmpPtrTy (TMemo _)     = True
isDmpPtrTy (THolePtr _)  = False
isDmpPtrTy TReuseTok     = False
isDmpPtrTy TF32          = False
isDmpPtrTy TF16          = False
isDmpPtrTy TBF16         = False
isDmpPtrTy TF8E4M3       = False
isDmpPtrTy TF8E5M2       = False
isDmpPtrTy (TPacked4 _)  = False
isDmpPtrTy (TVec _ _)    = False
isDmpPtrTy (TFin _)      = False

-- 5. Semigroup / Monoid / Commutative Monoid Reduction Hierarchy Connected to AcOp

public export
record ReduceSemigroup (a : Type) where
  constructor MkReduceSemigroup
  op      : a -> a -> a
  0 assoc : (x, y, z : a) -> op (op x y) z = op x (op y z)

public export
record ReduceMonoid (a : Type) where
  constructor MkReduceMonoid
  semi      : ReduceSemigroup a
  ident     : a
  0 leftId  : (x : a) -> semi.op ident x = x
  0 rightId : (x : a) -> semi.op x ident = x

public export
record CommReduceMonoid (a : Type) where
  constructor MkCommReduceMonoid
  mon    : ReduceMonoid a
  0 comm : (x, y : a) -> mon.semi.op x y = mon.semi.op y x

public export
data ReduceTree : Type -> Type where
  RTLeaf : a -> ReduceTree a
  RTNode : ReduceTree a -> ReduceTree a -> ReduceTree a

public export
evalTree : (a -> a -> a) -> ReduceTree a -> a
evalTree _  (RTLeaf x)   = x
evalTree op (RTNode l r) = op (evalTree op l) (evalTree op r)

public export
flattenTree : ReduceTree a -> List a
flattenTree (RTLeaf x)   = [x]
flattenTree (RTNode l r) = flattenTree l ++ flattenTree r

0 foldlApp : (op : a -> a -> a) -> (acc : a) -> (xs, ys : List a) ->
             foldl op acc (xs ++ ys) = foldl op (foldl op acc xs) ys
foldlApp _  _   []        _  = Refl
foldlApp op acc (x :: xs) ys = foldlApp op (op acc x) xs ys

||| Semigroup tree-reassociation law (requires only associativity, no identity).
public export
0 treeReduceSemiFold : (s : ReduceSemigroup a) -> (acc : a) -> (t : ReduceTree a) ->
                       foldl s.op acc (flattenTree t) = s.op acc (evalTree s.op t)
treeReduceSemiFold _ _   (RTLeaf _)   = Refl
treeReduceSemiFold s acc (RTNode l r) =
  rewrite foldlApp s.op acc (flattenTree l) (flattenTree r) in
  rewrite treeReduceSemiFold s acc l in
  rewrite treeReduceSemiFold s (s.op acc (evalTree s.op l)) r in
  s.assoc acc (evalTree s.op l) (evalTree s.op r)

||| Monoid parallel tree-reduction equals sequential left-fold.
public export
0 treeReduceEqSeqFold : (m : ReduceMonoid a) -> (t : ReduceTree a) ->
                        evalTree m.semi.op t = foldl m.semi.op m.ident (flattenTree t)
treeReduceEqSeqFold m t =
  rewrite treeReduceSemiFold m.semi m.ident t in sym (m.leftId (evalTree m.semi.op t))

public export
allIdentTree : a -> ReduceTree a -> Type
allIdentTree idt (RTLeaf x)   = x = idt
allIdentTree idt (RTNode l r) = (allIdentTree idt l, allIdentTree idt r)

0 evalAllIdent : (m : ReduceMonoid a) -> (p : ReduceTree a) -> allIdentTree m.ident p ->
                 evalTree m.semi.op p = m.ident
evalAllIdent _ (RTLeaf _)   eq       = eq
evalAllIdent m (RTNode l r) (pl, pr) =
  rewrite evalAllIdent m l pl in
  rewrite evalAllIdent m r pr in
  m.leftId m.ident

||| Inactive-lane identity padding preserves tree reductions.
public export
0 paddedTreeReduceSound : (m : ReduceMonoid a) -> (active, pad : ReduceTree a) ->
                          allIdentTree m.ident pad ->
                          evalTree m.semi.op (RTNode active pad) =
                          foldl m.semi.op m.ident (flattenTree active)
paddedTreeReduceSound m active pad okPad =
  rewrite evalAllIdent m pad okPad in
  rewrite m.rightId (evalTree m.semi.op active) in
  treeReduceEqSeqFold m active

||| Lane-XOR butterfly swap permutation on a binary warp reduction tree.
public export
butterflySwap : List Bool -> ReduceTree a -> ReduceTree a
butterflySwap []            t            = t
butterflySwap _             (RTLeaf x)   = RTLeaf x
butterflySwap (False :: ms) (RTNode l r) = RTNode (butterflySwap ms l) (butterflySwap ms r)
butterflySwap (True  :: ms) (RTNode l r) = RTNode (butterflySwap ms r) (butterflySwap ms l)

||| Commutative-monoid butterfly permutation invariance (`shfl.sync.bfly`).
public export
0 butterflyPermSound : (cm : CommReduceMonoid a) -> (mask : List Bool) -> (t : ReduceTree a) ->
                       evalTree cm.mon.semi.op (butterflySwap mask t) =
                       foldl cm.mon.semi.op cm.mon.ident (flattenTree t)
butterflyPermSound cm []            t            = treeReduceEqSeqFold cm.mon t
butterflyPermSound cm (_ :: _)      (RTLeaf x)   = sym (cm.mon.leftId x)
butterflyPermSound cm (False :: ms) (RTNode l r) =
  rewrite butterflyPermSound cm ms l in
  rewrite butterflyPermSound cm ms r in
  rewrite sym (treeReduceEqSeqFold cm.mon l) in
  rewrite sym (treeReduceEqSeqFold cm.mon r) in
  treeReduceEqSeqFold cm.mon (RTNode l r)
butterflyPermSound cm (True  :: ms) (RTNode l r) =
  rewrite butterflyPermSound cm ms r in
  rewrite butterflyPermSound cm ms l in
  rewrite sym (treeReduceEqSeqFold cm.mon r) in
  rewrite sym (treeReduceEqSeqFold cm.mon l) in
  rewrite cm.comm (evalTree cm.mon.semi.op r) (evalTree cm.mon.semi.op l) in
  treeReduceEqSeqFold cm.mon (RTNode l r)

-- Machine-type commutative monoid witnesses connected directly to `AcOp`

0 boolAndAssoc : (x, y, z : Bool) -> ((x && y) && z) = (x && (y && z))
boolAndAssoc False _ _ = Refl
boolAndAssoc True  _ _ = Refl

0 boolAndRightId : (x : Bool) -> (x && True) = x
boolAndRightId False = Refl
boolAndRightId True  = Refl

0 boolAndComm : (x, y : Bool) -> (x && y) = (y && x)
boolAndComm False False = Refl
boolAndComm False True  = Refl
boolAndComm True  False = Refl
boolAndComm True  True  = Refl

public export
boolAndCommMonoid : CommReduceMonoid Bool
boolAndCommMonoid = MkCommReduceMonoid
  (MkReduceMonoid (MkReduceSemigroup (\a, b => a && b) boolAndAssoc) True (\_ => Refl) boolAndRightId)
  boolAndComm

0 boolOrAssoc : (x, y, z : Bool) -> ((x || y) || z) = (x || (y || z))
boolOrAssoc False _ _ = Refl
boolOrAssoc True  _ _ = Refl

0 boolOrRightId : (x : Bool) -> (x || False) = x
boolOrRightId False = Refl
boolOrRightId True  = Refl

0 boolOrComm : (x, y : Bool) -> (x || y) = (y || x)
boolOrComm False False = Refl
boolOrComm False True  = Refl
boolOrComm True  False = Refl
boolOrComm True  True  = Refl

public export
boolOrCommMonoid : CommReduceMonoid Bool
boolOrCommMonoid = MkCommReduceMonoid
  (MkReduceMonoid (MkReduceSemigroup (\a, b => a || b) boolOrAssoc) False (\_ => Refl) boolOrRightId)
  boolOrComm

public export
boolXor : Bool -> Bool -> Bool
boolXor False b = b
boolXor True  b = not b

0 boolXorAssoc : (x, y, z : Bool) -> boolXor (boolXor x y) z = boolXor x (boolXor y z)
boolXorAssoc False _     _     = Refl
boolXorAssoc True  False _     = Refl
boolXorAssoc True  True  False = Refl
boolXorAssoc True  True  True  = Refl

0 boolXorRightId : (x : Bool) -> boolXor x False = x
boolXorRightId False = Refl
boolXorRightId True  = Refl

0 boolXorComm : (x, y : Bool) -> boolXor x y = boolXor y x
boolXorComm False False = Refl
boolXorComm False True  = Refl
boolXorComm True  False = Refl
boolXorComm True  True  = Refl

public export
boolXorCommMonoid : CommReduceMonoid Bool
boolXorCommMonoid = MkCommReduceMonoid
  (MkReduceMonoid (MkReduceSemigroup boolXor boolXorAssoc) False (\_ => Refl) boolXorRightId)
  boolXorComm

public export
acOpBoolMonoid : AcOp -> Maybe (CommReduceMonoid Bool)
acOpBoolMonoid AcAnd = Just boolAndCommMonoid
acOpBoolMonoid AcOr  = Just boolOrCommMonoid
acOpBoolMonoid AcXor = Just boolXorCommMonoid
acOpBoolMonoid AcMin = Just boolAndCommMonoid
acOpBoolMonoid AcMax = Just boolOrCommMonoid
acOpBoolMonoid AcAdd = Nothing
acOpBoolMonoid AcMul = Nothing

-- Fixed-width unsigned modular `Fin (S m)` machine-word instances (`u8`, `u16`, `u32`, `u64`)

public export
finAdd : {m : _} -> Fin (S m) -> Fin (S m) -> Fin (S m)
finAdd {m} x y = (divModTile m (finToNat x + finToNat y)).laneIdx

0 laneIdxAddMod : (m, q, a : Nat) -> (divModTile m (q * S m + a)).laneIdx = (divModTile m a).laneIdx
laneIdxAddMod m q a with (divModTile m a)
  _ | MkTileSplit sb sl sexact =
    let eq1  : (q * S m + a = q * S m + (sb * S m + finToNat sl))
        eq1  = cong (q * S m +) (sym sexact)
        eq2  : (q * S m + (sb * S m + finToNat sl) = (q * S m + sb * S m) + finToNat sl)
        eq2  = plusAssociative (q * S m) (sb * S m) (finToNat sl)
        eq3  : ((q * S m + sb * S m) + finToNat sl = (q + sb) * S m + finToNat sl)
        eq3  = cong (+ finToNat sl) (sym (multDistributesOverPlusLeft q sb (S m)))
        eqAll : (q * S m + a = (q + sb) * S m + finToNat sl)
        eqAll = trans eq1 (trans eq2 eq3)
    in trans (cong (\k => (divModTile m k).laneIdx) eqAll)
             (Builtin.snd (tileSplitInverse m (q + sb) sl))

0 finAddComm : {m : _} -> (x, y : Fin (S m)) -> finAdd x y = finAdd y x
finAddComm x y = cong (\k => (divModTile m k).laneIdx) (plusCommNat (finToNat x) (finToNat y))

0 finAddLeftId : {m : _} -> (x : Fin (S m)) -> finAdd FZ x = x
finAddLeftId {m} x = Builtin.snd (tileSplitInverse m 0 x)

0 finAddRightId : {m : _} -> (x : Fin (S m)) -> finAdd x FZ = x
finAddRightId x = trans (finAddComm x FZ) (finAddLeftId x)

0 finAddAssoc : {m : _} -> (x, y, z : Fin (S m)) -> finAdd (finAdd x y) z = finAdd x (finAdd y z)
finAddAssoc {m} x y z =
  let sxy = divModTile m (finToNat x + finToNat y)
      syz = divModTile m (finToNat y + finToNat z)
      eqSumL : ((finToNat x + finToNat y) + finToNat z = sxy.blockIdx * S m + (finToNat sxy.laneIdx + finToNat z))
      eqSumL = trans (cong (+ finToNat z) (sym sxy.exact))
                     (sym (plusAssociative (sxy.blockIdx * S m) (finToNat sxy.laneIdx) (finToNat z)))
      eqL : (finAdd (finAdd x y) z = (divModTile m ((finToNat x + finToNat y) + finToNat z)).laneIdx)
      eqL = trans (sym (laneIdxAddMod m sxy.blockIdx (finToNat sxy.laneIdx + finToNat z)))
                  (cong (\k => (divModTile m k).laneIdx) (sym eqSumL))
      eqSumR : (finToNat x + (finToNat y + finToNat z) = syz.blockIdx * S m + (finToNat syz.laneIdx + finToNat x))
      eqSumR = trans (cong (finToNat x +) (sym syz.exact))
                     (trans (plusCommNat (finToNat x) (syz.blockIdx * S m + finToNat syz.laneIdx))
                            (sym (plusAssociative (syz.blockIdx * S m) (finToNat syz.laneIdx) (finToNat x))))
      eqR : (finAdd x (finAdd y z) = (divModTile m (finToNat x + (finToNat y + finToNat z))).laneIdx)
      eqR = trans (cong (\k => (divModTile m k).laneIdx) (plusCommNat (finToNat x) (finToNat syz.laneIdx)))
                  (trans (sym (laneIdxAddMod m syz.blockIdx (finToNat syz.laneIdx + finToNat x)))
                         (cong (\k => (divModTile m k).laneIdx) (sym eqSumR)))
  in trans eqL (trans (cong (\k => (divModTile m k).laneIdx)
                        (sym (plusAssociative (finToNat x) (finToNat y) (finToNat z))))
                      (sym eqR))

public export
finAddCommMonoid : (m : Nat) -> CommReduceMonoid (Fin (S m))
finAddCommMonoid m = MkCommReduceMonoid
  (MkReduceMonoid (MkReduceSemigroup (finAdd {m}) finAddAssoc) FZ finAddLeftId finAddRightId)
  finAddComm

public export
finMin : Fin n -> Fin n -> Fin n
finMin FZ     _      = FZ
finMin _      FZ     = FZ
finMin (FS x) (FS y) = FS (finMin x y)

0 finMinAssoc : (x, y, z : Fin n) -> finMin (finMin x y) z = finMin x (finMin y z)
finMinAssoc FZ     _      _      = Refl
finMinAssoc (FS _) FZ     _      = Refl
finMinAssoc (FS _) (FS _) FZ     = Refl
finMinAssoc (FS x) (FS y) (FS z) = cong FS (finMinAssoc x y z)

0 finMinComm : (x, y : Fin n) -> finMin x y = finMin y x
finMinComm FZ     FZ     = Refl
finMinComm FZ     (FS _) = Refl
finMinComm (FS _) FZ     = Refl
finMinComm (FS x) (FS y) = cong FS (finMinComm x y)

0 finMinLeftId : {m : _} -> (x : Fin (S m)) -> finMin Data.Fin.last x = x
finMinLeftId {m = Z}   FZ     = Refl
finMinLeftId {m = S _} FZ     = Refl
finMinLeftId {m = S _} (FS x) = cong FS (finMinLeftId x)

0 finMinRightId : {m : _} -> (x : Fin (S m)) -> finMin x Data.Fin.last = x
finMinRightId x = trans (finMinComm x Data.Fin.last) (finMinLeftId x)

public export
finMinCommMonoid : (m : Nat) -> CommReduceMonoid (Fin (S m))
finMinCommMonoid m = MkCommReduceMonoid
  (MkReduceMonoid (MkReduceSemigroup finMin finMinAssoc) Data.Fin.last finMinLeftId finMinRightId)
  finMinComm

public export
finMax : Fin n -> Fin n -> Fin n
finMax FZ     y      = y
finMax x      FZ     = x
finMax (FS x) (FS y) = FS (finMax x y)

0 finMaxAssoc : (x, y, z : Fin n) -> finMax (finMax x y) z = finMax x (finMax y z)
finMaxAssoc FZ     _      _      = Refl
finMaxAssoc (FS _) FZ     _      = Refl
finMaxAssoc (FS _) (FS _) FZ     = Refl
finMaxAssoc (FS x) (FS y) (FS z) = cong FS (finMaxAssoc x y z)

0 finMaxComm : (x, y : Fin n) -> finMax x y = finMax y x
finMaxComm FZ     FZ     = Refl
finMaxComm FZ     (FS _) = Refl
finMaxComm (FS _) FZ     = Refl
finMaxComm (FS x) (FS y) = cong FS (finMaxComm x y)

0 finMaxRightId : (x : Fin (S m)) -> finMax x FZ = x
finMaxRightId FZ     = Refl
finMaxRightId (FS _) = Refl

public export
finMaxCommMonoid : (m : Nat) -> CommReduceMonoid (Fin (S m))
finMaxCommMonoid m = MkCommReduceMonoid
  (MkReduceMonoid (MkReduceSemigroup finMax finMaxAssoc) FZ (\_ => Refl) finMaxRightId)
  finMaxComm

public export
acOpFinMonoid : (m : Nat) -> AcOp -> Maybe (CommReduceMonoid (Fin (S m)))
acOpFinMonoid m AcAdd = Just (finAddCommMonoid m)
acOpFinMonoid m AcMin = Just (finMinCommMonoid m)
acOpFinMonoid m AcMax = Just (finMaxCommMonoid m)
acOpFinMonoid _ AcMul = Nothing
acOpFinMonoid _ AcAnd = Nothing
acOpFinMonoid _ AcOr  = Nothing
acOpFinMonoid _ AcXor = Nothing
