-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The same target travels from an array request to the emitted product.
||| A shared instruction protocol never makes two products interchangeable.
module Array.Gpu

import Data.List
import Data.String
import Decidable.Equality

%default total

public export data AppleFamily = Apple10 | Apple11
public export data BlackwellArch = Sm100a | Sm103a
public export data MetalTier = MetalM2 | MetalFamily AppleFamily
public export data PtxTier = PtxSm86 | PtxBlackwell BlackwellArch
public export data GpuProfileId = ProfMetal MetalTier | ProfPtx PtxTier

public export
allPtxTiers : List PtxTier
allPtxTiers = [PtxSm86, PtxBlackwell Sm100a, PtxBlackwell Sm103a]

public export
allGpuProfiles : List GpuProfileId
allGpuProfiles = map ProfMetal [MetalM2, MetalFamily Apple10, MetalFamily Apple11] ++ map ProfPtx allPtxTiers

||| Target and profile bytes are permanent. A retired byte stays vacant.
public export
gpuTargetCode : GpuProfileId -> Bits8
gpuTargetCode (ProfMetal MetalM2)                 = 16
gpuTargetCode (ProfPtx PtxSm86)                   = 21
gpuTargetCode (ProfPtx (PtxBlackwell Sm100a))     = 22
gpuTargetCode (ProfMetal (MetalFamily Apple10))   = 26
gpuTargetCode (ProfMetal (MetalFamily Apple11))   = 27
gpuTargetCode (ProfPtx (PtxBlackwell Sm103a))     = 28

public export
gpuProfileCode : GpuProfileId -> Bits8
gpuProfileCode (ProfMetal MetalM2)                 = 1
gpuProfileCode (ProfPtx PtxSm86)                   = 3
gpuProfileCode (ProfPtx (PtxBlackwell Sm100a))     = 4
gpuProfileCode (ProfMetal (MetalFamily Apple10))   = 6
gpuProfileCode (ProfMetal (MetalFamily Apple11))   = 7
gpuProfileCode (ProfPtx (PtxBlackwell Sm103a))     = 8

public export
Eq GpuProfileId where
  a == b = gpuTargetCode a == gpuTargetCode b

public export
DecEq GpuProfileId where
  decEq (ProfMetal _) (ProfPtx _) = No (\case Refl impossible)
  decEq (ProfPtx _) (ProfMetal _) = No (\case Refl impossible)
  decEq (ProfMetal MetalM2) (ProfMetal MetalM2) = Yes Refl
  decEq (ProfMetal MetalM2) (ProfMetal (MetalFamily _)) = No (\case Refl impossible)
  decEq (ProfMetal (MetalFamily _)) (ProfMetal MetalM2) = No (\case Refl impossible)
  decEq (ProfMetal (MetalFamily Apple10)) (ProfMetal (MetalFamily Apple10)) = Yes Refl
  decEq (ProfMetal (MetalFamily Apple11)) (ProfMetal (MetalFamily Apple11)) = Yes Refl
  decEq (ProfMetal (MetalFamily Apple10)) (ProfMetal (MetalFamily Apple11)) = No (\case Refl impossible)
  decEq (ProfMetal (MetalFamily Apple11)) (ProfMetal (MetalFamily Apple10)) = No (\case Refl impossible)
  decEq (ProfPtx PtxSm86) (ProfPtx PtxSm86) = Yes Refl
  decEq (ProfPtx PtxSm86) (ProfPtx (PtxBlackwell _)) = No (\case Refl impossible)
  decEq (ProfPtx (PtxBlackwell _)) (ProfPtx PtxSm86) = No (\case Refl impossible)
  decEq (ProfPtx (PtxBlackwell Sm100a)) (ProfPtx (PtxBlackwell Sm100a)) = Yes Refl
  decEq (ProfPtx (PtxBlackwell Sm103a)) (ProfPtx (PtxBlackwell Sm103a)) = Yes Refl
  decEq (ProfPtx (PtxBlackwell Sm100a)) (ProfPtx (PtxBlackwell Sm103a)) = No (\case Refl impossible)
  decEq (ProfPtx (PtxBlackwell Sm103a)) (ProfPtx (PtxBlackwell Sm100a)) = No (\case Refl impossible)

public export
Eq MetalTier where
  a == b = ProfMetal a == ProfMetal b

public export
Eq PtxTier where
  a == b = ProfPtx a == ProfPtx b

public export
Show GpuProfileId where
  show (ProfMetal MetalM2)               = "metal-m2-max"
  show (ProfMetal (MetalFamily Apple10)) = "metal-apple10"
  show (ProfMetal (MetalFamily Apple11)) = "metal-apple11"
  show (ProfPtx PtxSm86)                 = "nvidia-ampere-86"
  show (ProfPtx (PtxBlackwell Sm100a))   = "nvidia-blackwell-100"
  show (ProfPtx (PtxBlackwell Sm103a))   = "nvidia-blackwell-103"

public export
parseGpuProfile : String -> Maybe GpuProfileId
parseGpuProfile name = find (\p => show p == name) allGpuProfiles

public export
ptxArch : PtxTier -> String
ptxArch PtxSm86 = "sm_86"
ptxArch (PtxBlackwell Sm100a) = "sm_100a"
ptxArch (PtxBlackwell Sm103a) = "sm_103a"

public export
ptxIsa : PtxTier -> String
ptxIsa PtxSm86 = "8.0"
ptxIsa (PtxBlackwell Sm100a) = "8.7"
ptxIsa (PtxBlackwell Sm103a) = "8.8"

public export
gpuLanguageCode : GpuProfileId -> Bits8
gpuLanguageCode (ProfMetal _) = 1
gpuLanguageCode (ProfPtx PtxSm86) = 2
gpuLanguageCode (ProfPtx (PtxBlackwell Sm100a)) = 3
gpuLanguageCode (ProfPtx (PtxBlackwell Sm103a)) = 4
