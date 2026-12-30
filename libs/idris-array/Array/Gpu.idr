-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| GPU target profiles and contraction schedule descriptors.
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

public export allPtxTiers : List PtxTier
allPtxTiers = [PtxSm86, PtxBlackwell Sm100a, PtxBlackwell Sm103a]

public export allGpuProfiles : List GpuProfileId
allGpuProfiles = map ProfMetal [MetalM2, MetalFamily Apple10, MetalFamily Apple11] ++ map ProfPtx allPtxTiers

public export
gpuTargetCode : GpuProfileId -> Bits8
gpuTargetCode (ProfMetal MetalM2)               = 16
gpuTargetCode (ProfPtx PtxSm86)                 = 21
gpuTargetCode (ProfPtx (PtxBlackwell Sm100a))   = 22
gpuTargetCode (ProfMetal (MetalFamily Apple10)) = 26
gpuTargetCode (ProfMetal (MetalFamily Apple11)) = 27
gpuTargetCode (ProfPtx (PtxBlackwell Sm103a))   = 28

public export
gpuProfileCode : GpuProfileId -> Bits8
gpuProfileCode (ProfMetal MetalM2)               = 1
gpuProfileCode (ProfPtx PtxSm86)                 = 3
gpuProfileCode (ProfPtx (PtxBlackwell Sm100a))   = 4
gpuProfileCode (ProfMetal (MetalFamily Apple10)) = 6
gpuProfileCode (ProfMetal (MetalFamily Apple11)) = 7
gpuProfileCode (ProfPtx (PtxBlackwell Sm103a))   = 8

gpuProfileFromCode : Bits8 -> Maybe GpuProfileId
gpuProfileFromCode 16 = Just (ProfMetal MetalM2)
gpuProfileFromCode 21 = Just (ProfPtx PtxSm86)
gpuProfileFromCode 22 = Just (ProfPtx (PtxBlackwell Sm100a))
gpuProfileFromCode 26 = Just (ProfMetal (MetalFamily Apple10))
gpuProfileFromCode 27 = Just (ProfMetal (MetalFamily Apple11))
gpuProfileFromCode 28 = Just (ProfPtx (PtxBlackwell Sm103a))
gpuProfileFromCode _  = Nothing

gpuTargetCodeOk : (p : GpuProfileId) -> gpuProfileFromCode (gpuTargetCode p) = Just p
gpuTargetCodeOk (ProfMetal MetalM2)               = Refl
gpuTargetCodeOk (ProfPtx PtxSm86)                 = Refl
gpuTargetCodeOk (ProfPtx (PtxBlackwell Sm100a))   = Refl
gpuTargetCodeOk (ProfMetal (MetalFamily Apple10)) = Refl
gpuTargetCodeOk (ProfMetal (MetalFamily Apple11)) = Refl
gpuTargetCodeOk (ProfPtx (PtxBlackwell Sm103a))   = Refl

gpuTargetCodeInj : {a, b : GpuProfileId} -> gpuTargetCode a = gpuTargetCode b -> a = b
gpuTargetCodeInj {a} {b} eq =
  case trans (sym (gpuTargetCodeOk a)) (trans (cong gpuProfileFromCode eq) (gpuTargetCodeOk b)) of
    Refl => Refl

public export
DecEq GpuProfileId where
  decEq a b = case decEq (gpuTargetCode a) (gpuTargetCode b) of
    Yes eq => Yes (gpuTargetCodeInj eq)
    No neq => No (\h => neq (cong gpuTargetCode h))

public export
Eq GpuProfileId where a == b = gpuTargetCode a == gpuTargetCode b
public export
Eq MetalTier where a == b = ProfMetal a == ProfMetal b
public export
Eq PtxTier where a == b = ProfPtx a == ProfPtx b

public export
Show GpuProfileId where
  show (ProfMetal MetalM2)               = "metal-m2-max"
  show (ProfMetal (MetalFamily Apple10)) = "metal-apple10"
  show (ProfMetal (MetalFamily Apple11)) = "metal-apple11"
  show (ProfPtx PtxSm86)                 = "nvidia-ampere-86"
  show (ProfPtx (PtxBlackwell Sm100a))   = "nvidia-blackwell-100"
  show (ProfPtx (PtxBlackwell Sm103a))   = "nvidia-blackwell-103"

public export parseGpuProfile : String -> Maybe GpuProfileId
parseGpuProfile name = find (\p => show p == name) allGpuProfiles

public export ptxArch : PtxTier -> String
ptxArch PtxSm86 = "sm_86"; ptxArch (PtxBlackwell Sm100a) = "sm_100a"; ptxArch (PtxBlackwell Sm103a) = "sm_103a"

public export ptxIsa : PtxTier -> String
ptxIsa PtxSm86 = "8.0"; ptxIsa (PtxBlackwell Sm100a) = "8.7"; ptxIsa (PtxBlackwell Sm103a) = "8.8"

public export gpuLanguageCode : GpuProfileId -> Bits8
gpuLanguageCode (ProfMetal _) = 1
gpuLanguageCode (ProfPtx PtxSm86) = 2
gpuLanguageCode (ProfPtx (PtxBlackwell Sm100a)) = 3
gpuLanguageCode (ProfPtx (PtxBlackwell Sm103a)) = 4

public export
data ContractionTileKind
  = TileScalarExact | TileSimdgroupMma | TileMetal4Coop | TileAmpereMma | TileBlackwellTcgen05 | TileCpuRegBlock

public export tileKindCode : ContractionTileKind -> Bits8
tileKindCode TileScalarExact = 0; tileKindCode TileSimdgroupMma = 1; tileKindCode TileMetal4Coop = 2
tileKindCode TileAmpereMma = 3; tileKindCode TileBlackwellTcgen05 = 4; tileKindCode TileCpuRegBlock = 6

public export tileKindFromCode : Bits8 -> Maybe ContractionTileKind
tileKindFromCode 0 = Just TileScalarExact; tileKindFromCode 1 = Just TileSimdgroupMma
tileKindFromCode 2 = Just TileMetal4Coop; tileKindFromCode 3 = Just TileAmpereMma
tileKindFromCode 4 = Just TileBlackwellTcgen05; tileKindFromCode 6 = Just TileCpuRegBlock; tileKindFromCode _ = Nothing

tileKindFromCodeOk : (k : ContractionTileKind) -> tileKindFromCode (tileKindCode k) = Just k
tileKindFromCodeOk TileScalarExact = Refl; tileKindFromCodeOk TileSimdgroupMma = Refl; tileKindFromCodeOk TileMetal4Coop = Refl
tileKindFromCodeOk TileAmpereMma = Refl; tileKindFromCodeOk TileBlackwellTcgen05 = Refl; tileKindFromCodeOk TileCpuRegBlock = Refl

tileKindCodeInj : {a, b : ContractionTileKind} -> tileKindCode a = tileKindCode b -> a = b
tileKindCodeInj {a} {b} eq =
  case trans (sym (tileKindFromCodeOk a)) (trans (cong tileKindFromCode eq) (tileKindFromCodeOk b)) of Refl => Refl

public export
DecEq ContractionTileKind where
  decEq a b = case decEq (tileKindCode a) (tileKindCode b) of
    Yes eq => Yes (tileKindCodeInj eq)
    No neq => No (\h => neq (cong tileKindCode h))

public export
Eq ContractionTileKind where a == b = tileKindCode a == tileKindCode b

public export
Show ContractionTileKind where
  show TileScalarExact = "ScalarExact"; show TileSimdgroupMma = "SimdgroupMma"; show TileMetal4Coop = "Metal4Coop"
  show TileAmpereMma = "AmpereMma"; show TileBlackwellTcgen05 = "BlackwellTcgen05"; show TileCpuRegBlock = "CpuRegBlock"

public export isMmaTileKind : ContractionTileKind -> Bool
isMmaTileKind TileScalarExact = False; isMmaTileKind TileCpuRegBlock = False; isMmaTileKind _ = True

public export
record ContractionSchedule where
  constructor MkContractionSchedule
  tileM, tileN, tileK, sgM, sgN, threadsX, threadsY : Nat
  stageLhsSmem, stageRhsSmem : Bool
  smemPadElems, pipelineStages : Nat
  useXorSwizzle, dynamicSharedOptIn : Bool
  tmemCols, clusterBlocks, splitK : Nat
  tileKind : ContractionTileKind
  sharedBytes : Nat

public export
Eq ContractionSchedule where
  a == b = a.tileM == b.tileM && a.tileN == b.tileN && a.tileK == b.tileK
        && a.sgM == b.sgM && a.sgN == b.sgN && a.threadsX == b.threadsX && a.threadsY == b.threadsY
        && a.stageLhsSmem == b.stageLhsSmem && a.stageRhsSmem == b.stageRhsSmem
        && a.smemPadElems == b.smemPadElems && a.pipelineStages == b.pipelineStages
        && a.useXorSwizzle == b.useXorSwizzle && a.dynamicSharedOptIn == b.dynamicSharedOptIn
        && a.tmemCols == b.tmemCols && a.clusterBlocks == b.clusterBlocks
        && a.splitK == b.splitK && a.tileKind == b.tileKind && a.sharedBytes == b.sharedBytes

public export
Show ContractionSchedule where
  show s = show s.tileKind ++ "(" ++ show s.tileM ++ "x" ++ show s.tileN ++ "x" ++ show s.tileK
        ++ ", th=" ++ show s.threadsX ++ "x" ++ show s.threadsY ++ ", sg=" ++ show s.sgM ++ "x" ++ show s.sgN
        ++ ", stg=" ++ show s.pipelineStages ++ ", smem=" ++ show s.sharedBytes ++ "B"
        ++ (if s.tmemCols > 0 then ", tmem=" ++ show s.tmemCols ++ "c" else "") ++ ")"

public export
data PlanRequest : GpuProfileId -> Type where
  ReqElement     : PlanRequest p
  ReqWarpReduce  : PlanRequest p
  ReqGroupReduce : {0 tier : MetalTier} -> PlanRequest (ProfMetal tier)
  ReqMatrixFixed : ContractionSchedule -> PlanRequest p
