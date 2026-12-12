-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Target resource profiles, contraction operands and arithmetic permissions.
module UOp.Schedule.Spec

import Data.Bits
import Data.List
import Data.Nat
import UOp.Arena
import UOp.Bits
import UOp.Op
import public UOp.Pass.InlineUtil
import UOp.TargetProofs
import UOp.Types

%default total


||| Cost models shared by targets in the same family.
public export
data HwId = HwAppleM6 | HwAmdZen3 | HwMetalM6 | HwPtxSm86 | HwMetalM2Max

public export
allHwIds : List HwId
allHwIds = [HwMetalM6, HwPtxSm86, HwAppleM6, HwAmdZen3, HwMetalM2Max]

public export
Eq HwId where
  HwAppleM6    == HwAppleM6    = True
  HwAmdZen3    == HwAmdZen3    = True
  HwMetalM6    == HwMetalM6    = True
  HwPtxSm86    == HwPtxSm86    = True
  HwMetalM2Max == HwMetalM2Max = True
  _            == _            = False

public export
Show HwId where
  show HwAppleM6    = "apple-m6"
  show HwAmdZen3    = "amd-zen3"
  show HwMetalM6    = "metal-m6"
  show HwPtxSm86    = "ptx-sm86"
  show HwMetalM2Max = "metal-m2-max"

public export
hwTargetOf : HwId -> HwTarget
hwTargetOf HwAppleM6    = targetAppleM6
hwTargetOf HwAmdZen3    = targetZen3
hwTargetOf HwMetalM6    = targetMetalM6
hwTargetOf HwPtxSm86    = targetPtxSm86
hwTargetOf HwMetalM2Max = targetHardware TgtMetalM2

public export
isGpuBackend : BackendKind -> Bool
isGpuBackend BackendMetal = True
isGpuBackend BackendPTX   = True
isGpuBackend BackendLLVM  = False

||| The concrete target determines shared memory, warp width, MMA geometry,
||| vector width and async-copy capability. The model supplies cost estimates.
public export
record HwProfile where
  constructor MkHwProfile
  hwId                 : HwId
  target               : HwTarget
  peakFp32Gflops       : Nat
  peakFp16Gflops       : Nat
  memBandwidthGBs      : Nat
  maxSharedBytes       : Nat
  maxThreadsPerGroup   : Nat
  warpWidth            : Nat
  maxRegsPerThread     : Nat
  sharedBanks          : Nat
  sharedBankWidthBytes : Nat
  smCount              : Nat
  maxWarpsPerSm        : Nat
  l2CacheBytes         : Nat
  launchOverheadNs     : Nat
  supportsCpAsync      : Bool
  supportsTensorCore   : Bool
  simdWidthBytes       : Nat
  mmaM                 : Nat
  mmaN                 : Nat
  mmaK                 : Nat
  isGpu                : Bool

public export
Eq HwProfile where
  a == b = a.hwId == b.hwId && a.target.name == b.target.name

public export
Show HwProfile where
  show p = p.target.name

-- Fast O(1) total integer-backed Nat division/modulo (avoids unary O(n) subtraction)

public export
natDiv : Nat -> Nat -> Nat
natDiv _ Z = 0
natDiv a b = cast ((cast {to = Integer} a) `div` (cast {to = Integer} b))

public export
natMod : Nat -> Nat -> Nat
natMod _ Z = 0
natMod a b = cast ((cast {to = Integer} a) `mod` (cast {to = Integer} b))

public export
natCeilDiv : Nat -> Nat -> Nat
natCeilDiv _ Z = 0
natCeilDiv a b = natDiv (a + minus b 1) b

public export
mkProfile : HwTarget -> HwId -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> HwProfile
mkProfile t hid fp32 fp16 bw maxTh maxRegs banks sms warpsSm l2Bytes launchNs =
  let hasTc = t.mmaM > 0 && t.mmaN > 0 && t.mmaK > 0
      simdB = natDiv t.vectorBits 8
  in MkHwProfile
       hid t fp32 fp16 bw
       t.sharedMemBytes maxTh t.warpWidth maxRegs banks 4
       sms warpsSm l2Bytes launchNs
       t.hasAsyncCopy hasTc simdB
       t.mmaM t.mmaN t.mmaK (isGpuBackend t.backend)

public export
profileFor : HwTarget -> HwId -> HwProfile
profileFor t HwAppleM6    = mkProfile t HwAppleM6    2400  9600  400 1    32  1  12 1  25165824 200
profileFor t HwAmdZen3    = mkProfile t HwAmdZen3    640   640   64  1    16  1  8  1  33554432 250
profileFor t HwMetalM6    = mkProfile t HwMetalM6    16000 32000 400 1024 128 32 40 32 25165824 3500
profileFor t HwPtxSm86    = mkProfile t HwPtxSm86    35580 71000 936 1024 255 32 82 48 6291456  6000
profileFor t HwMetalM2Max = mkProfile t HwMetalM2Max 13600 13600 400 1024 128 32 38 32 25165824 3500

public export
hwProfileFor : HwId -> HwProfile
hwProfileFor hid = profileFor (hwTargetOf hid) hid

||| Targets without a dedicated cost model share the backend's estimates.
public export
hwProfileForTarget : HwTarget -> HwProfile
hwProfileForTarget t =
  profileFor t $ case t.backend of
    BackendMetal => if t.name == (hwTargetOf HwMetalM2Max).name then HwMetalM2Max else HwMetalM6
    BackendPTX   => HwPtxSm86
    BackendLLVM  => if t.hasFastBmi2 then HwAmdZen3 else HwAppleM6

public export
data KernelKind
  = KGemm
  | KGemvBatch1
  | KGemmBiasRelu
  | KOnlineSoftmax
  | KLayerNorm
  | KFlashAttentionTile

public export
allKernelKinds : List KernelKind
allKernelKinds =
  [ KGemm
  , KGemvBatch1
  , KGemmBiasRelu
  , KOnlineSoftmax
  , KLayerNorm
  , KFlashAttentionTile
  ]

public export
kernelKindCode : KernelKind -> Nat
kernelKindCode KGemm               = 0
kernelKindCode KGemvBatch1         = 1
kernelKindCode KGemmBiasRelu       = 2
kernelKindCode KOnlineSoftmax      = 3
kernelKindCode KLayerNorm          = 4
kernelKindCode KFlashAttentionTile = 5

public export
Eq KernelKind where
  a == b = kernelKindCode a == kernelKindCode b

public export
Show KernelKind where
  show KGemm               = "GEMM(1024x1024x1024,f16)"
  show KGemvBatch1         = "GEMV-b1(1x4096x4096,f16)"
  show KGemmBiasRelu       = "GEMM+Bias+ReLU(512^3,f16)"
  show KOnlineSoftmax      = "Online-Softmax(64x4096,f32)"
  show KLayerNorm          = "LayerNorm(64x4096,f32)"
  show KFlashAttentionTile = "FlashAttn-Tile(16x16x1024x64,f16)"

public export
tyElemBytes : Ty -> Nat
tyElemBytes TBool        = 1
tyElemBytes (TInt W8 _)  = 1
tyElemBytes (TInt W16 _) = 2
tyElemBytes (TInt W32 _) = 4
tyElemBytes (TInt W64 _) = 8
tyElemBytes TF8E4M3      = 1
tyElemBytes TF8E5M2      = 1
tyElemBytes (TPacked4 _) = 1
tyElemBytes (TVec n el)  = n * tyElemBytes el
tyElemBytes TF16         = 2
tyElemBytes TBF16        = 2
tyElemBytes TF32         = 4
tyElemBytes TF64         = 8
tyElemBytes _            = 8

public export
replaceAt : Nat -> a -> List a -> List a
replaceAt _     _ []        = []
replaceAt Z     v (_ :: xs) = v :: xs
replaceAt (S k) v (x :: xs) = x :: replaceAt k v xs

-- Canonical zero-collision Bits16 NodeFlags arithmetic permission constants.
-- Each bit grants one orthogonal relaxation; none implies another.

||| Node flag bit 9 (`512`): FMA contraction ONLY.
||| Does NOT authorize reduction reassociation, hardware MMA, group-scale
||| factoring, approximate math, or accumulator widening.
public export
nfFpContractFlag : Bits16
nfFpContractFlag = 512

||| Node flag bit 12 (`4096`): associative reduction reordering ONLY.
||| Does NOT authorize FMA contraction, hardware MMA, group-scale factoring,
||| approximate math, or accumulator widening.
public export
nfReduceReassocFlag : Bits16
nfReduceReassocFlag = 4096

||| Combined node flag (`512 .|. 4096 = 4608`): explicit FMA contraction and
||| associative reduction reordering authorizing hardware MMA matching the
||| exact declared `accTy`.
public export
nfRelaxedMmaFlag : Bits16
nfRelaxedMmaFlag = nfFpContractFlag .|. nfReduceReassocFlag

||| Node flag bit 13 (`8192`): explicit group-scale factoring permission.
public export
nfScaleFactorFlag : Bits16
nfScaleFactorFlag = 8192

||| Node flag bit 14 (`16384`): explicit approximate transcendentals and
||| online rescaling permission.
public export
nfApproxMathFlag : Bits16
nfApproxMathFlag = 16384

||| Node flag bit 15 (`32768`): explicit `TF16 -> TF32` accumulator widening
||| permission.
public export
nfAllowAccWidenFlag : Bits16
nfAllowAccWidenFlag = 32768

||| Normalized floating-point arithmetic permission contract parsed once from
||| `UOpNode.flags` (`Bits16`) at the graph boundary. Every permission bit is
||| independent; hardware MMA requires both `allowFma` and `allowReassoc`.
public export
record FpContract where
  constructor MkFpContract
  allowFma         : Bool
  allowReassoc     : Bool
  allowScaleFactor : Bool
  allowApproxMath  : Bool
  allowAccWiden    : Bool

public export
Eq FpContract where
  a == b = a.allowFma == b.allowFma
        && a.allowReassoc == b.allowReassoc
        && a.allowScaleFactor == b.allowScaleFactor
        && a.allowApproxMath == b.allowApproxMath
        && a.allowAccWiden == b.allowAccWiden

public export
fpContractStrict : FpContract
fpContractStrict = MkFpContract False False False False False

public export
parseFpContract : Bits16 -> FpContract
parseFpContract flags =
  MkFpContract
    ((flags .&. nfFpContractFlag) /= 0)
    ((flags .&. nfReduceReassocFlag) /= 0)
    ((flags .&. nfScaleFactorFlag) /= 0)
    ((flags .&. nfApproxMathFlag) /= 0)
    ((flags .&. nfAllowAccWidenFlag) /= 0)

public export
fpContractAllowsMma : FpContract -> Bool
fpContractAllowsMma c = c.allowFma && c.allowReassoc

public export
fpContractName : FpContract -> String
fpContractName (MkFpContract False False False False False) = "strict_order"
fpContractName (MkFpContract True  False False False False) = "contract_only"
fpContractName (MkFpContract False True  False False False) = "reassoc_only"
fpContractName (MkFpContract False True  False True  False) = "reassoc+approx"
fpContractName (MkFpContract True  True  scale approx widen) =
  "relaxed_mma"
    ++ (if scale  then "+scale"     else "")
    ++ (if approx then "+approx"    else "")
    ++ (if widen  then "+acc_widen" else "")
fpContractName (MkFpContract fma reassoc scale approx widen) =
  let tags = (if fma     then ["fma"]       else [])
          ++ (if reassoc then ["reassoc"]   else [])
          ++ (if scale   then ["scale"]     else [])
          ++ (if approx  then ["approx"]    else [])
          ++ (if widen   then ["acc_widen"] else [])
  in joinPlus tags
  where
    joinPlus : List String -> String
    joinPlus []        = ""
    joinPlus [x]       = x
    joinPlus (x :: xs) = x ++ "+" ++ joinPlus xs

public export
Show FpContract where
  show = fpContractName

||| Truthful hardware MMA accumulator precision policy derived from declared
||| `accTy` and `FpContract`. Hardware MMA never widens `TF16` accumulation to
||| `TF32` unless `allowAccWiden` is explicitly granted.
public export
data MmaAccumPolicy = AccExactF32 | AccExactF16 | AccWidenedF16ToF32

public export
Eq MmaAccumPolicy where
  AccExactF32        == AccExactF32        = True
  AccExactF16        == AccExactF16        = True
  AccWidenedF16ToF32 == AccWidenedF16ToF32 = True
  _                  == _                  = False

public export
Show MmaAccumPolicy where
  show AccExactF32        = "AccExactF32"
  show AccExactF16        = "AccExactF16"
  show AccWidenedF16ToF32 = "AccWidenedF16ToF32"

public export
resolveMmaAccumPolicy : Ty -> FpContract -> Maybe MmaAccumPolicy
resolveMmaAccumPolicy TF32 _ = Just AccExactF32
resolveMmaAccumPolicy TF16 c = Just (if c.allowAccWiden then AccWidenedF16ToF32 else AccExactF16)
resolveMmaAccumPolicy _    _ = Nothing

||| Independent scale storage representation for block-quantized operands.
||| Explicitly prices byte scales (`ScaleF8E4M3` = 0.5625 B/wt for g=16) vs
||| FP32 scales (`ScaleF32` = 0.75 B/wt for g=16).
public export
data ScaleEncoding
  = ScaleNone
  | ScaleF32     Nat        -- param slot of FP32 group scale array
  | ScaleF8E4M3  Nat        -- param slot of packed E4M3FN byte scale array (1B/16 wts)
  | ScaleBF16    Nat        -- param slot of BF16 group scale array

public export
Eq ScaleEncoding where
  ScaleNone     == ScaleNone     = True
  ScaleF32 a    == ScaleF32 b    = a == b
  ScaleF8E4M3 a == ScaleF8E4M3 b = a == b
  ScaleBF16 a   == ScaleBF16 b   = a == b
  _             == _             = False

public export
scaleBufSlotOf : ScaleEncoding -> Maybe Nat
scaleBufSlotOf ScaleNone       = Nothing
scaleBufSlotOf (ScaleF32 s)    = Just s
scaleBufSlotOf (ScaleF8E4M3 s) = Just s
scaleBufSlotOf (ScaleBF16 s)   = Just s

public export
scaleElemBytes : ScaleEncoding -> Nat
scaleElemBytes ScaleNone       = 0
scaleElemBytes (ScaleF32 _)    = 4
scaleElemBytes (ScaleF8E4M3 _) = 1
scaleElemBytes (ScaleBF16 _)   = 2

||| Independent addressing description for one contraction operand.
||| Contiguous axes (`AddrDirect`) carry zero indirection fields or overhead.
public export
data AddrMode
  = AddrDirect
  | AddrRowIndexed   Nat              -- idxBufSlot: row = idx[m] (left-indexed gather)
  | AddrGroupIndexed Nat Nat Nat (Maybe Nat)
    -- (tileDescBufSlot, tokOrderBufSlot, expertStrideSlot, slotWeightBufSlot)
    -- Active-expert tile table skips empty segments in one launch & reuses permutation.

public export
Eq AddrMode where
  AddrDirect                 == AddrDirect                 = True
  AddrRowIndexed a           == AddrRowIndexed b           = a == b
  AddrGroupIndexed a b c d   == AddrGroupIndexed e f g h   = a == e && b == f && c == g && d == h
  _                          == _                          = False

||| Independent storage/decoding layout for one contraction operand.
public export
data OperandRepr
  = ReprDense   Ty Bool                                          -- elemTy, transposed (row-major [N,K] if True)
  | ReprPacked4 Packed4Kind ScaleEncoding Nat (Maybe Nat) Bool   -- fmt, scale, groupSize, globalScaleSlot, transposed

public export
Eq OperandRepr where
  ReprDense t1 tr1                == ReprDense t2 tr2                = t1 == t2 && tr1 == tr2
  ReprPacked4 f1 s1 g1 gs1 tr1    == ReprPacked4 f2 s2 g2 gs2 tr2    =
    f1 == f2 && s1 == s2 && g1 == g2 && gs1 == gs2 && tr1 == tr2
  _                               == _                               = False

public export
isPackedRepr : OperandRepr -> Bool
isPackedRepr (ReprPacked4 _ _ _ _ _) = True
isPackedRepr (ReprDense _ _)         = False

||| Element type of a dense or packed operand representation.
public export
reprElemTy : OperandRepr -> Ty
reprElemTy (ReprDense ty _)          = ty
reprElemTy (ReprPacked4 fmt _ _ _ _) = TPacked4 fmt

||| True iff the operand is stored transposed (`[N, K]` row-major for RHS).
public export
reprIsTransposed : OperandRepr -> Bool
reprIsTransposed (ReprDense _ tr)         = tr
reprIsTransposed (ReprPacked4 _ _ _ _ tr) = tr

||| Packed rows round up to whole 32-bit words and whole group scales
||| independently, including the final partial group.
public export
reprRowBytes : Nat -> OperandRepr -> Nat
reprRowBytes k (ReprDense ty _) = k * tyElemBytes ty
reprRowBytes k (ReprPacked4 _ sc g _ _) =
  4 * natCeilDiv k 8 + scaleElemBytes sc * natCeilDiv k (max 1 g)

||| SSA axis-dependency summary for an operand's address expression.
||| Determines legality of hoisting & tile-level reuse across M, N, K, and scale group.
public export
record AxisDep where
  constructor MkAxisDep
  depM      : Bool
  depN      : Bool
  depK      : Bool
  depGroup  : Bool
  kDivShift : Nat  -- 0 for dense/packed word, 1 for 16-elem group scale (kw >> 1)

public export
Eq AxisDep where
  a == b = a.depM == b.depM && a.depN == b.depN && a.depK == b.depK
        && a.depGroup == b.depGroup && a.kDivShift == b.kDivShift

public export
record ContractionOperand where
  constructor MkContractionOperand
  bufSlot : Nat
  addr    : AddrMode
  repr    : OperandRepr
  dep     : AxisDep

public export
Eq ContractionOperand where
  a == b = a.bufSlot == b.bufSlot && a.addr == b.addr && a.repr == b.repr && a.dep == b.dep

||| Closed epilogue descriptor attached to a contraction.
public export
data ContractionEpilogue
  = CEpiNone
  | CEpiGeGluHalf                                                -- gate = out[:, :N/2], up = out[:, N/2:], gelu_tanh(gate) * up
  | CEpiSoftcapOnlineVocab Nat Nat Nat Nat (Maybe Nat)           -- softcapSlot, tempSlot, outEntSlot, outArgmaxSlot, outSoftEmbSlot
  | CEpiUOpNodes (List UOpId) (Maybe UOpId)                      -- verified pure UOp epilogue nodes + stored root

public export
Eq ContractionEpilogue where
  CEpiNone                        == CEpiNone                        = True
  CEpiGeGluHalf                   == CEpiGeGluHalf                   = True
  CEpiSoftcapOnlineVocab a b c d e == CEpiSoftcapOnlineVocab f g h i j = a == f && b == g && c == h && d == i && e == j
  CEpiUOpNodes ns1 s1             == CEpiUOpNodes ns2 s2             = ns1 == ns2 && s1 == s2
  _                               == _                               = False

||| Extent IDs supply loop bounds. The three hints are cost estimates only.
public export
record ContractionDesc where
  constructor MkContractionDesc
  mExtent       : Maybe UOpId
  nExtent       : Maybe UOpId
  kExtent       : Maybe UOpId       -- loop trip count (words if packed, elems if dense)
  rowOffSlot    : Maybe Nat         -- optional starting row offset param (for CPU shard slices)
  mParam        : Maybe UOpId
  nParam        : Maybe UOpId
  kParam        : Maybe UOpId
  redNode       : Maybe UOpId
  mHint         : Nat
  nHint         : Nat
  kElemsHint    : Nat               -- logical K elements (e.g. nWords * 8 for packed4)
  kElemsPerIter : Nat               -- 1 for dense, 8 for Bits32-packed 4-bit
  lhs           : ContractionOperand
  rhs           : ContractionOperand
  outBufSlot    : Nat
  outStrideSlot : Maybe Nat         -- optional leading dimension N stride slot (if distinct from nExtent)
  outTy         : Ty
  accTy         : Ty
  epilogue      : ContractionEpilogue
  fpContract    : FpContract

public export
Eq ContractionDesc where
  a == b = a.mExtent == b.mExtent && a.nExtent == b.nExtent && a.kExtent == b.kExtent
        && a.rowOffSlot == b.rowOffSlot && a.mParam == b.mParam && a.nParam == b.nParam
        && a.kParam == b.kParam && a.redNode == b.redNode
        && a.mHint == b.mHint && a.nHint == b.nHint && a.kElemsHint == b.kElemsHint
        && a.kElemsPerIter == b.kElemsPerIter
        && a.lhs == b.lhs && a.rhs == b.rhs
        && a.outBufSlot == b.outBufSlot && a.outStrideSlot == b.outStrideSlot
        && a.outTy == b.outTy && a.accTy == b.accTy
        && a.epilogue == b.epilogue
        && a.fpContract == b.fpContract

||| Closed backend execution tile strategy chosen by the scheduler for a `ContractionDesc`.
public export
data ContractionTileKind
  = TileScalarExact       -- 1 thread/output fallback (no SRAM staging)
  | TileSimdgroupMma      -- Apple Silicon `simdgroup_float8x8` / `simdgroup_half8x8` cooperative MMA
  | TileAmpereMma         -- NVIDIA `sm_86` `mma.sync.aligned.m16n8k16` cooperative MMA
  | TileCpuRegBlock       -- CPU register tiles over independent outputs

public export
Eq ContractionTileKind where
  TileScalarExact     == TileScalarExact     = True
  TileSimdgroupMma    == TileSimdgroupMma    = True
  TileAmpereMma       == TileAmpereMma       = True
  TileCpuRegBlock     == TileCpuRegBlock     = True
  _                   == _                   = False

public export
Show ContractionTileKind where
  show TileScalarExact     = "ScalarExact"
  show TileSimdgroupMma    = "SimdgroupMma"
  show TileAmpereMma       = "AmpereMma"
  show TileCpuRegBlock     = "CpuRegBlock"

public export
isMmaTileKind : ContractionTileKind -> Bool
isMmaTileKind TileSimdgroupMma = True
isMmaTileKind TileAmpereMma    = True
isMmaTileKind _                = False

||| Physical loops and launch geometry for LLVM, Metal and PTX.
public export
record ContractionSchedule where
  constructor MkContractionSchedule
  tileM            : Nat
  tileN            : Nat
  tileK            : Nat    -- logical K elements per step, one for ordered CPU loops
  sgM              : Nat    -- simdgroup / warp grid rows
  sgN              : Nat    -- simdgroup / warp grid cols
  threadsX         : Nat    -- authoritative launch block dim X (fixes PTX .maxntid drift)
  threadsY         : Nat    -- authoritative launch block dim Y
  stageLhsSmem     : Bool
  stageRhsSmem     : Bool
  smemPadElems     : Nat    -- bank-conflict-free row padding (e.g. +4 floats)
  pipelineStages   : Nat    -- 1 (Metal/exact) or 2..4 (PTX cp.async)
  useXorSwizzle    : Bool
  tileKind         : ContractionTileKind
  factorGroupScale : Bool   -- requires explicit scale movement permission
  sharedBytes      : Nat
  regsPerThread    : Nat
  estDecodeOps     : Nat
  estBytesMoved    : Nat

public export
Eq ContractionSchedule where
  a == b = a.tileM == b.tileM && a.tileN == b.tileN && a.tileK == b.tileK
        && a.sgM == b.sgM && a.sgN == b.sgN
        && a.threadsX == b.threadsX && a.threadsY == b.threadsY
        && a.stageLhsSmem == b.stageLhsSmem && a.stageRhsSmem == b.stageRhsSmem
        && a.smemPadElems == b.smemPadElems && a.pipelineStages == b.pipelineStages
        && a.useXorSwizzle == b.useXorSwizzle && a.tileKind == b.tileKind
        && a.factorGroupScale == b.factorGroupScale
        && a.sharedBytes == b.sharedBytes && a.regsPerThread == b.regsPerThread

public export
Show ContractionSchedule where
  show s = show s.tileKind ++ "(" ++ show s.tileM ++ "x" ++ show s.tileN ++ "x" ++ show s.tileK
        ++ ", th=" ++ show s.threadsX ++ "x" ++ show s.threadsY
        ++ ", sg=" ++ show s.sgM ++ "x" ++ show s.sgN
        ++ ", smem=" ++ show s.sharedBytes ++ "B"
        ++ ", regs=" ++ show s.regsPerThread
        ++ (if s.factorGroupScale then ", factorScale" else "") ++ ")"

||| Explicit rejection reason when a `FnGraph` cannot be parsed as a sound contraction.
||| Prevents silent dropping of reachable indices, scales, masks, or side outputs.
public export
data ContractionReject
  = RejectNoOutputStore
  | RejectNoContractionNest
  | RejectNoReductionMul
  | RejectMissingOperand String
  | RejectUnaccountedLoad Nat
  | RejectUnsupportedEpilogue String

public export
Eq ContractionReject where
  RejectNoOutputStore          == RejectNoOutputStore          = True
  RejectNoContractionNest      == RejectNoContractionNest      = True
  RejectNoReductionMul         == RejectNoReductionMul         = True
  RejectMissingOperand a       == RejectMissingOperand b       = a == b
  RejectUnaccountedLoad a      == RejectUnaccountedLoad b      = a == b
  RejectUnsupportedEpilogue a  == RejectUnsupportedEpilogue b  = a == b
  _                            == _                            = False

public export
Show ContractionReject where
  show RejectNoOutputStore           = "no output OpStore found in inner range"
  show RejectNoContractionNest       = "no nested OpRange(M) -> OpRange(N) -> OpReduce(AcAdd) nest"
  show RejectNoReductionMul          = "reduction body contains no multiply/FMA"
  show (RejectMissingOperand which)  = "could not resolve " ++ which ++ " operand from backward slice"
  show (RejectUnaccountedLoad slot)  = "reachable load from param slot p" ++ show slot ++ " is unaccounted for in contraction descriptor"
  show (RejectUnsupportedEpilogue s) = "unsupported epilogue: " ++ s

||| Explicit MMA input rounding contract for hardware matrix tiles.
||| - `InputExact`: preserves exact input precision (`F32`, `F16`, or exact
|||   `BF16 -> F32` widen).
||| - `InputViaF16`: selected ONLY when the UOp graph explicitly casts
|||   `TBF16 -> TF32 -> TF16 -> TF32` inside the reduction (never silently
|||   aliases BF16 to FP16).
public export
data MmaInputRounding
  = InputExact
  | InputViaF16

public export
Eq MmaInputRounding where
  InputExact  == InputExact  = True
  InputViaF16 == InputViaF16 = True
  _           == _           = False

public export
Show MmaInputRounding where
  show InputExact  = "InputExact"
  show InputViaF16 = "InputViaF16"

||| Closed storage layout for contraction weight matrices.
||| - `WLayoutRowMajor`: standard `[K, N]` row-major layout.
||| - `WLayoutTransposed`: `[N, K]` row-major layout with contiguous `K`.
||| - `WLayoutBlockedN bn`: N-blocked packed layout with block width `bn`.
public export
data WeightStorageLayout
  = WLayoutRowMajor
  | WLayoutTransposed
  | WLayoutBlockedN Nat

public export
Eq WeightStorageLayout where
  WLayoutRowMajor   == WLayoutRowMajor   = True
  WLayoutTransposed == WLayoutTransposed = True
  WLayoutBlockedN a == WLayoutBlockedN b = a == b
  _                 == _                 = False

public export
Show WeightStorageLayout where
  show WLayoutRowMajor      = "RowMajor"
  show WLayoutTransposed    = "Transposed"
  show (WLayoutBlockedN bn) = "BlockedN(" ++ show bn ++ ")"

||| Weight-buffer lifetime metadata governing whether layout repacking amortizes
||| and whether persistent extra memory must be retained.
public export
record LayoutLifetime where
  constructor MkLayoutLifetime
  reuseCount      : Nat
  isTiedEmbedding : Bool
  canDropOriginal : Bool

public export
Eq LayoutLifetime where
  a == b = a.reuseCount == b.reuseCount
        && a.isTiedEmbedding == b.isTiedEmbedding
        && a.canDropOriginal == b.canDropOriginal

public export
Show LayoutLifetime where
  show l = "LayoutLifetime(reuse=" ++ show l.reuseCount
        ++ ", tied=" ++ show l.isTiedEmbedding
        ++ ", dropOrig=" ++ show l.canDropOriginal ++ ")"

||| Selected weight storage layout paired with its packing footprint, persistent
||| extra bytes, and amortized pack + GEMM time estimate.
public export
record WeightLayoutChoice where
  constructor MkWeightLayoutChoice
  layout               : WeightStorageLayout
  packBytes            : Nat
  persistentExtraBytes : Nat
  packEstNs            : Nat
  amortizedPackNs      : Nat
  gemmEstNs            : Nat
  totalAmortizedNs     : Nat
  reuseCount           : Nat

public export
Eq WeightLayoutChoice where
  a == b = a.layout == b.layout
        && a.packBytes == b.packBytes
        && a.persistentExtraBytes == b.persistentExtraBytes
        && a.packEstNs == b.packEstNs
        && a.amortizedPackNs == b.amortizedPackNs
        && a.gemmEstNs == b.gemmEstNs
        && a.totalAmortizedNs == b.totalAmortizedNs
        && a.reuseCount == b.reuseCount

public export
Show WeightLayoutChoice where
  show c = show c.layout
        ++ "(pack=" ++ show c.packBytes ++ "B"
        ++ ", extra=" ++ show c.persistentExtraBytes ++ "B"
        ++ ", packNs=" ++ show c.packEstNs
        ++ ", amortPackNs=" ++ show c.amortizedPackNs
        ++ ", gemmNs=" ++ show c.gemmEstNs
        ++ ", totalNs=" ++ show c.totalAmortizedNs
        ++ ", reuse=" ++ show c.reuseCount ++ ")"


||| Pure bit-exact IEEE-754 binary64 -> binary32 round-to-nearest-even conversion.
||| Shared as a single source of truth by `UOp.Schedule.Search` (constant DAG
||| verification) and `UOp.Emit.GpuCommon` (PTX/MSL codecs).
public export
f64BitsToF32Bits : Bits64 -> Bits32
f64BitsToF32Bits b =
  let sign   : Bits64 = shiftR b 63
      exp64  : Nat    = cast (shiftR b 52 .&. 0x7FF)
      frac64 : Bits64 = b .&. 0x000FFFFFFFFFFFFF
      sign32 : Bits32 = shiftL (cast sign) 31
  in if exp64 == 2047 then
       if frac64 == 0
         then sign32 .|. 0x7F800000
         else sign32 .|. 0x7FC00000 .|. cast (shiftR frac64 29)
     else if exp64 == 0 then sign32
     else
       let exp32 : Integer = cast exp64 - 896 -- (exp64 - 1023) + 127
       in if exp32 >= 255 then sign32 .|. 0x7F800000
          else if exp32 <= 0 then
            if exp32 >= (-23) then
              let fullSig : Bits64 = 0x0010000000000000 .|. frac64
                  sh      : Bits64 = cast (30 - exp32)
                  mant    : Bits64 = prim__shr_Bits64 fullSig sh
                  mask    : Bits64 = prim__shl_Bits64 1 sh - 1
                  half    : Bits64 = prim__shl_Bits64 1 (sh - 1)
                  rem     : Bits64 = fullSig .&. mask
                  rUp     : Bool   = rem > half || (rem == half && (mant .&. 1) == 1)
                  mant'   : Bits64 = if rUp then mant + 1 else mant
              in sign32 .|. cast mant'
            else sign32
          else
            let mant  : Bits64 = shiftR frac64 29
                rem   : Bits64 = frac64 .&. 0x1FFFFFFF
                half  : Bits64 = 0x10000000
                rUp   : Bool   = rem > half || (rem == half && (mant .&. 1) == 1)
                raw   : Bits32 = shiftL (cast exp32) 23 .|. cast mant
                raw'  : Bits32 = if rUp then raw + 1 else raw
            in sign32 .|. raw'
