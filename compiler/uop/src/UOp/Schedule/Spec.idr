-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed scheduling language ADT, microarchitectural hardware roofline profiles
||| parameterized by `UOp.TargetProofs.HwTarget`, and typed ML kernel shape descriptors.
|||
||| Zero stringly-typed symbols: every transformation step, hardware target, axis role,
||| epilogue op, and associative reduction pair is a closed algebraic data type.
module UOp.Schedule.Spec

import Data.List
import Data.Nat
import UOp.Bits
import UOp.Op
import UOp.TargetProofs
import UOp.Types

%default total

-- 1. Closed Hardware Target Identifier & Microarchitectural Roofline Profile

public export
data HwId = HwAppleM6 | HwAmdZen3 | HwMetalM6 | HwPtxSm86

public export
allHwIds : List HwId
allHwIds = [HwMetalM6, HwPtxSm86, HwAppleM6, HwAmdZen3]

public export
hwIdCode : HwId -> Nat
hwIdCode HwAppleM6 = 0
hwIdCode HwAmdZen3 = 1
hwIdCode HwMetalM6 = 2
hwIdCode HwPtxSm86 = 3

public export
Eq HwId where
  a == b = hwIdCode a == hwIdCode b

public export
Show HwId where
  show HwAppleM6 = "apple-m6"
  show HwAmdZen3 = "amd-zen3"
  show HwMetalM6 = "metal-m6"
  show HwPtxSm86 = "ptx-sm86"

public export
hwTargetOf : HwId -> HwTarget
hwTargetOf HwAppleM6 = targetAppleM6
hwTargetOf HwAmdZen3 = targetZen3
hwTargetOf HwMetalM6 = targetMetalM6
hwTargetOf HwPtxSm86 = targetPtxSm86

public export
isGpuBackend : BackendKind -> Bool
isGpuBackend BackendMetal = True
isGpuBackend BackendPTX   = True
isGpuBackend BackendLLVM  = False

||| Exact microarchitectural limits and roofline constants derived from a `HwTarget`.
||| Keeps `target` as single source of truth for shared SRAM, warp width, MMA geometry,
||| vector width, and async-copy capability.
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
  a == b = a.hwId == b.hwId

public export
Show HwProfile where
  show p = show p.hwId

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
mkProfile : HwId -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> HwProfile
mkProfile hid fp32 fp16 bw maxTh maxRegs banks sms warpsSm l2Bytes launchNs =
  let t = hwTargetOf hid
      hasTc = t.mmaM > 0 && t.mmaN > 0 && t.mmaK > 0
      simdB = natDiv t.vectorBits 8
  in MkHwProfile
       hid t fp32 fp16 bw
       t.sharedMemBytes maxTh t.warpWidth maxRegs banks 4
       sms warpsSm l2Bytes launchNs
       t.hasAsyncCopy hasTc simdB
       t.mmaM t.mmaN t.mmaK (isGpuBackend t.backend)

||| Authoritative roofline & microarchitectural profile for each first-class target.
public export
hwProfileFor : HwId -> HwProfile
hwProfileFor HwAppleM6 = mkProfile HwAppleM6 2400  9600  400 1    32  1  12 1  25165824 200
hwProfileFor HwAmdZen3 = mkProfile HwAmdZen3 640   640   64  1    16  1  8  1  33554432 250
hwProfileFor HwMetalM6 = mkProfile HwMetalM6 16000 32000 400 1024 128 32 40 32 25165824 3500
hwProfileFor HwPtxSm86 = mkProfile HwPtxSm86 35580 71000 936 1024 255 32 82 48 6291456  6000

||| Map any `UOp.TargetProofs.HwTarget` onto its closest `HwProfile`.
public export
hwProfileFromTarget : HwTarget -> HwProfile
hwProfileFromTarget t =
  case t.backend of
    BackendMetal => hwProfileFor HwMetalM6
    BackendPTX   => hwProfileFor HwPtxSm86
    BackendLLVM  =>
      if t.mmaM > 0 || t.hasDmp
        then hwProfileFor HwAppleM6
        else hwProfileFor HwAmdZen3

-- 2. Closed Scheduling Language ADT (Zero Strings, Zero New UOp Opcodes)

||| Atomic schedule transformation steps over an ordered kernel loop nest.
||| Every step lowers onto the existing 45-op UOp IR (`OpRange`, `OpReduce`,
||| `OpAlloc AllocLocal`, `OpBarrier`, `AxisKind`, and node flags).
public export
data SchedStep : Type where
  ||| Split spatial or tiled axis `axis` by tile factor `factor > 1`.
  TileAxis           : (axis : Nat) -> (factor : Nat) -> SchedStep
  ||| Split reduction axis `axis` by factor `factor > 1` (K-tiling / split-K).
  SplitReduce        : (axis : Nat) -> (factor : Nat) -> SchedStep
  ||| Loop interchange of axes `a` and `b`.
  SwapAxes           : (a : Nat) -> (b : Nat) -> SchedStep
  ||| Vectorize / SIMD-lane upcast axis `axis` by lane width `factor > 1`.
  UpcastAxis         : (axis : Nat) -> (factor : Nat) -> SchedStep
  ||| Register unroll axis `axis` by `factor > 1`.
  UnrollAxis         : (axis : Nat) -> (factor : Nat) -> SchedStep
  ||| Bind axis `axis` to a concrete hardware `AxisKind` from `UOp.Op`.
  BindAxis           : (axis : Nat) -> (kind : AxisKind) -> SchedStep
  ||| Stage operand `operand` tile into shared/threadgroup SRAM with row bank-pad
  ||| delta `padElems` (e.g. `+1` for 32-bank conflict-free column access, or XOR swizzle).
  StageShared        : (operand : Nat) -> (padElems : Nat) -> SchedStep
  ||| Overlap `cp.async` staging across K-tile iterations with `stages >= 2` buffers.
  DoubleBuffer       : (stages : Nat) -> SchedStep
  ||| Map inner matrix multiply-accumulate onto hardware MMA tile `(m, n, k)`.
  UseTensorCore      : (m : Nat) -> (n : Nat) -> (k : Nat) -> SchedStep
  ||| Fuse consumer elementwise/activation epilogue `epilogueIdx` into producer store.
  FuseEpilogue       : (epilogueIdx : Nat) -> SchedStep
  ||| Fuse 2-pass associative reduction (`max`+`sum(exp)` / `mean`+`var`) into 1 pass.
  OnlineReduceFusion : SchedStep

public export
Eq SchedStep where
  TileAxis a1 f1       == TileAxis a2 f2       = a1 == a2 && f1 == f2
  SplitReduce a1 f1    == SplitReduce a2 f2    = a1 == a2 && f1 == f2
  SwapAxes a1 b1       == SwapAxes a2 b2       = a1 == a2 && b1 == b2
  UpcastAxis a1 f1     == UpcastAxis a2 f2     = a1 == a2 && f1 == f2
  UnrollAxis a1 f1     == UnrollAxis a2 f2     = a1 == a2 && f1 == f2
  BindAxis a1 k1       == BindAxis a2 k2       = a1 == a2 && k1 == k2
  StageShared o1 p1    == StageShared o2 p2    = o1 == o2 && p1 == p2
  DoubleBuffer s1      == DoubleBuffer s2      = s1 == s2
  UseTensorCore m1 n1 k1 == UseTensorCore m2 n2 k2 = m1 == m2 && n1 == n2 && k1 == k2
  FuseEpilogue e1      == FuseEpilogue e2      = e1 == e2
  OnlineReduceFusion   == OnlineReduceFusion   = True
  _                    == _                    = False

public export
Show SchedStep where
  show (TileAxis a f)        = "Tile(" ++ show a ++ "," ++ show f ++ ")"
  show (SplitReduce a f)     = "SplitK(" ++ show a ++ "," ++ show f ++ ")"
  show (SwapAxes a b)        = "Swap(" ++ show a ++ "," ++ show b ++ ")"
  show (UpcastAxis a f)      = "Upcast(" ++ show a ++ "," ++ show f ++ ")"
  show (UnrollAxis a f)      = "Unroll(" ++ show a ++ "," ++ show f ++ ")"
  show (BindAxis a k)        = "Bind(" ++ show a ++ "," ++ axisKindName k ++ ")"
  show (StageShared o p)     = "Shared(op" ++ show o ++ ",pad=" ++ show p ++ ")"
  show (DoubleBuffer s)      = "DoubleBuf(" ++ show s ++ "x)"
  show (UseTensorCore m n k) = "MMA(" ++ show m ++ "x" ++ show n ++ "x" ++ show k ++ ")"
  show (FuseEpilogue e)      = "FuseEpi(" ++ show e ++ ")"
  show OnlineReduceFusion    = "OnlineReduce"

-- 3. Typed Kernel Shape Descriptors & Standard ML Workloads

public export
data AxisRole = AxisSpatial | AxisReduction

public export
Eq AxisRole where
  AxisSpatial   == AxisSpatial   = True
  AxisReduction == AxisReduction = True
  _             == _             = False

||| Closed associative monoid pairs licensing 2-pass -> 1-pass online reduction fusion.
public export
data ReduceMonoidPair
  = PairNone
  | PairMaxSumExp   -- (max, sum(exp(x - m))) for Online Softmax & FlashAttention
  | PairMeanM2      -- Welford (count, mean, M2) for 1-pass LayerNorm / RMSNorm

public export
Eq ReduceMonoidPair where
  PairNone      == PairNone      = True
  PairMaxSumExp == PairMaxSumExp = True
  PairMeanM2    == PairMeanM2    = True
  _             == _             = False

public export
data EpilogueOp
  = EpiBiasRelu
  | EpiScaleMask
  | EpiResidualAdd

public export
Eq EpilogueOp where
  EpiBiasRelu    == EpiBiasRelu    = True
  EpiScaleMask   == EpiScaleMask   = True
  EpiResidualAdd == EpiResidualAdd = True
  _              == _              = False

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
record AxisSpec where
  constructor MkAxisSpec
  extent       : Nat
  role         : AxisRole
  vectorizable : Bool

public export
Eq AxisSpec where
  a == b = a.extent == b.extent && a.role == b.role && a.vectorizable == b.vectorizable

public export
record OperandSpec where
  constructor MkOperandSpec
  rowAxis   : Nat
  colAxis   : Nat
  elemBytes : Nat
  isWeight  : Bool

public export
Eq OperandSpec where
  a == b = a.rowAxis == b.rowAxis && a.colAxis == b.colAxis
        && a.elemBytes == b.elemBytes && a.isWeight == b.isWeight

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

||| Complete static shape & algebraic metadata of a tensor kernel.
public export
record KernelShape where
  constructor MkKernelShape
  kind               : KernelKind
  elemTy             : Ty
  axes               : List AxisSpec
  operands           : List OperandSpec
  epilogues          : List EpilogueOp
  reducePair         : ReduceMonoidPair
  flopsPerIter       : Nat
  hasDependentReduce : Bool
  supportsMma        : Bool
  hasQuadScoreMat    : Bool   -- True for Attention (N x N score matrix eliminated by SRAM tiling + online fusion)

public export
Eq KernelShape where
  a == b = a.kind == b.kind
        && a.elemTy == b.elemTy
        && a.axes == b.axes
        && a.operands == b.operands
        && a.epilogues == b.epilogues
        && a.reducePair == b.reducePair
        && a.flopsPerIter == b.flopsPerIter
        && a.hasDependentReduce == b.hasDependentReduce
        && a.supportsMma == b.supportsMma
        && a.hasQuadScoreMat == b.hasQuadScoreMat

-- Standard benchmark kernel shapes

||| Dense GEMM: C[M, N] = A[M, K] * B[K, N] (1024x1024x1024 FP16).
public export
shapeGemm : KernelShape
shapeGemm = MkKernelShape
  KGemm TF16
  [ MkAxisSpec 1024 AxisSpatial   False  -- 0: M
  , MkAxisSpec 1024 AxisSpatial   True   -- 1: N (unit-stride coalesced)
  , MkAxisSpec 1024 AxisReduction True   -- 2: K
  ]
  [ MkOperandSpec 0 2 2 False            -- op0: A[M, K]
  , MkOperandSpec 2 1 2 True             -- op1: B[K, N]
  ]
  [] PairNone 2 False True False

||| Low-latency Batch=1 LLM Decode GEMV: y[1, N] = x[1, K] * W[K, N] (1x4096x4096 FP16).
public export
shapeGemvBatch1 : KernelShape
shapeGemvBatch1 = MkKernelShape
  KGemvBatch1 TF16
  [ MkAxisSpec 1    AxisSpatial   False  -- 0: M = 1 (batch=1 decode!)
  , MkAxisSpec 4096 AxisSpatial   True   -- 1: N
  , MkAxisSpec 4096 AxisReduction True   -- 2: K
  ]
  [ MkOperandSpec 0 2 2 False            -- op0: x[1, K]
  , MkOperandSpec 2 1 2 True             -- op1: W[K, N]
  ]
  [] PairNone 2 False False False

||| Fused GEMM + Bias + ReLU: C[M, N] = max(0, A[M, K] * B[K, N] + bias[N]) (512^3 FP16).
public export
shapeGemmBiasRelu : KernelShape
shapeGemmBiasRelu = MkKernelShape
  KGemmBiasRelu TF16
  [ MkAxisSpec 512 AxisSpatial   False   -- 0: M
  , MkAxisSpec 512 AxisSpatial   True    -- 1: N
  , MkAxisSpec 512 AxisReduction True    -- 2: K
  ]
  [ MkOperandSpec 0 2 2 False            -- op0: A[M, K]
  , MkOperandSpec 2 1 2 True             -- op1: B[K, N]
  ]
  [EpiBiasRelu] PairNone 2 False True False

||| Row-wise Softmax over [64, 4096] FP32 (2-pass max + sum(exp) -> 1-pass online).
public export
shapeOnlineSoftmax : KernelShape
shapeOnlineSoftmax = MkKernelShape
  KOnlineSoftmax TF32
  [ MkAxisSpec 64   AxisSpatial   False  -- 0: batch/row
  , MkAxisSpec 4096 AxisReduction True   -- 1: sequence/vocab reduction
  ]
  [ MkOperandSpec 0 1 4 False            -- op0: X[B, L]
  ]
  [] PairMaxSumExp 5 True False False

||| Row-wise LayerNorm over [64, 4096] FP32 (2-pass mean + var -> 1-pass Welford online).
public export
shapeLayerNorm : KernelShape
shapeLayerNorm = MkKernelShape
  KLayerNorm TF32
  [ MkAxisSpec 64   AxisSpatial   False  -- 0: batch/row
  , MkAxisSpec 4096 AxisReduction True   -- 1: hidden dim reduction
  ]
  [ MkOperandSpec 0 1 4 False            -- op0: X[B, H]
  ]
  [] PairMeanM2 6 True False False

||| FlashAttention tile: O[B*H, N, D] = softmax(Q * K^T / sqrt(D)) * V
||| with B*H = 256, N = 1024, D = 64, K-seq = 1024 (FP16).
public export
shapeFlashAttention : KernelShape
shapeFlashAttention = MkKernelShape
  KFlashAttentionTile TF16
  [ MkAxisSpec 1024 AxisSpatial   False  -- 0: Q-seq (Br tiled)
  , MkAxisSpec 64   AxisSpatial   True   -- 1: head-dim D
  , MkAxisSpec 1024 AxisReduction True   -- 2: KV-seq (Bc tiled)
  ]
  [ MkOperandSpec 0 1 2 False            -- op0: Q[Br, D]
  , MkOperandSpec 2 1 2 True             -- op1: K[Bc, D]
  , MkOperandSpec 2 1 2 True             -- op2: V[Bc, D]
  ]
  [EpiScaleMask] PairMaxSumExp 4 False True True

public export
shapeForKind : KernelKind -> KernelShape
shapeForKind KGemm               = shapeGemm
shapeForKind KGemvBatch1         = shapeGemvBatch1
shapeForKind KGemmBiasRelu       = shapeGemmBiasRelu
shapeForKind KOnlineSoftmax      = shapeOnlineSoftmax
shapeForKind KLayerNorm          = shapeLayerNorm
shapeForKind KFlashAttentionTile = shapeFlashAttention

-- Small helper for indexing lists by `Nat` cleanly
public export
nthList : Nat -> List a -> Maybe a
nthList _     []        = Nothing
nthList Z     (x :: _)  = Just x
nthList (S k) (_ :: xs) = nthList k xs

public export
replaceAt : Nat -> a -> List a -> List a
replaceAt _     _ []        = []
replaceAt Z     v (_ :: xs) = v :: xs
replaceAt (S k) v (x :: xs) = x :: replaceAt k v xs
