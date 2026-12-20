-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Target resource profiles, contraction operands and arithmetic permissions.
module UOp.Schedule.Spec

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import UOp.Arena
import UOp.Bits
import public UOp.Op
import UOp.TargetProofs
import UOp.Types

%default total

||| A tree can be padded by an identity or by a proved repeatable seed.
||| Number-preferred extrema can change an all-NaN lane when combined
||| with infinity. The same infinity in the original seed makes that
||| contribution mandatory, and every partial then contains a number.
public export
data FoldPadding = ByIdentity FoldIdentity | BySeed

export
foldPadding : Reduction -> Maybe Bits64 -> Maybe FoldPadding
foldPadding red bits = case mergeIdentity red.permission of
  Just pad => Just (ByIdentity pad)
  Nothing =>
    if mayReassociate red.permission && red.accTy == TF32
      then case (red.combiner, bits) of
        (AcMin, Just b) => if b == f64PosInfBits then Just BySeed else Nothing
        (AcMax, Just b) => if b == f64NegInfBits then Just BySeed else Nothing
        _ => Nothing
      else Nothing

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
hwConcreteTarget : HwId -> ConcreteTarget
hwConcreteTarget HwAppleM6    = TgtMac MacM6
hwConcreteTarget HwAmdZen3    = TgtX86 Zen3
hwConcreteTarget HwMetalM6    = TgtMetal MetalM6
hwConcreteTarget HwPtxSm86    = TgtPtx PtxSm86
hwConcreteTarget HwMetalM2Max = TgtMetal MetalM2

public export
hwTargetOf : HwId -> HwTarget
hwTargetOf = targetHardware . hwConcreteTarget

public export
isGpuBackend : BackendKind -> Bool
isGpuBackend BackendMetal  = True
isGpuBackend BackendPTX    = True
isGpuBackend BackendCpu    = False
isGpuBackend BackendWasm64 = False
isGpuBackend BackendTPU    = False

||| Explicit hardware resource ceilings for NVIDIA Ampere `sm_86`
||| (Compute Capability 8.6 / RTX 3090, per NVIDIA Ampere Tuning Guide).
public export
record Sm86Limits where
  constructor MkSm86Limits
  archName              : String
  ptxVersion            : String
  warpSize              : Nat
  maxGridX              : Nat
  maxGridYZ             : Nat
  maxBlockXY            : Nat
  maxBlockZ             : Nat
  maxThreadsPerBlock    : Nat
  maxThreadsPerSm       : Nat
  maxWarpsPerSm         : Nat
  regsPerSm             : Nat
  maxRegsPerThread      : Nat
  maxStaticSharedBytes  : Nat
  sharedAlignBytes      : Nat

public export
sm86Limits : Sm86Limits
sm86Limits = MkSm86Limits
  (targetCpuFlag (TgtPtx PtxSm86))
  "8.0"
  (ptxCaps PtxSm86).warpWidth
  2147483647  -- max grid.x (2^31 - 1)
  65535       -- max grid.y / grid.z
  1024        -- max block.x / block.y
  64          -- max block.z
  1024        -- max threads per block
  1536        -- max resident threads per SM on GA102 sm_86
  48          -- max resident warps per SM (48 * 32 = 1536)
  65536       -- 32-bit registers per SM
  255         -- max 32-bit registers per thread
  49152       -- 48 KiB static `.shared` limit without dynamic opt-in
  16          -- 16-byte shared-memory alignment (vec4 / cp.async.cg)

||| Erased compile-time consistency proof over `sm86Limits` (zero runtime cost).
public export
0 sm86LimitsConsistent :
  ( UOp.Schedule.Spec.sm86Limits.maxWarpsPerSm * UOp.Schedule.Spec.sm86Limits.warpSize
      = UOp.Schedule.Spec.sm86Limits.maxThreadsPerSm
  , (UOp.Schedule.Spec.sm86Limits.maxThreadsPerBlock <= UOp.Schedule.Spec.sm86Limits.maxThreadsPerSm) = True
  , (UOp.Schedule.Spec.sm86Limits.maxRegsPerThread * UOp.Schedule.Spec.sm86Limits.warpSize
      <= UOp.Schedule.Spec.sm86Limits.regsPerSm) = True
  )
sm86LimitsConsistent = (Refl, Refl, Refl)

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
  a == b = a.hwId == b.hwId && hwTargetId a.target == hwTargetId b.target

public export
Show HwProfile where
  show p = targetName (hwTargetId p.target)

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
mkProfile : ConcreteTarget -> HwTarget -> HwId -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> HwProfile
mkProfile tid t hid fp32 fp16 bw maxTh maxRegs banks sms warpsSm l2Bytes launchNs =
  let c     = targetCaps tid
      mma   = case c of
                CapsCpu cc   => cc.mma
                CapsMetal gc => gc.mma
                CapsPtx gc   => gc.mma
                _            => Nothing
      hasTc = isJust mma
      (mm, mn, mk) = case mma of
                       Just g  => (g.m, g.n, g.k)
                       Nothing => (0, 0, 0)
      vecBits = case c of
                  CapsCpu cc   => cc.vectorBits
                  CapsWasm64   => 128
                  CapsMetal gc => gc.vectorBits
                  CapsPtx gc   => gc.vectorBits
                  CapsTpu tc   => tc.vregSublanes * tc.vregLanes * 32
      simdB = natDiv vecBits 8
      rawShared = case c of
                    CapsMetal gc => gc.sharedMemBytes
                    CapsPtx gc   => gc.sharedMemBytes
                    _            => 0
      -- PTX emits static declarations only. The per-SM capacity is
      -- available for occupancy estimates, never as a block budget.
      shared = if hid == HwPtxSm86 then min rawShared sm86Limits.maxStaticSharedBytes
               else rawShared
      warp   = case c of
                 CapsMetal gc => gc.warpWidth
                 CapsPtx gc   => gc.warpWidth
                 _            => 1
      asyncC = case c of
                 CapsMetal gc => gc.hasAsyncCopy
                 CapsPtx gc   => gc.hasAsyncCopy
                 CapsTpu _    => True
                 _            => False
  in MkHwProfile
       hid t fp32 fp16 bw
       shared maxTh warp maxRegs banks 4
       sms warpsSm l2Bytes launchNs
       asyncC hasTc simdB
       mm mn mk (isGpuBackend (targetBackend tid))

public export
profileFor : ConcreteTarget -> HwTarget -> HwId -> HwProfile
profileFor tid t HwAppleM6    = mkProfile tid t HwAppleM6    2400  9600  400 1    32  1  12 1  25165824 200
profileFor tid t HwAmdZen3    = mkProfile tid t HwAmdZen3    640   640   64  1    16  1  8  1  33554432 250
profileFor tid t HwMetalM6    = mkProfile tid t HwMetalM6    16000 32000 400 1024 128 32 40 32 25165824 3500
profileFor tid t HwPtxSm86    = mkProfile tid t HwPtxSm86 35580 71000 936
                                  sm86Limits.maxThreadsPerBlock sm86Limits.maxRegsPerThread
                                  32 82 sm86Limits.maxWarpsPerSm 6291456 6000
profileFor tid t HwMetalM2Max = mkProfile tid t HwMetalM2Max 13600 13600 400 1024 128 32 38 32 25165824 3500

public export
hwProfileFor : HwId -> HwProfile
hwProfileFor hid = profileFor (hwConcreteTarget hid) (hwTargetOf hid) hid

||| Targets without a dedicated cost model share the backend's estimates.
public export
profileId : HwTarget -> HwId
profileId t = case hwTargetId t of
  TgtMetal MetalM2 => HwMetalM2Max
  TgtMetal _       => HwMetalM6
  TgtPtx _         => HwPtxSm86
  TgtX86 _         => HwAmdZen3
  _                => HwAppleM6

public export
hwProfileForTarget : HwTarget -> HwProfile
hwProfileForTarget t = profileFor (hwTargetId t) t (profileId t)

public export
tyElemBytes : Ty -> Nat
tyElemBytes TBool        = 1
tyElemBytes (TInt W8 _)  = 1
tyElemBytes (TInt W16 _) = 2
tyElemBytes (TInt W32 _) = 4
tyElemBytes (TInt W64 _) = 8
tyElemBytes (TFin b)     = case finBoundWidth b of W8 => 1; W16 => 2; W32 => 4; W64 => 8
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

||| Closed physical storage layout of a verified contraction's RHS matrix.
||| - `RhsStrided False ldB`: row-major `B[k * ldB + j]`.
||| - `RhsStrided True  ldB`: transposed `B[j * ldB + k]`.
||| - `RhsBlockedN bn`: tile-blocked `B_blk[(j / bn) * (K * bn) + k * bn + (j % bn)]`
|||   with `bn` in `{32, 64, 128}`.
public export
data RhsStorage pitch
  = RhsStrided Bool pitch
  | RhsBlockedN Nat

public export
Eq pitch => Eq (RhsStorage pitch) where
  RhsStrided t1 l1 == RhsStrided t2 l2 = t1 == t2 && l1 == l2
  RhsBlockedN b1   == RhsBlockedN b2   = b1 == b2
  _                == _                = False

public export
Show pitch => Show (RhsStorage pitch) where
  show (RhsStrided False ldB) = "strided(ld=" ++ show ldB ++ ")"
  show (RhsStrided True  ldB) = "strided-t(ld=" ++ show ldB ++ ")"
  show (RhsBlockedN bn)       = "blocked-n(bn=" ++ show bn ++ ")"

||| Masking a logit after the dot leaves its operand reads eager. Only
||| clipping the address itself limits those reads to logical columns.
public export
data ColumnRead = LogicalColumns | WholeChunks

public export
Eq ColumnRead where
  LogicalColumns == LogicalColumns = True
  WholeChunks == WholeChunks = True
  _ == _ = False

public export
Show ColumnRead where
  show LogicalColumns = "logical"
  show WholeChunks = "chunks"

||| Closed structural form of a graph-verified contraction.
||| Every variant carries only the facts meaningful to that form.
public export
data ContractionForm : Type where
  FormDenseSingle : ContractionForm
  FormGateUpGeGlu : (rhsUpOffNode : UOpId) -> ContractionForm
  FormOnlineVocabStage1 : (numChunksNode, chunkColsNode : UOpId) -> (invTempSlot : Nat) -> (softcapSlot : Nat) ->
                          (rhsRead : ColumnRead) -> (mask : Maybe (Nat, ColumnRead)) ->
                          (partSumSlot : Nat) -> (partWSlot : Nat) ->
                          (partArgmaxSlot : Nat) -> (chunkContract : FpContract) -> ContractionForm

public export
Eq ContractionForm where
  FormDenseSingle       == FormDenseSingle       = True
  FormGateUpGeGlu n1 == FormGateUpGeGlu n2 = n1 == n2
  FormOnlineVocabStage1 c1 w1 t1 s1 r1 m1 ps1 pw1 pa1 f1 == FormOnlineVocabStage1 c2 w2 t2 s2 r2 m2 ps2 pw2 pa2 f2 =
    c1 == c2 && w1 == w2 && t1 == t2 && s1 == s2 && r1 == r2 && m1 == m2 && ps1 == ps2 && pw1 == pw2 && pa1 == pa2 && f1 == f2
  _                     == _                     = False

public export
Show ContractionForm where
  show FormDenseSingle        = "dense-single"
  show (FormGateUpGeGlu n) =
    "gateup-geglu(upOff=v" ++ show n ++ ")"
  show (FormOnlineVocabStage1 nc cc invT sc rhs msk pSum pW pArg chunkContract) =
    "online-vocab-stage1(chunks=v" ++ show nc ++ ",chunkCols=v" ++ show cc
    ++ ",invT=p" ++ show invT
    ++ ",softcap=p" ++ show sc
    ++ ",rhs=" ++ show rhs
    ++ maybe "" (\(m, read) => ",mask=p" ++ show m ++ "/" ++ show read) msk
    ++ ",sum=p" ++ show pSum
    ++ ",w=p" ++ show pW
    ++ ",argmax=p" ++ show pArg
    ++ ",chunkContract=" ++ show chunkContract ++ ")"

||| These slots, extents and pitches come from the same matched product.
||| Both reads have the same element type and input rounding. Only the
||| three hints used to rank schedules may stand in for dynamic extents.
public export
record ContractionDesc where
  constructor MkContractionDesc
  mExtent, nExtent, kExtent : UOpId
  lhsStride, outStride : UOpId
  rhsStorage : RhsStorage UOpId
  rowOffSlot : Maybe Nat
  mHint, nHint, kElemsHint : Nat
  lhsSlot, rhsSlot, outBufSlot : Nat
  inputTy, outTy, accTy : Ty
  inputRounding : MmaInputRounding
  form : ContractionForm
  fpContract : FpContract

||| The fragment conversion selects arithmetic and register width. In
||| particular, widening BF16 is different from rounding it through F16.
public export
data MmaInputFmt = FmtF32 | FmtF16 | FmtBf16Widen | FmtBf16ViaF16 | FmtBf16Native

public export
Eq MmaInputFmt where
  FmtF32        == FmtF32        = True
  FmtF16        == FmtF16        = True
  FmtBf16Widen  == FmtBf16Widen  = True
  FmtBf16ViaF16 == FmtBf16ViaF16 = True
  FmtBf16Native == FmtBf16Native = True
  _             == _             = False

public export
Show MmaInputFmt where
  show FmtF32        = "f32"
  show FmtF16        = "f16"
  show FmtBf16Widen  = "bf16_widen"
  show FmtBf16ViaF16 = "bf16_via_f16"
  show FmtBf16Native = "bf16_native"

public export
mmaFragment : HwId -> ContractionDesc -> Maybe MmaInputFmt
mmaFragment hw d = case (hw, d.inputRounding, d.inputTy) of
  (HwAppleM6, _, _) => Nothing
  (HwAmdZen3, _, _) => Nothing
  (_, InputExact, TF16) => Just FmtF16
  (HwPtxSm86, InputExact, TBF16) => Just FmtBf16Native
  (HwPtxSm86, _, _) => Nothing
  (_, InputExact, TF32) => Just FmtF32
  (HwMetalM6, InputExact, TBF16) => Just FmtBf16Native
  (HwMetalM2Max, InputExact, TBF16) => Just FmtBf16Widen
  (HwMetalM2Max, InputViaF16, TBF16) => Just FmtBf16ViaF16
  _ => Nothing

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
  sharedBytes      : Nat
  regsPerThread    : Nat

public export
Eq ContractionSchedule where
  a == b = a.tileM == b.tileM && a.tileN == b.tileN && a.tileK == b.tileK
        && a.sgM == b.sgM && a.sgN == b.sgN
        && a.threadsX == b.threadsX && a.threadsY == b.threadsY
        && a.stageLhsSmem == b.stageLhsSmem && a.stageRhsSmem == b.stageRhsSmem
        && a.smemPadElems == b.smemPadElems && a.pipelineStages == b.pipelineStages
        && a.useXorSwizzle == b.useXorSwizzle && a.tileKind == b.tileKind
        && a.sharedBytes == b.sharedBytes && a.regsPerThread == b.regsPerThread

public export
Show ContractionSchedule where
  show s = show s.tileKind ++ "(" ++ show s.tileM ++ "x" ++ show s.tileN ++ "x" ++ show s.tileK
        ++ ", th=" ++ show s.threadsX ++ "x" ++ show s.threadsY
        ++ ", sg=" ++ show s.sgM ++ "x" ++ show s.sgN
        ++ ", smem=" ++ show s.sharedBytes ++ "B"
        ++ ", regs=" ++ show s.regsPerThread ++ ")"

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
