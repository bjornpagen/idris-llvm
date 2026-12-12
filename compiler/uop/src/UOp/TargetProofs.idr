-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked hardware lowering and GPU/SIMD soundness proofs for
||| Apple Silicon M6 (AArch64 + DMP + SME2 + 16K pages + 128B lines + Unified Memory),
||| AMD Zen 3 (x86-64 + 256-bit AVX2/FMA + single-cycle BMI2 + 64B lines + 32 MiB L3),
||| Apple Metal (MSL 3.x + 32-wide SIMDgroups + threadgroup SRAM + simdgroup_matrix 8x8),
||| and NVIDIA PTX Ampere sm_86 (RTX 3090 + 32-thread warps + cp.async + mma.sync m16n8k16).
|||
||| All proofs operate strictly over the closed 45-op UOp IR (zero new opcodes).
module UOp.TargetProofs

import Data.List
import Data.List.Elem
import Data.Nat
import System.Info
import UOp.Bits
import UOp.Op
import UOp.Types

%default total

-- 1. First-Class Target Microarchitecture Descriptors & Alignment Proofs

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
  | TgtWasm64

public export
parseCpuTargetId : String -> Maybe TargetId
parseCpuTargetId "host"                 = Just TgtHost
parseCpuTargetId "apple-host"           = Just TgtHost
parseCpuTargetId "native"               = Just TgtHost
parseCpuTargetId "arm64-apple-darwin"   = Just TgtHost
parseCpuTargetId "aarch64-apple-darwin" = Just TgtHost
parseCpuTargetId "apple-m1"             = Just TgtAppleM1
parseCpuTargetId "m1"                   = Just TgtAppleM1
parseCpuTargetId "apple-m2"             = Just TgtAppleM2
parseCpuTargetId "m2"                   = Just TgtAppleM2
parseCpuTargetId "apple-m3"             = Just TgtAppleM3
parseCpuTargetId "m3"                   = Just TgtAppleM3
parseCpuTargetId "apple-m4"             = Just TgtAppleM4
parseCpuTargetId "m4"                   = Just TgtAppleM4
parseCpuTargetId "apple-m5"             = Just TgtAppleM5
parseCpuTargetId "m5"                   = Just TgtAppleM5
parseCpuTargetId "apple-m6"             = Just TgtAppleM6
parseCpuTargetId "m6"                   = Just TgtAppleM6
parseCpuTargetId "apple-ipad"           = Just TgtAppleIPad
parseCpuTargetId "ipad"                 = Just TgtAppleIPad
parseCpuTargetId "apple-iphone18-pro"   = Just TgtAppleIPhone18Pro
parseCpuTargetId "iphone18-pro"         = Just TgtAppleIPhone18Pro
parseCpuTargetId "aarch64-linux-4k"     = Just TgtArm64Linux4K
parseCpuTargetId "arm64-linux-4k"       = Just TgtArm64Linux4K
parseCpuTargetId "aarch64-linux-16k"    = Just TgtArm64Linux16K
parseCpuTargetId "arm64-linux-16k"      = Just TgtArm64Linux16K
parseCpuTargetId "zen3"                 = Just TgtZen3
parseCpuTargetId "amd-zen3"             = Just TgtZen3
parseCpuTargetId "x86_64-linux"         = Just TgtZen3
parseCpuTargetId "x86_64-linux-4k"      = Just TgtZen3
parseCpuTargetId "zen4"                 = Just TgtZen4
parseCpuTargetId "amd-zen4"             = Just TgtZen4
parseCpuTargetId "zen5"                 = Just TgtZen5
parseCpuTargetId "amd-zen5"             = Just TgtZen5
parseCpuTargetId "wasm64-unknown-unknown" = Just TgtWasm64
parseCpuTargetId _                      = Nothing

public export
data BackendKind = BackendLLVM | BackendMetal | BackendPTX

public export
Eq BackendKind where
  BackendLLVM  == BackendLLVM  = True
  BackendMetal == BackendMetal = True
  BackendPTX   == BackendPTX   = True
  _            == _            = False

public export
record HwTarget where
  constructor MkHwTarget
  name              : String
  backend           : BackendKind
  triple            : String
  cpuOrArch         : String
  pageBytes         : Nat
  cacheLineBytes    : Nat
  vectorBits        : Nat
  warpWidth         : Nat
  sharedMemBytes    : Nat
  mmaM              : Nat
  mmaN              : Nat
  mmaK              : Nat
  hasDmp            : Bool
  hasFastBmi2       : Bool
  hasFma            : Bool
  hasUnifiedMemory  : Bool
  hasAsyncCopy      : Bool

public export
appleMacTarget : String -> Nat -> Nat -> HwTarget
appleMacTarget cpu vecBits mmaDim = MkHwTarget
  cpu BackendLLVM "arm64-apple-macosx14.0" cpu
  16384 128 vecBits 1 0 mmaDim mmaDim mmaDim True False True True False

public export
targetAppleHost : HwTarget
targetAppleHost = { name := "apple-host" } (appleMacTarget "apple-m1" 128 0)

public export
targetAppleM6 : HwTarget
targetAppleM6 = appleMacTarget "apple-m6" 512 16

arm64LinuxTarget : String -> String -> Nat -> HwTarget
arm64LinuxTarget nm cpu page = MkHwTarget
  nm BackendLLVM "aarch64-unknown-linux-gnu" cpu
  page 64 128 1 0 0 0 0 False False True False False

public export
targetArm64Linux16K : HwTarget
targetArm64Linux16K = arm64LinuxTarget "aarch64-linux-16k" "cortex-a76" 16384

public export
targetArm64Linux4K : HwTarget
targetArm64Linux4K = arm64LinuxTarget "aarch64-linux-4k" "generic" 4096

-- Linear memory grows in 64 KiB pages. No cache geometry or fused
-- arithmetic is guaranteed by the portable SIMD instruction set.
public export
targetWasm64 : HwTarget
targetWasm64 = MkHwTarget
  "wasm64" BackendLLVM "wasm64-unknown-unknown" "generic"
  65536 16 128 1 0 0 0 0 False False False False False

public export
targetZen3 : HwTarget
targetZen3 = MkHwTarget
  "zen3" BackendLLVM "x86_64-unknown-linux-gnu" "znver3"
  4096 64 256 1 0 0 0 0
  False True True False False

-- The stock host exposes its OS but not its page size. Both stages
-- must use the same default, with Linux Arm profiles selected explicitly.
public export
resolveHost : TargetId -> TargetId
resolveHost TgtHost = if System.Info.os == "darwin" then TgtHost else TgtZen3
resolveHost tid = tid

public export
targetMetalM6 : HwTarget
targetMetalM6 = MkHwTarget
  "metal-m6" BackendMetal "air64-apple-macos" "metal3.2"
  16384 128 1024 32 32768 8 8 8
  False False True True False

public export
targetPtxSm86 : HwTarget
targetPtxSm86 = MkHwTarget
  "ptx-sm86" BackendPTX "nvptx64-nvidia-cuda" "sm_86"
  4096 128 1024 32 102400 16 8 16
  False False True False True

appleIosTarget : String -> String -> HwTarget
appleIosTarget nm cpu = { name := nm, triple := "arm64-apple-ios", cpuOrArch := cpu } targetAppleM6

zenTarget : String -> String -> HwTarget
zenTarget nm cpu = { name := nm, cpuOrArch := cpu, vectorBits := 512 } targetZen3

metalTarget : String -> String -> HwTarget
metalTarget nm version = { name := nm, cpuOrArch := version, hasAsyncCopy := False } targetMetalM6

ptxTarget : String -> String -> Nat -> HwTarget
ptxTarget nm cpu shared = { name := nm, cpuOrArch := cpu, sharedMemBytes := shared, mmaN := 16, mmaK := 32 } targetPtxSm86

tpuTarget : String -> String -> Nat -> HwTarget
tpuTarget nm triple shared = MkHwTarget nm BackendLLVM triple nm
  4096 128 8192 128 shared 256 256 128 False False True False True

public export
targetHardware : TargetId -> HwTarget
targetHardware TgtHost             = targetAppleHost
targetHardware TgtAppleM1          = appleMacTarget "apple-m1" 128 0
targetHardware TgtAppleM2          = appleMacTarget "apple-m2" 128 0
targetHardware TgtAppleM3          = appleMacTarget "apple-m3" 128 0
targetHardware TgtAppleM4          = appleMacTarget "apple-m4" 512 16
targetHardware TgtAppleM5          = appleMacTarget "apple-m5" 512 16
targetHardware TgtAppleM6          = targetAppleM6
targetHardware TgtAppleIPad        = appleIosTarget "apple-ipad" "apple-m4"
targetHardware TgtAppleIPhone18Pro = appleIosTarget "apple-iphone18-pro" "apple-a20"
targetHardware TgtArm64Linux4K     = targetArm64Linux4K
targetHardware TgtArm64Linux16K    = targetArm64Linux16K
targetHardware TgtZen3             = targetZen3
targetHardware TgtZen4             = zenTarget "zen4" "znver4"
targetHardware TgtZen5             = zenTarget "zen5" "znver5"
targetHardware TgtMetalM1          = metalTarget "metal-m1" "metal3.0"
targetHardware TgtMetalM2          = metalTarget "metal-m2" "metal3.1"
targetHardware TgtMetalM3          = metalTarget "metal-m3" "metal3.1"
targetHardware TgtMetalM4          = metalTarget "metal-m4" "metal3.2"
targetHardware TgtMetalM5          = metalTarget "metal-m5" "metal3.2"
targetHardware TgtMetalM6          = targetMetalM6
targetHardware TgtPtxSm86          = targetPtxSm86
targetHardware TgtPtxSm100a        = ptxTarget "ptx-sm100a" "sm_100a" 233472
targetHardware TgtPtxSm120a        = ptxTarget "ptx-sm120a" "sm_120a" 102400
targetHardware TgtTpuV6e           = tpuTarget "tpu-v6e" "tpu-google-v6e" 33554432
targetHardware TgtTpuV7            = tpuTarget "tpu-v7" "tpu-google-v7" 67108864
targetHardware TgtWasm64           = targetWasm64

||| Exact hardware divisibility & warp/MMA tile lane-mapping proofs:
||| - Apple M6: 128B cache line divides 16 KiB page (128 * 128 = 16384), 512b SME2 = 4 * 128b NEON
||| - AMD Zen 3: 64B cache line divides 4 KiB page (64 * 64 = 4096), 256b AVX2 = 4 * 64b lanes
||| - Metal M6: 32-wide SIMDgroup covers 8x8 simdgroup_matrix at exactly 2 elems/lane (8 * 8 = 32 * 2)
||| - PTX Ampere sm_86: 32-thread warp covers m16n8k16 MMA output at exactly 4 elems/lane (16 * 8 = 32 * 4),
|||   and 32 lanes * 4B f32 = 128B exact single coalesced cache-line transaction.
public export
hwTargetGeometrySound :
  (128 * UOp.TargetProofs.targetAppleM6.cacheLineBytes = UOp.TargetProofs.targetAppleM6.pageBytes,
   64 * UOp.TargetProofs.targetZen3.cacheLineBytes = UOp.TargetProofs.targetZen3.pageBytes,
   UOp.TargetProofs.targetMetalM6.mmaM * UOp.TargetProofs.targetMetalM6.mmaN = UOp.TargetProofs.targetMetalM6.warpWidth * 2,
   UOp.TargetProofs.targetPtxSm86.mmaM * UOp.TargetProofs.targetPtxSm86.mmaN = UOp.TargetProofs.targetPtxSm86.warpWidth * 4,
   UOp.TargetProofs.targetPtxSm86.warpWidth * 4 = UOp.TargetProofs.targetPtxSm86.cacheLineBytes,
   UOp.TargetProofs.targetMetalM6.warpWidth * 4 = UOp.TargetProofs.targetMetalM6.cacheLineBytes)
hwTargetGeometrySound = (Refl, Refl, Refl, Refl, Refl, Refl)

-- 2. Universal Rangeify 1D -> 2D Tile-Split Bijection & Data-Race-Freedom Theorems

||| Exact total structural Euclidean division by `S tm` (tile size >= 1).
||| Used to prove Rangeify tiling bijections without opaque primitive division.
public export
divModStep : (tm : Nat) -> (Nat, Nat) -> (Nat, Nat)
divModStep tm (q, r) =
  if S r == S tm then (S q, 0) else (q, S r)

public export
divModTile : (tm : Nat) -> (i : Nat) -> (Nat, Nat)
divModTile _  Z     = (0, 0)
divModTile tm (S k) = divModStep tm (divModTile tm k)

natEqTrueEq : (a, b : Nat) -> (a == b) = True -> a = b
natEqTrueEq Z     Z     _   = Refl
natEqTrueEq Z     (S _) prf = absurd prf
natEqTrueEq (S _) Z     prf = absurd prf
natEqTrueEq (S a) (S b) prf = cong S (natEqTrueEq a b prf)

natEqFalseLt : (a, b : Nat) -> LTE a b -> (a == b) = False -> LTE (S a) b
natEqFalseLt Z     Z     _              neq = absurd neq
natEqFalseLt Z     (S _) _              _   = LTESucc LTEZero
natEqFalseLt (S _) Z     lte            _   = absurd lte
natEqFalseLt (S a) (S b) (LTESucc lte') neq = LTESucc (natEqFalseLt a b lte' neq)

||| Universal invariant: the within-tile lane index is strictly less than the tile size.
public export
tileSplitModLt : (tm : Nat) -> (i : Nat) -> LTE (S (Builtin.snd (divModTile tm i))) (S tm)
tileSplitModLt tm Z = LTESucc LTEZero
tileSplitModLt tm (S k) =
  let ih = tileSplitModLt tm k
  in go (divModTile tm k) ih
  where
    go : (qr : (Nat, Nat)) -> LTE (S (Builtin.snd qr)) (S tm) ->
         LTE (S (Builtin.snd (divModStep tm qr))) (S tm)
    go (q, r) lte with (S r == S tm) proof eq
      _ | True  = LTESucc LTEZero
      _ | False = natEqFalseLt (S r) (S tm) lte eq

plusSuccRight : (a, b : Nat) -> a + S b = S (a + b)
plusSuccRight Z     _ = Refl
plusSuccRight (S a) b = cong S (plusSuccRight a b)

plusZeroRight : (a : Nat) -> a + 0 = a
plusZeroRight Z     = Refl
plusZeroRight (S a) = cong S (plusZeroRight a)

plusCommNat : (a, b : Nat) -> a + b = b + a
plusCommNat Z     b = sym (plusZeroRight b)
plusCommNat (S a) b = rewrite plusCommNat a b in sym (plusSuccRight b a)

||| Universal Rangeify tile-split reconstruction theorem:
||| for EVERY positive tile width `T = S tm` and EVERY linear element index `i`,
||| `blockIdx * T + threadIdx = i` (zero dropped elements, zero out-of-bounds).
public export
tileSplitRoundtrip : (tm : Nat) -> (i : Nat) ->
                     Builtin.fst (divModTile tm i) * S tm + Builtin.snd (divModTile tm i) = i
tileSplitRoundtrip _  Z     = Refl
tileSplitRoundtrip tm (S k) =
  let ih = tileSplitRoundtrip tm k
  in go (divModTile tm k) ih
  where
    go : (qr : (Nat, Nat)) ->
         Builtin.fst qr * S tm + Builtin.snd qr = k ->
         Builtin.fst (divModStep tm qr) * S tm + Builtin.snd (divModStep tm qr) = S k
    go (q, r) eqk with (S r == S tm) proof eq
      _ | True =
        let srEq : (S r = S tm)
            srEq = natEqTrueEq (S r) (S tm) eq
        in trans (plusZeroRight (S tm + q * S tm))
             (trans (plusCommNat (S tm) (q * S tm))
               (trans (cong ((q * S tm) +) (sym srEq))
                 (trans (plusSuccRight (q * S tm) r) (cong S eqk))))
      _ | False =
        rewrite plusSuccRight (q * S tm) r in
        cong S eqk

ltNotLte : {a, b : Nat} -> LTE (S a) b -> LTE b a -> Void
ltNotLte p q = succNotLTEpred (transitive p q)

plusCancelLeft : (c, a, b : Nat) -> c + a = c + b -> a = b
plusCancelLeft Z     _ _ eq = eq
plusCancelLeft (S c) a b eq = plusCancelLeft c a b (injective eq)

multAddLtSame : (tm, d, l1, l2 : Nat) -> LTE (S l1) (S tm) ->
                (S d) * S tm + l2 = l1 -> Void
multAddLtSame tm d l1 l2 lt1 eq =
  let ge1 : LTE (S tm) (S tm + (d * S tm + l2))
      ge1 = lteAddRight (S tm)
      eqAssoc : (S tm + (d * S tm + l2) = l1)
      eqAssoc = rewrite plusAssociative (S tm) (d * S tm) l2 in eq
      geL1 : LTE (S tm) l1
      geL1 = rewrite sym eqAssoc in ge1
  in ltNotLte lt1 geL1

||| Universal Rangeify race-freedom / injectivity theorem:
||| distinct `(blockIdx, threadIdx)` pairs with `threadIdx < tileWidth` NEVER
||| collide on the same output buffer slot (zero write-write data races on GPU/SIMD).
public export
tileSplitInjective : (tm, g1, l1, g2, l2 : Nat) ->
                     LTE (S l1) (S tm) -> LTE (S l2) (S tm) ->
                     g1 * S tm + l1 = g2 * S tm + l2 ->
                     (g1 = g2, l1 = l2)
tileSplitInjective _ Z     l1 Z     l2 _   _   eq = (Refl, eq)
tileSplitInjective tm Z     l1 (S g) l2 lt1 _   eq =
  void (multAddLtSame tm g l1 l2 lt1 (sym eq))
tileSplitInjective tm (S g) l1 Z     l2 _   lt2 eq =
  void (multAddLtSame tm g l2 l1 lt2 eq)
tileSplitInjective tm (S g1) l1 (S g2) l2 lt1 lt2 eq =
  let eq' : (S tm + (g1 * S tm + l1) = S tm + (g2 * S tm + l2))
      eq' = rewrite plusAssociative (S tm) (g1 * S tm) l1 in
            rewrite plusAssociative (S tm) (g2 * S tm) l2 in eq
  in let (eg, el) = tileSplitInjective tm g1 l1 g2 l2 lt1 lt2 (plusCancelLeft (S tm) _ _ eq')
     in (cong S eg, el)

-- 3. Universal Coalesced Unit-Stride Columnar View Address Theorem

multOneRight : (n : Nat) -> n * 1 = n
multOneRight Z     = Refl
multOneRight (S n) = cong S (multOneRight n)

||| For unit-stride inner axis (`stride = 1`), adjacent GPU lanes `lane` and `S lane`
||| address strictly consecutive elements — guaranteeing 128B coalesced warp loads
||| on both Apple Metal SIMDgroups and NVIDIA Ampere sm_86 warps.
public export
coalescedStrideOne : (base, lane : Nat) ->
                     base + (S lane) * 1 = S (base + lane * 1)
coalescedStrideOne base lane =
  rewrite multOneRight lane in
  rewrite plusSuccRight base lane in Refl

-- 4. Universal GPU Kernel Admissibility & Memory-Safety Gate

||| Scalar element types legal inside Metal/PTX device kernels (no GC/RC pointers,
||| no GMP bigints, no UTF-8 heap strings, no closures/thunks/handles).
public export
isGpuScalarTy : Ty -> Bool
isGpuScalarTy TUnit      = True
isGpuScalarTy TBool      = True
isGpuScalarTy (TInt _ _) = True
isGpuScalarTy TF64         = True
isGpuScalarTy TF32         = True
isGpuScalarTy TF16         = True
isGpuScalarTy TBF16        = True
isGpuScalarTy TF8E4M3      = True
isGpuScalarTy TF8E5M2      = True
isGpuScalarTy (TPacked4 _) = True
isGpuScalarTy (TVec _ a)   = isGpuScalarTy a
isGpuScalarTy _            = False

||| Parameter types legal at a Metal/PTX kernel boundary: GPU scalars or
||| unboxed/linear numeric arrays of GPU scalars.
public export
isGpuParamTy : Ty -> Bool
isGpuParamTy (TArray _ el)  = isGpuScalarTy el
isGpuParamTy (TLArray _ el) = isGpuScalarTy el
isGpuParamTy t              = isGpuScalarTy t

||| Closed subset of our 45 ops admissible inside Metal/PTX device kernels:
||| zero heap-cell allocation, zero Perceus RC, zero strings, zero frame stacks,
||| zero closures/memos, zero async waits.
public export
gpuOpAllowed : Op -> Bool
gpuOpAllowed OpConst       = True
gpuOpAllowed OpParam       = True
gpuOpAllowed OpAlu         = True
gpuOpAllowed OpCast        = True
gpuOpAllowed OpWhere       = True
gpuOpAllowed OpJoin        = True
gpuOpAllowed OpLoop        = True
gpuOpAllowed OpJump        = True
gpuOpAllowed OpSwitch      = True
gpuOpAllowed OpReturn      = True
gpuOpAllowed OpUnreachable = True
gpuOpAllowed OpArrayIndex  = True
gpuOpAllowed OpArrayView   = True
gpuOpAllowed OpRange       = True
gpuOpAllowed OpReduce      = True
gpuOpAllowed OpBarrier     = True
gpuOpAllowed OpAlloc       = True  -- restricted to AllocLocal / AllocShared
gpuOpAllowed OpLoad        = True
gpuOpAllowed OpStore       = True
gpuOpAllowed OpMma         = True
gpuOpAllowed OpShuffle     = True
gpuOpAllowed OpAsyncCopy   = True
gpuOpAllowed _             = False

||| Universal theorem: every GPU scalar type is unconditionally `Send` across
||| any `TypeEnv`.
public export
gpuScalarIsSend : (tenv : TypeEnv) -> (t : Ty) ->
                  isGpuScalarTy t = True -> isSendTy tenv t = True
gpuScalarIsSend _ TUnit      _ = Refl
gpuScalarIsSend _ TBool      _ = Refl
gpuScalarIsSend _ (TInt _ _) _ = Refl
gpuScalarIsSend _ TF64         _  = Refl
gpuScalarIsSend _ TF32         _  = Refl
gpuScalarIsSend _ TF16         _  = Refl
gpuScalarIsSend _ TBF16        _  = Refl
gpuScalarIsSend _ TF8E4M3      _  = Refl
gpuScalarIsSend _ TF8E5M2      _  = Refl
gpuScalarIsSend _ (TPacked4 _) _  = Refl
gpuScalarIsSend e (TVec _ a)   ok = gpuScalarIsSend e a ok
gpuScalarIsSend _ TChar      p = absurd p
gpuScalarIsSend _ TBig       p = absurd p
gpuScalarIsSend _ TStr       p = absurd p
gpuScalarIsSend _ TBuilder   p = absurd p
gpuScalarIsSend _ THandle    p = absurd p
gpuScalarIsSend _ (TSum _)   p = absurd p
gpuScalarIsSend _ (TProd _)  p = absurd p
gpuScalarIsSend _ (TArray _ _) p = absurd p
gpuScalarIsSend _ (TLArray _ _) p = absurd p
gpuScalarIsSend _ TBuffer    p = absurd p
gpuScalarIsSend _ (TIORef _) p = absurd p
gpuScalarIsSend _ (TIOArray _) p = absurd p
gpuScalarIsSend _ (TClosure _) p = absurd p
gpuScalarIsSend _ (TMemo _)  p = absurd p
gpuScalarIsSend _ (THolePtr _) p = absurd p
gpuScalarIsSend _ TReuseTok  p = absurd p
gpuScalarIsSend _ (TForeign _) p = absurd p

||| Universal theorem: every GPU scalar type has zero effectful drop.
public export
gpuScalarNoDrop : (tenv : TypeEnv) -> (t : Ty) ->
                  isGpuScalarTy t = True -> hasEffectfulDrop tenv t = False
gpuScalarNoDrop _ TUnit      _ = Refl
gpuScalarNoDrop _ TBool      _ = Refl
gpuScalarNoDrop _ (TInt _ _) _ = Refl
gpuScalarNoDrop _ TF64         _  = Refl
gpuScalarNoDrop _ TF32         _  = Refl
gpuScalarNoDrop _ TF16         _  = Refl
gpuScalarNoDrop _ TBF16        _  = Refl
gpuScalarNoDrop _ TF8E4M3      _  = Refl
gpuScalarNoDrop _ TF8E5M2      _  = Refl
gpuScalarNoDrop _ (TPacked4 _) _  = Refl
gpuScalarNoDrop e (TVec _ a)   ok = gpuScalarNoDrop e a ok
gpuScalarNoDrop _ TChar      p = absurd p
gpuScalarNoDrop _ TBig       p = absurd p
gpuScalarNoDrop _ TStr       p = absurd p
gpuScalarNoDrop _ TBuilder   p = absurd p
gpuScalarNoDrop _ THandle    p = absurd p
gpuScalarNoDrop _ (TSum _)   p = absurd p
gpuScalarNoDrop _ (TProd _)  p = absurd p
gpuScalarNoDrop _ (TArray _ _) p = absurd p
gpuScalarNoDrop _ (TLArray _ _) p = absurd p
gpuScalarNoDrop _ TBuffer    p = absurd p
gpuScalarNoDrop _ (TIORef _) p = absurd p
gpuScalarNoDrop _ (TIOArray _) p = absurd p
gpuScalarNoDrop _ (TClosure _) p = absurd p
gpuScalarNoDrop _ (TMemo _)  p = absurd p
gpuScalarNoDrop _ (THolePtr _) p = absurd p
gpuScalarNoDrop _ TReuseTok  p = absurd p
gpuScalarNoDrop _ (TForeign _) p = absurd p

||| Universal theorem: every GPU kernel boundary parameter type is `Send`
||| (safe to pass zero-copy via Apple Unified Memory or copy to RTX 3090 VRAM).
public export
gpuParamIsSend : (tenv : TypeEnv) -> (t : Ty) ->
                 isGpuParamTy t = True -> isSendTy tenv t = True
gpuParamIsSend tenv (TArray _ el)  ok = gpuScalarIsSend tenv el ok
gpuParamIsSend tenv (TLArray _ el) ok = gpuScalarIsSend tenv el ok
gpuParamIsSend tenv TUnit          ok = gpuScalarIsSend tenv TUnit ok
gpuParamIsSend tenv TBool          ok = gpuScalarIsSend tenv TBool ok
gpuParamIsSend tenv (TInt w s)     ok = gpuScalarIsSend tenv (TInt w s) ok
gpuParamIsSend tenv TF64           ok = gpuScalarIsSend tenv TF64 ok
gpuParamIsSend tenv TF32           ok = gpuScalarIsSend tenv TF32 ok
gpuParamIsSend tenv TF16           ok = gpuScalarIsSend tenv TF16 ok
gpuParamIsSend tenv TBF16          ok = gpuScalarIsSend tenv TBF16 ok
gpuParamIsSend tenv TF8E4M3        ok = gpuScalarIsSend tenv TF8E4M3 ok
gpuParamIsSend tenv TF8E5M2        ok = gpuScalarIsSend tenv TF8E5M2 ok
gpuParamIsSend tenv (TPacked4 k)   ok = gpuScalarIsSend tenv (TPacked4 k) ok
gpuParamIsSend tenv (TVec n a)     ok = gpuScalarIsSend tenv (TVec n a) ok
gpuParamIsSend _    TChar          p  = absurd p
gpuParamIsSend _    TBig           p  = absurd p
gpuParamIsSend _    TStr           p  = absurd p
gpuParamIsSend _    TBuilder       p  = absurd p
gpuParamIsSend _    THandle        p  = absurd p
gpuParamIsSend _    (TSum _)       p  = absurd p
gpuParamIsSend _    (TProd _)      p  = absurd p
gpuParamIsSend _    TBuffer        p  = absurd p
gpuParamIsSend _    (TIORef _)     p  = absurd p
gpuParamIsSend _    (TIOArray _)   p  = absurd p
gpuParamIsSend _    (TClosure _)   p  = absurd p
gpuParamIsSend _    (TMemo _)      p  = absurd p
gpuParamIsSend _    (THolePtr _)   p  = absurd p
gpuParamIsSend _    TReuseTok      p  = absurd p
gpuParamIsSend _    (TForeign _)   p  = absurd p

||| Universal theorem: every GPU kernel boundary parameter has zero effectful drop.
public export
gpuParamNoDrop : (tenv : TypeEnv) -> (t : Ty) ->
                 isGpuParamTy t = True -> hasEffectfulDrop tenv t = False
gpuParamNoDrop tenv (TArray _ el)  ok = gpuScalarNoDrop tenv el ok
gpuParamNoDrop tenv (TLArray _ el) ok = gpuScalarNoDrop tenv el ok
gpuParamNoDrop tenv TUnit          ok = gpuScalarNoDrop tenv TUnit ok
gpuParamNoDrop tenv TBool          ok = gpuScalarNoDrop tenv TBool ok
gpuParamNoDrop tenv (TInt w s)     ok = gpuScalarNoDrop tenv (TInt w s) ok
gpuParamNoDrop tenv TF64           ok = gpuScalarNoDrop tenv TF64 ok
gpuParamNoDrop tenv TF32           ok = gpuScalarNoDrop tenv TF32 ok
gpuParamNoDrop tenv TF16           ok = gpuScalarNoDrop tenv TF16 ok
gpuParamNoDrop tenv TBF16          ok = gpuScalarNoDrop tenv TBF16 ok
gpuParamNoDrop tenv TF8E4M3        ok = gpuScalarNoDrop tenv TF8E4M3 ok
gpuParamNoDrop tenv TF8E5M2        ok = gpuScalarNoDrop tenv TF8E5M2 ok
gpuParamNoDrop tenv (TPacked4 k)   ok = gpuScalarNoDrop tenv (TPacked4 k) ok
gpuParamNoDrop tenv (TVec n a)     ok = gpuScalarNoDrop tenv (TVec n a) ok
gpuParamNoDrop _    TChar          p  = absurd p
gpuParamNoDrop _    TBig           p  = absurd p
gpuParamNoDrop _    TStr           p  = absurd p
gpuParamNoDrop _    TBuilder       p  = absurd p
gpuParamNoDrop _    THandle        p  = absurd p
gpuParamNoDrop _    (TSum _)       p  = absurd p
gpuParamNoDrop _    (TProd _)      p  = absurd p
gpuParamNoDrop _    TBuffer        p  = absurd p
gpuParamNoDrop _    (TIORef _)     p  = absurd p
gpuParamNoDrop _    (TIOArray _)   p  = absurd p
gpuParamNoDrop _    (TClosure _)   p  = absurd p
gpuParamNoDrop _    (TMemo _)      p  = absurd p
gpuParamNoDrop _    (THolePtr _)   p  = absurd p
gpuParamNoDrop _    TReuseTok      p  = absurd p
gpuParamNoDrop _    (TForeign _)   p  = absurd p

||| Universal theorem: no GPU-admissible op (other than `OpAlloc` restricted to
||| on-chip `AllocLocal` SRAM) ever performs heap allocation.
public export
gpuOpNeverAllocatesHeap : (o : Op) -> gpuOpAllowed o = True ->
                          (o = OpAlloc -> Void) -> opAllocates o = False
gpuOpNeverAllocatesHeap OpConst       _ _   = Refl
gpuOpNeverAllocatesHeap OpParam       _ _   = Refl
gpuOpNeverAllocatesHeap OpAlu         _ _   = Refl
gpuOpNeverAllocatesHeap OpCast        _ _   = Refl
gpuOpNeverAllocatesHeap OpWhere       _ _   = Refl
gpuOpNeverAllocatesHeap OpJoin        _ _   = Refl
gpuOpNeverAllocatesHeap OpLoop        _ _   = Refl
gpuOpNeverAllocatesHeap OpJump        _ _   = Refl
gpuOpNeverAllocatesHeap OpSwitch      _ _   = Refl
gpuOpNeverAllocatesHeap OpReturn      _ _   = Refl
gpuOpNeverAllocatesHeap OpUnreachable _ _   = Refl
gpuOpNeverAllocatesHeap OpArrayIndex  _ _   = Refl
gpuOpNeverAllocatesHeap OpArrayView   _ _   = Refl
gpuOpNeverAllocatesHeap OpRange       _ _   = Refl
gpuOpNeverAllocatesHeap OpReduce      _ _   = Refl
gpuOpNeverAllocatesHeap OpBarrier     _ _   = Refl
gpuOpNeverAllocatesHeap OpAlloc       _ neq = void (neq Refl)
gpuOpNeverAllocatesHeap OpLoad        _ _   = Refl
gpuOpNeverAllocatesHeap OpStore       _ _   = Refl
gpuOpNeverAllocatesHeap OpMma         _ _   = Refl
gpuOpNeverAllocatesHeap OpShuffle     _ _   = Refl
gpuOpNeverAllocatesHeap OpAsyncCopy   _ _   = Refl
gpuOpNeverAllocatesHeap OpCall        p _   = absurd p
gpuOpNeverAllocatesHeap OpTailCall    p _   = absurd p
gpuOpNeverAllocatesHeap OpGuard       p _   = absurd p
gpuOpNeverAllocatesHeap OpCrash       p _   = absurd p
gpuOpNeverAllocatesHeap OpWait        p _   = absurd p
gpuOpNeverAllocatesHeap OpCon         p _   = absurd p
gpuOpNeverAllocatesHeap OpField       p _   = absurd p
gpuOpNeverAllocatesHeap OpTag         p _   = absurd p
gpuOpNeverAllocatesHeap OpLambda      p _   = absurd p
gpuOpNeverAllocatesHeap OpApply       p _   = absurd p
gpuOpNeverAllocatesHeap OpMemoDelay   p _   = absurd p
gpuOpNeverAllocatesHeap OpMemoForce   p _   = absurd p
gpuOpNeverAllocatesHeap OpArrayBuild  p _   = absurd p
gpuOpNeverAllocatesHeap OpExchange    p _   = absurd p
gpuOpNeverAllocatesHeap OpArrayUpdate p _   = absurd p
gpuOpNeverAllocatesHeap OpDup         p _   = absurd p
gpuOpNeverAllocatesHeap OpDrop        p _   = absurd p
gpuOpNeverAllocatesHeap OpIsUnique    p _   = absurd p
gpuOpNeverAllocatesHeap OpReset       p _   = absurd p
gpuOpNeverAllocatesHeap OpReuse       p _   = absurd p
gpuOpNeverAllocatesHeap OpHole        p _   = absurd p
gpuOpNeverAllocatesHeap OpFrameOp     p _   = absurd p
gpuOpNeverAllocatesHeap OpExtCall     p _   = absurd p

-- 5. Universal Apple Silicon DMP Pointer-First Field Layout Permutation Proofs

||| Predicate identifying heap-pointer fields that benefit from Apple Silicon
||| Data Memory-Dependent Prefetcher (DMP) placement at the front of ADT cells.
public export
isDmpPtrTy : Ty -> Bool
isDmpPtrTy (TSum _)      = True
isDmpPtrTy (TArray _ _)  = True
isDmpPtrTy (TLArray _ _) = True
isDmpPtrTy TStr          = True
isDmpPtrTy TBig          = True
isDmpPtrTy (TIORef _)    = True
isDmpPtrTy (TIOArray _)  = True
isDmpPtrTy (TClosure _)  = True
isDmpPtrTy (TMemo _)     = True
isDmpPtrTy TBuffer       = True
isDmpPtrTy _             = False

public export
dmpPtrFields : List (Nat, Ty) -> List (Nat, Ty)
dmpPtrFields [] = []
dmpPtrFields ((i, t) :: rest) =
  if isDmpPtrTy t then (i, t) :: dmpPtrFields rest else dmpPtrFields rest

public export
dmpScalarFields : List (Nat, Ty) -> List (Nat, Ty)
dmpScalarFields [] = []
dmpScalarFields ((i, t) :: rest) =
  if isDmpPtrTy t then dmpScalarFields rest else (i, t) :: dmpScalarFields rest

||| Stable pointer-first field permutation for ADT cells (preserves original
||| field index `Nat` on every entry).
public export
dmpSortFields : List (Nat, Ty) -> List (Nat, Ty)
dmpSortFields xs = dmpPtrFields xs ++ dmpScalarFields xs

public export
data AllBool : (a -> Bool) -> List a -> Type where
  ABNil  : AllBool p []
  ABCons : p x = True -> AllBool p xs -> AllBool p (x :: xs)

||| Proof witness that a field list places every DMP pointer strictly before
||| every non-pointer scalar field.
public export
data PtrFirstOrdered : List (Nat, Ty) -> Type where
  PFScalarsOnly : AllBool (\ft => not (isDmpPtrTy (Builtin.snd ft))) xs -> PtrFirstOrdered xs
  PFPtrCons     : isDmpPtrTy (Builtin.snd x) = True -> PtrFirstOrdered xs -> PtrFirstOrdered (x :: xs)

dmpPtrsSound : (xs : List (Nat, Ty)) -> AllBool (\ft => isDmpPtrTy (Builtin.snd ft)) (dmpPtrFields xs)
dmpPtrsSound [] = ABNil
dmpPtrsSound ((_, t) :: rest) with (isDmpPtrTy t) proof pt
  _ | True  = ABCons pt (dmpPtrsSound rest)
  _ | False = dmpPtrsSound rest

dmpScalarsSound : (xs : List (Nat, Ty)) -> AllBool (\ft => not (isDmpPtrTy (Builtin.snd ft))) (dmpScalarFields xs)
dmpScalarsSound [] = ABNil
dmpScalarsSound ((_, t) :: rest) with (isDmpPtrTy t) proof pt
  _ | True  = dmpScalarsSound rest
  _ | False = ABCons (rewrite pt in Refl) (dmpScalarsSound rest)

ptrFirstAppend : AllBool (\ft => isDmpPtrTy (Builtin.snd ft)) ps ->
                 AllBool (\ft => not (isDmpPtrTy (Builtin.snd ft))) ss ->
                 PtrFirstOrdered (ps ++ ss)
ptrFirstAppend ABNil okS = PFScalarsOnly okS
ptrFirstAppend (ABCons okP rest) okS = PFPtrCons okP (ptrFirstAppend rest okS)

||| Universal theorem: `dmpSortFields` places EVERY heap pointer strictly before
||| EVERY scalar field in every ADT constructor.
public export
dmpPointersBeforeScalars : (xs : List (Nat, Ty)) -> PtrFirstOrdered (dmpSortFields xs)
dmpPointersBeforeScalars xs = ptrFirstAppend (dmpPtrsSound xs) (dmpScalarsSound xs)

lenAppendNat : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lenAppendNat [] _ = Refl
lenAppendNat (_ :: xs) ys = cong S (lenAppendNat xs ys)

dmpSplitLen : (xs : List (Nat, Ty)) ->
              length (dmpPtrFields xs) + length (dmpScalarFields xs) = length xs
dmpSplitLen [] = Refl
dmpSplitLen ((_, t) :: rest) with (isDmpPtrTy t)
  _ | True  = cong S (dmpSplitLen rest)
  _ | False = rewrite plusSuccRight (length (dmpPtrFields rest)) (length (dmpScalarFields rest)) in
              cong S (dmpSplitLen rest)

||| Universal theorem: `dmpSortFields` preserves exact field count.
public export
dmpSortPreservesLength : (xs : List (Nat, Ty)) -> length (dmpSortFields xs) = length xs
dmpSortPreservesLength xs =
  rewrite lenAppendNat (dmpPtrFields xs) (dmpScalarFields xs) in dmpSplitLen xs

elemAppendL : Elem x xs -> Elem x (xs ++ ys)
elemAppendL Here = Here
elemAppendL (There e) = There (elemAppendL e)

elemAppendR : (xs : List a) -> Elem x ys -> Elem x (xs ++ ys)
elemAppendR [] e = e
elemAppendR (_ :: xs) e = There (elemAppendR xs e)

elemAppendSplit : (xs, ys : List a) -> Elem x (xs ++ ys) -> Either (Elem x xs) (Elem x ys)
elemAppendSplit [] _ e = Right e
elemAppendSplit (_ :: _) _ Here = Left Here
elemAppendSplit (_ :: xs) ys (There e) =
  case elemAppendSplit xs ys e of
    Left el  => Left (There el)
    Right er => Right er

dmpFwdSplit : (xs : List (Nat, Ty)) -> Elem x xs ->
              Either (Elem x (dmpPtrFields xs)) (Elem x (dmpScalarFields xs))
dmpFwdSplit ((_, t) :: _) Here with (isDmpPtrTy t)
  _ | True  = Left Here
  _ | False = Right Here
dmpFwdSplit ((_, t) :: rest) (There e) with (isDmpPtrTy t)
  _ | True  = case dmpFwdSplit rest e of Left l => Left (There l); Right r => Right r
  _ | False = case dmpFwdSplit rest e of Left l => Left l; Right r => Right (There r)

dmpBwdPtr : (xs : List (Nat, Ty)) -> Elem x (dmpPtrFields xs) -> Elem x xs
dmpBwdPtr [] e = absurd e
dmpBwdPtr ((_, t) :: rest) e with (isDmpPtrTy t)
  _ | True = case e of Here => Here; There e' => There (dmpBwdPtr rest e')
  _ | False = There (dmpBwdPtr rest e)

dmpBwdScalar : (xs : List (Nat, Ty)) -> Elem x (dmpScalarFields xs) -> Elem x xs
dmpBwdScalar [] e = absurd e
dmpBwdScalar ((_, t) :: rest) e with (isDmpPtrTy t)
  _ | True = There (dmpBwdScalar rest e)
  _ | False = case e of Here => Here; There e' => There (dmpBwdScalar rest e')

||| Universal bijective-membership theorem for `dmpSortFields`:
||| every `(fieldIdx, ty)` in input appears in output and vice versa.
public export
dmpSortPreservesMembership : (xs : List (Nat, Ty)) -> (x : (Nat, Ty)) ->
                             (Elem x xs -> Elem x (dmpSortFields xs),
                              Elem x (dmpSortFields xs) -> Elem x xs)
dmpSortPreservesMembership xs _ =
  ( \e => case dmpFwdSplit xs e of
            Left el  => elemAppendL el
            Right er => elemAppendR (dmpPtrFields xs) er
  , \e => case elemAppendSplit (dmpPtrFields xs) (dmpScalarFields xs) e of
            Left el  => dmpBwdPtr xs el
            Right er => dmpBwdScalar xs er )

-- 6. Universal Parallel Warp / SIMD Tree-Reduction Soundness Theorem

||| Algebraic monoid witness licensing parallel SIMDgroup (`simd_sum`),
||| PTX warp butterfly (`shfl.sync.bfly`), and AVX2/NEON tree reductions.
public export
record ReduceMonoid (a : Type) where
  constructor MkReduceMonoid
  op      : a -> a -> a
  ident   : a
  assoc   : (x, y, z : a) -> op (op x y) z = op x (op y z)
  leftId  : (x : a) -> op ident x = x
  rightId : (x : a) -> op x ident = x

||| Binary reduction tree modeling SIMD / warp butterfly reduction topology.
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

foldlApp : (op : a -> a -> a) -> (acc : a) -> (xs, ys : List a) ->
           foldl op acc (xs ++ ys) = foldl op (foldl op acc xs) ys
foldlApp _  _   []        _  = Refl
foldlApp op acc (x :: xs) ys = foldlApp op (op acc x) xs ys

foldlShift : (m : ReduceMonoid a) -> (acc : a) -> (xs : List a) ->
             foldl m.op acc xs = m.op acc (foldl m.op m.ident xs)
foldlShift m acc [] = sym (m.rightId acc)
foldlShift m acc (x :: xs) =
  rewrite foldlShift m (m.op acc x) xs in
  rewrite foldlShift m (m.op m.ident x) xs in
  rewrite m.leftId x in
  m.assoc acc x (foldl m.op m.ident xs)

||| Universal parallel tree-reduction soundness theorem:
||| for ANY `ReduceMonoid m` and ANY binary butterfly reduction tree `t`,
||| parallel tree reduction equals sequential left-fold over `flattenTree t`.
public export
treeReduceEqSeqFold : (m : ReduceMonoid a) -> (t : ReduceTree a) ->
                      evalTree m.op t = foldl m.op m.ident (flattenTree t)
treeReduceEqSeqFold m (RTLeaf x) = sym (m.leftId x)
treeReduceEqSeqFold m (RTNode l r) =
  rewrite treeReduceEqSeqFold m l in
  rewrite treeReduceEqSeqFold m r in
  rewrite foldlApp m.op m.ident (flattenTree l) (flattenTree r) in
  sym (foldlShift m (foldl m.op m.ident (flattenTree l)) (flattenTree r))

-- Concrete monoid witnesses for exact `AcOp` integer & boolean reductions

plusAssocL : (x, y, z : Nat) -> (x + y) + z = x + (y + z)
plusAssocL Z     _ _ = Refl
plusAssocL (S x) y z = cong S (plusAssocL x y z)

public export
natAddMonoid : ReduceMonoid Nat
natAddMonoid = MkReduceMonoid (+) 0 plusAssocL (\_ => Refl) plusZeroRight

multZeroR : (n : Nat) -> n * 0 = 0
multZeroR Z     = Refl
multZeroR (S n) = multZeroR n

multOneR : (n : Nat) -> n * 1 = n
multOneR Z     = Refl
multOneR (S n) = cong S (multOneR n)

multDistR : (a, b, c : Nat) -> (a + b) * c = a * c + b * c
multDistR Z     _ _ = Refl
multDistR (S a) b c = rewrite multDistR a b c in sym (plusAssocL c (a * c) (b * c))

multAssocNat : (a, b, c : Nat) -> (a * b) * c = a * (b * c)
multAssocNat Z     _ _ = Refl
multAssocNat (S a) b c = rewrite multDistR b (a * b) c in rewrite multAssocNat a b c in Refl

public export
natMulMonoid : ReduceMonoid Nat
natMulMonoid = MkReduceMonoid (*) 1 multAssocNat plusZeroRight multOneR

boolAndAssoc : (x, y, z : Bool) -> ((x && y) && z) = (x && (y && z))
boolAndAssoc False _ _ = Refl
boolAndAssoc True  _ _ = Refl

boolAndRightId : (x : Bool) -> (x && True) = x
boolAndRightId False = Refl
boolAndRightId True  = Refl

public export
boolAndMonoid : ReduceMonoid Bool
boolAndMonoid = MkReduceMonoid (\a, b => a && b) True boolAndAssoc (\_ => Refl) boolAndRightId

boolOrAssoc : (x, y, z : Bool) -> ((x || y) || z) = (x || (y || z))
boolOrAssoc False _ _ = Refl
boolOrAssoc True  _ _ = Refl

boolOrRightId : (x : Bool) -> (x || False) = x
boolOrRightId False = Refl
boolOrRightId True  = Refl

public export
boolOrMonoid : ReduceMonoid Bool
boolOrMonoid = MkReduceMonoid (\a, b => a || b) False boolOrAssoc (\_ => Refl) boolOrRightId

boolXor : Bool -> Bool -> Bool
boolXor False b = b
boolXor True  b = not b

boolXorAssoc : (x, y, z : Bool) -> boolXor (boolXor x y) z = boolXor x (boolXor y z)
boolXorAssoc False _     _     = Refl
boolXorAssoc True  False _     = Refl
boolXorAssoc True  True  False = Refl
boolXorAssoc True  True  True  = Refl

boolXorRightId : (x : Bool) -> boolXor x False = x
boolXorRightId False = Refl
boolXorRightId True  = Refl

public export
boolXorMonoid : ReduceMonoid Bool
boolXorMonoid = MkReduceMonoid boolXor False boolXorAssoc (\_ => Refl) boolXorRightId
