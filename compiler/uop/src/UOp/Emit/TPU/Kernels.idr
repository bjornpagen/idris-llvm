-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` Mosaic TPU MLIR kernel emitters for our locked TPU floor:
||| - `tpu-v6e` (Trillium): `32 MiB` VMEM, `1` TC, `0` SC, `256x256` BF16+INT8 MXU
||| - `tpu-v7` (Ironwood+): `64 MiB` VMEM/TC, `2` TC + `4` SC, `4,614 TF` native FP8 MXU
|||
||| Emits:
||| 1. 9-op pure bitwise VPU `MXFP4 (E2M1) -> native E4M3FN` unpack (`emitTpuMxfp4ToFp8Unpack`)
|||    with folded `E_eff = E_scale + 6` feeding Ironwood's `256x256` FP8 MXU (statically
|||    gated by `HasNativeFp8Mxu gen` so `tpu-v6e` cannot emit native FP8 MXU ops).
||| 2. 8-token parallel `(8, 128)` VREG Top-8/256 MoE router (`emitTpuVregTop8Router`)
|||    with deterministic tie-break key `(ord_score & 0xFFFFFF00) | (255 - expert_id)`.
||| 3. DFlash (arXiv:2602.06036) `T=16` parallel speculative verification fused
|||    Attention + MoE Mosaic schedule on both `tpu-v6e` and `tpu-v7`.
module UOp.Emit.TPU.Kernels

import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.String
import UOp.Emit.TPU.Types
import UOp.Proof.TpuV7
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.Types

%default total

-- 1. Locked Two-Generation TPU Floor (`tpu-v6e` Trillium & `tpu-v7` Ironwood+)

public export data TpuGen = TpuV6e | TpuV7

public export
Eq TpuGen where
  TpuV6e == TpuV6e = True
  TpuV7  == TpuV7  = True
  _      == _      = False

public export
record TpuGenProfile where
  constructor MkTpuGenProfile
  gen      : TpuGen
  archName : String
  tensorCores, sparseCores, vmemPerCoreBytes, mxuDim, sublanes, lanes : Nat
  bf16Tflops, fp8Tflops, int8Tops, hbmBwGBs, iciBwGBs : Nat

public export v6eVmemPerCoreBytes, dflashBlockT, mxfp4BitwiseOpCount, e2m1ScaleBiasShift : Nat
v6eVmemPerCoreBytes = 33554432; dflashBlockT = 16; mxfp4BitwiseOpCount = 9; e2m1ScaleBiasShift = 6

public export v6eVmemPerCoreBytesI : Integer
v6eVmemPerCoreBytesI = 33554432

public export
tpuGenProfile : TpuGen -> TpuGenProfile
tpuGenProfile TpuV6e =
  MkTpuGenProfile TpuV6e "tpu-v6e-trillium" 1 0 v6eVmemPerCoreBytes 256 v7Sublanes v7Lanes 918 0 1836 1640 400
tpuGenProfile TpuV7 =
  MkTpuGenProfile TpuV7 "tpu-v7-ironwood" v7TensorCoresPerChip v7SparseCoresPerChip v7VmemPerCoreBytes
    v7MxuDim v7Sublanes v7Lanes v7Bf16Tflops v7Fp8Tflops v7Fp8Tflops v7HbmBwGBs v7IciBwGBs

||| Capability witnesses making native FP8 MXU and SparseCore offload unrepresentable
||| on `tpu-v6e` (Trillium: BF16+INT8 only, 0 SparseCores).
public export
data HasNativeFp8Mxu : TpuGen -> Type where
  V7NativeFp8 : HasNativeFp8Mxu TpuV7

public export
data HasSparseCore : TpuGen -> Type where
  V7SparseCore : HasSparseCore TpuV7

||| Compile-time hardware identity witnesses for the locked `tpu-v6e`/`tpu-v7` floor.
public export
0 tpuFloorHardwareIdentities :
  ( 32 * 1024 * 1024 = UOp.Emit.TPU.Kernels.v6eVmemPerCoreBytesI
  , 64 * 1024 * 1024 = UOp.Proof.TpuV7.v7VmemPerCoreBytesI
  , (tpuGenProfile TpuV6e).tensorCores = 1
  , (tpuGenProfile TpuV6e).sparseCores = 0
  , (tpuGenProfile TpuV6e).fp8Tflops = 0
  , (tpuGenProfile TpuV7).tensorCores = 2
  , (tpuGenProfile TpuV7).sparseCores = 4
  , (tpuGenProfile TpuV7).fp8Tflops = 4614
  , 2 * UOp.Proof.TpuV7.v7Sublanes = UOp.Emit.TPU.Kernels.dflashBlockT
  , UOp.Proof.TpuV7.v7Sublanes * UOp.Proof.TpuV7.v7Lanes = 1024
  )
tpuFloorHardwareIdentities = (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

-- 2. Bit-Exact Reference Oracles & 16-Case Compile-Time `Refl` Proof

||| Exact 9-op pure bitwise VPU unpack: 8x packed E2M1 nibbles in one 32-bit lane
||| -> `(out_even, out_odd)` holding 8x native FP8 `E4M3FN` scaled by `2^-6`.
public export
unpackE2M1ToE4M3Word : Bits32 -> (Bits32, Bits32)
unpackE2M1ToE4M3Word w =
  let s0 = shiftL (w .&. 0x08080808) 4
      m0 = shiftL (w .&. 0x07070707) 2
      s1 = w .&. 0x80808080
      m1 = shiftR (w .&. 0x70707070) 2
  in (s0 .|. m0, s1 .|. m1)

public export
unpackE2M1Nibble : Fin 16 -> Bits8
unpackE2M1Nibble b =
  let x : Bits8 = cast (finToNat b)
  in shiftL (x .&. 0x08) 4 .|. shiftL (x .&. 0x07) 2

public export
expectedE4M3ScaledByte : Fin 16 -> Bits8
expectedE4M3ScaledByte 0  = 0x00; expectedE4M3ScaledByte 1  = 0x04; expectedE4M3ScaledByte 2  = 0x08; expectedE4M3ScaledByte 3  = 0x0C
expectedE4M3ScaledByte 4  = 0x10; expectedE4M3ScaledByte 5  = 0x14; expectedE4M3ScaledByte 6  = 0x18; expectedE4M3ScaledByte 7  = 0x1C
expectedE4M3ScaledByte 8  = 0x80; expectedE4M3ScaledByte 9  = 0x84; expectedE4M3ScaledByte 10 = 0x88; expectedE4M3ScaledByte 11 = 0x8C
expectedE4M3ScaledByte 12 = 0x90; expectedE4M3ScaledByte 13 = 0x94; expectedE4M3ScaledByte 14 = 0x98; expectedE4M3ScaledByte 15 = 0x9C

||| Exhaustive 16-case compile-time proof that the bitwise alignment produces exact
||| `E4M3FN(E2M1(b) * 2^-6)` for all 16 E2M1 patterns (incl. `-0.0` and `+-0.5`).
public export
0 e2m1ToE4M3BitExact : (b : Fin 16) -> unpackE2M1Nibble b = expectedE4M3ScaledByte b
e2m1ToE4M3BitExact 0  = Refl; e2m1ToE4M3BitExact 1  = Refl; e2m1ToE4M3BitExact 2  = Refl; e2m1ToE4M3BitExact 3  = Refl
e2m1ToE4M3BitExact 4  = Refl; e2m1ToE4M3BitExact 5  = Refl; e2m1ToE4M3BitExact 6  = Refl; e2m1ToE4M3BitExact 7  = Refl
e2m1ToE4M3BitExact 8  = Refl; e2m1ToE4M3BitExact 9  = Refl; e2m1ToE4M3BitExact 10 = Refl; e2m1ToE4M3BitExact 11 = Refl
e2m1ToE4M3BitExact 12 = Refl; e2m1ToE4M3BitExact 13 = Refl; e2m1ToE4M3BitExact 14 = Refl; e2m1ToE4M3BitExact 15 = Refl

||| Order-preserving IEEE-754 f32 bit mapping + deterministic lowest-`expert_id` tie-break.
public export
ieeeF32BitsToOrdered : Bits32 -> Bits32
ieeeF32BitsToOrdered bits =
  let neg  : Bool   = (bits .&. 0x80000000) /= 0
      mask : Bits32 = if neg then 0xFFFFFFFF else 0x80000000
  in xor bits mask

public export
packRouterKey : Bits32 -> Bits32 -> Bits32
packRouterKey f32Bits expertId =
  let ordScore = ieeeF32BitsToOrdered f32Bits
      tie      = 255 - (expertId .&. 0xFF)
  in (ordScore .&. 0xFFFFFF00) .|. tie

-- 3. Kernel 1: 9-Op Bitwise VPU MXFP4 (E2M1) -> Native E4M3FN + 256x256 FP8 MXU

public export
record TpuMxfp4Fp8Spec where
  constructor MkTpuMxfp4Fp8Spec
  kernelName : String
  tileM, tileN, tileK : Nat
  0 mxu256 : Mxu256TileShape tileM tileN tileK

public export
parseTpuMxfp4Fp8Spec : String -> Nat -> Nat -> Nat -> Either TpuEmitErr TpuMxfp4Fp8Spec
parseTpuMxfp4Fp8Spec nm m n k =
  case parseMxu256TileShape m n k of
    Nothing => Left (ErrMxuDimNotMultiple256 (if natMod m 256 /= 0 then m else if natMod n 256 /= 0 then n else k))
    Just ok => Right (MkTpuMxfp4Fp8Spec nm m n k ok)

||| Emit the 9-op pure bitwise VPU `MXFP4 (E2M1) -> native E4M3FN` unpack with folded
||| E8M0 block scale (`E_eff = E_scale + 6`) feeding Ironwood's `256x256` FP8 MXU.
||| Requires `HasNativeFp8Mxu gen` so `tpu-v6e` is rejected at compile time.
public export
emitTpuMxfp4ToFp8Unpack : {gen : TpuGen} -> {auto 0 fp8Ok : HasNativeFp8Mxu gen} ->
                          TpuMxfp4Fp8Spec -> String
emitTpuMxfp4ToFp8Unpack sp =
  let vregI32 = "vector<8x128xi32>"
      vregFp8 = "vector<8x512xf8E4M3FN>"
      vregF32 = "vector<8x128xf32>"
      aSubTy  = formatVectorTy [128, 128] TpuF8E4M3FN
      bSubTy  = formatVectorTy [128, 128] TpuF8E4M3FN
      cSubTy  = formatVectorTy [128, 128] TpuF32
      aMemTy  = formatMemRefTy [sp.tileM, sp.tileK] TpuF8E4M3FN SpaceVmem
      bRawTy  = formatMemRefTy [sp.tileK, natDiv sp.tileN 8] TpuS32 SpaceVmem
      bFp8Ty  = formatMemRefTy [sp.tileK, sp.tileN] TpuF8E4M3FN SpaceVmem
      scMemTy = formatMemRefTy [natDiv sp.tileK 32, sp.tileN] TpuS32 SpaceVmem
      cMemTy  = formatMemRefTy [sp.tileM, sp.tileN] TpuF32 SpaceVmem
  in finishMlir $ emitMlirLines 0
       [ "// SPDX-License-Identifier: 0BSD"
       , "// Ironwood+ TPU v7: 9-op pure bitwise VPU MXFP4 (E2M1) -> native E4M3FN + 256x256 FP8 MXU"
       , "module @" ++ sp.kernelName ++ " attributes {tpu.arch = \"tpu-v7-ironwood\", tpu.vmem_bytes = 67108864 : i64, tpu.fp8_tflops = 4614 : i64} {"
       , "  func.func @" ++ sp.kernelName ++ "(%vmem_act : " ++ aMemTy ++ ", %vmem_w_mxfp4 : " ++ bRawTy
           ++ ", %vmem_w_e8m0 : " ++ scMemTy ++ ", %vmem_w_fp8 : " ++ bFp8Ty ++ ", %vmem_acc : " ++ cMemTy ++ ") {"
       , "    %c0 = arith.constant 0 : index"
       , "    %c_08080808 = arith.constant dense<134744072> : " ++ vregI32 ++ " // 0x08080808"
       , "    %c_07070707 = arith.constant dense<117901063> : " ++ vregI32 ++ " // 0x07070707"
       , "    %c_80808080 = arith.constant dense<-2139062144> : " ++ vregI32 ++ " // 0x80808080"
       , "    %c_70707070 = arith.constant dense<1886417008> : " ++ vregI32 ++ " // 0x70707070"
       , "    %c2_v = arith.constant dense<2> : " ++ vregI32
       , "    %c4_v = arith.constant dense<4> : " ++ vregI32
       , "    %c6_v = arith.constant dense<6> : " ++ vregI32
       , "    %c23_v = arith.constant dense<23> : " ++ vregI32
       , "    %w = vector.load %vmem_w_mxfp4[%c0, %c0] : " ++ bRawTy ++ ", " ++ vregI32
       , "    // 9-op pure bitwise VPU unpack: out_even = ((w & 0x08080808) << 4) | ((w & 0x07070707) << 2)"
       , "    %s0_m = arith.andi %w, %c_08080808 : " ++ vregI32
       , "    %s0 = arith.shli %s0_m, %c4_v : " ++ vregI32
       , "    %m0_m = arith.andi %w, %c_07070707 : " ++ vregI32
       , "    %m0 = arith.shli %m0_m, %c2_v : " ++ vregI32
       , "    %out_even = arith.ori %s0, %m0 : " ++ vregI32
       , "    // out_odd = (w & 0x80808080) | ((w & 0x70707070) >> 2)"
       , "    %s1 = arith.andi %w, %c_80808080 : " ++ vregI32
       , "    %m1_m = arith.andi %w, %c_70707070 : " ++ vregI32
       , "    %m1 = arith.shrui %m1_m, %c2_v : " ++ vregI32
       , "    %out_odd = arith.ori %s1, %m1 : " ++ vregI32
       , "    %fp8_even = vector.bitcast %out_even : " ++ vregI32 ++ " to " ++ vregFp8
       , "    %fp8_odd = vector.bitcast %out_odd : " ++ vregI32 ++ " to " ++ vregFp8
       , "    tpu.vmem_interleave_store %fp8_even, %fp8_odd into %vmem_w_fp8[%c0, %c0] : " ++ vregFp8 ++ ", " ++ vregFp8 ++ " -> " ++ bFp8Ty
       , "    // Fold 2^+6 restoration into block-32 E8M0 scale: E_eff = E_scale + 6"
       , "    %e_scale = vector.load %vmem_w_e8m0[%c0, %c0] : " ++ scMemTy ++ ", " ++ vregI32
       , "    %e_eff = arith.addi %e_scale, %c6_v : " ++ vregI32
       , "    %scale_bits = arith.shli %e_eff, %c23_v : " ++ vregI32
       , "    %scale_f32 = arith.bitcast %scale_bits : " ++ vregI32 ++ " to " ++ vregF32
       , "    %lhs = vector.load %vmem_act[%c0, %c0] : " ++ aMemTy ++ ", " ++ aSubTy
       , "    %rhs = vector.load %vmem_w_fp8[%c0, %c0] : " ++ bFp8Ty ++ ", " ++ bSubTy
       , "    %acc = vector.load %vmem_acc[%c0, %c0] : " ++ cMemTy ++ ", " ++ cSubTy
       , "    %out = vector.contract {indexing_maps = [affine_map<(m, n, k) -> (m, k)>, affine_map<(m, n, k) -> (k, n)>, affine_map<(m, n, k) -> (m, n)>], iterator_types = [\"parallel\", \"parallel\", \"reduction\"], kind = #vector.kind<add>, tpu.mxu_precision = \"f8E4M3FN_f32\", tpu.mxu_dim = 256 : i32} %lhs, %rhs, %acc : "
           ++ aSubTy ++ ", " ++ bSubTy ++ " into " ++ cSubTy
       , "    vector.store %out, %vmem_acc[%c0, %c0] : " ++ cMemTy ++ ", " ++ cSubTy
       , "    %acc_head = vector.load %vmem_acc[%c0, %c0] : " ++ cMemTy ++ ", " ++ vregF32
       , "    %acc_scaled = arith.mulf %acc_head, %scale_f32 : " ++ vregF32
       , "    vector.store %acc_scaled, %vmem_acc[%c0, %c0] : " ++ cMemTy ++ ", " ++ vregF32
       , "    return", "  }", "}"
       ] initMlirBuilder

-- 4. Kernel 2: 8-Token Parallel `(8, 128)` VREG Top-8/256 MoE Router (v6e + v7)

emitPackHalf : String -> String -> String -> List String
emitPackHalf sfx srcVec expBase =
  let vF32 = "vector<8x128xf32>"; vI32 = "vector<8x128xi32>"
  in [ "    %bits_" ++ sfx ++ " = arith.bitcast " ++ srcVec ++ " : " ++ vF32 ++ " to " ++ vI32
     , "    %sgn_" ++ sfx ++ " = arith.shrsi %bits_" ++ sfx ++ ", %c31_v : " ++ vI32
     , "    %msk_" ++ sfx ++ " = arith.ori %sgn_" ++ sfx ++ ", %c_80000000 : " ++ vI32
     , "    %ord_" ++ sfx ++ " = arith.xori %bits_" ++ sfx ++ ", %msk_" ++ sfx ++ " : " ++ vI32
     , "    %hi24_" ++ sfx ++ " = arith.andi %ord_" ++ sfx ++ ", %c_FFFFFF00 : " ++ vI32
     , "    %eid_" ++ sfx ++ " = arith.addi %lane_id, " ++ expBase ++ " : " ++ vI32
     , "    %tie_" ++ sfx ++ " = arith.subi %c_255, %eid_" ++ sfx ++ " : " ++ vI32
     , "    %key_" ++ sfx ++ " = arith.ori %hi24_" ++ sfx ++ ", %tie_" ++ sfx ++ " : " ++ vI32 ]

||| Emit the 8-token parallel `(8, 128)` VREG Top-8/256 MoE router for `tpu-v6e` or `tpu-v7`.
||| Packs 8 tokens across the 8 sublanes of two `(8, 128)` VREGs (`experts 0..127` & `128..255`)
||| with `key_u32 = (ord_score & 0xFFFFFF00) | (255 - expert_id)`.
public export
emitTpuVregTop8Router : TpuGen -> String -> String
emitTpuVregTop8Router gen kernelName =
  let prof  = tpuGenProfile gen
      vF32  = "vector<8x128xf32>"; vI32 = "vector<8x128xi32>"
      logTy = formatMemRefTy [8, 256] TpuF32 SpaceVmem
      idxTy = formatMemRefTy [8, 128] TpuS32 SpaceVmem
      wgtTy = formatMemRefTy [8, 128] TpuF32 SpaceVmem
  in finishMlir $ emitMlirLines 0
       ([ "// SPDX-License-Identifier: 0BSD"
        , "// 8-Token Parallel (8, 128) VREG Top-8/256 MoE Router (" ++ prof.archName ++ ")"
        , "module @" ++ kernelName ++ " attributes {tpu.arch = \"" ++ prof.archName
            ++ "\", tpu.vmem_bytes = " ++ show prof.vmemPerCoreBytes
            ++ " : i64, tpu.tensor_cores = " ++ show prof.tensorCores
            ++ " : i32, tpu.sparse_cores = " ++ show prof.sparseCores ++ " : i32} {"
        , "  func.func @" ++ kernelName ++ "(%logits : " ++ logTy ++ ", %top8_idx : " ++ idxTy ++ ", %top8_wgt : " ++ wgtTy ++ ") {"
        , "    %c0 = arith.constant 0 : index"
        , "    %c128 = arith.constant 128 : index"
        , "    %c31_v = arith.constant dense<31> : " ++ vI32
        , "    %c0_v = arith.constant dense<0> : " ++ vI32
        , "    %c128_v = arith.constant dense<128> : " ++ vI32
        , "    %c_255 = arith.constant dense<255> : " ++ vI32
        , "    %c_80000000 = arith.constant dense<-2147483648> : " ++ vI32 ++ " // 0x80000000"
        , "    %c_FFFFFF00 = arith.constant dense<-256> : " ++ vI32 ++ " // 0xFFFFFF00"
        , "    %lane_id = tpu.iota {dimension = 1 : i32} : " ++ vI32
        , "    %s_lo = vector.load %logits[%c0, %c0] : " ++ logTy ++ ", " ++ vF32
        , "    %s_hi = vector.load %logits[%c0, %c128] : " ++ logTy ++ ", " ++ vF32
        ] ++ emitPackHalf "lo" "%s_lo" "%c0_v" ++ emitPackHalf "hi" "%s_hi" "%c128_v" ++
        [ "    %sorted_lo = tpu.bitonic_sort %key_lo {dimension = 1 : i32, descending = true, top_k = 8 : i32} : " ++ vI32
        , "    %sorted_hi = tpu.bitonic_sort %key_hi {dimension = 1 : i32, descending = true, top_k = 8 : i32} : " ++ vI32
        , "    %merged = tpu.bitonic_merge_top8 %sorted_lo, %sorted_hi {dimension = 1 : i32, descending = true} : " ++ vI32
        , "    %inv_eid = arith.andi %merged, %c_255 : " ++ vI32
        , "    %expert_ids = arith.subi %c_255, %inv_eid : " ++ vI32
        , "    %ord_top = arith.andi %merged, %c_FFFFFF00 : " ++ vI32
        , "    %wgt_bits = arith.xori %ord_top, %c_80000000 : " ++ vI32
        , "    %wgt_raw = arith.bitcast %wgt_bits : " ++ vI32 ++ " to " ++ vF32
        , "    %wgt_norm = tpu.vpu_top8_softmax %wgt_raw {dimension = 1 : i32} : " ++ vF32
        , "    vector.store %expert_ids, %top8_idx[%c0, %c0] : " ++ idxTy ++ ", " ++ vI32
        , "    vector.store %wgt_norm, %top8_wgt[%c0, %c0] : " ++ wgtTy ++ ", " ++ vF32
        , "    return", "  }", "}"
        ]) initMlirBuilder

-- 5. Kernel 3: DFlash (2602.06036) T=16 Parallel Spec-Verify Fused Attention + MoE

public export
record DFlashT16Spec where
  constructor MkDFlashT16Spec
  kernelName : String
  gen        : TpuGen
  hiddenDim, headDim, swaWindow, numExperts, topK, vmemEstBytes : Nat

public export
record VerifiedDFlashT16 where
  constructor MkVerifiedDFlashT16
  spec            : DFlashT16Spec
  profile         : TpuGenProfile
  0 vmemOk        : LTE spec.vmemEstBytes profile.vmemPerCoreBytes
  0 hiddenAligned : AlignedVregTile UOp.Emit.TPU.Kernels.dflashBlockT spec.hiddenDim

||| Parse and verify a DFlash `T=16` schedule against `tpu-v6e` (`32 MiB`) or
||| `tpu-v7` (`64 MiB`) static VMEM capacity and `(8, 128)` VREG alignment.
public export
buildDFlashT16Schedule : DFlashT16Spec -> Either TpuEmitErr VerifiedDFlashT16
buildDFlashT16Schedule sp =
  let prof = tpuGenProfile sp.gen
  in case decideBool (sp.vmemEstBytes <= prof.vmemPerCoreBytes) of
       IsFalse _ => Left (ErrVmemOverflow sp.vmemEstBytes prof.vmemPerCoreBytes)
       IsTrue leOk =>
         case parseAlignedVregTile dflashBlockT sp.hiddenDim of
           Nothing   => Left (ErrMisalignedVregTile dflashBlockT sp.hiddenDim)
           Just alOk => Right (MkVerifiedDFlashT16 sp prof (lteBoolSound sp.vmemEstBytes prof.vmemPerCoreBytes leOk) alOk)

||| Emit the DFlash (arXiv:2602.06036) `T=16` parallel speculative verification fused
||| Attention + MoE Mosaic schedule for `tpu-v6e` (BF16/INT8, 0 SC) or `tpu-v7` (FP8, 4 SC + ICI).
public export
emitTpuDFlashT16Schedule : VerifiedDFlashT16 -> String
emitTpuDFlashT16Schedule vd =
  let sp     = vd.spec; prof = vd.profile
      mxuDt  = case sp.gen of TpuV6e => TpuBF16; TpuV7 => TpuF8E4M3FN
      mxuStr = case sp.gen of TpuV6e => "bf16_f32"; TpuV7 => "f8E4M3FN_f32"
      qMem   = formatMemRefTy [16, sp.hiddenDim] mxuDt SpaceVmem
      kvMem  = formatMemRefTy [sp.swaWindow, sp.headDim] mxuDt SpaceVmem
      tapMem = formatMemRefTy [4, 16, sp.hiddenDim] TpuBF16 SpaceVmem
      logMem = formatMemRefTy [16, sp.numExperts] TpuF32 SpaceVmem
      dmaSem = "memref<!tpu.dma_semaphore, #tpu.memory_space<semaphore_mem>>"
      hwSem  = "memref<!tpu.semaphore, #tpu.memory_space<semaphore_mem>>"
      semParams = case sp.gen of
        TpuV6e => [ "      %sem_kv : " ++ dmaSem ++ ") {" ]
        TpuV7  => [ "      %sem_kv : " ++ dmaSem ++ ", %sem_sc : " ++ hwSem ++ ", %sem_ici_s : " ++ hwSem ++ ", %sem_ici_r : " ++ hwSem ++ ") {" ]
      genOps = case sp.gen of
        TpuV6e => [ "    tpu.dma_wait_vmem %sem_kv : " ++ dmaSem ]
        TpuV7  => [ "    tpu.sparsecore_pull_gather_async %kv_ring[%sem_sc] {stream = \"pull\"} : " ++ kvMem
                  , "    tpu.enqueue_remote_dma %q_block to %q_block (%sem_ici_s, %sem_ici_r) {ici_axis = \"x\"} : " ++ qMem ]
  in finishMlir $ emitMlirLines 0
       ([ "// SPDX-License-Identifier: 0BSD"
        , "// DFlash (2602.06036) T=16 Parallel Spec-Verify Fused Attention + MoE (" ++ prof.archName ++ ")"
        , "module @" ++ sp.kernelName ++ " attributes {tpu.arch = \"" ++ prof.archName
            ++ "\", tpu.vmem_cap_bytes = " ++ show prof.vmemPerCoreBytes
            ++ " : i64, tpu.vmem_used_bytes = " ++ show sp.vmemEstBytes
            ++ " : i64, tpu.tensor_cores = " ++ show prof.tensorCores
            ++ " : i32, tpu.sparse_cores = " ++ show prof.sparseCores
            ++ " : i32, tpu.dflash_block_t = 16 : i32, tpu.vreg_sublane_batches = 2 : i32} {"
        , "  func.func @" ++ sp.kernelName ++ "(%q_block : " ++ qMem ++ ", %kv_ring : " ++ kvMem
            ++ ", %tap_feats : " ++ tapMem ++ ", %router_logits : " ++ logMem ++ ","
        ] ++ semParams ++ genOps ++
        [ "    tpu.splash_attention_causal %q_block, %kv_ring {block_t = 16 : i32, swa_window = "
            ++ show sp.swaWindow ++ " : i32, mxu_precision = \"" ++ mxuStr ++ "\", mxu_dim = 256 : i32} : " ++ qMem ++ ", " ++ kvMem
        , "    tpu.dflash_tap_features %q_block into %tap_feats {tap_count = 4 : i32, block_t = 16 : i32} : " ++ qMem ++ " -> " ++ tapMem
        , "    tpu.vreg_top8_router_batch %router_logits {batch_idx = 0 : i32, tokens = 8 : i32, experts = "
            ++ show sp.numExperts ++ " : i32, top_k = " ++ show sp.topK ++ " : i32} : " ++ logMem
        , "    tpu.vreg_top8_router_batch %router_logits {batch_idx = 1 : i32, tokens = 8 : i32, experts = "
            ++ show sp.numExperts ++ " : i32, top_k = " ++ show sp.topK ++ " : i32} : " ++ logMem
        , "    tpu.megablox_ragged_gmm %q_block {mxu_precision = \"" ++ mxuStr ++ "\", mxu_dim = 256 : i32} : " ++ qMem
        , "    tpu.dflash_verify_commit {block_t = 16 : i32, zero_copy_kv = true}"
        , "    return", "  }", "}"
        ]) initMlirBuilder
