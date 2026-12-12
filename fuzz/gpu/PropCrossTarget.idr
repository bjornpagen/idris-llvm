-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Property 3: Cross-target NVIDIA PTX (`sm_86`, `sm_120a`, `sm_100a`) &
||| Google TPU (`v6e`, `v7`) structural, zero-spill, barrier-scope,
||| quantization (`MXFP4 E2M1+E8M0`, `FP8 E4M3FN`, `Int8` microscale, Marlin `Int4`),
||| and CuTe `Swizzle<B,M,S>` zero-bank-conflict differential oracle.
module PropCrossTarget

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import Test.Search
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Blackwell
import UOp.Emit.TPU.Kernels
import UOp.Emit.TPU.Mosaic
import UOp.Emit.TPU.StableHLO
import UOp.Emit.TPU.Types
import UOp.Proof.Quant
import UOp.Proof.TpuV7

%default total

------------------------------------------------------------------------------
-- 1. Closed Finite Feature Vocabulary (12 Features -> 156 Situations)
------------------------------------------------------------------------------

public export
data CrossFeat
  = CfPtxSm86Shift
  | CfPtxSm86Lut
  | CfPtxSm120a
  | CfPtxSm100a
  | CfPtxRouter
  | CfTpuV6e
  | CfTpuV7Mosaic
  | CfTpuV7Mxfp4Fp8
  | CfQuantMxfp4E8m0
  | CfQuantFp8E4m3
  | CfQuantInt8Micro
  | CfSwizzleBankFree

cfCode : CrossFeat -> Nat
cfCode CfPtxSm86Shift    = 0
cfCode CfPtxSm86Lut      = 1
cfCode CfPtxSm120a       = 2
cfCode CfPtxSm100a       = 3
cfCode CfPtxRouter       = 4
cfCode CfTpuV6e          = 5
cfCode CfTpuV7Mosaic     = 6
cfCode CfTpuV7Mxfp4Fp8   = 7
cfCode CfQuantMxfp4E8m0  = 8
cfCode CfQuantFp8E4m3    = 9
cfCode CfQuantInt8Micro  = 10
cfCode CfSwizzleBankFree = 11

public export
Eq CrossFeat where
  a == b = cfCode a == cfCode b

public export
Show CrossFeat where
  show CfPtxSm86Shift    = "ptx-sm86-shift"
  show CfPtxSm86Lut      = "ptx-sm86-lut"
  show CfPtxSm120a       = "ptx-sm120a-tma-mxf4"
  show CfPtxSm100a       = "ptx-sm100a-tcgen05"
  show CfPtxRouter       = "ptx-top8-router"
  show CfTpuV6e          = "tpu-v6e-dflash"
  show CfTpuV7Mosaic     = "tpu-v7-mosaic-shlo"
  show CfTpuV7Mxfp4Fp8   = "tpu-v7-mxfp4-fp8"
  show CfQuantMxfp4E8m0  = "quant-mxfp4-e8m0"
  show CfQuantFp8E4m3    = "quant-fp8-e4m3"
  show CfQuantInt8Micro  = "quant-int8-micro"
  show CfSwizzleBankFree = "cute-swizzle-0bank"

public export
Finite CrossFeat where
  count = 12
  toFin CfPtxSm86Shift    = 0
  toFin CfPtxSm86Lut      = 1
  toFin CfPtxSm120a       = 2
  toFin CfPtxSm100a       = 3
  toFin CfPtxRouter       = 4
  toFin CfTpuV6e          = 5
  toFin CfTpuV7Mosaic     = 6
  toFin CfTpuV7Mxfp4Fp8   = 7
  toFin CfQuantMxfp4E8m0  = 8
  toFin CfQuantFp8E4m3    = 9
  toFin CfQuantInt8Micro  = 10
  toFin CfSwizzleBankFree = 11
  fromFin 0  = CfPtxSm86Shift
  fromFin 1  = CfPtxSm86Lut
  fromFin 2  = CfPtxSm120a
  fromFin 3  = CfPtxSm100a
  fromFin 4  = CfPtxRouter
  fromFin 5  = CfTpuV6e
  fromFin 6  = CfTpuV7Mosaic
  fromFin 7  = CfTpuV7Mxfp4Fp8
  fromFin 8  = CfQuantMxfp4E8m0
  fromFin 9  = CfQuantFp8E4m3
  fromFin 10 = CfQuantInt8Micro
  fromFin 11 = CfSwizzleBankFree
  toFrom CfPtxSm86Shift    = Refl
  toFrom CfPtxSm86Lut      = Refl
  toFrom CfPtxSm120a       = Refl
  toFrom CfPtxSm100a       = Refl
  toFrom CfPtxRouter       = Refl
  toFrom CfTpuV6e          = Refl
  toFrom CfTpuV7Mosaic     = Refl
  toFrom CfTpuV7Mxfp4Fp8   = Refl
  toFrom CfQuantMxfp4E8m0  = Refl
  toFrom CfQuantFp8E4m3    = Refl
  toFrom CfQuantInt8Micro  = Refl
  toFrom CfSwizzleBankFree = Refl
  fromTo 0  = Refl; fromTo 1  = Refl; fromTo 2  = Refl; fromTo 3  = Refl
  fromTo 4  = Refl; fromTo 5  = Refl; fromTo 6  = Refl; fromTo 7  = Refl
  fromTo 8  = Refl; fromTo 9  = Refl; fromTo 10 = Refl; fromTo 11 = Refl

------------------------------------------------------------------------------
-- 2. Closed Cross-Target Case Representation
------------------------------------------------------------------------------

public export
data PtxCaseKind
  = PkSm86Shift
  | PkSm86Lut
  | PkSm120a
  | PkSm100a
  | PkDequantSm86
  | PkRouter NvArch

public export
Show PtxCaseKind where
  show PkSm86Shift   = "sm86-shift"
  show PkSm86Lut     = "sm86-lut"
  show PkSm120a      = "sm120a-mxf4"
  show PkSm100a      = "sm100a-tcgen05"
  show PkDequantSm86 = "sm86-dequant"
  show (PkRouter a)  = "router-" ++ show a

public export
data TpuCaseKind
  = TkV6eDFlash Nat Nat
  | TkV7DFlash Nat Nat
  | TkV7Mxfp4Fp8 Nat Nat Nat
  | TkV7Mosaic Nat Nat TpuDType TpuEpilogue Bool

public export
Show TpuCaseKind where
  show (TkV6eDFlash h sw)        = "tpu-v6e-dflash(H=" ++ show h ++ ",W=" ++ show sw ++ ")"
  show (TkV7DFlash h sw)         = "tpu-v7-dflash(H=" ++ show h ++ ",W=" ++ show sw ++ ")"
  show (TkV7Mxfp4Fp8 m n k)      = "tpu-v7-mxfp4-fp8(" ++ show m ++ "x" ++ show n ++ "x" ++ show k ++ ")"
  show (TkV7Mosaic l td dt _ mo) = "tpu-v7-mosaic(L=" ++ show l ++ ",T=" ++ show td ++ "," ++ show dt ++ ",moe=" ++ show mo ++ ")"

public export
record SwizzleCase where
  constructor MkSwizzleCase
  bitsB : Nat     -- 1..3
  mBase : Nat     -- 4..5
  shiftS : Nat    -- >= bitsB, <= 5
  rowStride : Nat -- 64 or 128
  sampleAddr : Bits32

public export
Show SwizzleCase where
  show s = "Swizzle<" ++ show s.bitsB ++ "," ++ show s.mBase ++ "," ++ show s.shiftS
           ++ ">(rowB=" ++ show s.rowStride ++ ", addr=" ++ show s.sampleAddr ++ ")"

public export
record QuantCase where
  constructor MkQuantCase
  packedWord : Bits32
  e8m0Scale  : Bits8
  microShift : Fin 4
  fp8Word    : Bits32

public export
Show QuantCase where
  show q = "Quant(w=" ++ hex32 q.packedWord ++ ", e8m0=" ++ show q.e8m0Scale
           ++ ", sh=" ++ show (finToNat q.microShift) ++ ", fp8=" ++ hex32 q.fp8Word ++ ")"

public export
record CrossTargetCase where
  constructor MkCrossTargetCase
  ptxKind : PtxCaseKind
  tpuKind : TpuCaseKind
  swiz    : SwizzleCase
  quant   : QuantCase

public export
Show CrossTargetCase where
  show c = "CrossCase(" ++ show c.ptxKind ++ " | " ++ show c.tpuKind
           ++ " | " ++ show c.swiz ++ " | " ++ show c.quant ++ ")"

------------------------------------------------------------------------------
-- 3. Structural, Quantization, and Zero-Bank-Conflict Oracles
------------------------------------------------------------------------------

balancedBracesC : String -> Bool
balancedBracesC s = go (unpack s) 0
  where
    go : List Char -> Integer -> Bool
    go [] d = d == 0
    go ('{' :: cs) d = go cs (d + 1)
    go ('}' :: cs) d = d > 0 && go cs (d - 1)
    go (_ :: cs) d = go cs d

emitPtxFor : PtxCaseKind -> (NvArch, String)
emitPtxFor PkSm86Shift   = (NvSm86,   emitTierMxf4GemmKernel NvSm86   "fuzz_mxf4_sm86_shift" Mxf4ShiftFusedScale)
emitPtxFor PkSm86Lut     = (NvSm86,   emitTierMxf4GemmKernel NvSm86   "fuzz_mxf4_sm86_lut"   Mxf4PrmtLutFtzSafe)
emitPtxFor PkSm120a      = (NvSm120a, emitTierMxf4GemmKernel NvSm120a "fuzz_mxf4_sm120a"     Mxf4ShiftFusedScale)
emitPtxFor PkSm100a      = (NvSm100a, emitTierMxf4GemmKernel NvSm100a "fuzz_mxf4_sm100a"     Mxf4ShiftFusedScale)
emitPtxFor PkDequantSm86 = (NvSm86,   emitSm86DequantKernel "fuzz_dequant_sm86")
emitPtxFor (PkRouter a)  = (a,        emitTop8RouterKernel a ("fuzz_router_" ++ show a))

checkPtxStructural : PtxCaseKind -> (String -> String) -> Either String ()
checkPtxStructural pk mutPtx =
  let (arch, raw) = emitPtxFor pk
      ptx = mutPtx raw
      sp  = nvArchSpec arch
      stripC : String -> String
      stripC s = pack (takeNonC (unpack s))
        where
          takeNonC : List Char -> List Char
          takeNonC [] = []
          takeNonC ('/' :: '/' :: _) = []
          takeNonC (c :: cs) = c :: takeNonC cs
      code = fastUnlines (map stripC (lines ptx))
  in if isInfixOf ".local" code
       then Left ("PTX " ++ show pk ++ " contains forbidden .local stack spill")
     else if not (isInfixOf (".version " ++ sp.ptxVersion) code)
       then Left ("PTX " ++ show pk ++ " missing .version " ++ sp.ptxVersion)
     else if not (isInfixOf (".target " ++ sp.targetName) code)
       then Left ("PTX " ++ show pk ++ " missing .target " ++ sp.targetName)
     else if not (isInfixOf ".address_size 64" code)
       then Left ("PTX " ++ show pk ++ " missing .address_size 64")
     else if not (isInfixOf ".visible .entry " code)
       then Left ("PTX " ++ show pk ++ " missing .visible .entry")
     else if not (balancedBracesC code)
       then Left ("PTX " ++ show pk ++ " has unbalanced braces")
     else case pk of
       PkSm86Shift =>
         if isInfixOf "tcgen05" code || isInfixOf "cp.async.bulk.tensor" code
           then Left "sm_86 must not emit Blackwell tcgen05/TMA"
         else if not (isInfixOf "bar.sync 0;" code && isInfixOf "bar.warp.sync 0xffffffff;" code
                      && isInfixOf "st.release.sys.global.u32" code && isInfixOf "ld.acquire.sys.global.u32" code)
           then Left "sm_86 GEMM missing required CTA/warp/NVLink .sys barrier & scope sync"
         else Right ()
       PkSm86Lut =>
         if not (isInfixOf "bar.sync 0;" code && isInfixOf "0x3E3C3800" code && isInfixOf "0x46444240" code)
           then Left "sm_86 LUT GEMM missing bar.sync or E2M1 LUT constants"
         else Right ()
       PkSm120a =>
         if isInfixOf "tcgen05" code
           then Left "sm_120a must not emit datacenter sm_100a tcgen05"
         else if not (isInfixOf "mbarrier.init.shared::cta.b64" code
                      && isInfixOf "mbarrier.try_wait.parity.shared::cta.b64" code
                      && isInfixOf "kind::mxf4" code)
           then Left "sm_120a missing mbarrier init/try_wait or kind::mxf4 MMA"
         else Right ()
       PkSm100a =>
         if not (isInfixOf "mbarrier.init.shared::cta.b64" code
                 && isInfixOf "mbarrier.try_wait.parity.shared::cta.b64" code
                 && isInfixOf "tcgen05.alloc.cta_group::1.sync.aligned" code
                 && isInfixOf "tcgen05.mma.cta_group::1.kind::mxf4" code
                 && isInfixOf "tcgen05.dealloc.cta_group::1.sync.aligned" code)
           then Left "sm_100a missing TMA mbarrier or tcgen05 alloc/mma/dealloc lifecycle"
         else Right ()
       PkDequantSm86 =>
         if isInfixOf ".ftz" code
           then Left "sm_86 dequantizer must not emit .ftz"
           else Right ()
       PkRouter _ =>
         if isInfixOf ".shared" code
           then Left "Top-8/256 router must use 0 bytes SMEM"
         else if not (isInfixOf "shfl.sync.bfly.b32" code)
           then Left "Top-8/256 router missing shfl.sync.bfly.b32"
         else Right ()

checkTpuStructural : TpuCaseKind -> Either String ()
checkTpuStructural (TkV6eDFlash h sw) =
  let sp = MkDFlashT16Spec "fuzz_dflash_v6e" TpuV6e h 128 sw 256 8 8388608
  in case buildDFlashT16Schedule sp of
       Left err => Left ("TPU v6e DFlash build failed: " ++ show err)
       Right vd =>
         let mlir = emitTpuDFlashT16Schedule vd
             rtr  = emitTpuVregTop8Router TpuV6e "fuzz_rtr_v6e"
         in if not (balancedBracesC mlir && balancedBracesC rtr)
              then Left "TPU v6e MLIR unbalanced braces"
            else if isInfixOf "sparsecore_pull_gather_async" mlir || isInfixOf "f8E4M3FN_f32" mlir
              then Left "TPU v6e illegally emitted v7-only SparseCore or native FP8 MXU"
            else if not (isInfixOf "tpu-v6e-trillium" mlir && isInfixOf "tpu.sparse_cores = 0" mlir)
              then Left "TPU v6e missing Trillium arch / 0-SparseCore metadata"
            else Right ()
checkTpuStructural (TkV7DFlash h sw) =
  let sp = MkDFlashT16Spec "fuzz_dflash_v7" TpuV7 h 128 sw 256 8 16777216
  in case buildDFlashT16Schedule sp of
       Left err => Left ("TPU v7 DFlash build failed: " ++ show err)
       Right vd =>
         let mlir = emitTpuDFlashT16Schedule vd
             rtr  = emitTpuVregTop8Router TpuV7 "fuzz_rtr_v7"
         in if not (balancedBracesC mlir && balancedBracesC rtr)
              then Left "TPU v7 DFlash MLIR unbalanced braces"
            else if not (isInfixOf "tpu-v7-ironwood" mlir && isInfixOf "f8E4M3FN_f32" mlir
                         && isInfixOf "tpu.sparsecore_pull_gather_async" mlir)
              then Left "TPU v7 DFlash missing Ironwood FP8 MXU or SparseCore pull"
            else Right ()
checkTpuStructural (TkV7Mxfp4Fp8 m n k) =
  case parseTpuMxfp4Fp8Spec "fuzz_mxfp4_fp8_v7" m n k of
    Left err => Left ("TPU v7 MXFP4->FP8 spec failed: " ++ show err)
    Right sp =>
      let mlir = emitTpuMxfp4ToFp8Unpack {gen = TpuV7} sp
      in if not (balancedBracesC mlir)
           then Left "TPU v7 MXFP4->FP8 MLIR unbalanced braces"
         else if not (isInfixOf "tpu.mxu_precision = \"f8E4M3FN_f32\"" mlir
                      && isInfixOf "tpu.mxu_dim = 256" mlir
                      && isInfixOf "arith.addi %e_scale, %c6_v" mlir)
           then Left "TPU v7 MXFP4->FP8 missing folded E_scale+6 or 256x256 FP8 MXU"
         else Right ()
checkTpuStructural (TkV7Mosaic layers td dt epi moe) =
  let colls = [CollAllReduce IciSum IciAxisX [[0, 1, 2, 3]] 1]
      spec = MkTpuKernelSpec "fuzz_mosaic_v7" layers DoubleBuffered
               (td * 2) (td * 2) (td * 2) td td td dt TpuF32 v7VmemPerCoreBytes
               [("vmem_p0", td, td, TpuF32)] colls moe 64 8 epi
  in case buildTpuKernel spec of
       Left err => Left ("TPU v7 buildTpuKernel failed: " ++ show err)
       Right k  =>
         let shlo   = emitTpuKernelStableHlo k
             mosaic = emitMosaicMegakernel k
         in if not (balancedBracesC shlo && balancedBracesC mosaic)
              then Left "TPU v7 StableHLO/Mosaic unbalanced braces"
            else if not (isInfixOf "stablehlo.dot_general" shlo && isInfixOf "stablehlo.all_reduce" shlo)
              then Left "TPU v7 StableHLO missing dot_general or ICI all_reduce"
            else if not (isInfixOf "tpu.enqueue_dma" mosaic && isInfixOf "tpu.wait_dma" mosaic
                         && isInfixOf "vector.contract" mosaic)
              then Left "TPU v7 Mosaic missing async DMA or MXU vector.contract"
            else Right ()

-- Generalized CuTe Swizzle<B, M, S> on 32-bit byte addresses with injectable shift delta for Kills.
applyCuteSwizzle : (bBits, mBase, shiftS : Nat) -> (shiftDelta : Nat) -> Bits32 -> Bits32
applyCuteSwizzle bBits mBase shiftS shiftDelta addr =
  let effS = minus shiftS shiftDelta
      mask : Bits32 = shiftL (shiftL (the Bits32 1) (restrict 31 (cast bBits)) - 1)
                             (restrict 31 (cast (mBase + shiftS)))
  in xor addr (shiftR (addr .&. mask) (restrict 31 (cast effS)))

hasDupNat : List Nat -> Bool
hasDupNat []        = False
hasDupNat (x :: xs) = elem x xs || hasDupNat xs

-- Verify 0 bank conflicts across 32 shared-memory banks (4B per bank -> bank = (addr >> 2) & 31).
checkSwizzleOracle : (shiftDelta : Nat) -> SwizzleCase -> Either String ()
checkSwizzleOracle shiftDelta sw =
  let a = sw.sampleAddr .&. 0x3FF
      f1 = applyCuteSwizzle sw.bitsB sw.mBase sw.shiftS shiftDelta a
      f2 = applyCuteSwizzle sw.bitsB sw.mBase sw.shiftS shiftDelta f1
  in if f2 /= a then
       Left ("Swizzle involution broken for " ++ show sw ++ ": f(f(" ++ show a ++ ")) = " ++ show f2)
     else if (f1 .&. 15) /= (a .&. 15) then
       Left ("Swizzle broke 16B alignment for " ++ show sw)
     else
       -- Check 32-bank zero-conflict on Swizzle<3,4,3> (128B rows) and Swizzle<2,4,3> (64B rows)
       -- across EVERY 8-row x 16B ldmatrix column AND every 128B row / row-pair!
       let nats4 : List Nat
           nats4 = [0, 1, 2, 3]
           nats8 : List Nat
           nats8 = [0, 1, 2, 3, 4, 5, 6, 7]
           colBanks343 : Nat -> List Nat
           colBanks343 chunk =
             concatMap (\r => map (\w =>
               let raw : Bits32 = cast (r * 128 + chunk * 16 + w * 4)
                   swz = applyCuteSwizzle 3 4 3 shiftDelta raw
               in cast ((swz `shiftR` 2) .&. 31)) nats4) nats8
           colBanks243 : Nat -> List Nat
           colBanks243 chunk =
             concatMap (\r => map (\w =>
               let raw : Bits32 = cast (r * 64 + chunk * 16 + w * 4)
                   swz = applyCuteSwizzle 2 4 3 shiftDelta raw
               in cast ((swz `shiftR` 2) .&. 31)) nats4) nats8
           c343Bad = any (\c => hasDupNat (colBanks343 c)) nats8
           c243Bad = any (\c => hasDupNat (colBanks243 c)) nats4
       in if c343Bad then Left "Swizzle<3,4,3> suffered shared-memory 32-bank conflict!"
          else if c243Bad then Left "Swizzle<2,4,3> suffered shared-memory 32-bank conflict!"
          else Right ()

-- Independent bit-exact PTX ALU & IEEE FP16 (NO FTZ) dequantization reference simulators.

shr32C : Bits32 -> Nat -> Bits32
shr32C x n = shiftR x (fromMaybe FZ (natToFin n 32))

getByte8C : Bits32 -> Bits32 -> Bits32 -> Bits32
getByte8C a b sel =
  let idx = sel .&. 7
      byt = shr32C (if idx < 4 then a else b) (cast ((idx .&. 3) * 8)) .&. 0xFF
  in if (sel .&. 8) /= 0 && (byt .&. 0x80) /= 0 then 0xFF else byt

simPrmtB32C : Bits32 -> Bits32 -> Bits32 -> Bits32
simPrmtB32C a b sel =
  getByte8C a b (sel .&. 0xF) .|. shiftL (getByte8C a b (shiftR sel 4 .&. 0xF)) 8
  .|. shiftL (getByte8C a b (shiftR sel 8 .&. 0xF)) 16 .|. shiftL (getByte8C a b (shiftR sel 12 .&. 0xF)) 24

simLop3EAC : Bits32 -> Bits32 -> Bits32 -> Bits32
simLop3EAC a b c = (a .&. b) .|. c

simFp16MulPow2C : Bits16 -> Nat -> Bits16
simFp16MulPow2C x k =
  let sgn = x .&. 0x8000; exp : Nat = cast (shiftR x 10 .&. 0x1F); mant = x .&. 0x03FF
  in if exp == 0 then
       if mant == 0 then sgn
       else let (sh, mNorm) = normSub 10 0 mant
            in sgn .|. shiftL (cast {to = Bits16} (minus (S k) sh)) 10 .|. (mNorm .&. 0x03FF)
     else sgn .|. shiftL (cast {to = Bits16} (exp + k)) 10 .|. mant
  where
    normSub : Nat -> Nat -> Bits16 -> (Nat, Bits16)
    normSub Z     s m = (s, m)
    normSub (S d) s m = if (m .&. 0x0400) /= 0 then (s, m) else normSub d (S s) (shiftL m 1)

simMulF16x2Pow2C : Bits32 -> Nat -> Bits32
simMulF16x2Pow2C p k =
  cast {to = Bits32} (simFp16MulPow2C (cast (p .&. 0xFFFF)) k)
  .|. shiftL (cast {to = Bits32} (simFp16MulPow2C (cast (shiftR p 16)) k)) 16

e2m1SpecFp16C : Bits8 -> Bits16
e2m1SpecFp16C b =
  (if (b .&. 8) /= 0 then 0x8000 else 0x0000) .|. (case b .&. 7 of
    0 => 0x0000; 1 => 0x3800; 2 => 0x3C00; 3 => 0x3E00
    4 => 0x4000; 5 => 0x4200; 6 => 0x4400; _ => 0x4600)

simMxf4ShiftWordC : Bits32 -> Vect 4 Bits32
simMxf4ShiftWordC q =
  [ simMulF16x2Pow2C (simLop3EAC (shiftL q 12) 0x80008000 (shiftL q 9 .&. 0x0E000E00)) 14
  , simMulF16x2Pow2C (simLop3EAC (shiftL q 8)  0x80008000 (shiftL q 5 .&. 0x0E000E00)) 14
  , simMulF16x2Pow2C (simLop3EAC (shiftL q 4)  0x80008000 (shiftL q 1 .&. 0x0E000E00)) 14
  , simMulF16x2Pow2C (simLop3EAC q             0x80008000 (shiftR q 3 .&. 0x0E000E00)) 14 ]

simMxf4PrmtLutWordC : Bits32 -> Vect 4 Bits32
simMxf4PrmtLutWordC q =
  let mag = q .&. 0x77777777
      hi0 = simPrmtB32C e2m1Lut0 e2m1Lut1 mag
      hi1 = simPrmtB32C e2m1Lut0 e2m1Lut1 (shiftR mag 16)
  in [ simLop3EAC (shiftL q 12) 0x80008000 (simPrmtB32C hi0 hi1 0x4000 .&. 0x7F007F00)
     , simLop3EAC (shiftL q 8)  0x80008000 (simPrmtB32C hi0 hi1 0x5010 .&. 0x7F007F00)
     , simLop3EAC (shiftL q 4)  0x80008000 (simPrmtB32C hi0 hi1 0x6020 .&. 0x7F007F00)
     , simLop3EAC q             0x80008000 (simPrmtB32C hi0 hi1 0x7030 .&. 0x7F007F00) ]

specMxf4WordC : Bits32 -> Vect 4 Bits32
specMxf4WordC q =
  let pair : Nat -> Nat -> Bits32
      pair i j = cast (e2m1SpecFp16C (cast (shr32C q (i * 4) .&. 0xF)))
                 .|. shiftL (cast {to = Bits32} (e2m1SpecFp16C (cast (shr32C q (j * 4) .&. 0xF)))) 16
  in [pair 0 4, pair 1 5, pair 2 6, pair 3 7]

e4m3SpecFp16C : Bits8 -> Bits16
e4m3SpecFp16C b =
  let sgn : Bits16 = if (b .&. 0x80) /= 0 then 0x8000 else 0x0000
      e : Nat = cast (shiftR b 3 .&. 0x0F); m : Bits16 = cast (b .&. 0x07)
  in if e == 0 then
       if m == 0 then sgn else if m == 1 then sgn .|. shiftL 6 10
       else if m < 4 then sgn .|. shiftL 7 10 .|. shiftL (m .&. 1) 9
       else sgn .|. shiftL 8 10 .|. shiftL (m .&. 3) 8
     else sgn .|. shiftL (cast (e + 8)) 10 .|. shiftL m 7

simE4M3WordC : Bits32 -> Vect 2 Bits32
simE4M3WordC w =
  let step = \sel => let t = simPrmtB32C w 0 sel
                     in simMulF16x2Pow2C (simLop3EAC t 0x80008000 (shiftR (t .&. 0x7F007F00) 1)) 8
  in [step 0x1404, step 0x3424]

-- Exact quantization roundtrip oracle across MXFP4 (PTX Shift + LUT + TPU E4M3FN),
-- E8M0 scale folding, Int8 microscaling (<= 96 < 127), FP8 E4M3FN, and Marlin INT4.
checkQuantOracle : (scaleDrift : Nat) -> QuantCase -> Either String ()
checkQuantOracle scaleDrift q =
  let w = q.packedWord
      shOut  = simMxf4ShiftWordC w
      lutOut = simMxf4PrmtLutWordC w
      spOut  = specMxf4WordC w
      (evW, odW) = unpackE2M1ToE4M3Word w
      all8Ok = all (nibOk w evW odW) (the (List Nat) [0, 1, 2, 3, 4, 5, 6, 7])
      fp8Safe : Bits32
      fp8Safe =
        let b0 = if (q.fp8Word .&. 0x7F) == 0x7F then 0x7E else (q.fp8Word .&. 0xFF)
            b1 = if ((shiftR q.fp8Word 8) .&. 0x7F) == 0x7F then 0x7E else ((shiftR q.fp8Word 8) .&. 0xFF)
            b2 = if ((shiftR q.fp8Word 16) .&. 0x7F) == 0x7F then 0x7E else ((shiftR q.fp8Word 16) .&. 0xFF)
            b3 = if ((shiftR q.fp8Word 24) .&. 0x7F) == 0x7F then 0x7E else ((shiftR q.fp8Word 24) .&. 0xFF)
        in b0 .|. shiftL b1 8 .|. shiftL b2 16 .|. shiftL b3 24
      e4Vec = simE4M3WordC fp8Safe
      e4Lo  = index 0 e4Vec
      e4Hi  = index 1 e4Vec
      e4Ok = (e4Lo .&. 0xFFFF) == cast (e4m3SpecFp16C (cast (fp8Safe .&. 0xFF)))
          && (shiftR e4Lo 16)  == cast (e4m3SpecFp16C (cast ((shiftR fp8Safe 8) .&. 0xFF)))
          && (e4Hi .&. 0xFFFF) == cast (e4m3SpecFp16C (cast ((shiftR fp8Safe 16) .&. 0xFF)))
          && (shiftR e4Hi 16)  == cast (e4m3SpecFp16C (cast ((shiftR fp8Safe 24) .&. 0xFF)))
  in case agree exactShow (MkSides ("ptx-mxf4-shift", shOut) ("ptx-mxf4-lut", lutOut) [("ocp-e2m1-spec", spOut)]) of
       Left dis => Left ("MXFP4 unpack disagreement: " ++ show dis)
       Right () =>
         if not all8Ok then Left ("TPU E2M1->E4M3FN / E8M0 scale / Int8 microscale mismatch for " ++ show q)
         else if not e4Ok then Left ("FP8 E4M3FN dequant mismatch for " ++ hex32 fp8Safe)
         else Right ()
  where
    nibOk : Bits32 -> Bits32 -> Bits32 -> Nat -> Bool
    nibOk w evW odW idx =
      let nib4 : Bits8 = cast ((shiftR w (restrict 31 (cast (idx * 4)))) .&. 0xF)
          isOdd = mod idx 2 == 1
          byteSlot = div idx 2
          tpuByte : Bits8 = cast ((shiftR (if isOdd then odW else evW) (restrict 31 (cast (byteSlot * 8)))) .&. 0xFF)
          eEff : Nat = cast q.e8m0Scale + minus e2m1ScaleBiasShift scaleDrift
          scaleOk = eEff == cast q.e8m0Scale + 6
      in case natToFin (cast nib4) 16 of
           Nothing => False
           Just fn =>
             let fp16Lut = unpackE2M1ViaLutFP16 fn
                 tpuDec  = decodeE4M3FNx2p9 tpuByte
                 expTpu  = e2m1ScaledNeg6X2p9 fn
                 mag     = e2m1TwiceMag fn
                 micro   = mag * shiftPow2 q.microShift
                 tpuMatch = case tpuDec of
                   Nothing => False
                   Just sm => sm.neg == expTpu.neg && sm.mag == expTpu.mag
             in scaleOk && tpuMatch && (fp16Lut .&. 0x00FF) == 0 && micro <= 96 && micro < 127

situationsOf : CrossTargetCase -> List (Situation CrossFeat)
situationsOf c =
  let fPtx = case c.ptxKind of
               PkSm86Shift   => CfPtxSm86Shift
               PkSm86Lut     => CfPtxSm86Lut
               PkSm120a      => CfPtxSm120a
               PkSm100a      => CfPtxSm100a
               PkDequantSm86 => CfQuantFp8E4m3
               PkRouter _    => CfPtxRouter
      fTpu = case c.tpuKind of
               TkV6eDFlash _ _      => CfTpuV6e
               TkV7DFlash _ _       => CfTpuV7Mosaic
               TkV7Mxfp4Fp8 _ _ _   => CfTpuV7Mxfp4Fp8
               TkV7Mosaic _ _ _ _ _ => CfTpuV7Mosaic
      base = [fPtx, fTpu, CfQuantMxfp4E8m0, CfQuantFp8E4m3, CfQuantInt8Micro, CfSwizzleBankFree]
  in map Single base ++ [Pair fPtx fTpu, Pair fPtx CfSwizzleBankFree]

checkCrossCase :
  (String -> String) -> (shiftDelta : Nat) -> (scaleDrift : Nat) ->
  CrossTargetCase -> Either String (List (Situation CrossFeat))
checkCrossCase mutPtx shiftDelta scaleDrift c = do
  checkPtxStructural c.ptxKind mutPtx
  checkTpuStructural c.tpuKind
  checkSwizzleOracle shiftDelta c.swiz
  checkQuantOracle scaleDrift c.quant
  Right (situationsOf c)

------------------------------------------------------------------------------
-- 4. Swarm Generator & Planted Kill Mutators
------------------------------------------------------------------------------

pickVc : {k : Nat} -> Vect (S k) a -> Gen a
pickVc xs = map (\i => index i xs) (genFin (S k))

genCrossCase : Gen CrossTargetCase
genCrossCase = do
  sw <- genSwarm {f = CrossFeat}
  pf <- swarmChoice sw [CfPtxSm86Shift, CfPtxSm86Lut, CfPtxSm120a, CfPtxSm100a, CfPtxRouter, CfQuantFp8E4m3]
  pk <- case pf of
    CfPtxSm86Shift => pure PkSm86Shift
    CfPtxSm86Lut   => pure PkSm86Lut
    CfPtxSm120a    => pure PkSm120a
    CfPtxSm100a    => pure PkSm100a
    CfPtxRouter    => map PkRouter (pickVc [NvSm86, NvSm120a, NvSm100a])
    _              => pure PkDequantSm86
  tf <- swarmChoice sw [CfTpuV6e, CfTpuV7Mosaic, CfTpuV7Mxfp4Fp8]
  tk <- case tf of
    CfTpuV6e => do
      h <- pickVc [256, 512, 1024, 2048]
      w <- pickVc [128, 256, 512]
      pure (TkV6eDFlash h w)
    CfTpuV7Mxfp4Fp8 => do
      m <- pickVc [256, 512]
      n <- pickVc [256, 512]
      k <- pickVc [256, 512]
      pure (TkV7Mxfp4Fp8 m n k)
    _ => do
      useDf <- genBool
      if useDf
        then do
          h <- pickVc [256, 512, 1024, 2048]
          w <- pickVc [128, 256, 512]
          pure (TkV7DFlash h w)
        else do
          lays <- pickVc [1, 2, 8, 32]
          td   <- pickVc [128, 256]
          dt   <- pickVc [TpuF8E4M3FN, TpuF8E5M2, TpuBF16]
          epi  <- pickVc [TpuEpiNone, TpuEpiRelu, TpuEpiSilu, TpuEpiBiasAdd "bias", TpuEpiRmsNorm "1.0e-5"]
          moe  <- genBool
          pure (TkV7Mosaic lays td dt epi moe)
  (bBits, mBase, shiftS) <- pickVc (the (Vect 10 (Nat, Nat, Nat))
    [ (1, 4, 1), (1, 4, 2), (1, 4, 3), (2, 4, 2), (2, 4, 3)
    , (2, 4, 4), (2, 5, 3), (3, 4, 3), (3, 4, 4), (3, 5, 3) ])
  rowB   <- pickVc (the (Vect 2 Nat) [64, 128])
  addr   <- map cast (chooseRange (mkRange 0 1023))
  pw     <- map cast pickBits64
  sc     <- map cast (chooseRange (mkRange 0 248))
  msh    <- genFin 4
  fw     <- map cast pickBits64
  pure (MkCrossTargetCase pk tk (MkSwizzleCase bBits mBase shiftS rowB addr) (MkQuantCase pw sc msh fw))

replaceFirstP : String -> String -> String -> String
replaceFirstP needle repl hay = pack (go (unpack needle) (unpack hay))
  where
    starts : List Char -> List Char -> Maybe (List Char)
    starts [] ys = Just ys
    starts _  [] = Nothing
    starts (a :: as) (b :: bs) = if a == b then starts as bs else Nothing

    go : List Char -> List Char -> List Char
    go _ [] = []
    go n (c :: cs) = case starts n (c :: cs) of
      Just rest => unpack repl ++ rest
      Nothing   => c :: go n cs

-- Kill 1: Wrong XOR swizzle shift (`S - 1` instead of `S` -> 32-bank conflicts & broken involution).
-- Kill 2: Injects forbidden `.local` stack spill into emitted PTX.
mutPtxSpill : String -> String
mutPtxSpill s = replaceFirstP "{\n" "{\n  .local .align 4 .b8 __spill[16];\n" s

-- Kill 3: Removes CTA/TMA barrier from emitted PTX.
mutPtxDropBarrier : String -> String
mutPtxDropBarrier s =
  if isInfixOf "bar.sync 0;" s then replaceFirstP "bar.sync 0;" "// dropped bar.sync" s
  else if isInfixOf "mbarrier.try_wait.parity.shared::cta.b64" s
    then replaceFirstP "mbarrier.try_wait.parity.shared::cta.b64" "// dropped mbarrier" s
  else s

allCrossFeats : List CrossFeat
allCrossFeats =
  [ CfPtxSm86Shift, CfPtxSm86Lut, CfPtxSm120a, CfPtxSm100a, CfPtxRouter
  , CfTpuV6e, CfTpuV7Mosaic, CfTpuV7Mxfp4Fp8
  , CfQuantMxfp4E8m0, CfQuantFp8E4m3, CfQuantInt8Micro, CfSwizzleBankFree ]

public export
crossTargetProperty : NamedProperty
crossTargetProperty =
  let kills : List (Kill CrossTargetCase)
      kills =
        [ MkKill "wrong-xor-swizzle-shift"
            "off-by-1 XOR shift breaks CuTe Swizzle involution and causes 32-bank conflicts"
            (\c => map (\_ => ()) (checkCrossCase id 1 0 c))
        , MkKill "ptx-local-stack-spill"
            "injected .local register spill violates zero-spill PTX contract"
            (\c => map (\_ => ()) (checkCrossCase mutPtxSpill 0 0 c))
        , MkKill "missed-ptx-barrier"
            "dropped CTA/TMA barrier breaks PTX synchronization contract"
            (\c => map (\_ => ()) (checkCrossCase mutPtxDropBarrier 0 0 c))
        , MkKill "quant-e8m0-scale-drift"
            "off-by-1 E8M0 scale fold violates exact TPU E2M1->E4M3FN roundtrip"
            (\c => map (\_ => ()) (checkCrossCase id 0 1 c))
        ]
  in named "gpu-ptx-tpu-quant-swizzle" $ explore (MkExploreSpec
       (Plain genCrossCase)
       (map Single allCrossFeats)
       (checkCrossCase id 0 0)
       show
       []
       kills
       (MkBudget 80 60 Nothing (Bounded 200)))
