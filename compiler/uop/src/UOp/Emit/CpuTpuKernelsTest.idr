-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract & live LLVM 24 verification suite for `UOp.Emit.CpuMicrokernel`
||| (`apple-m6` SME2 `32x32` + `zen3` spill-free `6x16` AVX2+FMA + MXFP4) and
||| `UOp.Emit.TPU.Kernels` (`tpu-v6e` + `tpu-v7`, 9-op bitwise `E2M1 -> E4M3FN`,
||| 8-token `(8, 128)` VREG Top-8/256 router, DFlash `T=16` fused Attention + MoE).
module UOp.Emit.CpuTpuKernelsTest

import Data.Bits
import Data.Buffer
import Data.Fin
import Data.List
import Data.Nat
import Data.String
import System
import System.File
import System.File.Buffer
import UOp.Emit.CpuMicrokernel
import UOp.Emit.TPU.Kernels
import UOp.Emit.TPU.Types
import UOp.Proof.TpuV7
import UOp.Schedule.Spec
import UOp.TargetProofs

%default total

-- 1. Compile-Time Erased Proof Witness Bundle (`--total`, 0 Escape Hatches)

public export
0 cpuTpuProofBundle :
  ( ( UOp.Emit.CpuMicrokernel.sme2GridRows * UOp.Emit.CpuMicrokernel.sme2TileElems32 = UOp.Emit.CpuMicrokernel.sme2TileM
    , UOp.Emit.CpuMicrokernel.sme2GridCols * UOp.Emit.CpuMicrokernel.sme2TileElems32 = UOp.Emit.CpuMicrokernel.sme2TileN
    , UOp.Emit.CpuMicrokernel.sme2GridRows * UOp.Emit.CpuMicrokernel.sme2GridCols = UOp.Emit.CpuMicrokernel.sme2ZaTiles
    , 4 * UOp.Emit.CpuMicrokernel.sme2TileElems32 = UOp.Emit.CpuMicrokernel.sme2SvlBytes
    , 16 * 4 = UOp.Emit.CpuMicrokernel.sme2Zt0Bytes
    , UOp.TargetProofs.targetAppleM6.vectorBits = 8 * UOp.Emit.CpuMicrokernel.sme2SvlBytes
    )
  , ( UOp.Emit.CpuMicrokernel.zen3Mr * UOp.Emit.CpuMicrokernel.zen3NrVecs = UOp.Emit.CpuMicrokernel.zen3AccYmms
    , UOp.Emit.CpuMicrokernel.zen3NrVecs * 8 = UOp.Emit.CpuMicrokernel.zen3Nr
    , UOp.Emit.CpuMicrokernel.zen3AccYmms + UOp.Emit.CpuMicrokernel.zen3BVecYmms + UOp.Emit.CpuMicrokernel.zen3ABcastYmms
        = UOp.Emit.CpuMicrokernel.zen3YmmTotal
    , UOp.TargetProofs.targetZen3.vectorBits = 256
    )
  , ( 32 * 1024 * 1024 = UOp.Emit.TPU.Kernels.v6eVmemPerCoreBytesI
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
  , ((b : Fin 16) -> unpackE2M1Nibble b = expectedE4M3ScaledByte b)
  )
cpuTpuProofBundle =
  ( sme2GeometrySound
  , zen3RegBudgetSound
  , tpuFloorHardwareIdentities
  , e2m1ToE4M3BitExact
  )

-- 2. Contract Search & Structural Delimiter Helpers

startsWithChars : List Char -> List Char -> Bool
startsWithChars []        _         = True
startsWithChars (_ :: _)  []        = False
startsWithChars (p :: ps) (c :: cs) = p == c && startsWithChars ps cs

hasSubstr : String -> String -> Bool
hasSubstr needle hay = go (unpack needle) (unpack hay)
  where
    go : List Char -> List Char -> Bool
    go [] _         = True
    go _  []        = False
    go ns (c :: cs) = startsWithChars ns (c :: cs) || go ns cs

countSubstr : String -> String -> Nat
countSubstr needle hay = go (unpack needle) (unpack hay)
  where
    go : List Char -> List Char -> Nat
    go [] _         = 0
    go _  []        = 0
    go ns (c :: cs) = (if startsWithChars ns (c :: cs) then 1 else 0) + go ns cs

checkBalanced : String -> Bool
checkBalanced txt = go (unpack txt) 0 0 0 False
  where
    go : List Char -> Int -> Int -> Int -> Bool -> Bool
    go [] cb cp ck inStr = cb == 0 && cp == 0 && ck == 0 && not inStr
    go ('\\' :: _ :: rs) cb cp ck True  = go rs cb cp ck True
    go ('"'  :: rs)      cb cp ck inStr = go rs cb cp ck (not inStr)
    go (_    :: rs)      cb cp ck True  = go rs cb cp ck True
    go ('{'  :: rs)      cb cp ck False = go rs (cb + 1) cp ck False
    go ('}'  :: rs)      cb cp ck False = if cb <= 0 then False else go rs (cb - 1) cp ck False
    go ('('  :: rs)      cb cp ck False = go rs cb (cp + 1) ck False
    go (')'  :: rs)      cb cp ck False = if cp <= 0 then False else go rs cb (cp - 1) ck False
    go ('['  :: rs)      cb cp ck False = go rs cb cp (ck + 1) False
    go (']'  :: rs)      cb cp ck False = if ck <= 0 then False else go rs cb cp (ck - 1) False
    go (_    :: rs)      cb cp ck False = go rs cb cp ck False

||| Extract lines inside the `%k_loop` basic block of an x86-64 `.s` disassembly.
extractKLoopLines : String -> List String
extractKLoopLines asm = go False (lines asm)
  where
    go : Bool -> List String -> List String
    go _     []        = []
    go False (l :: ls) =
      if hasSubstr "# %k_loop" l && not (hasSubstr "preheader" l) then go True ls else go False ls
    go True  (l :: ls) =
      if hasSubstr ".LBB" l && hasSubstr ":" l then []
      else l :: go True ls

assertOk : String -> Bool -> Either String String
assertOk lbl True  = Right ("  [PASS] " ++ lbl)
assertOk lbl False = Left  ("  [FAIL] " ++ lbl)

-- 3. Exhaustive Bitwise MXFP4 & Router Key Oracles

checkAll256PackedBytePairs : Bool
checkAll256PackedBytePairs = all checkByte [0..255]
  where
    nibByte : Nat -> Bits8
    nibByte n =
      let x : Bits8 = cast n
      in shiftL (x .&. 0x08) 4 .|. shiftL (x .&. 0x07) 2

    checkByte : Nat -> Bool
    checkByte b =
      let lo  : Nat = natMod b 16
          hi  : Nat = natDiv b 16
          b32 : Bits32 = cast b
          w   : Bits32 = b32 .|. shiftL b32 8 .|. shiftL b32 16 .|. shiftL b32 24
          (ev, od) = unpackE2M1ToE4M3Word w
          eExp : Bits32 = cast (nibByte lo)
          oExp : Bits32 = cast (nibByte hi)
          evOk = (ev .&. 0xFF) == eExp && (shiftR ev 24) == eExp && eExp /= 0x7F && eExp /= 0xFF
          odOk = (od .&. 0xFF) == oExp && (shiftR od 24) == oExp && oExp /= 0x7F && oExp /= 0xFF
      in evOk && odOk

checkRouterTieBreak : Bool
checkRouterTieBreak =
  let scores : List Bits32 = [0xC1200000, 0xBF800000, 0x80000000, 0x00000000, 0x3F800000, 0x41200000]
      orderOk = checkAscending scores
      tieOk   = all (\e => packRouterKey 0x3F800000 (cast e) > packRouterKey 0x3F800000 (cast (S e))) [0..254]
      roundOk = all (\e => 255 - (packRouterKey 0x40400000 (cast e) .&. 0xFF) == cast e) [0..255]
  in orderOk && tieOk && roundOk
  where
    checkAscending : List Bits32 -> Bool
    checkAscending []            = True
    checkAscending [_]           = True
    checkAscending (a :: b :: r) = packRouterKey a 0 < packRouterKey b 255 && checkAscending (b :: r)

-- 4. Pure TPU & CPU IR Contract Checks

tpuContractChecks : List (Either String String)
tpuContractChecks =
  let fp8Mlir = case parseTpuMxfp4Fp8Spec "ironwood_mxfp4_fp8" 256 256 256 of
                  Left  _  => ""
                  Right sp => emitTpuMxfp4ToFp8Unpack {gen = TpuV7} sp
      rV6e = emitTpuVregTop8Router TpuV6e "trillium_vreg_top8"
      rV7  = emitTpuVregTop8Router TpuV7  "ironwood_vreg_top8"
      dfV6eRes = buildDFlashT16Schedule (MkDFlashT16Spec "dflash16_v6e" TpuV6e 4096 128 512 256 8 24000000)
      dfV6eOvf = buildDFlashT16Schedule (MkDFlashT16Spec "dflash16_v6e_ovf" TpuV6e 4096 128 512 256 8 42000000)
      dfV7Res  = buildDFlashT16Schedule (MkDFlashT16Spec "dflash16_v7"  TpuV7  4096 128 512 256 8 42000000)
      dfV6eMlir = either (const "") emitTpuDFlashT16Schedule dfV6eRes
      dfV7Mlir  = either (const "") emitTpuDFlashT16Schedule dfV7Res
      v6eRejected40M = case dfV6eOvf of Left (ErrVmemOverflow _ cap) => cap == v6eVmemPerCoreBytes; _ => False
      v7Accepted40M  = case dfV7Res  of Right _ => True; Left _ => False
      m4Ir = emitAppleSme2Module AppleM4
  in [ assertOk "MXFP4 E2M1->E4M3FN 9-op bitwise oracle (256/256 packed byte pairs, 0 NaN)" checkAll256PackedBytePairs
     , assertOk "Router key ordering & deterministic lowest-expert-ID tie-break (256/256)" checkRouterTieBreak
     , assertOk "TPU v7 9-op MXFP4->E4M3FN MLIR balanced & carries exact masks + E_eff=E_scale+6 + FP8 MXU" $
         checkBalanced fp8Mlir
           && hasSubstr "0x08080808" fp8Mlir && hasSubstr "0x07070707" fp8Mlir
           && hasSubstr "0x80808080" fp8Mlir && hasSubstr "0x70707070" fp8Mlir
           && hasSubstr "arith.addi %e_scale, %c6_v" fp8Mlir
           && hasSubstr "vector.contract" fp8Mlir && hasSubstr "f8E4M3FN_f32" fp8Mlir
           && countSubstr "arith.andi" fp8Mlir == 4
           && countSubstr "arith.shli" fp8Mlir == 3
           && countSubstr "arith.shrui" fp8Mlir == 1
           && countSubstr "arith.ori" fp8Mlir == 2
     , assertOk "TPU v6e & v7 8-token (8, 128) VREG Top-8/256 router balanced & carries 0xFFFFFF00 + (255-eid)" $
         checkBalanced rV6e && checkBalanced rV7
           && hasSubstr "tpu-v6e-trillium" rV6e && hasSubstr "tpu.sparse_cores = 0" rV6e
           && hasSubstr "tpu-v7-ironwood" rV7 && hasSubstr "tpu.sparse_cores = 4" rV7
           && hasSubstr "vector<8x128xf32>" rV6e && hasSubstr "0xFFFFFF00" rV6e
           && hasSubstr "arith.subi %c_255" rV7 && hasSubstr "tpu.bitonic_merge_top8" rV7
     , assertOk "TPU VMEM boundary: 42 MB DFlash T=16 rejected on v6e (32 MiB) & accepted on v7 (64 MiB)" $
         v6eRejected40M && v7Accepted40M
     , assertOk "DFlash T=16 v6e schedule balanced, BF16 MXU, 0 FP8/SparseCore leaks" $
         checkBalanced dfV6eMlir && hasSubstr "tpu.dflash_block_t = 16" dfV6eMlir
           && hasSubstr "bf16_f32" dfV6eMlir && not (hasSubstr "f8E4M3FN" dfV6eMlir)
           && not (hasSubstr "sparsecore" dfV6eMlir)
     , assertOk "DFlash T=16 v7 schedule balanced, native FP8 MXU, SparseCore pull + ICI RDMA + 2x8 VREG router" $
         checkBalanced dfV7Mlir && hasSubstr "f8E4M3FN_f32" dfV7Mlir
           && hasSubstr "tpu.sparsecore_pull_gather_async" dfV7Mlir
           && hasSubstr "tpu.enqueue_remote_dma" dfV7Mlir
           && countSubstr "tpu.vreg_top8_router_batch" dfV7Mlir == 2
     , assertOk "Apple M4 target-cpu profile emits exact SME2 attributes" $
         hasSubstr "\"target-cpu\"=\"apple-m4\"" m4Ir
           && hasSubstr "\"aarch64_pstate_sm_enabled\"" m4Ir
           && hasSubstr "\"aarch64_new_za\"" m4Ir
           && hasSubstr "\"vscale_range\"=\"4,4\"" m4Ir
     ]

-- 5. Live LLVM 24 `opt -passes=verify` & `llc` Disassembly Verification

readFileTotal : String -> IO (Either FileError String)
readFileTotal path = do
  Right buf <- createBufferFromFile path | Left err => pure (Left err)
  sz <- rawSize buf
  str <- getString buf 0 sz
  pure (Right str)

runChecks : List (Either String String) -> IO Bool
runChecks [] = pure True
runChecks (Right msg :: rest) = do putStrLn msg; runChecks rest
runChecks (Left  msg :: rest) = do putStrLn msg; _ <- runChecks rest; pure False

export
main : IO ()
main = do
  putStrLn "=== CPU Microkernel (SME2 + Zen3 6x16) & TPU (v6e + v7) Contract Suite ==="
  okPure <- runChecks tpuContractChecks
  let smePath = "/tmp/uop_cputpu/apple_m6_sme2.ll"
      zenPath = "/tmp/uop_cputpu/zen3_6x16.ll"
      smeAsm  = "/tmp/uop_cputpu/apple_m6_sme2.s"
      zenAsm  = "/tmp/uop_cputpu/zen3_6x16.s"
  Right () <- writeFile smePath (emitAppleSme2Module AppleM6)
    | Left err => putStrLn ("  [FAIL] write SME2 .ll: " ++ show err) >> exitFailure
  Right () <- writeFile zenPath emitZen3Module
    | Left err => putStrLn ("  [FAIL] write Zen3 .ll: " ++ show err) >> exitFailure
  rcOptSme <- system (".toolchain/llvm/bin/opt -passes=verify -disable-output " ++ smePath)
  rcOptZen <- system (".toolchain/llvm/bin/opt -passes=verify -disable-output " ++ zenPath)
  rcLlcZen <- system (".toolchain/llvm/bin/llc -mtriple=x86_64-unknown-linux-gnu -mcpu=znver3 "
                      ++ "-mattr=+avx2,+fma,+f16c,+bmi2,-avx512f " ++ zenPath ++ " -o " ++ zenAsm)
  rcLlcSme <- system (".toolchain/llvm/bin/llc -mtriple=aarch64-apple-darwin "
                      ++ "-mattr=+sme,+sme2,+bf16,+i8mm " ++ smePath ++ " -o " ++ smeAsm)
  Right zTxt <- readFileTotal zenAsm
    | Left err => putStrLn ("  [FAIL] read Zen3 .s: " ++ show err) >> exitFailure
  Right sTxt <- readFileTotal smeAsm
    | Left err => putStrLn ("  [FAIL] read SME2 .s: " ++ show err) >> exitFailure
  let kLoop   = extractKLoopLines zTxt
      kSpills = filter (\l => hasSubstr "(%rsp)" l || hasSubstr "(%rbp)" l || hasSubstr "subq" l) kLoop
      kFmas   = countSubstr "vfmadd231ps" (unlines kLoop)
      zmmCnt  = countSubstr "zmm" zTxt
      llvmChecks =
        [ assertOk "opt -passes=verify on apple-m6 SME2 .ll (exit 0)" (rcOptSme == 0)
        , assertOk "opt -passes=verify on zen3 6x16 + MXFP4 .ll (exit 0)" (rcOptZen == 0)
        , assertOk "llc zen3 znver3 -avx512f compile (exit 0)" (rcLlcZen == 0)
        , assertOk ("llc zen3 0 zmm regs, 0 K-loop spills, >=12 vfmadd231ps (got fma="
                    ++ show kFmas ++ ", spills=" ++ show (length kSpills) ++ ", zmm=" ++ show zmmCnt ++ ")") $
            zmmCnt == 0 && length kSpills == 0 && kFmas >= 12
              && hasSubstr "vpshufb" zTxt && hasSubstr "vcvtph2ps" zTxt
        , assertOk "llc apple-m6 SME2 compile (exit 0)" (rcLlcSme == 0)
        , assertOk "llc apple-m6 SME2 emits smstart/smstop/zero/fmopa/bfmopa/smopa/luti4/za0h..za3h" $
            hasSubstr "smstart" sTxt && hasSubstr "smstop" sTxt && hasSubstr "zero\t{za}" sTxt
              && hasSubstr "fmopa\tza0.s" sTxt && hasSubstr "fmopa\tza3.s" sTxt
              && hasSubstr "bfmopa\tza0.s" sTxt && hasSubstr "smopa\tza0.s" sTxt
              && hasSubstr "luti4" sTxt && hasSubstr "za0h.s" sTxt && hasSubstr "za3h.s" sTxt
        ]
  okLlvm <- runChecks llvmChecks
  if okPure && okLlvm
    then putStrLn "ALL CPU MICROKERNEL & TPU KERNEL CHECKS PASSED"
    else exitFailure
