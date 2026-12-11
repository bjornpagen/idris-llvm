-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract, differential-oracle, proof-witness, kernel-dump, and CPU-baseline
||| benchmark suite for `UOp.Decide` (hardware-agnostic finite-domain reflection
||| targeting Apple Metal 3.2, NVIDIA PTX `sm_86`/`sm_100a`/`sm_120a`, and CPU).
|||
||| CLI modes:
|||   (default)          Run all proof, contract, and differential-oracle checks
|||   --dump-dir <dir>   Emit all 5 `.metal`, `.ptx` (`sm_86` & `sm_120a`), and manifest
|||   --cpu-bench        Time pure-Idris `evalPred` exhaustive scans on host CPU
module UOp.DecideTest

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.String
import System
import System.Clock
import System.File
import UOp.Bits
import UOp.Decide
import UOp.Emit.GpuCommon
import UOp.Pass.DivConst
import UOp.Proof.Quant
import UOp.TargetProofs
import UOp.Types

%default total

-- 1. Compile-Time Erased Proof Bundles (Dispatch, Single-Source Constants & Witnesses)

public export
0 dispatchProofs :
  ( chooseDecideBackend UOp.Decide.capAppleM2Max 16 = DecideCpuBytecode
  , chooseDecideBackend UOp.Decide.capAppleM2Max 4096 = DecideCpuSimd
  , chooseDecideBackend UOp.Decide.capAppleM2Max 65536 = DecideMetal
  , chooseDecideBackend UOp.Decide.capNvidiaRtx3090 65536 = DecidePtx "sm_86"
  , chooseDecideBackend UOp.Decide.capNvidiaBlackwell 16777216 = DecidePtx "sm_120a"
  )
dispatchProofs = (Refl, Refl, Refl, Refl, Refl)

public export
0 dispatchFallbackProofs :
  ( chooseDecideBackend UOp.Decide.capGoogleTpuV7 16777216 = DecideTpu "tpu-v7"
  , chooseDecideBackend UOp.Decide.capCpuOnly 16777216 = DecideCpuSimd
  , UOp.Decide.decideTgSize = 8 * UOp.TargetProofs.targetMetalM6.warpWidth
  )
dispatchFallbackProofs = (Refl, Refl, Refl)

public export
0 singleSourceAnchorProofs :
  ( cuteSwizzleMask Swizzle343 = 0x380
  , UOp.Proof.Quant.e2m1Fp16Lut0 = 0x3E3C3800
  , UOp.Proof.Quant.e2m1Fp16Lut1 = 0x46444240
  )
singleSourceAnchorProofs = (Refl, Refl, Refl)

public export
0 domainContractProofs :
  ( UOp.Decide.swizzle343Theorem.expectedFail = Nothing
  , UOp.Decide.mxfp4MicroscaleTheorem.expectedFail = Nothing
  , UOp.Decide.warrenDiv7Theorem.expectedFail = Nothing
  , UOp.Decide.utf8BranchlessTheorem.expectedFail = Nothing
  , UOp.Decide.bugInject24Theorem.expectedFail = Just 13371337
  )
domainContractProofs = (Refl, Refl, Refl, Refl, Refl)

-- 2. Contract & Structural Assertion Helpers (Check Contracts Only)

balancedBraces : String -> Bool
balancedBraces s = go (unpack s) 0
  where
    go : List Char -> Integer -> Bool
    go [] d = d == 0
    go ('{' :: cs) d = go cs (d + 1)
    go ('}' :: cs) d = if d <= 0 then False else go cs (d - 1)
    go (_ :: cs) d = go cs d

assertOk : String -> Bool -> Either String String
assertOk lbl True  = Right ("PASS: " ++ lbl)
assertOk lbl False = Left  ("FAIL: " ++ lbl)

assertHas : String -> String -> String -> Either String String
assertHas lbl needle hay = assertOk (lbl ++ " has `" ++ needle ++ "`") (isInfixOf needle hay)

assertNo : String -> String -> String -> Either String String
assertNo lbl needle hay = assertOk (lbl ++ " omits `" ++ needle ++ "`") (not (isInfixOf needle hay))

-- 3. Differential Oracles (Independent Reference Implementations)

refSwizzle343 : Bits32 -> Bool
refSwizzle343 x =
  let y = cuteSwizzleByte Swizzle343 x
      z = cuteSwizzleByte Swizzle343 y
  in z == x && (y .&. 15) == (x .&. 15)

refMxfp4Nibble : Bits32 -> Bool
refMxfp4Nibble raw =
  case natToFin (cast (raw .&. 15)) 16 of
    Nothing => False
    Just n  =>
      let h = unpackE2M1ViaLutFP16 n
          m = e2m1TwiceMag n
          ev = e2m1ValX2p24 n
          decOk = case decodeFP16x2p24 h of
                    Just sm => sm.neg == ev.neg && sm.mag == ev.mag
                    Nothing => False
      in (h .&. 0x00FF) == 0 && decOk && (m * 8 <= 96)

refMxfp4Word : Bits32 -> Bool
refMxfp4Word w =
  refMxfp4Nibble w && refMxfp4Nibble (shiftR w 4) && refMxfp4Nibble (shiftR w 8) && refMxfp4Nibble (shiftR w 12)

refDiv7 : Bits32 -> Bool
refDiv7 x =
  let q = shiftR (cast {to = Bits32} (shiftR (cast {to = Bits64} x * 0x92492493) 32)) 2
      r = x - q * 7
  in q == div x 7 && r == mod x 7 && r < 7 && q * 7 + r == x

refUtf8 : Bits32 -> Bool
refUtf8 c =
  let bl : Bits32 = 1 + (if c >= 0x80 then 1 else 0) + (if c >= 0x800 then 1 else 0) + (if c >= 0x10000 then 1 else 0)
      sp : Bits32 = if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4
  in bl == sp && bl >= 1 && bl <= 4

samplePoints : List Bits32
samplePoints = [0, 1, 6, 7, 8, 15, 16, 127, 128, 255, 0x380, 0x7FF, 0x800, 0xD800, 0xFFFF, 0x10000, 0x10FFFF, 1048575, 13371336, 13371337, 13371338, 16777215]

diffAgree : String -> DecideExpr 1 DBool -> (Bits32 -> Bool) -> List Bits32 -> Either String String
diffAgree lbl expr ref pts =
  assertOk ("differential oracle: " ++ lbl) (all (\x => evalPred expr x == ref x) pts)

-- 4. Full Contract Suite Across Metal, PTX (`sm_86`, `sm_120a`), Certificates & Oracles

checkTheoremCodegen : DecideTheorem -> List (Either String String)
checkTheoremCodegen th =
  let msl = emitDecideMetal th
      p86 = emitDecidePtx "sm_86" th
      p12 = emitDecidePtx "sm_120a" th
      domN = domainSize th.domain
      rawExpect = fromMaybe noFailSentinel th.expectedFail
      certM = mkDecideCertificate th DecideMetal msl rawExpect 120
      certP = mkDecideCertificate th (DecidePtx "sm_120a") p12 rawExpect 95
      corruptReject = case decodeOutcome domN domN of Left _ => True; Right _ => False
  in [ assertOk (th.name ++ " Metal balanced braces") (balancedBraces msl)
     , assertHas (th.name ++ " Metal") ("kernel void decide_" ++ th.name) msl
     , assertHas (th.name ++ " Metal") "atomic_fetch_min_explicit" msl
     , assertHas (th.name ++ " Metal") "memory_order_relaxed" msl
     , assertOk (th.name ++ " PTX sm_86 balanced braces") (balancedBraces p86)
     , assertHas (th.name ++ " PTX sm_86") ".version 8.0" p86
     , assertHas (th.name ++ " PTX sm_86") ".target sm_86" p86
     , assertHas (th.name ++ " PTX sm_86") "atom.global.min.u32" p86
     , assertNo  (th.name ++ " PTX sm_86") ".local" p86
     , assertHas (th.name ++ " PTX sm_120a") ".version 8.5" p12
     , assertHas (th.name ++ " PTX sm_120a") ".target sm_120a" p12
     , assertOk  (th.name ++ " fingerprint deterministic") (kernelFingerprint msl == kernelFingerprint (emitDecideMetal th))
     , assertOk  (th.name ++ " rejects corrupt counterexample >= N") corruptReject
     , assertOk  (th.name ++ " Metal certificate outcome matches") (map (.firstCounterexample) certM == Right th.expectedFail)
     , assertOk  (th.name ++ " PTX certificate outcome matches") (map (.firstCounterexample) certP == Right th.expectedFail)
     ]

runContractSuite : List (Either String String)
runContractSuite =
  concatMap checkTheoremCodegen allDecideTheorems ++
  [ assertOk  "DivConst.planUDivConst W32 7 1048575 == Just (UDivFastMul 0x92492493 2)"
              (planUDivConst W32 7 1048575 == Just (UDivFastMul 0x92492493 2))
  , assertHas "warren_div7 Metal uses hardware mulhi" "mulhi(" (emitDecideMetal warrenDiv7Theorem)
  , assertHas "warren_div7 PTX uses hardware mul.hi.u32" "mul.hi.u32" (emitDecidePtx "sm_86" warrenDiv7Theorem)
  , assertHas "mxfp4 Metal emits LUT table" "const uint lut_" (emitDecideMetal mxfp4MicroscaleTheorem)
  , diffAgree "swizzle343" swizzle343Theorem.pred refSwizzle343 (filter (< 65536) samplePoints)
  , diffAgree "mxfp4_microscale" mxfp4MicroscaleTheorem.pred refMxfp4Word (filter (< 65536) samplePoints)
  , diffAgree "warren_div7" warrenDiv7Theorem.pred refDiv7 (filter (< 1048576) samplePoints)
  , diffAgree "utf8_branchless" utf8BranchlessTheorem.pred refUtf8 samplePoints
  , diffAgree "bug_inject_24bit" bugInject24Theorem.pred (\x => refUtf8 x && x /= 13371337) samplePoints
  , assertOk "small CPU exhaustive check swizzle343 [0..1024)" (isNothing (checkRangeCpu swizzle343Theorem.pred 0 1024))
  , assertOk "bug_inject_24bit boundary 13371336=True, 13371337=False, 13371338=True"
      (evalPred bugInject24Theorem.pred 13371336 && not (evalPred bugInject24Theorem.pred 13371337) && evalPred bugInject24Theorem.pred 13371338)
  , assertOk "small CPU bug catch around 13371337" (checkRangeCpu bugInject24Theorem.pred 13371300 64 == Just 13371337)
  ]

-- 5. Kernel Dump (`--dump-dir`) & Monotonic-Clock CPU Baseline (`--cpu-bench`)

dumpAll : String -> IO ()
dumpAll dir = do
  mLines <- go allDecideTheorems []
  Right () <- writeFile (dir ++ "/manifest.txt") (fastUnlines (reverse mLines))
    | Left err => do putStrLn ("ERROR writing manifest: " ++ show err); exitFailure
  putStrLn ("Dumped " ++ show (length allDecideTheorems) ++ " Metal + PTX(sm_86, sm_120a) kernels to " ++ dir)
  where
    go : List DecideTheorem -> List String -> IO (List String)
    go [] acc = pure acc
    go (th :: rest) acc = do
      let msl = emitDecideMetal th
          p86 = emitDecidePtx "sm_86" th
          p12 = emitDecidePtx "sm_120a" th
          domN = domainSize th.domain
          expRaw = fromMaybe noFailSentinel th.expectedFail
          bk = chooseDecideBackend capAppleM2Max domN
      Right () <- writeFile (dir ++ "/" ++ th.name ++ ".metal") msl
        | Left e => do putStrLn ("ERROR writing " ++ th.name ++ ".metal: " ++ show e); exitFailure
      Right () <- writeFile (dir ++ "/" ++ th.name ++ ".sm86.ptx") p86
        | Left e => do putStrLn ("ERROR writing " ++ th.name ++ ".sm86.ptx: " ++ show e); exitFailure
      Right () <- writeFile (dir ++ "/" ++ th.name ++ ".sm120a.ptx") p12
        | Left e => do putStrLn ("ERROR writing " ++ th.name ++ ".sm120a.ptx: " ++ show e); exitFailure
      let row = th.name ++ " " ++ show domN ++ " " ++ show (ptsPerThreadFor domN) ++ " "
                ++ show decideTgSize ++ " " ++ show expRaw ++ " " ++ show bk ++ " "
                ++ kernelFingerprint msl ++ " " ++ kernelFingerprint p86
      go rest (row :: acc)

clockNs : IO Integer
clockNs = do
  t <- clockTime Monotonic
  pure (seconds t * 1000000000 + nanoseconds t)

benchOneCpu : DecideTheorem -> Nat -> IO ()
benchOneCpu th scanN = do
  t0 <- clockNs
  let res = checkRangeCpu th.pred 0 scanN
  t1 <- clockNs
  let domN : Integer = cast (domainSize th.domain)
      elUs : Integer = (t1 - t0) `div` 1000
      estFullUs : Integer = if scanN == 0 then 0 else (elUs * domN) `div` cast scanN
      tag = if cast scanN == domN then "EXACT" else "SCALED_FROM_" ++ show scanN
  putStrLn ("CPU_BENCH " ++ th.name ++ " domain=" ++ show domN ++ " scanned=" ++ show scanN
            ++ " elapsed_us=" ++ show elUs ++ " full_est_us=" ++ show estFullUs
            ++ " mode=" ++ tag ++ " outcome=" ++ show res)

runCpuBench : IO ()
runCpuBench = do
  benchOneCpu swizzle343Theorem 65536
  benchOneCpu mxfp4MicroscaleTheorem 65536
  benchOneCpu warrenDiv7Theorem 1048576
  benchOneCpu utf8BranchlessTheorem 16777216
  benchOneCpu bugInject24Theorem 16777216

printResults : List (Either String String) -> IO Bool
printResults [] = pure True
printResults (Right msg :: rs) = do putStrLn msg; printResults rs
printResults (Left err :: rs)  = do putStrLn err; _ <- printResults rs; pure False

main : IO ()
main = do
  args <- getArgs
  case drop 1 args of
    ["--dump-dir", dir] => dumpAll dir
    ["--cpu-bench"]     => runCpuBench
    _ => do
      ok <- printResults runContractSuite
      if ok
        then putStrLn ("ALL " ++ show (length runContractSuite) ++ " UOp.Decide CONTRACT & ORACLE CHECKS PASSED")
        else exitFailure
