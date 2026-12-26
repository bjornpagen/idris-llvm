-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract, differential-oracle, lawful UOp-lowering, certificate, and
||| CPU-baseline benchmark suite for `UOp.Decide`.
|||
||| CLI modes:
|||   (default)      Run all proof, lowering, contract, and oracle checks
|||   --cpu-bench    Time pure-Idris `evalPred` exhaustive scans on host CPU
module UOp.DecideTest

import Data.Bits
import Data.Either
import Data.Fin
import Data.List
import Data.Maybe
import Data.String
import System
import System.Clock
import UOp.Arena
import UOp.Bits
import UOp.Decide
import UOp.Emit.GpuCommon
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.Eval
import UOp.Pass.DivConst
import UOp.Proof.Quant
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

-- 1. Compile-Time Erased Proof Bundles (Single-Source Constants & Witnesses)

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
    go ('}' :: cs) d = d > 0 && go cs (d - 1)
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
          decOk = maybe False (\sm => sm.neg == ev.neg && sm.mag == ev.mag) (decodeFP16x2p24 h)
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

-- 4. Ordinary UOp Lowering, Metal M2 / PTX sm_86 Emission, Evaluator Parity & Certificates

lowerForTarget : (p : GpuProfileId) -> DecideTheorem -> Either String (GpuKernelSpec p)
lowerForTarget p th = do
  fg <- mapFst show (lowerDecideGraph th)
  vk <- verifyKernel (gpuProfileTarget p) fg
  mapFst show (planGpuKernel p ReqWarpReduce vk)

emitViaMetalM2 : DecideTheorem -> Either String String
emitViaMetalM2 th = lowerForTarget ProfMetalM2Max th >>= \sp => emitMetal [sp]

emitViaPtxSm86 : DecideTheorem -> Either String String
emitViaPtxSm86 th = lowerForTarget ProfPtxSm86 th >>= \sp => map (.ptxSource) (emitPTX PtxSm86 [sp])

checkLoweredEvalParity : String -> DecideTheorem -> Either String String
checkLoweredEvalParity lbl th = do
  fg <- mapFst show (lowerDecideGraph th)
  let domN = domainSize th.domain
      cpuAns = checkRangeCpu th.pred 0 (cast domN)
  case runFn 4096 [fg] fg [] emptyHeap of
    OutReturned (_ ** VBits W32 Unsigned w) _ => do
      evalAns <- decodeOutcome domN (cast (rawBits w))
      assertOk ("UOp.Eval parity: " ++ lbl) (evalAns == cpuAns)
    _ => Left ("UOp.Eval parity: " ++ lbl ++ " unexpected outcome")

checkTheoremCodegen : DecideTheorem -> List (Either String String)
checkTheoremCodegen th =
  let domN = domainSize th.domain
      rawExpect = fromMaybe noFailSentinel th.expectedFail
      corruptReject = isLeft (decodeOutcome domN domN)
  in case (emitViaMetalM2 th, emitViaPtxSm86 th) of
       (Left err, _) => [Left (th.name ++ " Metal M2 lowering failed: " ++ err)]
       (_, Left err) => [Left (th.name ++ " PTX sm_86 lowering failed: " ++ err)]
       (Right msl, Right p86) =>
         let certM = mkDecideCertificate th (TgtMetal MetalM2) msl rawExpect 120
             certP = mkDecideCertificate th (TgtPtx PtxSm86) p86 rawExpect 95
         in [ assertOk  (th.name ++ " Metal M2 balanced braces") (balancedBraces msl)
            , assertHas (th.name ++ " Metal M2") ("kernel void decide_" ++ th.name) msl
            , assertHas (th.name ++ " Metal M2") "simd_min(" msl
            , assertNo  (th.name ++ " Metal M2") "metal-m6" msl
            , assertOk  (th.name ++ " PTX sm_86 balanced braces") (balancedBraces p86)
            , assertHas (th.name ++ " PTX sm_86") ".version 8.0" p86
            , assertHas (th.name ++ " PTX sm_86") ".target sm_86" p86
            , assertHas (th.name ++ " PTX sm_86") "min.u32" p86
            , assertNo  (th.name ++ " PTX sm_86") ".local" p86
            , assertOk  (th.name ++ " fingerprint deterministic") (Right (kernelFingerprint msl) == map kernelFingerprint (emitViaMetalM2 th))
            , assertOk  (th.name ++ " rejects corrupt counterexample >= N") corruptReject
            , assertOk  (th.name ++ " Metal M2 certificate outcome matches") (map (.firstCounterexample) certM == Right th.expectedFail)
            , assertOk  (th.name ++ " PTX sm_86 certificate outcome matches") (map (.firstCounterexample) certP == Right th.expectedFail)
            ]

export
runContractSuite : List (Either String String)
runContractSuite =
  let dynDiv   = MkDecideTheorem "dyn_div" (Pow2Dom 4) (CmpU32 CmpEq (BinU32 U32Div (Var FZ) (Var FZ)) (LitU32 1)) Nothing
      bigFor   = MkDecideTheorem "big_forall" (Pow2Dom 4) (ForAll (S maxForAllUnroll) (CmpU32 CmpGe (Var (FS FZ)) (LitU32 0))) Nothing
      smFault  = MkDecideTheorem "small_fault_16" (Pow2Dom 4) (CmpU32 CmpNe (Var FZ) (LitU32 9)) (Just 9)
      smDiv7   = MkDecideTheorem "small_div7_16" (Pow2Dom 4) warrenDiv7Theorem.pred Nothing
      smMxfp4  = MkDecideTheorem "small_mxfp4_8" (Pow2Dom 3) mxfp4MicroscaleTheorem.pred Nothing
  in concatMap checkTheoremCodegen allDecideTheorems ++
  [ assertOk  "DivConst.planUDivConst W32 7 1048575 == Just (UDivFastMul 0x92492493 2)"
              (planUDivConst W32 7 1048575 == Just (UDivFastMul 0x92492493 2))
  , assertOk  "warren_div7 Metal M2 uses hardware mulhi" (either (const False) (isInfixOf "mulhi(") (emitViaMetalM2 warrenDiv7Theorem))
  , assertOk  "warren_div7 PTX sm_86 uses hardware mul.hi.u32" (either (const False) (isInfixOf "mul.hi.u32") (emitViaPtxSm86 warrenDiv7Theorem))
  , assertOk  "lowerDecideGraph refuses dynamic divisor honestly" (lowerDecideGraph dynDiv == Left ErrDynamicDiv)
  , assertOk  "lowerDecideGraph refuses oversized ForAll honestly" (lowerDecideGraph bigFor == Left (ErrForAllUnrollBound (S maxForAllUnroll) maxForAllUnroll))
  , checkLoweredEvalParity "small_fault_16" smFault
  , checkLoweredEvalParity "small_div7_16" smDiv7
  , checkLoweredEvalParity "small_mxfp4_8" smMxfp4
  , diffAgree "swizzle343" swizzle343Theorem.pred refSwizzle343 (filter (< 65536) samplePoints)
  , diffAgree "mxfp4_microscale" mxfp4MicroscaleTheorem.pred refMxfp4Word (filter (< 65536) samplePoints)
  , diffAgree "warren_div7" warrenDiv7Theorem.pred refDiv7 (filter (< 1048576) samplePoints)
  , diffAgree "utf8_branchless" utf8BranchlessTheorem.pred refUtf8 samplePoints
  , diffAgree "bug_inject_24bit" bugInject24Theorem.pred (\x => refUtf8 x && x /= 13371337) samplePoints
  , assertOk  "small CPU exhaustive check swizzle343 [0..1024)" (isNothing (checkRangeCpu swizzle343Theorem.pred 0 1024))
  , assertOk  "bug_inject_24bit boundary 13371336=True, 13371337=False, 13371338=True"
              (evalPred bugInject24Theorem.pred 13371336 && not (evalPred bugInject24Theorem.pred 13371337) && evalPred bugInject24Theorem.pred 13371338)
  , assertOk  "small CPU bug catch around 13371337" (checkRangeCpu bugInject24Theorem.pred 13371300 64 == Just 13371337)
  ]

-- 5. Monotonic-Clock CPU Baseline (`--cpu-bench`)

benchOneCpu : DecideTheorem -> Nat -> IO ()
benchOneCpu th scanN = do
  t0 <- clockTime Monotonic
  let res = checkRangeCpu th.pred 0 scanN
  t1 <- clockTime Monotonic
  let domN : Integer = cast (domainSize th.domain)
      elUs : Integer = ((seconds t1 - seconds t0) * 1000000000 + (nanoseconds t1 - nanoseconds t0)) `div` 1000
      estFullUs : Integer = if scanN == 0 then 0 else (elUs * domN) `div` cast scanN
      tag = if cast scanN == domN then "EXACT" else "SCALED_FROM_" ++ show scanN
  putStrLn ("CPU_BENCH " ++ th.name ++ " domain=" ++ show domN ++ " scanned=" ++ show scanN
            ++ " elapsed_us=" ++ show elUs ++ " full_est_us=" ++ show estFullUs
            ++ " mode=" ++ tag ++ " outcome=" ++ show res)

main : IO ()
main = do
  args <- getArgs
  case drop 1 args of
    ["--cpu-bench"] => traverse_ (uncurry benchOneCpu)
      [(swizzle343Theorem, 65536), (mxfp4MicroscaleTheorem, 65536), (warrenDiv7Theorem, 1048576),
       (utf8BranchlessTheorem, 16777216), (bugInject24Theorem, 16777216)]
    _ => do
      let results = runContractSuite
      traverse_ (putStrLn . either id id) results
      if all isRight results
        then putStrLn ("ALL " ++ show (length results) ++ " UOp.Decide CONTRACT & ORACLE CHECKS PASSED")
        else exitFailure
