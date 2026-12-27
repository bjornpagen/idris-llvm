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
import UOp.Check
import UOp.Decide
import UOp.Emit.GpuCommon
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.Eval
import UOp.ExtSym
import UOp.Pass.DivConst
import UOp.Proof.Quant
import UOp.Schedule.Apply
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

assertHas : String -> String -> String -> Tested String
assertHas lbl needle hay = assertEq (lbl ++ " has `" ++ needle ++ "`") True (isInfixOf needle hay)

assertNo : String -> String -> String -> Tested String
assertNo lbl needle hay = assertEq (lbl ++ " omits `" ++ needle ++ "`") False (isInfixOf needle hay)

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

diffAgree : String -> DecideExpr 1 DBool -> (Bits32 -> Bool) -> List Bits32 -> Tested String
diffAgree lbl expr ref pts =
  assertEq ("differential oracle: " ++ lbl) (map ref pts) (map (evalPred expr) pts)

-- 4. Ordinary UOp Lowering, Metal M2 / PTX sm_86 Emission, Evaluator Parity & Certificates

public export
IncomingIssuer : Type
IncomingIssuer = (o : KernelOrder) -> (g : FnGraph) ->
  IO (Either String (Subset (SourceGraph (kernelHardware o) UOp.ExtSym.noImports)
    (\src => ((src.input.mod = kernelModule g [], src.intent.artifact = EmitKernel (generalKernel g) o), Permission src))))

lowerForTarget : IncomingIssuer -> (p : GpuProfileId) -> DecideTheorem -> IO (Tested (GpuKernelSpec p))
lowerForTarget issue p th = do
  Right fg <- pure (lowerDecideGraph th) | Left e => pure (Left (Refused (th.name ++ " lowering") e))
  let order = Grid p ReqWarpReduce fpContractStrict
  Right (Element src (bound, permit)) <- issue order fg | Left e => pure (Left (Broken (th.name ++ " origin: " ++ e)))
  pure $ do
    Element vk issued <- assertOk (th.name ++ " kernel") (verifySource order (generalKernel fg) src bound permit)
    (\(Element spec _) => spec) <$> assertOk (th.name ++ " plan") (planGpuKernel p ReqWarpReduce vk fpContractStrict (snd issued))

emitViaMetalM2 : IncomingIssuer -> DecideTheorem -> IO (Tested String)
emitViaMetalM2 issue th = do
  Right sp <- lowerForTarget issue (ProfMetal MetalM2) th | Left e => pure (Left e)
  pure $ do
    bound <- assertOk (th.name ++ " bind") (bindLaunch sp [])
    Element img _ <- assertOk (th.name ++ " authorize") (authorizeLaunch bound)
    assertOk (th.name ++ " Metal M2") (map (.metalSource) (emitMetal [img]))

emitViaPtxSm86 : IncomingIssuer -> DecideTheorem -> IO (Tested String)
emitViaPtxSm86 issue th = do
  Right sp <- lowerForTarget issue (ProfPtx PtxSm86) th | Left e => pure (Left e)
  pure $ do
    bound <- assertOk (th.name ++ " bind") (bindLaunch sp [])
    Element img _ <- assertOk (th.name ++ " authorize") (authorizeLaunch bound)
    assertOk (th.name ++ " PTX sm_86") (map (.ptxSource) (emitPTX PtxSm86 [img]))

checkLoweredEvalParity : String -> DecideTheorem -> Tested String
checkLoweredEvalParity lbl th = do
  fg <- assertOk (lbl ++ " lowering") (lowerDecideGraph th)
  let domN = domainSize th.domain
      cpuAns = checkRangeCpu th.pred 0 (cast domN)
  case runFn 4096 [fg] fg [] emptyHeap of
    OutReturned (_ ** VBits W32 Unsigned w) _ => do
      evalAns <- assertOk (lbl ++ " outcome") (decodeOutcome domN (cast (rawBits w)))
      assertEq ("UOp.Eval parity: " ++ lbl) cpuAns evalAns
    _ => Left (Broken ("UOp.Eval parity: " ++ lbl ++ " unexpected outcome"))

export
checkTheoremCodegen : IncomingIssuer -> DecideTheorem -> IO (List (Tested String))
checkTheoremCodegen issue th = do
  let domN = domainSize th.domain
      rawExpect = fromMaybe noFailSentinel th.expectedFail
      corruptReject = isLeft (decodeOutcome domN domN)
  em <- emitViaMetalM2 issue th
  ep <- emitViaPtxSm86 issue th
  pure $ case [| (em, ep) |] of
    Left why => [Left why]
    Right (msl, p86) =>
      let certM = mkDecideCertificate th (TgtGpu (ProfMetal MetalM2)) msl rawExpect 120
          certP = mkDecideCertificate th (TgtGpu (ProfPtx PtxSm86)) p86 rawExpect 95
      in [ assertEq  (th.name ++ " Metal M2 balanced braces") True (balancedBraces msl)
         , assertHas (th.name ++ " Metal M2") ("kernel void decide_" ++ th.name) msl
         , assertHas (th.name ++ " Metal M2") "simd_min(" msl
         , assertNo  (th.name ++ " Metal M2") "metal-m6" msl
         , assertEq  (th.name ++ " PTX sm_86 balanced braces") True (balancedBraces p86)
         , assertHas (th.name ++ " PTX sm_86") ".version 8.0" p86
         , assertHas (th.name ++ " PTX sm_86") ".target sm_86" p86
         , assertHas (th.name ++ " PTX sm_86") "min.u32" p86
         , assertNo  (th.name ++ " PTX sm_86") ".local" p86
         , assertEq  (th.name ++ " rejects corrupt counterexample >= N") True corruptReject
         , assertOk (th.name ++ " Metal M2 certificate") certM >>= assertEq (th.name ++ " Metal M2 certificate outcome matches") th.expectedFail . (.firstCounterexample)
         , assertOk (th.name ++ " PTX sm_86 certificate") certP >>= assertEq (th.name ++ " PTX sm_86 certificate outcome matches") th.expectedFail . (.firstCounterexample)
         ]

export
runCodegenContractSuite : IncomingIssuer -> IO (List (Tested String))
runCodegenContractSuite issue = do
  perTh <- concat <$> traverse (checkTheoremCodegen issue) allDecideTheorems
  divM <- emitViaMetalM2 issue warrenDiv7Theorem
  divP <- emitViaPtxSm86 issue warrenDiv7Theorem
  pure (perTh ++
    [ divM >>= assertHas "warren_div7 Metal M2 uses hardware mulhi:" "mulhi("
    , divP >>= assertHas "warren_div7 PTX sm_86 uses hardware mul.hi.u32:" "mul.hi.u32"
    ])

export
runContractSuite : List (Tested String)
runContractSuite =
  let dynDiv   = MkDecideTheorem "dyn_div" (Pow2Dom 4) (CmpU32 CmpEq (BinU32 U32Div (Var FZ) (Var FZ)) (LitU32 1)) Nothing
      bigFor   = MkDecideTheorem "big_forall" (Pow2Dom 4) (ForAll (S maxForAllUnroll) (CmpU32 CmpGe (Var (FS FZ)) (LitU32 0))) Nothing
      smFault  = MkDecideTheorem "small_fault_16" (Pow2Dom 4) (CmpU32 CmpNe (Var FZ) (LitU32 9)) (Just 9)
      smDiv7   = MkDecideTheorem "small_div7_16" (Pow2Dom 4) warrenDiv7Theorem.pred Nothing
      smMxfp4  = MkDecideTheorem "small_mxfp4_8" (Pow2Dom 3) mxfp4MicroscaleTheorem.pred Nothing
  in
  [ assertEq  "DivConst.planUDivConst W32 7 1048575 == Just (UDivFastMul 0x92492493 2)" True
              (planUDivConst W32 7 1048575 == Just (UDivFastMul 0x92492493 2))
  , assertEq  "lowerDecideGraph refuses dynamic divisor honestly" True (lowerDecideGraph dynDiv == Left ErrDynamicDiv)
  , assertEq  "lowerDecideGraph refuses oversized ForAll honestly" True (lowerDecideGraph bigFor == Left (ErrForAllUnrollBound (S maxForAllUnroll) maxForAllUnroll))
  , checkLoweredEvalParity "small_fault_16" smFault
  , checkLoweredEvalParity "small_div7_16" smDiv7
  , checkLoweredEvalParity "small_mxfp4_8" smMxfp4
  , diffAgree "swizzle343" swizzle343Theorem.pred refSwizzle343 (filter (< 65536) samplePoints)
  , diffAgree "mxfp4_microscale" mxfp4MicroscaleTheorem.pred refMxfp4Word (filter (< 65536) samplePoints)
  , diffAgree "warren_div7" warrenDiv7Theorem.pred refDiv7 (filter (< 1048576) samplePoints)
  , diffAgree "utf8_branchless" utf8BranchlessTheorem.pred refUtf8 samplePoints
  , diffAgree "bug_inject_24bit" bugInject24Theorem.pred (\x => refUtf8 x && x /= 13371337) samplePoints
  , assertEq  "small CPU exhaustive check swizzle343 [0..1024)" Nothing (checkRangeCpu swizzle343Theorem.pred 0 1024)
  , assertEq  "bug_inject_24bit boundary 13371336=True, 13371337=False, 13371338=True"
              [True, False, True] (map (evalPred bugInject24Theorem.pred) [13371336, 13371337, 13371338])
  , assertEq  "small CPU bug catch around 13371337" (Just 13371337) (checkRangeCpu bugInject24Theorem.pred 13371300 64)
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
      traverse_ (putStrLn . either show id) results
      if all isRight results
        then putStrLn ("ALL " ++ show (length results) ++ " UOp.Decide CONTRACT & ORACLE CHECKS PASSED")
        else exitFailure
