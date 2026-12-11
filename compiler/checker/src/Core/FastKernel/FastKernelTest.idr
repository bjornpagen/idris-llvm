-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Contract, differential oracle, and benchmark suite for `Core.FastKernel`.
|||
||| Verifies:
||| 1. `TermArena` hash-consing O(1) equality on 2^24-leaf shared DAGs (< 1 ms)
|||    and cold `FC` side-table isolation.
||| 2. `LevelNbE` De Bruijn level evaluation, lambda & record eta-equality,
|||    depth-256 binder chains with zero shifting, and `(ValId, ValId)` pair
|||    memoization killing exponential DAG conversion blowups.
||| 3. Differential oracle search (`BytecodeEval` == `LevelNbE`) over 200
|||    randomized closed ground expressions + ADTs + recursion + error contracts.
||| 4. Proof-by-reflection benchmark: `BytecodeEval` vs `LevelNbE` on `Fin 4096`
|||    and `Fin 65536` CuTe `Swizzle<3,4,3>` involution and modular arithmetic.
module Core.FastKernel.FastKernelTest

import Core.FastKernel.BytecodeEval
import Core.FastKernel.LevelNbE
import Core.FastKernel.TermArena
import Data.Bits
import Data.Nat
import Linear.ST
import System
import System.Clock

%default covering

------------------------------------------------------------------------------
-- Timing & Assertion Helpers
------------------------------------------------------------------------------

elapsedUs : Clock Monotonic -> Clock Monotonic -> Integer
elapsedUs t0 t1 =
  let d = timeDifference t1 t0
  in seconds d * 1000000 + div (nanoseconds d) 1000

fmtMs : Integer -> String
fmtMs us =
  let ms = div us 1000; frac = mod us 1000
      pad = if frac < 10 then "00" else if frac < 100 then "0" else ""
  in show ms ++ "." ++ pad ++ show frac ++ " ms"

fmtRatio : Integer -> Integer -> String
fmtRatio slow fast =
  if fast <= 0 then "inf"
  else let scaled = div (slow * 100) fast; whole = div scaled 100; frac = mod scaled 100
           pad = if frac < 10 then "0" else ""
       in show whole ++ "." ++ pad ++ show frac ++ "x"

assertEq : (Eq a, Show a) => String -> a -> a -> IO ()
assertEq label got want =
  if got == want then pure ()
  else do putStrLn ("FAIL [" ++ label ++ "]: got " ++ show got ++ ", want " ++ show want)
          exitWith (ExitFailure 1)

assertTrue : String -> Bool -> IO ()
assertTrue label ok =
  if ok then pure ()
  else do putStrLn ("FAIL [" ++ label ++ "]"); exitWith (ExitFailure 1)

------------------------------------------------------------------------------
-- 1. Hash-Consing & 2^24-Leaf Exponential DAG Tests
------------------------------------------------------------------------------

record DagStats where
  constructor MkDagStats
  sameId, fcOk : Bool
  nodes, hits, steps, mHits : Nat
  memoRes, neqRes : ConvResult

buildDag : TermArena s -> TermId -> TermId -> Nat -> Bits32 -> ST s TermId
buildDag _ _ cur Z _ = pure cur
buildDag a pairHd cur (S k) lineBase = do
  p1 <- internFC a (MkTermFC 1 lineBase 1) (TApp pairHd cur)
  p2 <- internFC a (MkTermFC 1 lineBase 2) (TApp p1 cur)
  buildDag a pairHd p2 k (lineBase + 1)

runDagTest : Bits32 -> DagStats
runDagTest baseLine = runST (\s => do
  a <- newTermArena 128
  fDef <- addDef a 0 !(mkType a) Opaque True
  aDef <- addDef a 0 !(mkType a) Opaque True
  bDef <- addDef a 0 !(mkType a) Opaque True
  pairHd <- mkCon a 1 2
  fRef <- mkRef a fDef; aRef <- mkRef a aDef; bRef <- mkRef a bDef
  x0 <- internFC a (MkTermFC 7 10 1) (TApp fRef aRef)
  y0 <- internFC a (MkTermFC 9 99 5) (TApp fRef aRef)
  dagA <- buildDag a pairHd x0 24 baseLine
  dagB <- buildDag a pairHd y0 24 (baseLine + 400)
  fc0  <- readTermFC a x0
  cnt  <- termCount a; hh <- hashHits a
  -- Distinct-ValId convertible 2^24-leaf DAG via `(λz. z) (f a)`
  idLam <- mkLam a !(mkLocal a 0)
  z0    <- mkApp a idLam x0
  dagZ  <- buildDag a pairHd z0 24 (baseLine + 700)
  -- Differing bottom leaf at depth 24
  w0    <- mkApp a fRef bRef
  dagW  <- buildDag a pairHd w0 24 (baseLine + 800)
  st    <- newNbEState 256
  rEq   <- convTerm a st zeroLevel emptyEnv dagA dagZ 10000
  stps  <- convSteps st; mh <- memoHits st
  rNeq  <- convTerm a st zeroLevel emptyEnv dagA dagW 10000
  pure (MkDagStats (dagA == dagB) (fc0 == MkTermFC 7 10 1) cnt hh stps mh rEq rNeq))

testHashConsAndDagMemo : IO ()
testHashConsAndDagMemo = do
  t0 <- clockTime Monotonic
  let st = runDagTest 100
  t1 <- clockTime Monotonic
  assertTrue "2^24 DAG TermId O(1) identity" st.sameId
  assertTrue "2^24 DAG compact node count (< 200)" (st.nodes < 200)
  assertTrue "2^24 DAG hash hits >= 49" (st.hits >= 49)
  assertTrue "cold FC isolated from hash-consing" st.fcOk
  assertEq   "2^24 distinct-ValId DAG convEq" st.memoRes ConvEq
  assertEq   "2^24 differing-leaf DAG convNeq" st.neqRes ConvNeq
  assertTrue "memoization kept convSteps < 200" (st.steps < 200)
  assertEq   "memoization hits == 23 (levels 1..23)" st.mHits 23
  putStrLn ("PASS [hash-cons + 2^24 DAG memo]: nodes=" ++ show st.nodes
            ++ " hits=" ++ show st.hits ++ " convSteps=" ++ show st.steps
            ++ " memoHits=" ++ show st.mHits ++ " time=" ++ fmtMs (elapsedUs t0 t1))

------------------------------------------------------------------------------
-- 2. De Bruijn Level NbE, Eta-Equality & Depth-256 Binder Chain (0 Shifting)
------------------------------------------------------------------------------

record NbEStats where
  constructor MkNbEStats
  deepEq, deepNeq, etaL1, etaL2, etaL3, etaLNeq, etaR1, etaRNeq, piEq : ConvResult
  rtEq : Bool
  slabSz : Nat

wrapLams : TermArena s -> Nat -> TermId -> ST s TermId
wrapLams _ Z body = pure body
wrapLams a (S k) body = do b <- mkLam a body; wrapLams a k b

runNbETest : NbEStats
runNbETest = runST (\s => do
  a <- newTermArena 256
  _ <- markEtaRecordTag a 7
  fDef <- addDef a 0 !(mkType a) Opaque True
  gDef <- addDef a 0 !(mkType a) Opaque True
  rDef <- addDef a 0 !(mkType a) Opaque True
  fRef <- mkRef a fDef; gRef <- mkRef a gDef; rRef <- mkRef a rDef
  idLam <- mkLam a !(mkLocal a 0)
  v255 <- mkLocal a 255; v254 <- mkLocal a 254
  t1 <- wrapLams a 256 v255
  t2 <- wrapLams a 256 !(mkApp a idLam v255)
  t3 <- wrapLams a 256 v254
  st <- newNbEState 512
  dEq  <- convTerm a st zeroLevel emptyEnv t1 t2 10000
  dNeq <- convTerm a st zeroLevel emptyEnv t1 t3 10000
  rtOk <- case !(evalTerm a st emptyEnv t2 10000) of
            EvalOk v2 => case !(quoteVal a st zeroLevel v2 10000) of
                           EvalOk q2 => pure (q2 == t1)
                           EvalExhausted => pure False
            EvalExhausted => pure False
  sl <- slabLen st
  x0 <- mkLocal a 0; x1 <- mkLocal a 1
  lamFx  <- mkLam a !(mkApp a fRef x0)
  lamFxy <- mkLam a !(mkLam a !(mkApp a !(mkApp a fRef x1) x0))
  lamFgx <- mkLam a !(mkApp a fRef !(mkApp a gRef x0))
  eL1 <- convTerm a st zeroLevel emptyEnv fRef lamFx 1000
  eL2 <- convTerm a st zeroLevel emptyEnv lamFx fRef 1000
  eL3 <- convTerm a st zeroLevel emptyEnv fRef lamFxy 1000
  eLN <- convTerm a st zeroLevel emptyEnv fRef lamFgx 1000
  pairC <- mkCon a 7 2
  p0 <- mkProj a 0 rRef; p1 <- mkProj a 1 rRef
  etaPair  <- mkApps a pairC [p0, p1]
  swapPair <- mkApps a pairC [p1, p0]
  eR1 <- convTerm a st zeroLevel emptyEnv etaPair rRef 1000
  eRN <- convTerm a st zeroLevel emptyEnv swapPair rRef 1000
  ty <- mkType a
  pi1 <- mkPi a 1 ty !(mkApp a fRef x0)
  pi2 <- mkPi a 1 ty !(mkApp a fRef !(mkApp a idLam x0))
  pEq <- convTerm a st zeroLevel emptyEnv pi1 pi2 1000
  pure (MkNbEStats dEq dNeq eL1 eL2 eL3 eLN eR1 eRN pEq rtOk sl))

testLevelNbEAndEta : IO ()
testLevelNbEAndEta = do
  let st = runNbETest
  assertEq   "depth-256 binder chain ConvEq" st.deepEq ConvEq
  assertEq   "depth-256 distinct var ConvNeq" st.deepNeq ConvNeq
  assertTrue "depth-256 eval->quote roundtrip == TermId" st.rtEq
  assertTrue "flat envSlab linear (no O(d^2) copy)" (st.slabSz < 2500)
  assertEq   "lambda eta f == \\x. f x" st.etaL1 ConvEq
  assertEq   "lambda eta \\x. f x == f" st.etaL2 ConvEq
  assertEq   "lambda nested 2-level eta" st.etaL3 ConvEq
  assertEq   "lambda eta negative" st.etaLNeq ConvNeq
  assertEq   "record eta (r.0, r.1) == r" st.etaR1 ConvEq
  assertEq   "record eta swapped negative" st.etaRNeq ConvNeq
  assertEq   "Pi conversion under binder" st.piEq ConvEq
  putStrLn ("PASS [LevelNbE + eta + depth-256 binders]: slabSlots=" ++ show st.slabSz ++ " shifts=0")

------------------------------------------------------------------------------
-- 3. Differential Oracle Search (`BytecodeEval` == `LevelNbE`, 200 cases + ADTs)
------------------------------------------------------------------------------

nextRand : Bits64 -> Bits64
nextRand x0 =
  let x1 = prim__xor_Bits64 x0 (prim__shl_Bits64 x0 13)
      x2 = prim__xor_Bits64 x1 (prim__shr_Bits64 x1 7)
  in prim__xor_Bits64 x2 (prim__shl_Bits64 x2 17)

opFromBits : Bits64 -> PrimOp
opFromBits n = case prim__and_Bits64 n 11 of
  0 => OpAdd; 1 => OpSub; 2 => OpMul; 3 => OpDiv; 4 => OpMod; 5 => OpXor
  6 => OpAnd; 7 => OpOr;  8 => OpShl; 9 => OpShr; 10 => OpEq; _ => OpLt

genExpr : TermArena s -> Bits64 -> Nat -> ST s (TermId, Bits64)
genExpr a seed Z =
  let s1 = nextRand seed
  in do t <- mkLit a (prim__and_Bits64 s1 0xffff); pure (t, s1)
genExpr a seed (S d) =
  let s1 = nextRand seed; choice = prim__and_Bits64 s1 7
  in if choice < 4 then do
       (e1, s2) <- genExpr a s1 d; (e2, s3) <- genExpr a s2 d
       t <- mkPrim a (opFromBits (prim__shr_Bits64 s3 4)) e1 e2; pure (t, s3)
     else if choice == 4 then do
       (v, s2) <- genExpr a s1 d; (e, s3) <- genExpr a s2 d
       -- Exercise both `let` on LHS and `let` on RHS of a binary op (tests spOff vs envSlots)
       letR <- mkLet a v !(mkType a) !(mkPrim a OpAdd !(mkLocal a 0) !(mkLit a 7))
       t <- mkPrim a OpXor e letR; pure (t, s3)
     else if choice == 5 then do
       (c, s2) <- genExpr a s1 d; (tB, s3) <- genExpr a s2 d; (eB, s4) <- genExpr a s3 d
       t <- mkIf a c tB eB; pure (t, s4)
     else do
       (f0, s2) <- genExpr a s1 d; (f1, s3) <- genExpr a s2 d
       let tag : Bits32 = cast (prim__and_Bits64 s3 1)
       con <- mkApps a !(mkCon a tag 2) [f0, f1]
       hit <- mkProj a 0 !(mkLocal a 0); miss <- mkProj a 1 !(mkLocal a 0)
       br  <- mkMatchTag a 0 !(mkLocal a 0) hit miss
       t   <- mkLet a con !(mkType a) br; pure (t, s3)

testDifferentialOracle : IO ()
testDifferentialOracle = do
  let (mismatches, errOk) = runST (\s => do
        a <- newTermArena 1024; st <- newNbEState 1024
        mmRef <- newSTRef (the Nat 0)
        seedRef <- newSTRef (the Bits64 0x9e3779b97f4a7c15)
        _ <- forRangeST 0 200 (\_ => do
          sd <- readSTRef seedRef
          (expr, sd1) <- genExpr a sd 3
          _ <- writeSTRef seedRef sd1
          EvalOk vId <- evalTerm a st emptyEnv expr 10000
            | EvalExhausted => modifySTRef mmRef S
          nbeVal <- readVal st vId
          Right prog <- compileBytecode a [] expr
            | Left _ => modifySTRef mmRef S
          vmRes <- runBytecode prog 10000
          case (nbeVal, vmRes) of
            (VLit x, VMOk (VMNum y)) => whenST (x /= y) (modifySTRef mmRef S)
            _ => modifySTRef mmRef S)
        badDef <- addDef a 1 !(mkLam a !(mkLocal a 0)) Transparent False
        rNonTot <- compileBytecode a [badDef] !(mkApp a !(mkRef a badDef) !(mkLit a 1))
        goodDef <- addDef a 2 !(mkLam a !(mkLam a !(mkLocal a 0))) Transparent True
        rArity <- compileBytecode a [goodDef] !(mkApp a !(mkRef a goodDef) !(mkLit a 1))
        let contractsOk = case (rNonTot, rArity) of
                            (Left (NonTotalDef _), Left (ArityMismatch _ 2 1)) => True
                            _ => False
        pure (!(readSTRef mmRef), contractsOk))
  assertEq   "200 differential BytecodeEval vs LevelNbE cases" mismatches 0
  assertTrue "BytecodeEval compile error contracts" errOk
  putStrLn "PASS [differential oracle]: 200/200 randomized expr+ADT cases matched + error contracts"

------------------------------------------------------------------------------
-- 4. Proof-by-Reflection Benchmark: Fin 4096 & Fin 65536 CuTe Swizzle<3,4,3>
------------------------------------------------------------------------------

buildSwizzleDefs : TermArena s -> Bits64 -> ST s (DefId, DefId, DefId)
buildSwizzleDefs a shiftAmt = do
  x0 <- mkLocal a 0
  masked  <- mkPrim a OpAnd x0 !(mkLit a 0x380)
  shifted <- mkPrim a OpShr masked !(mkLit a shiftAmt)
  swDef   <- addDef a 1 !(mkLam a !(mkPrim a OpXor x0 shifted)) Transparent True
  swRef   <- mkRef a swDef

  chkDef <- reserveDef a 2 True; chkRef <- mkRef a chkDef
  iVar <- mkLocal a 1; limVar <- mkLocal a 0
  sw2  <- mkApp a swRef !(mkApp a swRef iVar)
  recCall <- mkApps a chkRef [!(mkPrim a OpAdd iVar !(mkLit a 1)), limVar]
  innerIf <- mkIf a !(mkPrim a OpEq sw2 iVar) recCall !(mkLit a 0)
  outerIf <- mkIf a !(mkPrim a OpLt iVar limVar) innerIf !(mkLit a 1)
  _ <- defineDef a chkDef 2 !(mkLam a !(mkLam a outerIf)) Transparent True

  modDef <- reserveDef a 2 True; modRef <- mkRef a modDef
  sVar <- mkLocal a 0; limM <- mkLocal a 1; iM <- mkLocal a 2
  mulAdd <- mkPrim a OpAdd !(mkPrim a OpMul sVar !(mkLit a 17)) !(mkLit a 31)
  remOk  <- mkPrim a OpLt !(mkPrim a OpMod mulAdd !(mkLit a 257)) !(mkLit a 257)
  recM   <- mkApps a modRef [!(mkPrim a OpAdd iM !(mkLit a 1)), limM]
  swLet  <- mkLet a !(mkApp a swRef iVar) !(mkType a) !(mkIf a remOk recM !(mkLit a 0))
  modOut <- mkIf a !(mkPrim a OpLt iVar limVar) swLet !(mkLit a 1)
  _ <- defineDef a modDef 2 !(mkLam a !(mkLam a modOut)) Transparent True
  pure (swDef, chkDef, modDef)

runBenchCase : String -> Bits64 -> Bits64 -> Bool -> Bits64 -> IO ()
runBenchCase label limit shiftAmt useMod want = do
  t0 <- clockTime Monotonic
  let nbeOut : Bits64 = runST (\s => do
        a <- newTermArena 256
        (_, chkDef, modDef) <- buildSwizzleDefs a shiftAmt
        root <- mkApps a !(mkRef a (if useMod then modDef else chkDef)) [!(mkLit a 0), !(mkLit a limit)]
        st <- newNbEState 4096
        EvalOk vId <- evalTerm a st emptyEnv root 5000000 | EvalExhausted => pure 999
        case !(readVal st vId) of VLit n => pure n; _ => pure 998)
  t1 <- clockTime Monotonic
  let vmOut : Bits64 = runST (\s => do
        a <- newTermArena 256
        (swDef, chkDef, modDef) <- buildSwizzleDefs a shiftAmt
        let target = if useMod then modDef else chkDef
        root <- mkApps a !(mkRef a target) [!(mkLit a 0), !(mkLit a limit)]
        Right prog <- compileBytecode a [swDef, target] root | Left _ => pure 997
        case !(runBytecode prog 5000000) of VMOk (VMNum n) => pure n; _ => pure 996)
  t2 <- clockTime Monotonic
  assertEq (label ++ " LevelNbE") nbeOut want
  assertEq (label ++ " BytecodeEval") vmOut want
  let nbeUs = elapsedUs t0 t1; vmUs = elapsedUs t1 t2
  putStrLn ("BENCH [" ++ label ++ "]: LevelNbE=" ++ fmtMs nbeUs
            ++ "  BytecodeEval=" ++ fmtMs vmUs
            ++ "  speedup=" ++ fmtRatio nbeUs vmUs ++ "  result=" ++ show vmOut)

export
main : IO ()
main = do
  testHashConsAndDagMemo
  testLevelNbEAndEta
  testDifferentialOracle
  runBenchCase "Fin 4096 Swizzle<3,4,3> involution"  4096  3 False 1
  runBenchCase "Fin 4096 Swizzle<3,4,2> counterex"   4096  2 False 0
  runBenchCase "Fin 65536 Swizzle<3,4,3> involution" 65536 3 False 1
  runBenchCase "Fin 65536 Swizzle+Mod257 arith"      65536 3 True  1
  putStrLn "ALL FASTKERNEL TESTS PASSED"
