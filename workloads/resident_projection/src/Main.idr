-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ordinary user application exercising `Array` and `Array.ML` end-to-end:
|||   1. Resident-weight `[4,8] x [8,6]` projection bound once and called twice.
|||   2. Transposed `[N,K]` checkpoint view (`X x W^T`) + tied reverse (`P x W`)
|||      proving identical `backingId` with zero weight copy.
|||   3. Non-Gemma prime shapes `[13,37] x [37,19]` and odd tails `[7,11] x [11,5]`.
|||   4. Generic `[17,53]` row reductions (sum, max, online-lse) under
|||      `StrictOrder` vs `ReassocOnly`.
|||   5. Edge cases: `K=0` (non-zero seed `3.5` reaches every `[4,6]` output)
|||      and `M=0` (eager input effect runs before empty `[0,6]` return).
|||   6. Explicit `--target=cpu|metal|sm_86|tpu`, `--plan[=tsv|json]` binding
|||      plan output, and honest 4-field structured refusals with zero silent
|||      CPU fallback.
module Main

import Array
import Array.ML
import Data.Fin
import Data.IORef
import Data.List
import Data.Nat
import Data.String
import System

%default total

------------------------------------------------------------------------------
-- CLI parsing (parse once at the boundary)
------------------------------------------------------------------------------

data PlanFormat
  = PlanTsv
  | PlanJson

data RunMode
  = ModeExecute
  | ModePlan PlanFormat
  | ModeHelp

record CliOptions where
  constructor MkCliOptions
  target : DeviceTarget
  mode   : RunMode

defaultCli : CliOptions
defaultCli = MkCliOptions TargetCpuNative ModeExecute

parseArgsLoop : List String -> CliOptions -> Either Refusal CliOptions
parseArgsLoop [] opts = Right opts
parseArgsLoop ("--help" :: rest) opts =
  parseArgsLoop rest ({ mode := ModeHelp } opts)
parseArgsLoop ("-h" :: rest) opts =
  parseArgsLoop rest ({ mode := ModeHelp } opts)
parseArgsLoop ("--plan" :: rest) opts =
  parseArgsLoop rest ({ mode := ModePlan PlanTsv } opts)
parseArgsLoop ("--plan=tsv" :: rest) opts =
  parseArgsLoop rest ({ mode := ModePlan PlanTsv } opts)
parseArgsLoop ("--plan=json" :: rest) opts =
  parseArgsLoop rest ({ mode := ModePlan PlanJson } opts)
parseArgsLoop (arg :: rest) opts =
  if isPrefixOf "--target=" arg
    then do
      t <- parseDeviceTarget (substr 9 (length arg) arg)
      parseArgsLoop rest ({ target := t } opts)
    else Left (MkRefusal
           ("unrecognized command-line argument '" ++ arg ++ "'")
           "Main.parseArgsLoop"
           UnsupportedTarget
           "Use --target=cpu|metal|sm_86|tpu, --plan, --plan=tsv, --plan=json, or --help.")

usageText : String
usageText = unlines
  [ "resident_projection — ordinary Array.ML resident contraction workload"
  , ""
  , "Usage:"
  , "  resident_projection [--target=cpu|metal|sm_86|tpu] [--plan[=tsv|json]] [--help]"
  , ""
  , "Flags:"
  , "  --target=<t>   Execution target (default: cpu). Non-CPU targets refuse"
  , "                 honestly with MissingDriver when unlinked (no CPU fallback)."
  , "  --plan         Print inspectable TSV execution binding plans for --target."
  , "  --plan=tsv     Print TSV execution binding plans for --target."
  , "  --plan=json    Print JSON execution binding plans for --target."
  , "  --help         Show this help message."
  ]

------------------------------------------------------------------------------
-- Exact verification helpers (total loops over MatrixView)
------------------------------------------------------------------------------

absDiff : Double -> Double -> Double
absDiff a b = if a >= b then a - b else b - a

sumAllCols : MatrixView m n Double -> Fin m -> (done, left : Nat) -> (0 _ : done + left = n) -> Double -> Double
sumAllCols _ _ _ Z _ acc = acc
sumAllCols v i done (S left) fits acc =
  let 0 next = trans (plusSuccRightSucc done left) fits
      0 ltN : LT done n
      ltN = replace {p = LTE (S done)} next (lteAddRight (S done))
      j : Fin n
      j = natToFinLT done {prf = ltN}
  in sumAllCols v i (S done) left next (acc + at2D v i j)

sumAllRows : MatrixView m n Double -> (done, left : Nat) -> (0 _ : done + left = m) -> Double -> Double
sumAllRows _ _ Z _ acc = acc
sumAllRows v done (S left) fits acc =
  let 0 next = trans (plusSuccRightSucc done left) fits
      0 ltM : LT done m
      ltM = replace {p = LTE (S done)} next (lteAddRight (S done))
      i : Fin m
      i = natToFinLT done {prf = ltM}
  in case v.extents of
       [<_, n] => sumAllRows v (S done) left next (sumAllCols v i 0 n Refl acc)

viewChecksum : MatrixView m n Double -> Double
viewChecksum v =
  let [<m, _] = v.extents
  in sumAllRows v 0 m Refl 0.0

maxErrCols : MatrixView m n Double -> (Fin m -> Fin n -> Double) -> Fin m ->
             (done, left : Nat) -> (0 _ : done + left = n) -> Double -> Double
maxErrCols _ _ _ _ Z _ best = best
maxErrCols v refFn i done (S left) fits best =
  let 0 next = trans (plusSuccRightSucc done left) fits
      0 ltN : LT done n
      ltN = replace {p = LTE (S done)} next (lteAddRight (S done))
      j : Fin n
      j = natToFinLT done {prf = ltN}
      err = absDiff (at2D v i j) (refFn i j)
      best' = if err > best then err else best
  in maxErrCols v refFn i (S done) left next best'

maxErrRows : MatrixView m n Double -> (Fin m -> Fin n -> Double) ->
             (done, left : Nat) -> (0 _ : done + left = m) -> Double -> Double
maxErrRows _ _ _ Z _ best = best
maxErrRows v refFn done (S left) fits best =
  let 0 next = trans (plusSuccRightSucc done left) fits
      0 ltM : LT done m
      ltM = replace {p = LTE (S done)} next (lteAddRight (S done))
      i : Fin m
      i = natToFinLT done {prf = ltM}
  in case v.extents of
       [<_, n] =>
         let rowBest = maxErrCols v refFn i 0 n Refl best
         in maxErrRows v refFn (S done) left next rowBest

maxAbsErr : MatrixView m n Double -> (Fin m -> Fin n -> Double) -> Double
maxAbsErr v refFn =
  let [<m, _] = v.extents
  in maxErrRows v refFn 0 m Refl 0.0

-- Closed-form exact sum for:
--   sum_{t=0}^{K-1} (a + b * t) * (c - d * t)
-- = a*c*K + (b*c - a*d)*(K*(K-1)/2) - b*d*((K-1)*K*(2*K-1)/6)
closedFormDot : (k : Nat) -> (a, b, c, d : Double) -> Double
closedFormDot Z _ _ _ _ = 0.0
closedFormDot (S km1) a b c d =
  let kN   : Nat = S km1
      s0   : Double = cast kN
      s1   : Double = cast ((kN * km1) `div` 2)
      s2   : Double = cast ((km1 * kN * S (2 * km1)) `div` 6)
  in a * c * s0 + (b * c - a * d) * s1 - b * d * s2

-- Exact stable reference log-sum-exp for arithmetic row `base + step * t`
-- where `step > 0`, so max is at `t = k - 1`.
refArithLse : (k : Nat) -> (base, step : Double) -> Double
refArithLse Z _ _ = negInf
refArithLse (S km1) base step =
  let maxVal = base + step * cast km1
      accExp : Nat -> Double -> Double
      accExp Z acc = acc + exp (0.0 - step * cast km1)
      accExp (S t) acc = accExp t (acc + exp (step * cast (S t) - step * cast km1))
  in maxVal + log (accExp km1 0.0)

requireCheck : String -> Bool -> IO ()
requireCheck label True  = pure ()
requireCheck label False = do
  putStrLn ("FAIL: " ++ label)
  exitFailure

requireRight : String -> Either Refusal a -> IO a
requireRight _ (Right x) = pure x
requireRight label (Left r) = do
  putStrLn ("FAIL [" ++ label ++ "]: " ++ formatRefusal r)
  exitFailure

------------------------------------------------------------------------------
-- Deterministic test tensors (exact dyadic rationals for bit-exact checks)
------------------------------------------------------------------------------

directWeight486 : Matrix 8 6 Double
directWeight486 = tabulate [<8, 6] (\[<k, j] =>
  cast (finToNat j + 1) * 0.5 - cast (finToNat k) * 0.0625)

directInput1 : MatrixView 4 8 Double
directInput1 = tabulateView 101 [<4, 8] F32 CallerInput (\i, k =>
  cast (finToNat i + 1) * 0.25 + cast (finToNat k) * 0.125)

directInput2 : MatrixView 4 8 Double
directInput2 = tabulateView 102 [<4, 8] F32 CallerInput (\i, k =>
  cast (finToNat i + 2) * 0.5 + cast (finToNat k) * 0.125)

ckptWeight68 : Matrix 6 8 Double
ckptWeight68 = tabulate [<6, 8] (\[<n, k] =>
  cast (finToNat n + 1) * 0.5 - cast (finToNat k) * 0.0625)

tiedInputX : MatrixView 4 8 Double
tiedInputX = tabulateView 201 [<4, 8] F32 CallerInput (\i, k =>
  cast (finToNat i + 1) * 0.25 + cast (finToNat k) * 0.125)

tiedInputP : MatrixView 4 6 Double
tiedInputP = tabulateView 202 [<4, 6] F32 CallerInput (\i, n =>
  cast (finToNat i + 1) * 0.5 + cast (finToNat n) * 0.25)

primeLhs : (bid : Nat) -> (m, k : Nat) -> MatrixView m k Double
primeLhs bid m k = tabulateView bid [<m, k] F32 CallerInput (\i, t =>
  cast (finToNat i + 1) * 0.25 + cast (finToNat t) * 0.125)

primeRhs : (k, n : Nat) -> Matrix k n Double
primeRhs k n = tabulate [<k, n] (\[<t, j] =>
  cast (finToNat j + 1) * 0.5 - cast (finToNat t) * 0.0625)

reduceInput1753 : MatrixView 17 53 Double
reduceInput1753 = tabulateView 401 [<17, 53] F32 CallerInput (\i, k =>
  1000.0 + cast (finToNat i) * 0.5 + cast (finToNat k) * 0.25)

------------------------------------------------------------------------------
-- Declarative plan bundle for --plan[=tsv|json]
------------------------------------------------------------------------------

buildPlanBundle : DeviceTarget -> List ExecutionPlanDesc
buildPlanBundle target =
  let (s1, rwDirect) = bindWeight initSession F32 KeepStrided directWeight486
      (s2, rwCkpt)   = bindWeight s1 F32 KeepStrided ckptWeight68
      (s3, rw13)     = bindWeight s2 F32 KeepStrided (primeRhs 37 19)
      (s4, rw7)      = bindWeight s3 F32 KeepStrided (primeRhs 11 5)
      (_,  rwK0)     = bindWeight s4 F32 KeepStrided (fill [<0, 6] 0.0)
      pDirect1 = planProjection "s1_direct_call1" target StrictOrder f32Precision 0.0 directInput1 rwDirect.view
      pDirect2 = planProjection "s1_direct_call2" target StrictOrder f32Precision 0.0 directInput2 rwDirect.view
      (pTiedFwd, pTiedRev, _) = planTiedPair "s2_tied" target StrictOrder f32Precision tiedInputX tiedInputP rwCkpt.view
      pPrime13 = planProjection "s3_prime_13x37x19" target relaxedMma f32Precision 0.0 (primeLhs 301 13 37) rw13.view
      pOdd7    = planProjection "s3_odd_7x11x5" target StrictOrder f32Precision 0.0 (primeLhs 302 7 11) rw7.view
      pRedSumStrict = planRowReduce "s4_row_sum_strict" target StrictOrder f32Precision ReduceSum 0.0 reduceInput1753
      pRedSumReass  = planRowReduce "s4_row_sum_reassoc" target ReassocOnly f32Precision ReduceSum 0.0 reduceInput1753
      pRedMaxStrict = planRowReduce "s4_row_max_strict" target StrictOrder f32Precision ReduceMax (reduceIdentity ReduceMax) reduceInput1753
      pRedLseStrict = planRowReduce "s4_row_lse_strict" target StrictOrder f32Precision ReduceOnlineLse (reduceIdentity ReduceOnlineLse) reduceInput1753
      pRedLseReass  = planRowReduce "s4_row_lse_reassoc" target ReassocOnly f32Precision ReduceOnlineLse (reduceIdentity ReduceOnlineLse) reduceInput1753
      pK0 = planProjection "s5_edge_k0_seed3_5" target StrictOrder f32Precision 3.5 (fillView 501 [<4, 0] F32 CallerInput 0.0) rwK0.view
      pM0 = planProjection "s5_edge_m0_eager" target StrictOrder f32Precision 0.0 (fillView 502 [<0, 8] F32 CallerInput 0.0) rwDirect.view
  in [ pDirect1, pDirect2, pTiedFwd, pTiedRev, pPrime13, pOdd7
     , pRedSumStrict, pRedSumReass, pRedMaxStrict, pRedLseStrict, pRedLseReass
     , pK0, pM0
     ]

------------------------------------------------------------------------------
-- Scenario runners
------------------------------------------------------------------------------

runScenario1 : Session -> IO Session
runScenario1 sess0 = do
  putStrLn "=== Scenario 1: Direct [4,8] x [8,6] -> [4,6] Resident Weight Reuse ==="
  let (sess1, rw) = bindWeight sess0 F32 KeepStrided directWeight486
  (sess2, prog) <- requireRight "s1 prepare"
    (prepareProjection sess1 "s1_direct_4x8x6" TargetCpuNative StrictOrder f32Precision [<4, 8] RowMajor F32 rw)
  -- Re-preparing with the identical ProgramKey must hit the compile cache.
  (sess3, progHit) <- requireRight "s1 prepare cache hit"
    (prepareProjection sess2 "s1_direct_4x8x6_hit" TargetCpuNative StrictOrder f32Precision [<4, 8] RowMajor F32 rw)
  (sess4, rec1) <- requireRight "s1 call1" (runPrepared sess3 prog directInput1)
  (sess5, rec2) <- requireRight "s1 call2" (runPrepared sess4 prog directInput2)

  let err1 = maxAbsErr rec1.output (\i, j =>
        closedFormDot 8 (cast (finToNat i + 1) * 0.25) 0.125 (cast (finToNat j + 1) * 0.5) 0.0625)
      err2 = maxAbsErr rec2.output (\i, j =>
        closedFormDot 8 (cast (finToNat i + 2) * 0.5) 0.125 (cast (finToNat j + 1) * 0.5) 0.0625)
      chk1 = viewChecksum rec1.output
      chk2 = viewChecksum rec2.output

  putStrLn ("  bind:    backingId=" ++ show rw.view.backingId ++
            " allocs=" ++ show rw.bindAllocCount ++
            " uploadedBytes=" ++ show rw.uploadedBytes)
  putStrLn ("  prepare: firstCompiles=" ++ show prog.compiledOnPrep ++
            " cacheHitCompiles=" ++ show progHit.compiledOnPrep)
  putStrLn ("  call-1:  " ++ formatCallStats rec1.stats ++
            " checksum=" ++ show chk1 ++ " maxErr=" ++ show err1)
  putStrLn ("  call-2:  " ++ formatCallStats rec2.stats ++
            " checksum=" ++ show chk2 ++ " maxErr=" ++ show err2)

  requireCheck "s1 bind once" (rw.bindAllocCount == 1 && rw.uploadedBytes == 192)
  requireCheck "s1 compile once + cache hit" (prog.compiledOnPrep == 1 && progHit.compiledOnPrep == 0)
  requireCheck "s1 call-1 zero weight upload/compile"
    (rec1.stats.callIndex == 1 && rec1.stats.weightAllocations == 0 &&
     rec1.stats.compilations == 0 && rec1.stats.weightBytesTransferred == 0 &&
     rec1.stats.weightBackingId == rw.view.backingId)
  requireCheck "s1 call-2 zero weight upload/compile"
    (rec2.stats.callIndex == 2 && rec2.stats.weightAllocations == 0 &&
     rec2.stats.compilations == 0 && rec2.stats.weightBytesTransferred == 0 &&
     rec2.stats.weightBackingId == rw.view.backingId)
  requireCheck "s1 exact math & distinct inputs" (err1 == 0.0 && err2 == 0.0 && chk1 /= chk2)
  putStrLn "  PASS Scenario 1"
  pure sess5

runScenario2 : Session -> IO Session
runScenario2 sess0 = do
  putStrLn "=== Scenario 2: Transposed [6,8] Checkpoint View (X x W^T) + Tied Reverse (P x W) ==="
  let (sess1, rwCkpt) = bindWeight sess0 F32 KeepStrided ckptWeight68
      rwCkptT = transposeResident rwCkpt
  (sess2, progFwd) <- requireRight "s2 prepare fwd"
    (prepareProjection sess1 "s2_tied_fwd" TargetCpuNative StrictOrder f32Precision [<4, 8] RowMajor F32 rwCkptT)
  (sess3, progRev) <- requireRight "s2 prepare rev"
    (prepareProjection sess2 "s2_tied_rev" TargetCpuNative StrictOrder f32Precision [<4, 6] RowMajor F32 rwCkpt)
  (sess4, recFwd) <- requireRight "s2 run fwd" (runPrepared sess3 progFwd tiedInputX)
  (sess5, recRev) <- requireRight "s2 run rev" (runPrepared sess4 progRev tiedInputP)

  -- Also verify pure `projectTiedPair` and comparison against materialized `Array.Core.transpose`.
  (pairFwd, pairRev) <- requireRight "s2 projectTiedPair"
    (projectTiedPair StrictOrder f32Precision tiedInputX tiedInputP rwCkpt.view)
  let matTView = rowMajorView 999 F32 CallerInput (transpose ckptWeight68)
  refFwd <- requireRight "s2 materialized transpose ref"
    (project StrictOrder f32Precision tiedInputX matTView)

  let errFwdVsMat  = maxAbsErr recFwd.output (\i, j => at2D refFwd i j)
      errFwdVsPair = maxAbsErr recFwd.output (\i, j => at2D pairFwd i j)
      errRevVsPair = maxAbsErr recRev.output (\i, j => at2D pairRev i j)
      errFwdClosed = maxAbsErr recFwd.output (\i, j =>
        closedFormDot 8 (cast (finToNat i + 1) * 0.25) 0.125 (cast (finToNat j + 1) * 0.5) 0.0625)

  putStrLn ("  checkpoint W [6,8]:  backingId=" ++ show rwCkpt.view.backingId ++
            " orient=" ++ show rwCkpt.view.orientation ++
            " strides=(" ++ show rwCkpt.view.rowStride ++ "," ++ show rwCkpt.view.colStride ++ ")" ++
            " uploadedBytes=" ++ show rwCkpt.uploadedBytes)
  putStrLn ("  transposed W^T [8,6]: backingId=" ++ show rwCkptT.view.backingId ++
            " orient=" ++ show rwCkptT.view.orientation ++
            " strides=(" ++ show rwCkptT.view.rowStride ++ "," ++ show rwCkptT.view.colStride ++ ")" ++
            " uploadedBytes=" ++ show rwCkptT.uploadedBytes)
  putStrLn ("  fwd (X x W^T): " ++ formatCallStats recFwd.stats ++
            " checksum=" ++ show (viewChecksum recFwd.output))
  putStrLn ("  rev (P x W):   " ++ formatCallStats recRev.stats ++
            " checksum=" ++ show (viewChecksum recRev.output))

  requireCheck "s2 identical backingId & zero copy"
    (rwCkptT.view.backingId == rwCkpt.view.backingId &&
     rwCkptT.uploadedBytes == 0 && rwCkptT.bindAllocCount == 0 &&
     recFwd.stats.weightBackingId == recRev.stats.weightBackingId &&
     recFwd.stats.weightBytesTransferred == 0 && recRev.stats.weightBytesTransferred == 0)
  requireCheck "s2 exact match vs materialized transpose & tied pair"
    (errFwdVsMat == 0.0 && errFwdVsPair == 0.0 && errRevVsPair == 0.0 && errFwdClosed == 0.0)
  putStrLn "  PASS Scenario 2"
  pure sess5

runScenario3 : Session -> IO Session
runScenario3 sess0 = do
  putStrLn "=== Scenario 3: Non-Gemma Prime [13,37]x[37,19] + Odd Tail [7,11]x[11,5] ==="
  let (sess1, rw13) = bindWeight sess0 F32 KeepStrided (primeRhs 37 19)
      (sess2, rw7)  = bindWeight sess1 F32 KeepStrided (primeRhs 11 5)
      lhs13 = primeLhs 301 13 37
      lhs7  = primeLhs 302 7 11

  (sess3, prog13) <- requireRight "s3 prepare 13x37x19"
    (prepareProjection sess2 "s3_prime_13x37x19" TargetCpuNative relaxedMma f32Precision [<13, 37] RowMajor F32 rw13)
  (sess4, prog7) <- requireRight "s3 prepare 7x11x5"
    (prepareProjection sess3 "s3_odd_7x11x5" TargetCpuNative StrictOrder f32Precision [<7, 11] RowMajor F32 rw7)
  (sess5, rec13) <- requireRight "s3 run 13x37x19" (runPrepared sess4 prog13 lhs13)
  (sess6, rec7)  <- requireRight "s3 run 7x11x5"  (runPrepared sess5 prog7 lhs7)

  let err13 = maxAbsErr rec13.output (\i, j =>
        closedFormDot 37 (cast (finToNat i + 1) * 0.25) 0.125 (cast (finToNat j + 1) * 0.5) 0.0625)
      err7  = maxAbsErr rec7.output (\i, j =>
        closedFormDot 11 (cast (finToNat i + 1) * 0.25) 0.125 (cast (finToNat j + 1) * 0.5) 0.0625)

  putStrLn ("  [13,37]x[37,19]: " ++ formatCallStats rec13.stats ++
            " checksum=" ++ show (viewChecksum rec13.output) ++ " maxErr=" ++ show err13)
  putStrLn ("  [7,11]x[11,5]:   " ++ formatCallStats rec7.stats ++
            " checksum=" ++ show (viewChecksum rec7.output) ++ " maxErr=" ++ show err7)

  requireCheck "s3 prime 13x37x19 exact" (err13 == 0.0 && rowsOf rec13.output == 13 && colsOf rec13.output == 19)
  requireCheck "s3 odd 7x11x5 exact" (err7 == 0.0 && rowsOf rec7.output == 7 && colsOf rec7.output == 5)
  putStrLn "  PASS Scenario 3"
  pure sess6

runScenario4 : IO ()
runScenario4 = do
  putStrLn "=== Scenario 4: Generic Row Reduction [17,53] (sum, max, online-lse) StrictOrder vs ReassocOnly ==="
  sumStrict <- requireRight "s4 sum strict" (rowReduce StrictOrder ReduceSum 0.0 reduceInput1753)
  sumReass  <- requireRight "s4 sum reassoc" (rowReduce ReassocOnly ReduceSum 0.0 reduceInput1753)
  maxStrict <- requireRight "s4 max strict" (rowReduce StrictOrder ReduceMax (reduceIdentity ReduceMax) reduceInput1753)
  maxReass  <- requireRight "s4 max reassoc" (rowReduce ReassocOnly ReduceMax (reduceIdentity ReduceMax) reduceInput1753)
  lseStrict <- requireRight "s4 lse strict" (rowReduce StrictOrder ReduceOnlineLse (reduceIdentity ReduceOnlineLse) reduceInput1753)
  lseReass  <- requireRight "s4 lse reassoc" (rowReduce ReassocOnly ReduceOnlineLse (reduceIdentity ReduceOnlineLse) reduceInput1753)

  let sumRef : Fin 17 -> Fin 1 -> Double
      sumRef i _ = 53.0 * (1000.0 + cast (finToNat i) * 0.5) + 0.25 * cast ((53 * 52) `div` 2)
      maxRef : Fin 17 -> Fin 1 -> Double
      maxRef i _ = 1000.0 + cast (finToNat i) * 0.5 + 0.25 * 52.0
      lseRef : Fin 17 -> Fin 1 -> Double
      lseRef i _ = refArithLse 53 (1000.0 + cast (finToNat i) * 0.5) 0.25

      errSumS = maxAbsErr sumStrict sumRef
      errSumR = maxAbsErr sumReass  sumRef
      errMaxS = maxAbsErr maxStrict maxRef
      errMaxR = maxAbsErr maxReass  maxRef
      errLseS = maxAbsErr lseStrict lseRef
      errLseR = maxAbsErr lseReass  lseRef

      planStrict = planRowReduce "s4_lse_strict" TargetCpuNative StrictOrder f32Precision ReduceOnlineLse (reduceIdentity ReduceOnlineLse) reduceInput1753
      planReass  = planRowReduce "s4_lse_reassoc" TargetCpuNative ReassocOnly f32Precision ReduceOnlineLse (reduceIdentity ReduceOnlineLse) reduceInput1753

  putStrLn ("  sum [17,53]:        strictErr=" ++ show errSumS ++ " reassocErr=" ++ show errSumR ++
            " row0=" ++ show (at2D sumStrict FZ FZ))
  putStrLn ("  max [17,53]:        strictErr=" ++ show errMaxS ++ " reassocErr=" ++ show errMaxR ++
            " row0=" ++ show (at2D maxStrict FZ FZ))
  putStrLn ("  online-lse [17,53]: strictErr=" ++ show errLseS ++ " reassocErr=" ++ show errLseR ++
            " row0=" ++ show (at2D lseStrict FZ FZ))
  putStrLn ("  contract flags:     strict.allowsReassoc=" ++ show (allowsReductionReassoc planStrict.arithPolicy) ++
            " reassoc.allowsReassoc=" ++ show (allowsReductionReassoc planReass.arithPolicy))

  requireCheck "s4 sum exact" (errSumS == 0.0 && errSumR == 0.0)
  requireCheck "s4 max exact" (errMaxS == 0.0 && errMaxR == 0.0)
  requireCheck "s4 online-lse stable & accurate" (errLseS < 1.0e-11 && errLseR < 1.0e-11)
  requireCheck "s4 policy contract preserved"
    (not (allowsReductionReassoc planStrict.arithPolicy) && allowsReductionReassoc planReass.arithPolicy)
  putStrLn "  PASS Scenario 4"

runScenario5 : Session -> IO Session
runScenario5 sess0 = do
  putStrLn "=== Scenario 5: Edge Cases (K=0 non-zero seed 3.5 & M=0 eager input effect) ==="
  -- 5a: K = 0 with seed = 3.5 must initialize every nonempty [4,6] output position to 3.5.
  let xK0 : MatrixView 4 0 Double = fillView 501 [<4, 0] F32 CallerInput 0.0
      (sess1, rwK0) = bindWeight sess0 F32 KeepStrided (fill [<0, 6] 0.0)
  (sess2, progK0) <- requireRight "s5 prepare k=0"
    (prepareProjection sess1 "s5_k0_4x0x6" TargetCpuNative StrictOrder f32Precision [<4, 0] RowMajor F32 rwK0)
  (sess3, recK0) <- requireRight "s5 run k=0" (runPreparedWithSeed sess2 progK0 3.5 xK0)
  let errK0 = maxAbsErr recK0.output (\_, _ => 3.5)

  -- Also verify K = 0 for all three row reductions returns seed 3.5 for every row.
  rSum0 <- requireRight "s5 rowReduce sum k=0" (rowReduce StrictOrder ReduceSum 3.5 xK0)
  rMax0 <- requireRight "s5 rowReduce max k=0" (rowReduce StrictOrder ReduceMax 3.5 xK0)
  rLse0 <- requireRight "s5 rowReduce lse k=0" (rowReduce StrictOrder ReduceOnlineLse 3.5 xK0)
  let errRowK0 =
        maxAbsErr rSum0 (\_, _ => 3.5) +
        maxAbsErr rMax0 (\_, _ => 3.5) +
        maxAbsErr rLse0 (\_, _ => 3.5)

  -- 5b: M = 0 must execute eager input effect before returning empty [0,6] output.
  effectRan <- newIORef False
  let produceEmptyInput : IO (MatrixView 0 8 Double)
      produceEmptyInput = do
        writeIORef effectRan True
        pure (fillView 502 [<0, 8] F32 CallerInput 0.0)
  let (sess4, rwM0) = bindWeight sess3 F32 KeepStrided directWeight486
  (sess5, progM0) <- requireRight "s5 prepare m=0"
    (prepareProjection sess4 "s5_m0_0x8x6" TargetCpuNative StrictOrder f32Precision [<0, 8] RowMajor F32 rwM0)
  xM0 <- produceEmptyInput
  (sess6, recM0) <- requireRight "s5 run m=0" (runPrepared sess5 progM0 xM0)
  ranFlag <- readIORef effectRan

  putStrLn ("  K=0 [4,0]x[0,6] seed=3.5: outShape=[" ++ show (rowsOf recK0.output) ++ "," ++
            show (colsOf recK0.output) ++ "] checksum=" ++ show (viewChecksum recK0.output) ++
            " maxErr=" ++ show errK0 ++ " rowReduceK0Err=" ++ show errRowK0)
  putStrLn ("  M=0 [0,8]x[8,6] eager:    inputEffectRan=" ++ show ranFlag ++
            " outShape=[" ++ show (rowsOf recM0.output) ++ "," ++
            show (colsOf recM0.output) ++ "] backingLen=" ++ show (backingLength recM0.output) ++
            " allocs=" ++ show recM0.stats.allocations)

  requireCheck "s5 K=0 fills all 24 outputs with 3.5"
    (rowsOf recK0.output == 4 && colsOf recK0.output == 6 &&
     viewChecksum recK0.output == 84.0 && errK0 == 0.0 && errRowK0 == 0.0)
  requireCheck "s5 M=0 eager input effect ran & empty output"
    (ranFlag && rowsOf recM0.output == 0 && colsOf recM0.output == 6 &&
     backingLength recM0.output == 0)
  putStrLn "  PASS Scenario 5"
  pure sess6

checkRefusalReason : String -> RefusalReason -> Either Refusal a -> IO ()
checkRefusalReason label expected (Left r) = do
  putStrLn ("  " ++ label ++ ": " ++ formatRefusal r)
  requireCheck (label ++ " reason") (r.why == expected)
checkRefusalReason label expected (Right _) = do
  putStrLn ("FAIL: expected refusal " ++ show expected ++ " for " ++ label ++ ", got Right")
  exitFailure

runScenario6 : Session -> IO ()
runScenario6 sess0 = do
  putStrLn "=== Scenario 6: Honest 4-Field Refusals (Unlinked GPU/TPU, Bounds, Arith Contract) ==="
  let (sess1, rw) = bindWeight sess0 F32 KeepStrided directWeight486

  -- Probe every unlinked non-CPU target: MUST refuse with MissingDriver (never silent CPU!).
  (sess2, pMetal) <- requireRight "s6 prepare metal"
    (prepareProjection sess1 "s6_probe_metal" TargetMetalApple StrictOrder f32Precision [<4, 8] RowMajor F32 rw)
  checkRefusalReason "metal unlinked" MissingDriver (runPrepared sess2 pMetal directInput1)

  (sess3, pSm86) <- requireRight "s6 prepare sm_86"
    (prepareProjection sess2 "s6_probe_sm86" TargetNvidiaSm86 StrictOrder f32Precision [<4, 8] RowMajor F32 rw)
  checkRefusalReason "sm_86 unlinked" MissingDriver (runPrepared sess3 pSm86 directInput1)

  (sess4, pTpu) <- requireRight "s6 prepare tpu"
    (prepareProjection sess3 "s6_probe_tpu" TargetTpuStableHlo StrictOrder f32Precision [<4, 8] RowMajor F32 rw)
  checkRefusalReason "tpu unlinked" MissingDriver (runPrepared sess4 pTpu directInput1)

  -- Out-of-bounds strided view refuses at the boundary with InvalidBounds.
  let smallVec : Vector 4 Double = fill [<4] 1.0
  checkRefusalReason "strided OOB" InvalidBounds
    (stridedView 701 [<4, 4] 0 4 1 RowMajor F32 CallerInput KeepStrided smallVec)

  -- Non-floating precision contract on Double projection refuses with UnsupportedArithContract.
  checkRefusalReason "integer precision on Double" UnsupportedArithContract
    (project StrictOrder (uniformPrecision I32) directInput1 rw.view)

  putStrLn "  PASS Scenario 6"

------------------------------------------------------------------------------
-- Entrypoint
------------------------------------------------------------------------------

runForTarget : DeviceTarget -> IO ()
runForTarget TargetCpuNative = do
  putStrLn "resident_projection target=cpu (pure Idris reference)"
  s1 <- runScenario1 initSession
  s2 <- runScenario2 s1
  s3 <- runScenario3 s2
  runScenario4
  s5 <- runScenario5 s3
  runScenario6 s5
  putStrLn "ALL 6 SCENARIOS PASSED."
runForTarget nonCpu = do
  let (s1, rw) = bindWeight initSession F32 KeepStrided directWeight486
  (s2, prog) <- requireRight "prepare non-cpu target"
    (prepareProjection s1 "resident_proj_target_probe" nonCpu StrictOrder f32Precision [<4, 8] RowMajor F32 rw)
  case runPrepared s2 prog directInput1 of
    Left refusal => do
      putStrLn (formatRefusal refusal)
      exitFailure
    Right (_, receipt) => do
      putStrLn ("EXECUTED on " ++ show receipt.stats.executedDevice ++ ": " ++ formatCallStats receipt.stats)

main : IO ()
main = do
  args <- getArgs
  let cliArgs = case args of
        []       => []
        (_ :: t) => t
  case parseArgsLoop cliArgs defaultCli of
    Left refusal => do
      putStrLn (formatRefusal refusal)
      exitFailure
    Right opts =>
      case opts.mode of
        ModeHelp => putStr usageText
        ModePlan PlanTsv =>
          putStr (renderPlansTsv (buildPlanBundle opts.target))
        ModePlan PlanJson =>
          putStr (renderPlansJson (buildPlanBundle opts.target))
        ModeExecute =>
          runForTarget opts.target
