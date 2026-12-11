-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- Low-latency batch=1 GEMV + Bias + GeLU/ReLU in pure shape-indexed linear Idris 2.
-- Mutates a linear LArray [<m] Double in place (0 heap allocations per call in
-- gemvInPlace / gemvRows / dotRow) and measures p50 / p99 / p99.9 us latency.
module Main

import Prelude
import Array
import Data.Nat
import Data.Fin
import Data.List
import Linear.Notation
import System.Clock

%default total

0 flatCount : (m, k : Nat) -> count [<m, k] = count [<m * k]
flatCount m k = trans (cong (* k) (multOneLeftNeutral m)) (sym (multOneLeftNeutral (m * k)))

0 multLteLeft : (a, b, k : Nat) -> LTE a b -> LTE (a * k) (b * k)
multLteLeft Z _ k _ = LTEZero
multLteLeft (S a) (S b) k (LTESucc p) = plusLteMonotoneLeft k (a * k) (b * k) (multLteLeft a b k p)

0 rowColBound : (r, m, c, k : Nat) -> LT r m -> LT c k -> LT (r * k + c) (m * k)
rowColBound r m c k rLt cLt =
  let 0 s1 = replace {p = \t => LTE t (r * k + k)} (sym (plusSuccRightSucc (r * k) c))
               (plusLteMonotoneLeft (r * k) (S c) k cLt)
      0 s2 = plusCommutative (r * k) k
      0 s3 = multLteLeft (S r) m k rLt
  in transitive (replace {p = LTE (S (r * k + c))} s2 s1) s3

export
relu : Double -> Double
relu x = if x > 0.0 then x else 0.0

export
fastGelu : Double -> Double
fastGelu x = x / (1.0 + exp (-1.702 * x))

dotRow : (m, k : Nat) -> Vector (m * k) Double -> Vector k Double ->
         (r : Nat) -> (0 _ : LT r m) -> (c, left : Nat) -> (0 _ : c + left = k) -> Double -> Double
dotRow m k w x r rLt c Z _ acc = acc
dotRow m k w x r rLt c (S left) prf acc =
  let 0 next = trans (plusSuccRightSucc c left) prf
      0 cLt = replace {p = LTE (S c)} next (lteAddRight (S c))
      0 idxLt = rowColBound r m c k rLt cLt
      wv = index1 w (natToFinLT (r * k + c) {prf = idxLt})
      xv = index1 x (natToFinLT c {prf = cLt})
  in dotRow m k w x r rLt (S c) left next (acc + wv * xv)

gemvRows : (m, k : Nat) -> Vector (m * k) Double -> Vector k Double -> Vector m Double ->
           (r, left : Nat) -> (0 _ : r + left = m) -> (1 _ : LArray [<m] Double) -> LArray [<m] Double
gemvRows m k w x bias r Z _ out = out
gemvRows m k w x bias r (S left) prf out =
  let 0 next = trans (plusSuccRightSucc r left) prf
      0 rLt = replace {p = LTE (S r)} next (lteAddRight (S r))
      fi = natToFinLT r {prf = rLt}
      dot = dotRow m k w x r rLt 0 k Refl 0.0
      val = fastGelu (dot + index1 bias fi)
  in gemvRows m k w x bias (S r) left next (LArray.write1 out fi val)

||| Batch=1 GEMV + Bias + GeLU written in place into a uniquely owned linear array (0 allocs/call).
export
gemvInPlace : (m, k : Nat) -> Vector (m * k) Double -> Vector k Double -> Vector m Double ->
              (1 _ : LArray [<m] Double) -> LArray [<m] Double
gemvInPlace m k w x bias out = gemvRows m k w x bias 0 m Refl out

repeatGemv : (m, k : Nat) -> Vector (m * k) Double -> Vector k Double -> Vector m Double ->
             Nat -> (1 _ : LArray [<m] Double) -> LArray [<m] Double
repeatGemv _ _ _ _ _ Z out = out
repeatGemv m k w x bias (S n) out = repeatGemv m k w x bias n (gemvInPlace m k w x bias out)

checksumL : (m : Nat) -> (i, left : Nat) -> (0 _ : i + left = m) ->
            Double -> (1 _ : LArray [<m] Double) -> Res Double (const (LArray [<m] Double))
checksumL m i Z _ acc out = acc # out
checksumL m i (S left) prf acc out =
  let 0 next = trans (plusSuccRightSucc i left) prf
      0 iLt = replace {p = LTE (S i)} next (lteAddRight (S i))
      (v # out1) = LArray.read1 out (natToFinLT i {prf = iLt})
  in checksumL m (S i) left next (acc + v) out1

discardFrozen : Double -> (1 _ : !* (Array [<m] Double)) -> !* Double
discardFrozen v (MkBang _) = MkBang v

finishCheck : (1 _ : Res Double (const (LArray [<m] Double))) -> !* Double
finishCheck (chk # outF) = discardFrozen chk (freeze outF)

runBatch : (m, k : Nat) -> Vector (m * k) Double -> Vector k Double -> Vector m Double -> Nat -> Double
runBatch m k w x bias reps =
  unrestricted (withArray [<m] 0.0 (\out0 =>
    finishCheck (checksumL m 0 m Refl 0.0 (repeatGemv m k w x bias reps out0))))

readFirst : (m, k : Nat) -> Vector (m * k) Double -> Vector k Double -> Vector m Double ->
            (0 _ : LT 0 m) -> Double
readFirst m k w x bias mPos =
  unrestricted (withArray [<m] 0.0 (\out0 =>
    finishCheck (LArray.read1 (gemvInPlace m k w x bias out0) (natToFinLT 0 {prf = mPos}))))

clockNs : Clock Monotonic -> Int
clockNs clk = cast (seconds clk) * 1000000000 + cast (nanoseconds clk)

insertInt : Int -> List Int -> List Int
insertInt x [] = [x]
insertInt x (y :: ys) = if x <= y then x :: y :: ys else y :: insertInt x ys

sortInts : List Int -> List Int
sortInts [] = []
sortInts (x :: xs) = insertInt x (sortInts xs)

atIdx : Nat -> List Int -> Int
atIdx _ [] = 0
atIdx Z (x :: _) = x
atIdx (S k) (_ :: xs) = atIdx k xs

collectSamples : (m, k : Nat) -> Vector (m * k) Double -> Vector k Double -> Vector m Double ->
                 Nat -> Nat -> List Int -> Double -> IO (Double, List Int)
collectSamples _ _ _ _ _ Z _ acc chk = pure (chk, acc)
collectSamples m k w x bias (S rem) batch acc _ = do
  t0 <- clockTime Monotonic
  let chk = runBatch m k w x bias batch
  t1 <- clockTime Monotonic
  let dt = (clockNs t1 - clockNs t0) `div` cast batch
  collectSamples m k w x bias rem batch (dt :: acc) chk

main : IO ()
main = do
  let wMat : Matrix 512 512 Double
      wMat = tabulate [<512, 512] (\[<i, j] =>
               let ii : Int = cast (finToNat i)
                   jj : Int = cast (finToNat j)
               in cast (((ii * 7 + jj * 13) `mod` 17) - 8) * 0.01)
      wFlat : Vector (512 * 512) Double
      wFlat = reshape [<512 * 512] @{flatCount 512 512} wMat
      xVec : Vector 512 Double
      xVec = tabulate [<512] (\[<j] => cast ((cast {to = Int} (finToNat j) * 5) `mod` 11 - 5) * 0.1)
      bias : Vector 512 Double
      bias = tabulate [<512] (\[<i] => cast ((cast {to = Int} (finToNat i) * 3) `mod` 7 - 3) * 0.05)
      warm = runBatch 512 512 wFlat xVec bias 10
  (chk, raw) <- collectSamples 512 512 wFlat xVec bias 100 10 [] warm
  let sorted = sortInts raw
      p50  = cast {to = Double} (atIdx 50 sorted) / 1000.0
      p99  = cast {to = Double} (atIdx 98 sorted) / 1000.0
      p999 = cast {to = Double} (atIdx 99 sorted) / 1000.0
      ref0 = fastGelu (dotRow 512 512 wFlat xVec 0 (LTESucc LTEZero) 0 512 Refl 0.0 + index1 bias FZ)
      got0 = readFirst 512 512 wFlat xVec bias (LTESucc LTEZero)
      err0 = abs (got0 - ref0)
  putStrLn ("gemv_lowlat_cpu_512x512 p50_us=" ++ show p50 ++ " p99_us=" ++ show p99 ++
            " p999_us=" ++ show p999 ++ " err0=" ++ show err0 ++ " checksum=" ++ show chk)
