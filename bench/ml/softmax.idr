-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- Shape-indexed 1-pass Online Numerically-Stable Softmax (Milakov-Gimelshein).
module Main

import Prelude
import Array
import Data.Nat
import Data.Fin
import Data.Fin.Properties
import System.Clock

%default total

0 flatCount : (m, n : Nat) -> count [<m, n] = count [<m * n]
flatCount m n = trans (cong (* n) (multOneLeftNeutral m)) (sym (multOneLeftNeutral (m * n)))

0 multLteLeft : (a, b, k : Nat) -> LTE a b -> LTE (a * k) (b * k)
multLteLeft Z _ k _ = LTEZero
multLteLeft (S a) (S b) k (LTESucc p) = plusLteMonotoneLeft k (a * k) (b * k) (multLteLeft a b k p)

0 rowColBound : (r, m, c, n : Nat) -> LT r m -> LT c n -> LT (r * n + c) (m * n)
rowColBound r m c n rLt cLt =
  let 0 s1 = replace {p = \t => LTE t (r * n + n)} (sym (plusSuccRightSucc (r * n) c))
               (plusLteMonotoneLeft (r * n) (S c) n cLt)
      0 s2 = plusCommutative (r * n) n
      0 s3 = multLteLeft (S r) m n rLt
  in transitive (replace {p = LTE (S (r * n + c))} s2 s1) s3

||| 1-pass online (max, sum_exp) accumulator over a single row.
onlineRowStats : (m, n : Nat) -> Vector (m * n) Double ->
                 (r : Nat) -> (0 _ : LT r m) -> (c, left : Nat) -> (0 _ : c + left = n) ->
                 Double -> Double -> (Double, Double)
onlineRowStats m n mat r rLt c Z _ maxV sumD = (maxV, sumD)
onlineRowStats m n mat r rLt c (S left) prf maxV sumD =
  let 0 next = trans (plusSuccRightSucc c left) prf
      0 cLt = replace {p = LTE (S c)} next (lteAddRight (S c))
      x = index1 mat (natToFinLT (r * n + c) {prf = rowColBound r m c n rLt cLt})
      mn = if sumD > 0.0 then (if x > maxV then x else maxV) else x
      d' = (if sumD > 0.0 then sumD * exp (maxV - mn) else 0.0) + exp (x - mn)
  in onlineRowStats m n mat r rLt (S c) left next mn d'

applySoftmax : (m, n : Nat) -> Vector (m * n) Double -> Vector m (Double, Double) -> Matrix m n Double
applySoftmax m n flat stats =
  tabulate [<m, n] (\[<i, j] =>
    let (gm, gd) = index1 stats i
        x = index1 flat (natToFinLT (finToNat i * n + finToNat j)
              {prf = rowColBound (finToNat i) m (finToNat j) n (elemSmallerThanBound i) (elemSmallerThanBound j)})
    in exp (x - gm) / gd)

export
softmax2D : (m, n : Nat) -> Matrix m n Double -> Matrix m n Double
softmax2D m n mat =
  let flat = reshape [<m * n] @{flatCount m n} mat
      stats = tabulate [<m] (\[<i] =>
                onlineRowStats m n flat (finToNat i) (elemSmallerThanBound i) 0 n Refl 0.0 0.0)
  in applySoftmax m n flat stats

clockNs : Clock Monotonic -> Int
clockNs clk = cast (seconds clk) * 1000000000 + cast (nanoseconds clk)

runMain : Matrix 64 256 Double -> IO ()
runMain logits = do
  t0 <- clockTime Monotonic
  let probs = softmax2D 64 256 logits
      totalSum = sum probs
  t1 <- clockTime Monotonic
  let us = cast {to = Double} (clockNs t1 - clockNs t0) / 1000.0
      rowErr = abs (totalSum - 64.0)
      validRange = foldl (\ok, v => ok && v >= 0.0 && v <= 1.0) True probs
  putStrLn ("softmax_cpu_64x256 us=" ++ show us ++ " valid_range=" ++ show validRange ++
            " sum_err=" ++ show rowErr ++ " total_sum=" ++ show totalSum)

main : IO ()
main = runMain (tabulate [<64, 256] (\[<i, j] =>
         1000.0 + cast ((cast {to = Int} (finToNat i) * 7 + cast (finToNat j) * 13) `mod` 23 - 11) * 0.25))
