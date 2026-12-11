-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- Shape-indexed 1-Pass Welford Fused LayerNorm in pure Idris 2.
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

||| 1-pass Welford online (mean, m2) scan — avoids E[x^2] - E[x]^2 catastrophic cancellation.
welfordRow : (m, n : Nat) -> Vector (m * n) Double ->
             (r : Nat) -> (0 _ : LT r m) -> (c, left : Nat) -> (0 _ : c + left = n) ->
             Double -> Double -> Double -> (Double, Double)
welfordRow m n mat r rLt c Z _ mean m2 _ = (mean, m2)
welfordRow m n mat r rLt c (S left) prf mean m2 cnt =
  let 0 next = trans (plusSuccRightSucc c left) prf
      0 cLt = replace {p = LTE (S c)} next (lteAddRight (S c))
      x = index1 mat (natToFinLT (r * n + c) {prf = rowColBound r m c n rLt cLt})
      cnt' = cnt + 1.0
      delta = x - mean
      mean' = mean + delta / cnt'
      m2' = m2 + delta * (x - mean')
  in welfordRow m n mat r rLt (S c) left next mean' m2' cnt'

applyLayerNorm : (m, n : Nat) -> Vector (m * n) Double -> Vector m (Double, Double) ->
                 Vector n Double -> Vector n Double -> Matrix m n Double
applyLayerNorm m n flat stats gamma beta =
  tabulate [<m, n] (\[<i, j] =>
    let (mu, invStd) = index1 stats i
        x = index1 flat (natToFinLT (finToNat i * n + finToNat j)
              {prf = rowColBound (finToNat i) m (finToNat j) n (elemSmallerThanBound i) (elemSmallerThanBound j)})
    in (x - mu) * invStd * index1 gamma j + index1 beta j)

export
layerNorm2D : (m, n : Nat) -> Double -> Matrix m n Double ->
              Vector n Double -> Vector n Double -> Matrix m n Double
layerNorm2D m n eps mat gamma beta =
  let flat = reshape [<m * n] @{flatCount m n} mat
      nf : Double = cast n
      stats = tabulate [<m] (\[<i] =>
                let (mu, m2) = welfordRow m n flat (finToNat i) (elemSmallerThanBound i) 0 n Refl 0.0 0.0 0.0
                in (mu, 1.0 / sqrt (m2 / nf + eps)))
  in applyLayerNorm m n flat stats gamma beta

clockNs : Clock Monotonic -> Int
clockNs clk = cast (seconds clk) * 1000000000 + cast (nanoseconds clk)

runMain : Matrix 64 256 Double -> Vector 256 Double -> Vector 256 Double -> IO ()
runMain inp gamma beta = do
  t0 <- clockTime Monotonic
  let out = layerNorm2D 64 256 1.0e-5 inp gamma beta
      meanAll = sum out / 16384.0
      sqSum = foldl (\a, v => a + v * v) 0.0 out
      varAll = sqSum / 16384.0
  t1 <- clockTime Monotonic
  let us = cast {to = Double} (clockNs t1 - clockNs t0) / 1000.0
  putStrLn ("layernorm_cpu_64x256 us=" ++ show us ++ " mean=" ++ show meanAll ++ " var=" ++ show varAll)

main : IO ()
main = runMain
         (tabulate [<64, 256] (\[<i, j] =>
            1000000.0 + cast ((cast {to = Int} (finToNat i) * 5 + cast (finToNat j) * 11) `mod` 19 - 9) * 0.1))
         (fill [<256] 1.0)
         (fill [<256] 0.0)
