-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- Shape-indexed Matrix Multiply + Bias + ReLU/GeLU Epilogue in pure Idris 2.
module Main

import Prelude
import Array
import Data.Nat
import Data.Fin
import Data.Fin.Properties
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

relu : Double -> Double
relu x = if x > 0.0 then x else 0.0

fastGelu : Double -> Double
fastGelu x = x / (1.0 + exp (-1.702 * x))

dotMK : (m, n, k : Nat) -> Vector (m * k) Double -> Vector (k * n) Double ->
        (r : Nat) -> (0 _ : LT r m) -> (c : Nat) -> (0 _ : LT c n) ->
        (p, left : Nat) -> (0 _ : p + left = k) -> Double -> Double
dotMK m n k a b r rLt c cLt p Z _ acc = acc
dotMK m n k a b r rLt c cLt p (S left) prf acc =
  let 0 next = trans (plusSuccRightSucc p left) prf
      0 pLt = replace {p = LTE (S p)} next (lteAddRight (S p))
      av = index1 a (natToFinLT (r * k + p) {prf = rowColBound r m p k rLt pLt})
      bv = index1 b (natToFinLT (p * n + c) {prf = rowColBound p k c n pLt cLt})
  in dotMK m n k a b r rLt c cLt (S p) left next (acc + av * bv)

||| Fused shape-indexed GEMM + Bias + activation epilogue (no intermediate C matrix).
export
gemmBiasAct : (m, n, k : Nat) -> (Double -> Double) ->
              Matrix m k Double -> Matrix k n Double -> Vector n Double -> Matrix m n Double
gemmBiasAct m n k act a b bias =
  let aFlat = reshape [<m * k] @{flatCount m k} a
      bFlat = reshape [<k * n] @{flatCount k n} b
  in tabulate [<m, n] (\[<i, j] =>
       let d = dotMK m n k aFlat bFlat (finToNat i) (elemSmallerThanBound i)
                     (finToNat j) (elemSmallerThanBound j) 0 k Refl 0.0
       in act (d + index1 bias j))

clockNs : Clock Monotonic -> Int
clockNs clk = cast (seconds clk) * 1000000000 + cast (nanoseconds clk)

main : IO ()
main = do
  let a : Matrix 64 64 Double
      a = tabulate [<64, 64] (\[<i, j] => cast ((cast {to = Int} (finToNat i) * 5 + cast (finToNat j)) `mod` 11 - 5) * 0.1)
      b : Matrix 64 64 Double
      b = tabulate [<64, 64] (\[<i, j] => cast ((cast {to = Int} (finToNat i) * 3 + cast (finToNat j) * 7) `mod` 9 - 4) * 0.1)
      bias : Vector 64 Double
      bias = tabulate [<64] (\[<j] => cast ((cast {to = Int} (finToNat j) * 3) `mod` 7 - 3) * 0.05)
  t0 <- clockTime Monotonic
  let cRelu = gemmBiasAct 64 64 64 relu a b bias
      cGelu = gemmBiasAct 64 64 64 fastGelu a b bias
      sRelu = sum cRelu
      sGelu = sum cGelu
  t1 <- clockTime Monotonic
  let us = cast {to = Double} (clockNs t1 - clockNs t0) / 1000.0
      nonNeg = foldl (\ok, v => ok && v >= 0.0) True cRelu
  putStrLn ("gemm_epilogue_cpu_64x64 us=" ++ show us ++ " relu_nonneg=" ++ show nonNeg ++
            " sum_relu=" ++ show sRelu ++ " sum_gelu=" ++ show sGelu)
