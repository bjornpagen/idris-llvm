-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- Shape-indexed FlashAttention-style Tiled Scaled Dot-Product Attention in pure Idris 2.
-- Streams KV blocks online with (m_i, l_i, O_i) rescaling in a linear LArray [<d] Double
-- (zero N x N score matrix materialized!) and checks exact equivalence vs naive SDPA.
module Main

import Prelude
import Array
import Data.Nat
import Data.Fin
import Data.Fin.Properties
import Linear.Notation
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

dotQK : (n, d : Nat) -> Vector (n * d) Double -> Vector (n * d) Double ->
        (qi : Nat) -> (0 _ : LT qi n) -> (kj : Nat) -> (0 _ : LT kj n) ->
        (c, left : Nat) -> (0 _ : c + left = d) -> Double -> Double
dotQK n d q k qi qLt kj kLt c Z _ acc = acc
dotQK n d q k qi qLt kj kLt c (S left) prf acc =
  let 0 next = trans (plusSuccRightSucc c left) prf
      0 cLt = replace {p = LTE (S c)} next (lteAddRight (S c))
      qv = index1 q (natToFinLT (qi * d + c) {prf = rowColBound qi n c d qLt cLt})
      kv = index1 k (natToFinLT (kj * d + c) {prf = rowColBound kj n c d kLt cLt})
  in dotQK n d q k qi qLt kj kLt (S c) left next (acc + qv * kv)

rescaleAccV : (n, d : Nat) -> Vector (n * d) Double -> (kj : Nat) -> (0 _ : LT kj n) ->
              Double -> Double -> (c, left : Nat) -> (0 _ : c + left = d) ->
              (1 _ : LArray [<d] Double) -> LArray [<d] Double
rescaleAccV n d v kj kLt alpha p c Z _ out = out
rescaleAccV n d v kj kLt alpha p c (S left) prf out =
  let 0 next = trans (plusSuccRightSucc c left) prf
      0 cLt = replace {p = LTE (S c)} next (lteAddRight (S c))
      fi = natToFinLT c {prf = cLt}
      vv = index1 v (natToFinLT (kj * d + c) {prf = rowColBound kj n c d kLt cLt})
      (old # out1) = LArray.read1 out fi
      out2 = LArray.write1 out1 fi (alpha * old + p * vv)
  in rescaleAccV n d v kj kLt alpha p (S c) left next out2

scaleOut : (d : Nat) -> Double -> (c, left : Nat) -> (0 _ : c + left = d) ->
           (1 _ : LArray [<d] Double) -> LArray [<d] Double
scaleOut d invL c Z _ out = out
scaleOut d invL c (S left) prf out =
  let 0 next = trans (plusSuccRightSucc c left) prf
      0 cLt = replace {p = LTE (S c)} next (lteAddRight (S c))
      fi = natToFinLT c {prf = cLt}
      (old # out1) = LArray.read1 out fi
  in scaleOut d invL (S c) left next (LArray.write1 out1 fi (old * invL))

flashRowLoop : (n, d : Nat) -> Double ->
               Vector (n * d) Double -> Vector (n * d) Double -> Vector (n * d) Double ->
               (qi : Nat) -> (0 _ : LT qi n) -> (kj, left : Nat) -> (0 _ : kj + left = n) ->
               Double -> Double -> (1 _ : LArray [<d] Double) -> LArray [<d] Double
flashRowLoop n d scale q k v qi qLt kj Z _ mAcc lAcc out = scaleOut d (1.0 / lAcc) 0 d Refl out
flashRowLoop n d scale q k v qi qLt kj (S left) prf mAcc lAcc out =
  let 0 next = trans (plusSuccRightSucc kj left) prf
      0 kLt = replace {p = LTE (S kj)} next (lteAddRight (S kj))
      s = dotQK n d q k qi qLt kj kLt 0 d Refl 0.0 * scale
      mNew = if lAcc > 0.0 then (if s > mAcc then s else mAcc) else s
      alpha = if lAcc > 0.0 then exp (mAcc - mNew) else 0.0
      p = exp (s - mNew)
      lNew = alpha * lAcc + p
      out1 = rescaleAccV n d v kj kLt alpha p 0 d Refl out
  in flashRowLoop n d scale q k v qi qLt (S kj) left next mNew lNew out1

flashRow : (n, d : Nat) -> Double ->
           Vector (n * d) Double -> Vector (n * d) Double -> Vector (n * d) Double ->
           Fin n -> Vector d Double
flashRow n d scale q k v qi =
  unrestricted (withArray [<d] 0.0 (\acc0 =>
    freeze (flashRowLoop n d scale q k v (finToNat qi) (elemSmallerThanBound qi) 0 n Refl 0.0 0.0 acc0)))

packRows : (n, d : Nat) -> Vector n (Vector d Double) -> Matrix n d Double
packRows n d rows = tabulate [<n, d] (\[<i, c] => index1 (index1 rows i) c)

export
flashAttention : (n, d : Nat) -> Matrix n d Double -> Matrix n d Double -> Matrix n d Double -> Matrix n d Double
flashAttention n d q k v =
  let qf = reshape [<n * d] @{flatCount n d} q
      kf = reshape [<n * d] @{flatCount n d} k
      vf = reshape [<n * d] @{flatCount n d} v
      scale = 1.0 / sqrt (cast d)
  in packRows n d (tabulate [<n] (\[<i] => flashRow n d scale qf kf vf i))

-- Naive 2-pass reference oracle (top-level staged helpers so no array is recomputed).
rowMaxLoop : (n : Nat) -> Vector (n * n) Double -> (r : Nat) -> (0 _ : LT r n) ->
             (c, left : Nat) -> (0 _ : c + left = n) -> Double -> Double
rowMaxLoop n s r rLt c Z _ best = best
rowMaxLoop n s r rLt c (S left) prf best =
  let 0 next = trans (plusSuccRightSucc c left) prf
      0 cLt = replace {p = LTE (S c)} next (lteAddRight (S c))
      x = index1 s (natToFinLT (r * n + c) {prf = rowColBound r n c n rLt cLt})
  in rowMaxLoop n s r rLt (S c) left next (if x > best then x else best)

rowExpSum : (n : Nat) -> Vector (n * n) Double -> Double -> (r : Nat) -> (0 _ : LT r n) ->
            (c, left : Nat) -> (0 _ : c + left = n) -> Double -> Double
rowExpSum n s m r rLt c Z _ acc = acc
rowExpSum n s m r rLt c (S left) prf acc =
  let 0 next = trans (plusSuccRightSucc c left) prf
      0 cLt = replace {p = LTE (S c)} next (lteAddRight (S c))
      x = index1 s (natToFinLT (r * n + c) {prf = rowColBound r n c n rLt cLt})
  in rowExpSum n s m r rLt (S c) left next (acc + exp (x - m))

rowOutVal : (n, d : Nat) -> Vector (n * n) Double -> Vector (n * d) Double ->
            Double -> Double -> (qi : Nat) -> (0 _ : LT qi n) -> (ci : Nat) -> (0 _ : LT ci d) ->
            (kj, left : Nat) -> (0 _ : kj + left = n) -> Double -> Double
rowOutVal n d s vf m invS qi qLt ci cLt kj Z _ acc = acc
rowOutVal n d s vf m invS qi qLt ci cLt kj (S left) prf acc =
  let 0 next = trans (plusSuccRightSucc kj left) prf
      0 kLt = replace {p = LTE (S kj)} next (lteAddRight (S kj))
      sc = index1 s (natToFinLT (qi * n + kj) {prf = rowColBound qi n kj n qLt kLt})
      vv = index1 vf (natToFinLT (kj * d + ci) {prf = rowColBound kj n ci d kLt cLt})
  in rowOutVal n d s vf m invS qi qLt ci cLt (S kj) left next (acc + exp (sc - m) * invS * vv)

naiveFromScores : (n, d : Nat) -> Vector (n * n) Double -> Vector (n * d) Double ->
                  Vector n (Double, Double) -> Matrix n d Double
naiveFromScores n d sf vf stats =
  tabulate [<n, d] (\[<i, c] =>
    let (m, invS) = index1 stats i
    in rowOutVal n d sf vf m invS (finToNat i) (elemSmallerThanBound i)
                 (finToNat c) (elemSmallerThanBound c) 0 n Refl 0.0)

naiveAttention : (n, d : Nat) -> Matrix n d Double -> Matrix n d Double -> Matrix n d Double -> Matrix n d Double
naiveAttention n d q k v =
  let qf = reshape [<n * d] @{flatCount n d} q
      kf = reshape [<n * d] @{flatCount n d} k
      vf = reshape [<n * d] @{flatCount n d} v
      scale = 1.0 / sqrt (cast d)
      scMat = tabulate [<n, n] (\[<i, j] =>
                dotQK n d qf kf (finToNat i) (elemSmallerThanBound i)
                      (finToNat j) (elemSmallerThanBound j) 0 d Refl 0.0 * scale)
      sf = reshape [<n * n] @{flatCount n n} scMat
      stats = tabulate [<n] (\[<i] =>
                let m = rowMaxLoop n sf (finToNat i) (elemSmallerThanBound i) 0 n Refl (-1.0e30)
                    s = rowExpSum n sf m (finToNat i) (elemSmallerThanBound i) 0 n Refl 0.0
                in (m, 1.0 / s))
  in naiveFromScores n d sf vf stats

clockNs : Clock Monotonic -> Int
clockNs clk = cast (seconds clk) * 1000000000 + cast (nanoseconds clk)

runMain : Matrix 64 32 Double -> Matrix 64 32 Double -> Matrix 64 32 Double -> IO ()
runMain q k v = do
  t0 <- clockTime Monotonic
  let outFlash = flashAttention 64 32 q k v
      chk = sum outFlash
  t1 <- clockTime Monotonic
  let us = cast {to = Double} (clockNs t1 - clockNs t0) / 1000.0
      outRef = naiveAttention 64 32 q k v
      maxErr = foldl (\a, b => if b > a then b else a) 0.0 (zipWith (\x, y => abs (x - y)) outFlash outRef)
  putStrLn ("attention_tile_cpu_64x32 us=" ++ show us ++ " maxErr=" ++ show maxErr ++ " checksum=" ++ show chk)

main : IO ()
main = runMain
         (tabulate [<64, 32] (\[<i, c] => cast ((cast {to = Int} (finToNat i) * 5 + cast (finToNat c) * 3) `mod` 13 - 6) * 0.1))
         (tabulate [<64, 32] (\[<i, c] => cast ((cast {to = Int} (finToNat i) * 7 + cast (finToNat c) * 11) `mod` 11 - 5) * 0.1))
         (tabulate [<64, 32] (\[<i, c] => cast ((cast {to = Int} (finToNat i) * 3 + cast (finToNat c) * 5) `mod` 9 - 4) * 0.15))
