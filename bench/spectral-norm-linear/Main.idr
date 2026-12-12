-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- spectral-norm (the Benchmarks Game) in pure %default total code over typed
-- arrays (Array): ten rounds of the power method, each row accumulated
-- directly over index1 with erased bounds proofs (zero inner row allocations).

import Prelude
import Data.Bits
import Data.List
import Data.Nat
import Array

%default total

a : Int -> Int -> Double
a i j = 1.0 / cast ((((i + j) * (i + j + 1)) `shiftR` 1) + i + 1)

dotA : {n : Nat} -> Vector n Double -> Int -> (j, left : Nat) -> (0 _ : j + left = n) -> Double -> Double
dotA _ _ _ Z _ acc = acc
dotA v i j (S left) prf acc =
  let 0 next = trans (plusSuccRightSucc j left) prf
      vj = index1 v (natToFinLT j {prf = replace {p = LTE (S j)} next (lteAddRight (S j))})
  in dotA v i (S j) left next (acc + a i (cast j) * vj)

dotAt : {n : Nat} -> Vector n Double -> Int -> (j, left : Nat) -> (0 _ : j + left = n) -> Double -> Double
dotAt _ _ _ Z _ acc = acc
dotAt v i j (S left) prf acc =
  let 0 next = trans (plusSuccRightSucc j left) prf
      vj = index1 v (natToFinLT j {prf = replace {p = LTE (S j)} next (lteAddRight (S j))})
  in dotAt v i (S j) left next (acc + a (cast j) i * vj)

mulAv : (n : Nat) -> Vector n Double -> Vector n Double
mulAv n v = tabulate [<n] (\[<i] => dotA v (cast (finToNat i)) 0 n Refl 0.0)

mulAtv : (n : Nat) -> Vector n Double -> Vector n Double
mulAtv n v = tabulate [<n] (\[<i] => dotAt v (cast (finToNat i)) 0 n Refl 0.0)

mulAtAv : (n : Nat) -> Vector n Double -> Vector n Double
mulAtAv n v = mulAtv n (mulAv n v)

iter : (n : Nat) -> Nat -> Vector n Double -> Vector n Double -> (Vector n Double, Vector n Double)
iter _ Z u v = (u, v)
iter n (S k) u v = let v' = mulAtAv n u in iter n k (mulAtAv n v') v'

dotPair : {n : Nat} -> Vector n Double -> Vector n Double -> (i, left : Nat) -> (0 _ : i + left = n) -> Double -> Double -> Double
dotPair _ _ _ Z _ uv vv = sqrt (uv / vv)
dotPair u v i (S left) prf uv vv =
  let 0 next = trans (plusSuccRightSucc i left) prf
      idx = natToFinLT i {prf = replace {p = LTE (S i)} next (lteAddRight (S i))}
      ui = index1 u idx
      vi = index1 v idx
  in dotPair u v (S i) left next (uv + ui * vi) (vv + vi * vi)

run : Nat -> Double
run n =
  let (u, v) = iter n 10 (fill [<n] 1.0) (fill [<n] 0.0)
  in dotPair u v 0 n Refl 0.0 0.0

fixed : Nat -> Double -> String
fixed d x =
  let scale = cast {to = Int} (pow 10.0 (cast d))
      s = cast {to = Int} (x * cast scale + 0.5)
      frac = show (s `mod` scale)
  in show (s `div` scale) ++ "." ++ pack (replicate (minus d (length frac)) '0') ++ frac

covering
readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

covering
main : IO ()
main = do
  n <- readInt
  putStrLn (fixed 9 (run (cast n)))
