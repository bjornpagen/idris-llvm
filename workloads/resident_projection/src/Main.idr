-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Array client with runtime inputs and no compiler dependencies.
module Main

import Array
import Array.Core
import Array.Device
import Data.Fin
import Data.String
import System
import System.File

%default total

usage : String
usage = "resident_projection DIR cpu|metal|sm_86|tpu static|dynamic product|half|bf16|transpose|gram|sum|scaled|fanout|scale M K N"

refuse : String -> Either Refusal a
refuse msg = Left (MkRefusal msg "resident_projection" UnsupportedShape usage)

extent : String -> Either Refusal Nat
extent s = case the (Maybe Nat) (parsePositive s) of
  Just n => if show n == s then Right n else refuse s
  Nothing => refuse s

binding : String -> Either Refusal RowBinding
binding "static" = Right StaticRows
binding "dynamic" = Right RuntimeRows
binding s = refuse s

-- Deterministic dyadic samples are exactly representable in binary32.
sample : Nat -> Double
sample i = (cast (mod i 23) - 11.0) / 8.0

signal : (m, k : Nat) -> MatrixView m k Double
signal m k = tabulateView 1 [<m,k] F32 CallerInput (\i,j => sample (finToNat i * k + finToNat j))

weights : (k, n : Nat) -> MatrixView k n Double
weights k n = tabulateView 2 [<k,n] F32 ResidentReadOnly (\i,j => sample (finToNat j * k + finToNat i + 3))

operation : String -> (m, k, n : Nat) -> Either Refusal ArrayCall
operation "product" m k n = Right (Multiply Singles StrictOrder 0.0 (signal m k) (weights k n))
operation "half" m k n = Right (Multiply HalfBits StrictOrder 0.0
  (fillView 1 [<m,k] F16 CallerInput 0x3C00) (fillView 2 [<k,n] F16 ResidentReadOnly 0x3800))
operation "bf16" m k n = Right (Multiply BrainBits StrictOrder 0.0
  (fillView 1 [<m,k] BF16 CallerInput 0x3F80) (fillView 2 [<k,n] BF16 ResidentReadOnly 0x3F00))
operation "transpose" m k n = Right (Multiply Singles StrictOrder 0.0 (signal m k) (transposeView (weights n k)))
operation "gram" m k _ = Right (Gram (signal m k))
operation "sum" m k _ = Right (RowSum 1.5 RawRows (signal m k))
operation "scaled" m k _ = Right (RowSum 1.5 (ScaledRows 0.5) (signal m k))
operation "fanout" m k _ = Right (RowSum 1.5 (BothRows 0.5) (signal m k))
operation "scale" m k _ = do
  let width = 2 * k + 1
      samples = tabulate [<m * width] (\[<i] => sample (finToNat i))
  view <- stridedView 1 [<m,k] 1 width 2 RowMajor F32 CallerInput KeepStrided samples
  Right (ScaleBy 0.5 view)
operation other _ _ _ = refuse other

request : List String -> Either Refusal (String, DeviceTarget, RowBinding, ArrayCall)
request [dir, backend, mode, op, rows, inner, cols] = do
  target <- parseDeviceTarget backend
  extentMode <- binding mode
  m <- extent rows
  k <- extent inner
  n <- extent cols
  call <- operation op m k n
  Right (dir, target, extentMode, call)
request _ = refuse "invalid arguments"

report : Refusal -> IO ()
report err = do
  _ <- fPutStrLn stderr (formatRefusal err)
  exitFailure

main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  case args of
    ["--help"] => putStrLn usage
    _ => case request args of
      Left err => report err
      Right (dir, target, mode, call) => do
        Right () <- compileArray dir target mode call | Left err => report err
        putStrLn (dir ++ "/plan.json")
