-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Array client with runtime inputs and no compiler dependencies.
module Main

import Array
import Array.Core
import Array.Device
import Data.Fin
import Data.List
import Data.Maybe
import Data.String
import System
import System.File

%default total

usage : String
usage = "resident_projection --check-source FILE MOD DECL [REQ] | --from-source FILE MOD DECL DIR "
     ++ joinBy "|" ("cpu" :: map show allGpuProfiles)
     ++ " static|dynamic product|relaxed-product|half|relaxed-half|bf16|transpose|gram|sum|parallel-sum|scaled|fanout|scale|windows|segments|scatter M K N [REQ]"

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

halfProduct : ArithPolicy -> (m, k, n : Nat) -> ArrayCall
halfProduct policy m k n = Multiply16 HalfBits policy 0.0
  (fillView 1 [<m,k] F16 CallerInput 0x3C00) (fillView 2 [<k,n] F16 ResidentReadOnly 0x3800)

operation : String -> (m, k, n : Nat) -> Either Refusal ArrayCall
operation "product" m k n = Right (Multiply StrictOrder 0.0 (signal m k) (weights k n))
operation "relaxed-product" m k n = Right (Multiply relaxedMma 0.0 (signal m k) (weights k n))
operation "half" m k n = Right (halfProduct StrictOrder m k n)
operation "relaxed-half" m k n = Right (halfProduct relaxedMma m k n)
operation "bf16" m k n = Right (Multiply16 BrainBits StrictOrder 0.0
  (fillView 1 [<m,k] BF16 CallerInput 0x3F80) (fillView 2 [<k,n] BF16 ResidentReadOnly 0x3F00))
operation "transpose" m k n = Right (Multiply StrictOrder 0.0 (signal m k) (transposeView (weights n k)))
operation "gram" m k _ = Right (Gram (signal m k))
operation "sum" m k _ = Right (RowSum StrictOrder 1.5 RawRows (signal m k))
operation "parallel-sum" m k _ = Right (RowSum ReassocOnly 1.5 RawRows (signal m k))
operation "scaled" m k _ = Right (RowSum StrictOrder 1.5 (ScaledRows 0.5) (signal m k))
operation "fanout" m k _ = Right (RowSum StrictOrder 1.5 (BothRows 0.5) (signal m k))
operation "windows" m (S k) _ = do
  let samples = tabulate [<m + k] (\[<i] => sample (finToNat i))
  view <- stridedView 1 [<m,S k] 0 1 1 RowMajor F32 CallerInput KeepStrided samples
  Right (RowSum StrictOrder 0.0 (ScaledRows (1.0 / cast (S k))) view)
operation "segments" m k Z =
  Right (WeightedRows 1.5 (Array.fromList []) (replicate m []))
operation "segments" m k (S n) =
  let samples = tabulate [<S n] (\[<i] => sample (finToNat i))
      row : Nat -> List (Fin (S n), Double)
      row = \i => let len = mod i (S k) in
        map (\j => (restrict n (cast (i + div j 2)), sample j)) (take len [0..len])
  in Right (WeightedRows 1.5 samples (map row (take m [0..m])))
operation "scatter" m Z n = Right (weightedScatter m 1.5
  (tabulate [<n] (\[<i] => sample (finToNat i))) (Array.fromList []))
operation "scatter" (S m) count (S n) =
  let samples = tabulate [<S n] (\[<i] => sample (finToNat i))
      updates = tabulate [<count] (\[<j] => let i = finToNat j in
        (restrict m (cast (3 * i)), restrict n (cast (div i 2)), sample (i + 1)))
  in Right (weightedScatter (S m) 1.5 samples updates)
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

runCompile : String -> String -> String -> Maybe String -> List String -> IO ()
runCompile srcFile modName declName reqPath rest = case request rest of
  Left err => report err
  Right (dir, target, mode, call) => do
    Right order <- pure (defaultArrayOrder target call) | Left err => report err
    Right () <- compileArray (checkedSourceFor srcFile modName declName reqPath) dir target order mode call
      | Left err => report err
    pure ()

envReq : String -> IO (Maybe String)
envReq key = do
  val <- getEnv key
  pure (case val of Just s => if s == "" then Nothing else Just s; Nothing => Nothing)

export covering
main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  case args of
    ["--help"] => putStrLn usage
    ["--route", name] => case parseDeviceTarget name of
      Left err => report err
      Right TargetCpuNative => putStrLn "cpu"
      Right (TargetGpu (ProfMetal _)) => putStrLn "metal"
      Right (TargetGpu (ProfPtx _)) => putStrLn "ptx"
    ["--check-source", srcFile, modName, declName] => do
      Right summary <- describeCheckedSourceFile srcFile modName declName Nothing
        | Left err => die err
      putStrLn summary
    ["--check-source", srcFile, modName, declName, reqPath] => do
      Right summary <- describeCheckedSourceFile srcFile modName declName (Just reqPath)
        | Left err => die err
      putStrLn summary
    "--from-source" :: srcFile :: modName :: declName :: rest =>
      case rest of
        [dir, backend, mode, op, rows, inner, cols, reqPath] =>
          runCompile srcFile modName declName (Just reqPath) [dir, backend, mode, op, rows, inner, cols]
        _ => runCompile srcFile modName declName Nothing rest
    _ => do
      Just srcFile <- envReq "IDRIS_LLVM_KERNEL_SOURCE"
        | Nothing => report (refuse "missing IDRIS_LLVM_KERNEL_SOURCE; pass --from-source FILE MOD DECL")
      Just modName <- envReq "IDRIS_LLVM_KERNEL_MODULE"
        | Nothing => report (refuse "missing IDRIS_LLVM_KERNEL_MODULE; pass --from-source FILE MOD DECL")
      Just declName <- envReq "IDRIS_LLVM_KERNEL_DECL"
        | Nothing => report (refuse "missing IDRIS_LLVM_KERNEL_DECL; pass --from-source FILE MOD DECL")
      reqPath <- envReq "IDRIS_LLVM_KERNEL_REQUEST"
      runCompile srcFile modName declName reqPath args
