-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone `Test.Search.Golden` entrypoint for the generative GPU &
||| cross-target differential fuzzer (`tests/fuzz-gpu`).
|||
||| Compiles `metal_oracle.mm` into an ephemeral `/tmp/gpu_fuzz_oracle_<pid>`,
||| runs a persistent live Apple Silicon Metal server across:
|||   1. `gpu-metal-tensor-diff`     (Live Metal vs exact FP64 CPU oracle)
|||   2. `gpu-decide-cpu-vs-metal`   (`UOp.Decide` 2D/3D CPU vs live Metal + single-point faults)
|||   3. `gpu-ptx-tpu-quant-swizzle` (`PTX sm_86/120a/100a` + `TPU v6e/v7` + MXFP4/FP8/Int8 + CuTe Swizzle)
||| and cleans up all temporary files before exiting.
module HostMain

import Data.List
import Data.Maybe
import Data.String
import MetalBridge
import PropCrossTarget
import PropDecideMetal
import PropTensorMetal
import System
import System.File
import Test.Search
import Test.Search.Golden

findOracleSource : IO (Maybe String)
findOracleSource = do
  a <- exists "metal_oracle.mm"
  if a
    then pure (Just "metal_oracle.mm")
    else do
      b <- exists "fuzz/gpu/metal_oracle.mm"
      if b
        then pure (Just "fuzz/gpu/metal_oracle.mm")
        else pure Nothing

compileOracleBin : String -> String -> IO Bool
compileOracleBin srcPath outBin = do
  let cmd = "clang++ -std=c++20 -O2 -Wall -Wextra -Werror -fobjc-arc "
            ++ "-framework Metal -framework Foundation "
            ++ srcPath ++ " -o " ++ outBin
  rc <- system cmd
  pure (rc == 0)

finishAndExit : SearchOptions -> Summary -> IO ()
finishAndExit opts res = do
  let nsucc  = length res.success
      nfail  = length res.failure
      ntotal = nsucc + nfail
  putStrLn (show nsucc ++ "/" ++ show ntotal ++ " tests successful")
  let failText = fastUnlines res.failure
  when (nfail > 0) $ do
    putStrLn "Failing tests:"
    putStr failText
  whenJust opts.failureFile $ \path => do
    Right _ <- writeFile path failText
      | Left err => die (show err)
    pure ()
  if nfail == 0 then exitSuccess else exitFailure

main : IO ()
main = do
  args <- getArgs
  Just opts <- parseSearchOptions args
    | Nothing => do putStrLn searchUsage; exitFailure
  envBin <- getEnv "METAL_ORACLE_BIN"
  (oracleBin, isTemp) <- case envBin of
    Just b  => pure (b, False)
    Nothing => do
      Just src <- findOracleSource
        | Nothing => die "fuzz-gpu: cannot locate metal_oracle.mm (run from repo root or fuzz/gpu)"
      pid <- getPID
      let tmpBin = "/tmp/gpu_fuzz_oracle_" ++ show pid
      ok <- compileOracleBin src tmpBin
      if ok then pure (tmpBin, True)
            else die "fuzz-gpu: failed compiling metal_oracle.mm"
  Right srv <- startMetalServer oracleBin
    | Left err => do
        when isTemp (ignore (removeFile oracleBin))
        die ("fuzz-gpu: " ++ err)
  let props : List NamedProperty
      props = [ metalTensorProperty srv
              , metalDecideProperty srv
              , crossTargetProperty
              ]
  summary <- runPropertiesWith opts props
  stats <- queryMetalStats srv
  putStrLn stats
  stopMetalServer srv
  when isTemp (ignore (removeFile oracleBin))
  finishAndExit opts summary
