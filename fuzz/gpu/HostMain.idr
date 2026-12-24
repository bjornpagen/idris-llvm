-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Run the checked Metal tensor and Decide properties plus PTX contracts.
||| METAL_ORACLE_BIN is the explicit path of the pinned Metal test peer.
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
  Just oracleBin <- getEnv "METAL_ORACLE_BIN" | Nothing => die "Set METAL_ORACLE_BIN to the test peer"
  Right srv <- startMetalServer oracleBin | Left err => die ("fuzz-gpu: " ++ err)
  let props : List NamedProperty
      props = [ metalTensorProperty srv
              , metalDecideProperty srv
              , crossTargetProperty
              ]
  summary <- runPropertiesWith opts props
  stats <- queryMetalStats srv
  putStrLn stats
  stopped <- stopMetalServer srv
  unless (stopped && isPrefixOf "STATS device=" stats && not (null summary.success && null summary.failure))
    (die "GPU peer failure or empty test selection")
  finishAndExit opts summary
