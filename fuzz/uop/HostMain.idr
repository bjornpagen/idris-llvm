-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone CLI entrypoint for the generative 45-op `UOp` IR fuzzer suite,
||| combining `Test.Search.Golden` pure property execution with the 4-way
||| native LLVM differential suite under one unified CLI, summary, and exit code.
module HostMain

import Data.List
import Data.String
import System
import System.File
import Test.Search.Golden
import FuzzUOp.Props
import FuzzUOp.Native

%default covering

finishMerged : SearchOptions -> Summary -> IO ()
finishMerged opts res = do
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
  pureSum   <- runPropertiesWith opts pureProperties
  nativeSum <- runNativeDifferential opts
  finishMerged opts (pureSum <+> nativeSum)
