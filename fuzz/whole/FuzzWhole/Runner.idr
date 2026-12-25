-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| One checked request feeds both optimization modes. Only program output can
||| disagree with the model. A broken tool is never a killed mutant.
module FuzzWhole.Runner

import Data.List
import Data.String
import System
import System.File
import Test.Search.Oracle

%default covering

required : String -> IO String
required key = do
  Just value <- getEnv key | Nothing => die ("missing " ++ key)
  if value == "" then die ("empty " ++ key) else pure value

readResult : String -> IO String
readResult file = do
  Right s <- readFile file | Left e => die (file ++ ": " ++ show e)
  pure s

store : String -> String -> IO ()
store file contents = do
  Right () <- writeFile file contents | Left e => die (file ++ ": " ++ show e)
  pure ()

data Optimization = Optimized | Reference
data Expectation = Original | Mutated String

compareBoth : Expectation -> String -> String -> String -> List String -> Either String ()
compareBoth expected model src input packages = unsafePerformIO $ do
  compiler <- required "IDRIS_LLVM_COMPILER"
  pre <- required "IDRIS_LLVM_PREFIX"
  clock <- required "IDRIS_LLVM_TIMEOUT"
  root <- required "TMPDIR"
  let stem = root ++ "/whole."
  (path, 0) <- System.Escaped.run [clock, "15", "mktemp", "-d", stem ++ "XXXXXXXX"]
    | _ => die "cannot create whole-program scratch"
  [dir] <- pure (lines path) | _ => die "invalid scratch path"
  let suffix = drop (length (unpack stem)) (unpack dir)
  True <- pure (isPrefixOf "/" root && isPrefixOf stem dir && length suffix == 8 && all isAlphaNum suffix)
    | False => die "unexpected scratch path"
  let file = dir ++ "/Main.idr"
      request = dir ++ "/prog.uir"
      compile : String -> List String -> IO ()
      compile = \stage, argv => do
        let log = dir ++ "/" ++ stage ++ ".log"
        0 <- system (escapeCmd (clock :: "90" :: compiler :: argv) ++ " >" ++ escapeArg log ++ " 2>&1")
          | rc => die (log ++ " exit " ++ show rc ++ "\n" ++ !(readResult log))
        pure ()
      runMode : Optimization -> IO String
      runMode = \mode => do
        let (name, flags) = case mode of
              Optimized => ("opt", the (List String) [])
              Reference => ("reference", ["--no-opt"])
            exe = dir ++ "/" ++ name
        compile name (["--checked", "--tool-processes=1"] ++ flags ++ ["-o", exe, request])
        rc <- system (escapeCmd [clock, "15", exe] ++ " <" ++ escapeArg (dir ++ "/stdin")
                      ++ " >" ++ escapeArg (exe ++ ".out") ++ " 2>" ++ escapeArg (exe ++ ".err"))
        err <- readResult (exe ++ ".err")
        case (rc, err) of
          (0, "") => readResult (exe ++ ".out")
          _ => die (exe ++ " exit " ++ show rc ++ "\n" ++ err)
  store file src
  store (dir ++ "/stdin") input
  compile "front" (["--prefix", pre, "--emit=request", "-o", request]
                   ++ concatMap (\p => ["-p", p]) packages ++ [file])
  opt <- runMode Optimized
  ref <- runMode Reference
  case agree exactShow (MkSides ("model", model) ("checked O3", opt) [("checked reference", ref)]) of
    Left d => case expected of
      Original => pure (Left (dir ++ ": " ++ show d))
      Mutated _ => die ("invalid mutation control in " ++ dir ++ ": " ++ show d)
    Right () => do
      0 <- System.Escaped.system ["rm", "-rf", "--", dir]
        | _ => die ("failed to retire " ++ dir)
      pure $ case expected of
        Original => Right ()
        Mutated bad => if model == bad then Right () else Left "changed model output"

export
verify3WayNative : String -> String -> String -> List String -> Either String ()
verify3WayNative = compareBoth Original

||| The unmodified model must already explain both native executions.
export
checkMutant : String -> String -> String -> String -> List String -> Either String ()
checkMutant good bad = compareBoth (Mutated bad) good
