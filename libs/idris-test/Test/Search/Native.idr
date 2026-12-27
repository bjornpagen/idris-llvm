-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| One request feeds every native comparison. Tool failures are never kills.
module Test.Search.Native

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

public export
data NativeInput = FromSource String String (List String)

public export
data Challenge = Original | ChangeModel String

export
compareNative : Challenge -> String -> NativeInput -> IO (Either String ())
compareNative expected model (FromSource src input packages) = do
  compiler <- required "IDRIS_LLVM_COMPILER"
  clock <- required "IDRIS_LLVM_TIMEOUT"
  pre <- required "IDRIS_LLVM_PREFIX"
  root <- required "TMPDIR"
  let stem = root ++ "/native."
  (path, 0) <- System.Escaped.run [clock, "15", "mktemp", "-d", stem ++ "XXXXXXXX"]
    | _ => die "cannot create whole-program scratch"
  [dir] <- pure (lines path) | _ => die "invalid scratch path"
  let suffix = drop (length (unpack stem)) (unpack dir)
  True <- pure (isPrefixOf "/" root && isPrefixOf stem dir && length suffix == 8 && all isAlphaNum suffix)
    | False => die "unexpected scratch path"
  let file = dir ++ "/Main.idr"
      request = dir ++ "/prog.uir"
      pkgFlags = "--prefix" :: pre :: concatMap (\p => ["-p", p]) packages
      compile : String -> List String -> IO ()
      compile = \stage, argv => do
        let log = dir ++ "/" ++ stage ++ ".log"
        0 <- system (escapeCmd (clock :: "90" :: compiler :: argv) ++ " >" ++ escapeArg log ++ " 2>&1")
          | rc => die (log ++ " exit " ++ show rc ++ "\n" ++ !(readResult log))
        pure ()
      runMode : String -> String -> List String -> IO String
      runMode = \name, budget, flags => do
        let exe = dir ++ "/" ++ name
        compile name (pkgFlags ++ ["--checked", "--tool-processes=" ++ budget] ++ flags
                      ++ ["--replay-request=" ++ request, "-o", exe, file])
        rc <- system (escapeCmd [clock, "15", exe] ++ " <" ++ escapeArg (dir ++ "/stdin")
                      ++ " >" ++ escapeArg (exe ++ ".out") ++ " 2>" ++ escapeArg (exe ++ ".err"))
        err <- readResult (exe ++ ".err")
        case (rc, err) of
          (0, "") => do out <- readResult (exe ++ ".out")
                        if out == "" then die (exe ++ " empty output") else pure out
          _ => die (exe ++ " exit " ++ show rc ++ "\n" ++ err)
  store file src
  store (dir ++ "/stdin") input
  compile "front" (pkgFlags ++ ["--emit=request", "-o", request, file])
  Right size <- withFile request Read pure fileSize
    | Left err => die (request ++ ": " ++ show err)
  when (size == 0) (die (request ++ " empty request"))
  opt <- runMode "opt" "1" ["--cgu=1"]
  ref <- runMode "reference" "1" ["--no-opt"]
  let compare = \want, rest => agree exactString $
        MkSides ("model", want) ("checked O3", opt) (("checked reference", ref) :: rest)
  case compare model [] of
    Left d => case expected of
      Original => pure (Left (dir ++ ": " ++ show d))
      _ => die ("invalid mutation control in " ++ dir ++ ": " ++ show d)
    Right () => do
      0 <- System.Escaped.system ["rm", "-rf", "--", dir]
        | _ => die ("failed to retire " ++ dir)
      pure $ case expected of
        Original => Right ()
        ChangeModel bad => either (Left . show) Right (compare bad [])
