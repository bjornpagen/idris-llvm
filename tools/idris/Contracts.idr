-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contracts

import Contracts.Fixture
import Contracts.Process
import Data.IORef
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.String
import System
import System.Directory
import System.Escape

%default covering

record Options where
  constructor Opt
  worker, suite, compiler, packageRoot : Maybe String
  glob : Maybe String
  timeout : Maybe Integer
  jobs : Maybe Nat
  flags : List String
  verbose : Bool

defaults : Options
defaults = Opt Nothing Nothing Nothing Nothing Nothing Nothing Nothing [] False

usage : String
usage = "contracts --suite DIR --compiler BIN [--prefix DIR] [--checked] [--filter GLOB] [--timeout SECONDS] [-j N] [-v]"

data Entry = Direct | Test

option : Entry -> Options -> String -> String -> Either String Options
option Direct o "--worker" name = Right ({ worker := Just name } o)
option Direct o "--suite" value = Right ({ suite := Just value } o)
option Direct o "--compiler" value = Right ({ compiler := Just value } o)
option Direct o "--prefix" value = Right ({ packageRoot := Just value } o)
option _ o "--filter" "" = Left "expected a nonempty filter"
option _ o "--filter" value = Right ({ glob := Just value } o)
option _ o "--timeout" value = do
  Just n <- pure (parseDouble value) | _ => Left "invalid timeout"
  let us = n * 1000000
  unless (us >= 1 && us - us == 0) (Left "timeout must be finite and at least one microsecond")
  Right ({ timeout := Just (cast us) } o)
option _ o "--jobs" value = do
  Just (S n) <- pure (parsePositive {a=Nat} value) | _ => Left "expected positive job count"
  Right ({ jobs := Just (S n) } o)
option mode o "-j" value = option mode o "--jobs" value
option Test _ flag _ = Left ("invalid test option " ++ flag)
option Direct _ flag _ = Left ("unknown option " ++ flag)

options : Entry -> Options -> List String -> Either String Options
options mode o [] = Right o
options mode o ("--checked" :: xs) = options mode ({ flags $= ("--checked" ::) } o) xs
options mode o ("-v" :: xs) = options mode ({ verbose := True } o) xs
options mode o ("--verbose" :: xs) = options mode ({ verbose := True } o) xs
options mode o (flag :: xs) =
  let (key, rest) = break (== '=') flag in
  if not (null rest)
    then do next <- option mode o key (pack (drop 1 (unpack rest)))
            options mode next xs
    else if isPrefixOf "-j" flag && flag /= "-j"
      then do next <- option mode o "-j" (pack (drop 2 (unpack flag)))
              options mode next xs
      else case xs of
        [] => Left ("missing value for " ++ flag)
        value :: tail => do next <- option mode o flag value
                            options mode next tail

-- The build supplies the suite, tool paths and packages for ./dev test.
export
unfiltered : List String -> Either String Bool
unfiltered args = isNothing . glob <$> options Test defaults args

-- Print each result once in discovery order. A missing worker cannot be
-- mistaken for a completed run, even if another wrote two results.
record Progress where
  constructor Pending
  remaining : List String
  ready : SortedMap String String
  bad : Bool
  tags : List String

advance : Bool -> Progress -> IO Progress
advance verbose p@(Pending [] _ _ _) = pure p
advance verbose p@(Pending (name :: xs) results bad tags) = do
  let Just line = lookup name results | Nothing => pure p
  let tag :: _ = words line | [] => die ("empty worker result for " ++ name)
  when (verbose || tag /= "[PASSED]") $ do
    putStr line
    fflush stdout
  -- A machine may be unable to run a script. A program has no such excuse.
  let fine = elem tag ["[PASSED]", "[COMPILED]"] || tag == "[UNSUPPORTED]" && isSuffixOf "/run" name
  advance verbose (Pending xs (delete name results) (bad || not fine) (tag :: tags))

receive : Bool -> IORef Progress -> String -> IO ()
receive verbose progress line = do
  let (name, recordLine) = break (== '\t') line
  unless (null name) $ do
    p <- readIORef progress
    when (isJust (lookup name p.ready)) (die ("duplicate worker result for " ++ name))
    writeIORef progress !(advance verbose ({ ready $= insert name (pack (drop 1 (unpack recordLine))) } p))

error : String -> IO Int
error msg = do
  ignore (fPutStrLn stderr ("error: " ++ msg))
  pure 2

worker : Integer -> Options -> String -> String -> String -> String -> IO Int
worker start o timer compiler dir name = do
  pfx <- traverse absolute o.packageRoot
  let flags = maybe [] (\p => ["--prefix", p]) pfx ++ o.flags
      tools = Programs !(absolute compiler) pfx flags timer o.timeout
  scratch $ \tmp => do
    outcome <- case split (== '/') name of
      test ::: ["run"] => script tools (dir ++ "/" ++ test) tmp
      _ => fixture tools (dir ++ "/" ++ name) tmp start
    elapsed <- now
    let (tag, msg) = report outcome
        detail = if null msg then "" else " -- " ++ joinBy " " (lines msg)
    putStr (name ++ "\t[" ++ tag ++ "] " ++ name ++ " (" ++ duration (elapsed - start) ++ ")" ++ detail ++ "\n")
    pure 0

-- The device scripts belong to the device checks, and harness-cases judges
-- this driver, so ./dev test starts it before the driver judges anything.
elsewhere : List String
elsewhere = ["gpu-views", "harness-cases", "metal-array-plan"]

-- The processes run this same Idris driver. No fixture name becomes an
-- option or shell expression, and the timer covers every compiler and case.
suite : Integer -> Options -> String -> List String -> IO Int
suite start o path args = do
  True <- directory path | False => error ("suite directory not found: " ++ path)
  let pattern = fromMaybe "*" o.glob
  (found, 0) <- System.run (escapeCmd ["find", path, "-mindepth", "1", "-maxdepth", "1",
                                       "-type", "d", "-name", pattern, "-print"])
    | _ => error ("cannot enumerate " ++ path)
  groups <- for (sort (lines found)) $ \entry => do
    let name = last (split (== '/') entry)
    -- The runtime scripts choose their own archive, so they run once.
    script <- if not (elem "--checked" o.flags && !(exists (entry ++ "/run"))) then pure Nothing
              else if elem name elsewhere then putStrLn ("[SEPARATE] " ++ name ++ "/run (not started by the suite)") $> Nothing
              else pure (Just (name ++ "/run"))
    (script ::) <$> for [name, name ++ "/near", name ++ "/exclusive"] (\n => do
      file <- firstExists (map ((path ++ "/" ++ n ++ "/") ++) ["Main.idr", "Main.idr.in", "variants"])
      -- Cases whose program is gone are still a fixture, and it fails.
      let cases = path ++ "/" ++ n ++ "/cases"
      left <- if isNothing file && !(directory cases) then fst <$> System.run (escapeCmd ["find", cases, "-type", "f"])
                                                      else pure ""
      pure (if isNothing file && null left then Nothing else Just n))
  let entries = catMaybes (concat groups)
  False <- pure (null entries) | True => error ("no contract fixtures in " ++ path ++ " matching " ++ show pattern)
  ncpu <- getEnv "IDRIS_LLVM_NCPU"
  let jobs = max 1 (fromMaybe 1 (o.jobs <|> (ncpu >>= parsePositive)))
  self :: _ <- getArgs | [] => error "missing tool path"
  tool <- fromMaybe self <$> getEnv "IDRIS_LLVM_TOOL"
  False <- pure (isSuffixOf ".so" tool)
    | True => error "set IDRIS_LLVM_TOOL to the absolute path of the driver launcher"
  progress <- newIORef (Pending entries empty False [])
  -- Own the worker workspace here too, so a worker that exits before
  -- reporting its result cannot strand its build directory.
  status <- scratch $ \tmp => do
    let workers = ["env", "TMPDIR=" ++ tmp, "xargs", "-0", "-n", "1", "-P", show jobs, tool, "contracts"] ++
                  args ++ ["--worker"]
    System.runProcessingOutput (receive o.verbose progress)
        ("printf '%s\\0' " ++ escapeCmd entries ++ " | " ++ escapeCmd workers)
  Pending missing ready bad tags <- readIORef progress
  elapsed <- now
  putStrLn ("suite summary: " ++ unwords (map (\k => toLower k ++ "=" ++ show (count (== "[" ++ k ++ "]") tags)) kinds) ++
            " (" ++ duration (elapsed - start) ++ ")")
  if status /= 0 || not (null missing) || not (null (Data.SortedMap.toList ready))
    then error ("incomplete contract worker results, exit " ++ show status ++ ", waiting for " ++ show (take 3 missing))
    else pure (if bad then 1 else 0)

export
runContracts : List String -> IO Int
runContracts ["--help"] = putStrLn usage $> 0
runContracts args = do
  let Right o = options Direct defaults args | Left msg => error msg
  let (Just dir, Just compiler) = (o.suite, o.compiler) | _ => error "--suite and --compiler are both required"
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT"
    | Nothing => error "set IDRIS_LLVM_TIMEOUT to the timeout executable"
  start <- now
  path <- absolute dir
  maybe (suite start o path args) (worker start o timer compiler path) o.worker
