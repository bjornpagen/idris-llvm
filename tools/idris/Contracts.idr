-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contracts

import Contracts.Fixture
import Contracts.Process
import Contracts.Upstream
import Data.IORef
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.String
import System
import System.Directory
import System.Escape
import System.File

%default covering

public export
data HostCapability = CapAddressSpaceLimit | CapMetalDevice | CapCudaDevice

parseCapability : String -> Maybe HostCapability
parseCapability "address-space-limit" = Just CapAddressSpaceLimit
parseCapability "metal"               = Just CapMetalDevice
parseCapability "cuda"                = Just CapCudaDevice
parseCapability _                     = Nothing

record Options where
  constructor Opt
  suite : String
  worker, glob : Maybe String
  timeout, jobs : Maybe Nat
  flags : List String
  withoutCaps : List HostCapability
  verbose : Bool

defaults : Options
defaults = Opt "tests" Nothing Nothing Nothing Nothing [] [] False

usage : String
usage = "IDRIS_LLVM_HOSTED=BUILD contracts [--suite DIR] [--checked] [--filter GLOB] [--timeout SECONDS] [--without-capability CAP] [-j N] [-v]"

data Entry = Direct | Test

option : Entry -> Options -> String -> String -> Either String Options
option Direct o "--worker" name = Right ({ worker := Just name } o)
option Direct o "--suite" value = Right ({ suite := value } o)
option _ o "--filter" "" = Left "expected a nonempty filter"
option _ o "--filter" value = Right ({ glob := Just value } o)
option _ o "--timeout" value = do
  Just (S n) <- pure (parsePositive {a=Nat} value) | _ => Left "expected positive seconds"
  Right ({ timeout := Just (S n) } o)
option _ o "--without-capability" value = do
  Just cap <- pure (parseCapability value) | Nothing => Left ("unknown capability " ++ value)
  Right ({ withoutCaps $= (cap ::) } o)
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

advance : Bool -> Options -> Progress -> IO Progress
advance verbose o p@(Pending [] _ _ _) = pure p
advance verbose o p@(Pending (name :: xs) results bad tags) = do
  let Just line = lookup name results | Nothing => pure p
  let tag :: _ = words line | [] => die ("empty worker result for " ++ name)
  when (verbose || tag /= "[PASSED]") $ do
    putStr line
    fflush stdout
  -- Only [PASSED] passes. [COMPILED] and [UNSUPPORTED] fail closed unless
  -- the caller explicitly opted out of a host capability via --without-capability.
  let fine = tag == "[PASSED]" || (tag == "[UNSUPPORTED]" && not (null o.withoutCaps) && (isSuffixOf "/run" name || isSuffixOf "/builtin" name))
  advance verbose o (Pending xs (delete name results) (bad || not fine) (tag :: tags))

receive : Bool -> Options -> IORef Progress -> String -> IO ()
receive verbose o progress line = do
  let (name, recordLine) = break (== '\t') line
  unless (null name) $ do
    p <- readIORef progress
    when (isJust (lookup name p.ready)) (die ("duplicate worker result for " ++ name))
    writeIORef progress !(advance verbose o ({ ready $= insert name (pack (drop 1 (unpack recordLine))) } p))

error : String -> IO Int
error msg = do
  ignore (fPutStrLn stderr ("error: " ++ msg))
  pure 2

runtimeShims : List String
runtimeShims =
  [ "runtime-api", "runtime-bigs", "runtime-checked", "runtime-doubles", "runtime-frame-stack"
  , "runtime-strings", "runtime-text", "runtime-utf8", "runtime-shard"
  , "big-cell", "big-past-gmp", "heap-region"
  , "packet-boundary", "ordered-admission", "idris2ts", "idris2ts-browser"
  , "page-size-mismatch", "runtime-commit-limit", "runtime-reactors", "no-environment", "builder-across-framed-calls" ]

builtinShims : List String
builtinShims = ["checker-cache", "checker-ttc-inputs", "package-builds", "wasm-library", "runtime-archive"] ++ runtimeShims

builtinCommand : String -> String -> String -> String -> String -> String -> Maybe (List String)
builtinCommand tool "checker-cache" compiler packages _ _ = Just [tool, "checker-test", compiler, packages]
builtinCommand tool "checker-ttc-inputs" compiler packages _ dir = Just [tool, "checker-inputs", compiler, packages, dir]
builtinCommand tool "package-builds" compiler packages _ _ = Just [tool, "package-test", compiler, packages]
builtinCommand tool "wasm-library" compiler packages _ _ = Just [tool, "wasm-check", compiler, packages]
builtinCommand tool "runtime-archive" _ _ runtimeDir _ = Just [tool, "archive-test", runtimeDir ++ "/libidris_rt.a"]
builtinCommand tool test compiler packages runtimeDir dir =
  if elem test runtimeShims
    then Just [tool, "runtime-test", test, compiler, packages, runtimeDir, dir]
    else Nothing

stripPrefixLines : String -> String -> String
stripPrefixLines pfx txt =
  unlines (map (\l => if isPrefixOf pfx l then substr (length pfx) (length l) l else l) (lines txt))

runBuiltinSubprocess : Tools -> String -> String -> String -> String -> IO Outcome
runBuiltinSubprocess tools test dir runtimeDir tmp = do
  self :: _ <- getArgs | [] => pure (Failed "missing tool path")
  tool <- fromMaybe self <$> getEnv "IDRIS_LLVM_TOOL"
  let Just argv = builtinCommand tool test tools.compiler tools.packageRoot runtimeDir dir
        | Nothing => pure (Failed ("unknown builtin contract: " ++ test))
      budget = Limit tools.timer (fromMaybe (if isPrefixOf "idris2ts" test then 300 else 180) tools.timeout)
  Right res <- command budget ("builtin " ++ test) tmp argv | Left e => pure e
  case res.status of
    77 => pure (Unsupported !(text res.output))
    0 => do
      rawOut <- text res.output
      let cleaned = if test == "runtime-archive"
                      then stripPrefixLines (runtimeDir ++ ": ") rawOut
                      else rawOut
          answer = tmp ++ "/answer"
      Right () <- writeFile answer cleaned | Left err => pure (Failed (show err))
      Right same <- command budget "diff" tmp ["diff", dir ++ "/expected", answer] | Left e => pure e
      if same.status == 0 then pure (Passed "") else Failed <$> diagnostic same
    code => pure (Failed ("builtin " ++ test ++ " exit " ++ show code ++ ": " ++ substr 0 200 !(diagnostic res)))

worker : Integer -> Options -> String -> String -> String -> String -> IO Int
worker start o build timer dir name = do
  let packages = build ++ "/prefix"
      runtimeDir = build ++ "/runtime"
      tools = Programs (build ++ "/exec/idris-llvm") packages (["--prefix", packages] ++ o.flags) timer o.timeout
  scratch $ \tmp => do
    outcome <- case split (== '/') name of
      test ::: ["upstream"] => do
        Just p <- pure (probe test) | Nothing => pure (Failed ("unknown upstream contract " ++ test))
        Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => pure (Failed "missing repository root")
        verify root (Limit timer (fromMaybe 30 o.timeout)) (dir ++ "/" ++ test) tmp p
      test ::: ["builtin"] => runBuiltinSubprocess tools test (dir ++ "/" ++ test) runtimeDir tmp
      test ::: ["run"] => script tools (dir ++ "/" ++ test) tmp
      _ => fixture tools (dir ++ "/" ++ name) tmp
    elapsed <- now
    let (tag, msg) = report outcome
        detail = if null msg then "" else " -- " ++ joinBy " " (lines msg)
    putStr (name ++ "\t[" ++ tag ++ "] " ++ name ++ " (" ++ duration (elapsed - start) ++ ")" ++ detail ++ "\n")
    pure 0

-- What a script is told of the build under test, by the name it reads.
parts : List (String, String)
parts = [("COMPILER", "/exec/idris-llvm"), ("PREFIX", "/prefix"), ("RUNTIME_DIR", "/runtime")]

-- The device scripts belong to the device checks, and harness-cases judges
-- this driver, so ./dev test starts it before the driver judges anything.
elsewhere : List String
elsewhere = ["gpu-views", "harness-cases", "metal-array-plan"]

-- The processes run this same Idris driver. No fixture name becomes an
-- option or shell expression, and the timer covers every compiler and case.
suite : Integer -> Options -> String -> String -> List String -> IO Int
suite start o build path args = do
  True <- directory path | False => error ("suite directory not found: " ++ path)
  let pattern = fromMaybe "*" o.glob
  (found, 0) <- System.run (escapeCmd ["find", path, "-mindepth", "1", "-maxdepth", "1",
                                       "-type", "d", "-name", pattern, "-print"])
    | _ => error ("cannot enumerate " ++ path)
  groups <- for (sort (lines found)) $ \entry => do
    let name = last (split (== '/') entry)
    -- The runtime scripts choose their own archive, so they run once.
    script <- if not (elem "--checked" o.flags) then pure Nothing
              else if isJust (probe name) then pure (Just (name ++ "/upstream"))
              else if elem name builtinShims then pure (Just (name ++ "/builtin"))
              else if not !(exists (entry ++ "/run")) then pure Nothing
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
    let workers = ["env", "TMPDIR=" ++ tmp] ++
                  map (\(name, part) => "IDRIS_LLVM_" ++ name ++ "=" ++ build ++ part) parts ++
                  ["xargs", "-0", "-n", "1", "-P", show jobs, tool, "contracts"] ++
                  args ++ ["--worker"]
    System.runProcessingOutput (receive o.verbose o progress)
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
  [Just build, Just timer] <- traverse getEnv ["IDRIS_LLVM_HOSTED", "IDRIS_LLVM_TIMEOUT"]
    | _ => error "set IDRIS_LLVM_HOSTED to the build and IDRIS_LLVM_TIMEOUT to the timeout executable"
  start <- now
  path <- absolute o.suite
  [] <- filter (not . snd) <$> for parts (\(_, part) => (part,) <$> exists (build ++ part))
    | absent => error ("the build " ++ build ++ " lacks " ++ joinBy ", " (map fst absent))
  maybe (suite start o build path args) (worker start o build timer path) o.worker
