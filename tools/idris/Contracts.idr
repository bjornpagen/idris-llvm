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
  unit, suite, front, compiler, packageRoot : Maybe String
  glob : String
  timeout : Maybe Integer
  jobs : Maybe Nat
  frontFlags, emitFlags : List String
  verbose : Bool

defaults : Options
defaults = Opt Nothing Nothing Nothing Nothing Nothing "*" Nothing Nothing [] [] False

usage : String
usage = "contracts [--uop-tests BIN] [--suite DIR --frontend BIN --compiler BIN] " ++
        "[--prefix DIR] [--no-prelude] [--checked] [--filter GLOB] [--timeout SECONDS] [-j N] [-v]"

option : Options -> String -> String -> Either String Options
option o "--uop-tests" value = Right ({ unit := Just value } o)
option o "--suite" value = Right ({ suite := Just value } o)
option o "--frontend" value = Right ({ front := Just value } o)
option o "--compiler" value = Right ({ compiler := Just value } o)
option o "--prefix" value = Right ({ packageRoot := Just value } o)
option o "--filter" value = Right ({ glob := value } o)
option o "--timeout" value = do
  Just n <- pure (parseDouble value) | _ => Left "invalid timeout"
  Right ({ timeout := Just (cast (n * 1000000)) } o)
option o "--jobs" value = do
  Just (S n) <- pure (parsePositive {a=Nat} value) | _ => Left "expected positive job count"
  Right ({ jobs := Just (S n) } o)
option o "-j" value = option o "--jobs" value
option o flag _ = Left ("unknown option " ++ flag)

options : Options -> List String -> Either String Options
options o [] = Right o
options o ("--checked" :: xs) = options ({ emitFlags := ["--checked"] } o) xs
options o ("--no-prelude" :: xs) = options ({ frontFlags := ["--no-prelude"] } o) xs
options o ("-v" :: xs) = options ({ verbose := True } o) xs
options o ("--verbose" :: xs) = options ({ verbose := True } o) xs
options o (flag :: xs) =
  let (key, rest) = break (== '=') flag in
  if not (null rest)
    then do next <- option o key (pack (drop 1 (unpack rest)))
            options next xs
    else if isPrefixOf "-j" flag && flag /= "-j"
      then do next <- option o "-j" (pack (drop 2 (unpack flag)))
              options next xs
      else case xs of
        [] => Left ("missing value for " ++ flag)
        value :: tail => do next <- option o flag value
                            options next tail

record Counts where
  constructor Totals
  passed, failed, unsupported, timedOut : Nat

tally : Counts -> String -> Counts
tally c "[PASSED]" = { passed $= S } c
tally c "[UNSUPPORTED]" = { unsupported $= S } c
tally c "[TIMED_OUT]" = { timedOut $= S } c
tally c _ = { failed $= S } c

-- Print each result once in discovery order. A missing worker cannot be
-- mistaken for a completed run, even if another wrote two results.
record Progress where
  constructor Pending
  remaining : List String
  ready : SortedMap String String
  counts : Counts

advance : Bool -> List String -> SortedMap String String -> Counts -> IO Progress
advance verbose [] results c = pure (Pending [] results c)
advance verbose names@(name :: xs) results c = do
  let Just line = lookup name results | Nothing => pure (Pending names results c)
  let tag :: _ = words line | [] => die ("empty worker result for " ++ name)
  when (verbose || not (elem tag ["[PASSED]", "[UNSUPPORTED]"])) $ do
    putStr line
    fflush stdout
  advance verbose xs (delete name results) (tally c tag)

receive : Bool -> IORef Progress -> String -> IO ()
receive verbose progress line = do
  let (name, recordLine) = break (== '\t') line
  unless (null name) $ do
    p <- readIORef progress
    let ready = insert name (pack (drop 1 (unpack recordLine))) p.ready
    writeIORef progress !(advance verbose p.remaining ready p.counts)

absolute : String -> String -> String
absolute root path = if isPrefixOf "/" path then path else root ++ "/" ++ path

error : String -> IO Int
error msg = do
  ignore (fPutStrLn stderr ("error: " ++ msg))
  pure 2

toolsFor : String -> Options -> IO Tools
toolsFor timer o = do
  Just cwd <- currentDir | Nothing => die "cannot determine working directory"
  let path = absolute cwd
  let Just front = o.front | Nothing => die "--suite requires --frontend"
  let Just compiler = o.compiler | Nothing => die "--suite requires --compiler"
  pfx <- case o.packageRoot of
    Just dir => pure (Just (path dir))
    Nothing => do present <- directory "build/idris2"
                  pure (if present then Just (path "build/idris2") else Nothing)
  let flags = maybe [] (\p => ["--prefix", p]) pfx ++ o.frontFlags
  pure (Programs (path front) (path compiler) pfx flags o.emitFlags timer o.timeout)

worker : String -> String -> Options -> IO Int
worker timer name o = do
  let Just dir = o.suite | Nothing => error "worker needs a suite"
  Just cwd <- currentDir | Nothing => error "cannot resolve suite path"
  tools <- toolsFor timer o
  start <- now
  scratch $ \tmp => do
    outcome <- fixture tools (absolute cwd dir ++ "/" ++ name) tmp start
    elapsed <- now
    let (tag, msg) = report outcome
        detail = if null msg then "" else " -- " ++ joinBy " " (lines msg)
    putStr (name ++ "\t[" ++ tag ++ "] " ++ name ++ " (" ++ duration (elapsed - start) ++ ")" ++ detail ++ "\n")
    pure 0

defaultJobs : IO Nat
defaultJobs = do
  Just count <- getEnv "IDRIS_LLVM_NCPU" | Nothing => pure 1
  pure (max 1 (fromMaybe 1 (parsePositive count)))

-- The processes run this same Idris driver. No fixture name becomes an
-- option or shell expression, and the timer covers every compiler and case.
suite : Integer -> Options -> String -> String -> List String -> IO Int
suite start o timer dir args = do
  True <- directory dir | False => error ("suite directory not found: " ++ dir)
  Just cwd <- currentDir | Nothing => error "cannot determine working directory"
  let path = absolute cwd dir
  (found, 0) <- System.run (escapeCmd ["find", path, "-mindepth", "1", "-maxdepth", "1",
                                       "-type", "d", "-name", o.glob, "-print"])
    | _ => error ("cannot enumerate " ++ path)
  names <- for (sort (lines found)) $ \entry => do
    candidate <- firstExists (map ((entry ++ "/") ++) ["Main.idr", "Main.idr.in", "variants"])
    pure (map (const (last (split (== '/') entry))) candidate)
  let entries = catMaybes names
  jobs <- maybe defaultJobs pure o.jobs
  self :: _ <- getArgs | [] => error "missing tool path"
  tool <- fromMaybe self <$> getEnv "IDRIS_LLVM_TOOL"
  False <- pure (isSuffixOf ".so" tool)
    | True => error "set IDRIS_LLVM_TOOL to the absolute path of the driver launcher"
  progress <- newIORef (Pending entries empty (Totals 0 0 0 0))
  status <- if null entries then pure 0 else do
    let workers = ["xargs", "-0", "-n", "1", "-P", show jobs, tool, "contracts",
                   "--worker", timer] ++ args
    System.runProcessingOutput (receive o.verbose progress)
        ("printf '%s\\0' " ++ escapeCmd entries ++ " | " ++ escapeCmd workers)
  Pending missing ready c <- readIORef progress
  elapsed <- now
  putStrLn ("suite summary: passed=" ++ show c.passed ++ " failed=" ++ show c.failed ++
            " unsupported=" ++ show c.unsupported ++ " timed_out=" ++ show c.timedOut ++
            " (" ++ duration (elapsed - start) ++ ")")
  if status /= 0 || not (null missing) || not (null (Data.SortedMap.toList ready))
    then error ("incomplete contract worker results, exit " ++ show status ++ ", waiting for " ++ show (take 3 missing))
    else pure (if c.failed + c.timedOut == 0 then 0 else 1)

unitCheck : String -> Maybe Integer -> String -> IO Int
unitCheck timer timeout bin = do
  True <- exists bin | False => error ("uop test binary not found: " ++ bin)
  scratch $ \tmp => do
    let budget = Limit timer (fromMaybe 30000000 timeout) Nothing
    start <- now
    Right res <- command budget "uop" tmp [bin]
      | Left (TimedOut _) => do ignore (fPutStrLn stderr ("[TIMEOUT] " ++ bin ++ " after " ++ duration budget.step))
                                pure 1
      | Left failure => do ignore (fPutStrLn stderr ("[FAIL] " ++ bin ++ " " ++ snd (report failure)))
                           pure 1
    elapsed <- now
    putStr !(text res.output)
    ignore (fPutStr stderr !(text res.errors))
    let took = " (" ++ duration (elapsed - start) ++ ")"
    if res.status == 0 then do putStrLn ("[PASS] " ++ bin ++ took)
                               pure 0
      else do ignore (fPutStrLn stderr ("[FAIL] " ++ bin ++ " exited with " ++ show res.status ++ took))
              pure 1

export
runContracts : List String -> IO Int
runContracts ("--worker" :: timer :: rest) = do
  let name :: rev = reverse rest | [] => error "missing fixture"
  let Right o = options defaults (reverse rev) | Left msg => error msg
  worker timer name o
runContracts ["--help"] = putStrLn usage $> 0
runContracts args = do
  let Right o = options defaults args | Left msg => error msg
  False <- pure (isNothing o.unit && isNothing o.suite)
    | True => error "provide --uop-tests and/or --suite"
  False <- pure (isJust o.suite && (isNothing o.front || isNothing o.compiler))
    | True => error "--suite requires --compiler and --frontend"
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT"
    | Nothing => error "set IDRIS_LLVM_TIMEOUT to the timeout executable"
  start <- now
  a <- maybe (pure 0) (unitCheck timer o.timeout) o.unit
  b <- maybe (pure 0) (\d => suite start o timer d args) o.suite
  pure (max a b)
