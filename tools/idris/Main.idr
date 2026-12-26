-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Build
import Data.String
import Contracts
import CheckerTest
import PackageTest
import GpuGate
import Contractions
import Packages
import SelfPlan
import Bench
import Bench.Compile
import ArchiveTest
import Wasm
import Archive
import System

%default covering

usage : IO ()
usage = putStrLn $ unlines
  [ "./dev bootstrap | doctor | runtime | build | compiler | metal-run"
  , "./dev test [--filter GLOB] [-j N] [-v] | uop-check | wasm-test | self"
  , "./dev contracts --help | check-archive | verify-prefix | configure | archive-check wrapper ARCHIVE"
  , "./dev archive-test ARCHIVE | package-test, checker-test or wasm-check COMPILER PREFIX"
  , "./dev self-plan FILE | bench-build DIR NAME ID SECONDS"
  , "./dev package-check FILE.ipkg | gpu-check FILE... | devices"
  , "./dev contractions [--warmups N] [--runs N] | bench --help" ]

require : IO Bool -> IO ()
require run = do
  True <- run | False => exitFailure
  pure ()

-- The cases of tests/ on the compiler that was just built.
suite : List String -> IO Int
suite args = do
  Just dir <- getEnv "IDRIS_LLVM_HOSTED" | Nothing => die "missing private compiler"
  runContracts (["--suite","tests","--compiler",dir ++ "/exec/idris-llvm","--prefix",dir ++ "/prefix"] ++ args)

dispatch : List String -> IO ()
dispatch [] = usage >> exitFailure
dispatch ["--help"] = usage
dispatch ["self-plan", path] = SelfPlan.freeze path
dispatch ("archive-test" :: args) = require (ArchiveTest.run args)
dispatch ("wasm-check" :: args) = require (Wasm.run args)
dispatch ("contracts" :: args) = require ((== 0) <$> runContracts args)
dispatch ("archive-check" :: args) = require (Archive.check args)
dispatch ["checker-test", compiler, packages] = require (CheckerTest.run compiler packages)
dispatch ["package-test", compiler, packages] = require (PackageTest.run compiler packages)
dispatch ("package-check" :: args) = require (checkPackage args)
dispatch ("bench" :: args) = require (Bench.run args)
dispatch ["bench-build", dir, name, cid, secs] = require (Bench.Compile.build dir name cid secs)
dispatch ("contractions" :: args) = do
  runBuild "devices"
  require (Contractions.run !hostCommand args)
dispatch ("gpu-check" :: args) = require (GpuGate.run args)
dispatch ["wasm-test"] = do
  runBuild "build"
  require ((== 0) <$> suite ["--checked", "-v", "--filter", "wasm-library"])
dispatch ("test" :: args) = do
  let Right full = unfiltered args | Left msg => die msg
  runBuild "test"
  -- What judges the driver cannot be a case of it.
  outside <- if not full then pure [] else
    for [("gpu-check --self-test", GpuGate.run ["--self-test"]),
         ("harness-cases/run", (== 0) <$> System.runProcessingOutput putStr "sh tests/harness-cases/run")] $
      \(name, run) => (name,) <$> run
  putStrLn "\nChecked runtime"
  checked <- suite ("--checked" :: args)
  release <- if full && not (elem "--checked" args) then putStrLn "Release runtime" *> suite args else pure 0
  for_ outside $ \(name, ok) => putStrLn ((if ok then "[PASSED] " else "[FAILED] ") ++ name)
  unless (all snd outside && checked == 0 && release == 0) exitFailure
dispatch [goal] = runBuild goal
dispatch _ = usage >> exitFailure

main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  dispatch args
