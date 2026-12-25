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
  , "./dev contracts --help | check-archive | verify-prefix"
  , "./dev configure | archive-test ARCHIVE | archive-check | wasm-check | checker-test | resident-test"
  , "./dev self-plan FILE | bench-build DIR NAME ID SECONDS"
  , "./dev package-check FILE.ipkg | gpu-check FILE... | devices"
  , "./dev contractions [--warmups N] [--runs N] | bench --help" ]

require : IO Bool -> IO ()
require run = do
  True <- run | False => exitFailure
  pure ()

hostedDir : IO String
hostedDir = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
  let fallback = root ++ "/build/hosted/current"
  maybe fallback (\d => if null d then fallback else d) <$> getEnv "IDRIS_LLVM_HOSTED"

dispatch : List String -> IO ()
dispatch [] = usage >> exitFailure
dispatch ["--help"] = usage
dispatch ["self-plan", path] = SelfPlan.freeze path
dispatch ("archive-test" :: args) = require (ArchiveTest.run args)
dispatch ("wasm-check" :: args) = require (Wasm.run args)
dispatch ("contracts" :: args) = require ((== 0) <$> runContracts args)
dispatch ("archive-check" :: args) = require (Archive.check args)
dispatch ["checker-test", compiler, packages] = require (CheckerTest.run compiler packages)
dispatch ["checker-test"] =
  hostedDir >>= \d => require (CheckerTest.run (d ++ "/exec/idris-llvm") (d ++ "/prefix"))
dispatch ["resident-test", dir] = require (CheckerTest.runResident dir)
dispatch ["resident-test"] = hostedDir >>= require . CheckerTest.runResident
dispatch ("package-check" :: args) = require (checkPackage args)
dispatch ("bench" :: args) = require (Bench.run args)
dispatch ["bench-build", dir, name, cid, secs] = require (Bench.Compile.build dir name cid secs)
dispatch ("contractions" :: args) = do
  runBuild "devices"
  require (Contractions.run !hostCommand args)
dispatch ("gpu-check" :: args) = require (GpuGate.run args)
dispatch ("test" :: args) = do
  let Right full = unfiltered args | Left msg => die msg
  runBuild "test"
  Just dir <- getEnv "IDRIS_LLVM_HOSTED" | Nothing => die "missing private compiler"
  let compiler = dir ++ "/exec/idris-llvm"
      packages = dir ++ "/prefix"
  -- Each runs whatever became of the one before, so none hides the rest.
  early <- if full then sequence [GpuGate.run ["--self-test"], PackageTest.run compiler packages,
                                  CheckerTest.run compiler packages, CheckerTest.runResident dir,
                                  (== 0) <$> System.runProcessingOutput putStr "sh tests/harness-cases/run"]
                   else pure []
  let suite = ["--suite","tests","--compiler",compiler,"--prefix",packages] ++ args
  putStrLn "Checked runtime"
  checked <- runContracts ("--checked" :: suite)
  release <- if full && not (elem "--checked" args)
                then putStrLn "Release runtime" *> runContracts suite
                else pure 0
  unless (all id early && checked == 0 && release == 0) exitFailure
dispatch [goal] = runBuild goal
dispatch _ = usage >> exitFailure

main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  dispatch args
