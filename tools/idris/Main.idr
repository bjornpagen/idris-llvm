-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Build
import Data.Maybe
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
import Parity
import Wasm
import Archive
import Native
import RuntimeTest
import SemanticWitness
import System
import System.Escape

%default covering

usage : IO ()
usage = putStrLn $ unlines
  [ "./dev bootstrap | doctor | runtime | build | compiler | metal-run | chez-support OUT [PROV.a ...]"
  , "./dev test [--filter GLOB] [-j N] [-v] | uop-check | wasm-test | self"
  , "./dev contracts --help | check-archive | verify-prefix | configure | archive-check wrapper ARCHIVE"
  , "./dev archive-test ARCHIVE | package-test, checker-test or wasm-check COMPILER PREFIX"
  , "./dev checker-inputs COMPILER PREFIX DIR | runtime-test TEST COMPILER PREFIX RUNTIME DIR"
  , "./dev semantic-witness [--checked] COMPILER PREFIX RUNTIME DIR | --stages S2 P2 S3 P3 RUNTIME DIR"
  , "./dev self-plan FILE | parity-check [--platform KIND] RUN_DIR | parity-check --classify-native PATH | parity-check --self-test"
  , "./dev bench-build DIR NAME ID SECONDS"
  , "./dev package-check FILE.ipkg | devices"
  , "./dev gpu-check --plan FILE --expect-plan HEX | gpu-check --self-test"
  , "./dev contractions [--warmups N] [--runs N] | bench --help" ]

require : IO Bool -> IO ()
require run = do
  True <- run | False => exitFailure
  pure ()

dispatch : List String -> IO ()
dispatch [] = usage >> exitFailure
dispatch ["--help"] = usage
dispatch ["self-plan", path] = SelfPlan.freeze path
dispatch ("parity-check" :: args) = require (Parity.run args)
dispatch ("archive-test" :: args) = require (ArchiveTest.run args)
dispatch ("wasm-check" :: args) = require (Wasm.run args)
dispatch ("contracts" :: args) = require ((== 0) <$> runContracts args)
dispatch ("archive-check" :: args) = require (Archive.check args)
dispatch ["checker-test", compiler, packages] = require (CheckerTest.run compiler packages)
dispatch ["checker-inputs", compiler, packages, dir] = require (CheckerTest.runInputs compiler packages dir)
dispatch ("runtime-test" :: args) = require (RuntimeTest.run args)
dispatch ("semantic-witness" :: args) = require (SemanticWitness.run args)
dispatch ("chez-support" :: args) = require (Native.runChezSupport args)
dispatch ["package-test", compiler, packages] = require (PackageTest.run compiler packages)
dispatch ("package-check" :: args) = require (checkPackage args)
dispatch ("bench" :: args) = require (Bench.run args)
dispatch ["bench-build", dir, name, cid, secs] = require (Bench.Compile.build dir name cid secs)
dispatch ("contractions" :: args) = do
  runBuild "devices"
  require (Contractions.run !hostCommand args)
dispatch ("gpu-check" :: args) = require (GpuGate.run args)
dispatch ["ptx-diagnostics", arch, entry] = require (GpuGate.lintPtx arch entry)
dispatch ["wasm-test"] = do
  runBuild "build"
  require ((== 0) <$> runContracts ["--checked", "-v", "--filter", "wasm-library"])
dispatch ("test" :: args) = do
  let Right full = unfiltered args | Left msg => die msg
  runBuild "test"
  -- What judges the driver cannot be a case of it.
  timer <- fromMaybe "timeout" <$> getEnv "IDRIS_LLVM_TIMEOUT"
  outside <- if not full then pure [] else
    for [("gpu-check --self-test", GpuGate.run ["--self-test"]),
         ("parity-check --self-test", Parity.run ["--self-test"]),
         ("harness-cases/run", (== 0) <$> System.runProcessingOutput putStr (escapeCmd [timer, "-k", "2", "180", "sh", "tests/harness-cases/run"]))] $
      \(name, run) => (name,) <$> run
  putStrLn "\nChecked runtime"
  checked <- runContracts ("--checked" :: args)
  release <- if full && not (elem "--checked" args) then putStrLn "Release runtime" *> runContracts args else pure 0
  for_ outside $ \(name, ok) => putStrLn ((if ok then "[PASSED] " else "[FAILED] ") ++ name)
  unless (all snd outside && checked == 0 && release == 0) exitFailure
dispatch [goal] = runBuild goal
dispatch _ = usage >> exitFailure

main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  dispatch args
