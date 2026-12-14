-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Build
import Data.String
import Contracts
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

contracts : List String -> IO ()
contracts args = do
  0 <- runContracts args | _ => exitFailure
  pure ()

usage : IO ()
usage = putStrLn $ unlines
  [ "./dev bootstrap | doctor | runtime | build | compiler | metal-run"
  , "./dev test [--filter GLOB] [-j N] [-v] | uop-check | wasm-test | self"
  , "./dev contracts --help | check-archive | verify-prefix"
  , "./dev package-check FILE.ipkg | gpu-check FILE... | devices"
  , "./dev contractions [--warmups N] [--runs N] | bench --help" ]

require : IO Bool -> IO ()
require run = do
  True <- run | False => exitFailure
  pure ()

dispatch : List String -> IO ()
dispatch [] = usage
dispatch ["--help"] = usage
dispatch ["self-plan", path] = SelfPlan.freeze path
dispatch ("archive-test" :: args) = require (ArchiveTest.run args)
dispatch ("wasm-check" :: args) = require (Wasm.run args)
dispatch ("contracts" :: args) = contracts args
dispatch ("archive-check" :: args) = require (Archive.check args)
dispatch ("package-check" :: args) = require (checkPackage args)
dispatch ("bench" :: args) = require (Bench.run args)
dispatch ["bench-build", dir, name, cid, secs] = require (Bench.Compile.build dir name cid secs)
dispatch ("contractions" :: args) = do
  runBuild "devices"
  require (Contractions.run !hostCommand args)
dispatch ("gpu-check" :: args) = require (GpuGate.run args)
dispatch ("test" :: args) = do
  let Right () = testOptions args | Left msg => die msg
  runBuild "test"
  Just dir <- getEnv "IDRIS_LLVM_HOSTED" | Nothing => die "missing private compiler"
  let compiler = dir ++ "/exec/idris-llvm"
      packages = dir ++ "/prefix"
  unless (elem "--filter" args) $ require (PackageTest.run compiler packages)
  contracts (["--suite","tests","--compiler",compiler,"--prefix",packages,"--checked"] ++ args)
dispatch [goal] = runBuild goal
dispatch _ = usage >> exitFailure

main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  dispatch args
