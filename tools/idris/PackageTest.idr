-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module PackageTest

import Contracts.Process
import Data.String
import System
import System.Directory

%default covering

data Expect = Runs String | Rejects Int String

record Trial where
  constructor Build
  flags, fields : List String
  expect : Expect

projects : List (String, List Trial)
projects =
  let main = "main = App.Start"
      link = ["--tool-processes=1"]
      exe = "executable = greet"
      strict = "opts = \"--total\""
      weak = ["main = Extra", exe] in
  [ ("default", [Build link [main, exe] (Runs "build/exec/greet")])
  , ("custom", [Build ("--checked" :: link)
      [main, "executable = \"greet all\"", "builddir = \"cache\"", "outputdir = \"dist/bin files\"",
       strict] (Runs "dist/bin files/greet all")])
  , ("missing entry", [Build link [exe] (Rejects 3 "main")])
  , ("script", [Build link [main, exe, "prebuild = \"true\""] (Rejects 3 "prebuild")])
  , ("conflicting output", [Build ["--emit=request"] [main, exe] (Rejects 2 "a package action takes only a package file")])
  , ("unused module", [Build link [main, exe, strict, "modules = Extra"] (Rejects 3 "repeatForever")])
  -- Change only the totality requirement, leaving the main module's TTC in place.
  , ("stricter rebuild", [Build link weak (Runs "build/exec/greet"),
                          Build link (weak ++ [strict]) (Rejects 3 "repeatForever")]) ]

write : String -> List String -> IO ()
write path contents = do
  Right () <- writeFile path (unlines contents) | Left err => die (path ++ ": " ++ show err)
  pure ()

project : String -> IO ()
project dir = do
  for_ [dir, dir ++ "/src", dir ++ "/src/App"] $ \path => do
    Right () <- createDir path | Left err => die (path ++ ": " ++ show err)
    pure ()
  let program = ["import System", "import Greeting", "main : IO ()", "main = do",
                 "  putStrLn greeting", "  exitWith (ExitFailure 7)"]
  write (dir ++ "/src/App/Start.idr") ("module App.Start" :: program)
  write (dir ++ "/src/Greeting.idr")
    ["module Greeting", "export", "greeting : String", "greeting = \"Hello, package!\""]
  write (dir ++ "/src/Extra.idr")
    ["module Extra", "import System", "main : IO ()", "main = do",
     "  putStrLn \"Hello, package!\"", "  exitWith (ExitFailure 7)",
     "repeatForever : Bool -> Int", "repeatForever b = repeatForever b",
     "%default total", "later : Bool", "later = True"]

check : Budget -> List String -> String -> Trial -> IO Bool
check budget cli dir p = do
  write (dir ++ "/hello.ipkg") (["package hello", "sourcedir = \"src\"", "depends = base"] ++ p.fields)
  Right build <- command budget dir dir (cli ++ ["--build-pkg",dir ++ "/hello.ipkg"] ++ p.flags)
    | Left err => issue (snd (report err))
  case p.expect of
    Rejects code reason => do
      msg <- diagnostic build
      True <- pure (build.status == code && isInfixOf reason msg && not !(exists (dir ++ "/build/exec/greet")))
        | False => issue ("expected refusal naming " ++ reason ++ ", got " ++ show build.status ++ "\n" ++ msg)
      pure True
    Runs name => do
      0 <- pure build.status | rc => issue ("compiler exit " ++ show rc ++ "\n" ++ !(diagnostic build))
      Right run <- command budget name dir [dir ++ "/" ++ name]
        | Left err => issue (snd (report err))
      (7, "Hello, package!\n", "") <- pure (run.status, !(text run.output), !(text run.errors))
        | got => issue (name ++ " returned " ++ show got)
      Right () <- removeFile (dir ++ "/" ++ name) | Left err => issue (show err)
      pure True
  where
    issue : String -> IO Bool
    issue msg = fPutStrLn stderr ("package " ++ dir ++ ": " ++ msg) $> False

export
run : String -> String -> IO Bool
run compiler packages = do
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "set IDRIS_LLVM_TIMEOUT"
  result <- scratch $ \tmp => do
    ok <- for projects $ \(label, trials) => do
      let dir = tmp ++ "/" ++ label
      project dir
      all id <$> traverse (check (Limit timer 60) [compiler,"--prefix",packages] dir) trials
    when (all id ok) $ putStrLn (show (length ok) ++ " projects behave as stated")
    pure (if all id ok then 0 else 1)
  pure (result == 0)
