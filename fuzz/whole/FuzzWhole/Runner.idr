-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Native compiler + execution bridge for `fuzz-whole`: compiles generated
||| Idris 2 programs through `idris-llvm-front`, `idris-llvm --checked` (-O3),
||| and `idris-llvm --no-opt --checked`, executes both native binaries with
||| stdin, and judges 3-way `Oracle.agree` (`PureModel` == `-O3 --checked` ==
||| `--no-opt --checked`, exit 0, empty stderr / 0 leaks / 0 UAF).
module FuzzWhole.Runner

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import Test.Search.Random
import System
import System.Directory
import System.File
import Test.Search.Oracle

%default covering

------------------------------------------------------------------------------
-- Observable Native Run Outcome
------------------------------------------------------------------------------

public export
record RunOutcome where
  constructor MkRunOutcome
  exitCode : Int
  stdout   : String
  stderr   : String

public export
Eq RunOutcome where
  a == b = a.exitCode == b.exitCode && a.stdout == b.stdout && a.stderr == b.stderr

public export
Show RunOutcome where
  show r = "RunOutcome(exit=" ++ show r.exitCode
        ++ ", stdout=" ++ show r.stdout
        ++ ", stderr=" ++ show r.stderr ++ ")"

------------------------------------------------------------------------------
-- Repo Root Discovery & Temp Workspace Helpers
------------------------------------------------------------------------------

findRepoRoot : IO (Either String String)
findRepoRoot = do
  envRoot <- getEnv "IDRIS_LLVM_ROOT"
  let cands = maybe [] (\r => [r]) envRoot ++ [".", "../..", ".."]
  probe cands
  where
    probe : List String -> IO (Either String String)
    probe [] = pure (Left "cannot locate idris-llvm repo root (set IDRIS_LLVM_ROOT)")
    probe (d :: ds) = do
      ex <- exists (d ++ "/compiler/front/build/exec/idris-llvm-front")
      if ex then pure (Right d) else probe ds

readFileOrEmpty : String -> IO String
readFileOrEmpty p = do
  Right s <- readFile p
    | Left _ => pure ""
  pure s

shellQuote : String -> String
shellQuote s = "'" ++ s ++ "'"

runStep : String -> IO Int
runStep cmd = system cmd

pkgFlags : List String -> String
pkgFlags = fastConcat . map (\p => " -p " ++ p)

------------------------------------------------------------------------------
-- Compile & Execute Both `-O3 --checked` and `--no-opt --checked`
------------------------------------------------------------------------------

compileAndRunBothIO : (src : String) -> (stdinTxt : String) -> (pkgs : List String)
                   -> IO (Either String (RunOutcome, RunOutcome))
compileAndRunBothIO src stdinTxt pkgs = do
  Right root <- findRepoRoot
    | Left err => pure (Left err)
  pid <- getPID
  let tag = labelHash (src ++ "\n---STDIN---\n" ++ stdinTxt)
      tmpDir = "/tmp/idris-llvm-fw-" ++ show pid ++ "-" ++ show tag
      mainPath = tmpDir ++ "/Main.idr"
      inPath   = tmpDir ++ "/stdin.txt"
      uirPath  = tmpDir ++ "/prog.uir"
      optExe   = tmpDir ++ "/prog_opt"
      nooptExe = tmpDir ++ "/prog_noopt"
      frontBin = root ++ "/compiler/front/build/exec/idris-llvm-front"
      compBin  = root ++ "/compiler/uop/build/exec/idris-llvm"
      prefixDir = root ++ "/build/idris2"
  _ <- runStep ("mkdir -p " ++ shellQuote tmpDir)
  Right () <- writeFile mainPath src
    | Left ferr => do _ <- runStep ("rm -rf " ++ shellQuote tmpDir)
                      pure (Left ("write Main.idr failed: " ++ show ferr))
  Right () <- writeFile inPath stdinTxt
    | Left ferr => do _ <- runStep ("rm -rf " ++ shellQuote tmpDir)
                      pure (Left ("write stdin.txt failed: " ++ show ferr))
  -- 1. Frontend: Idris 2 -> UIRM binary
  let frontCmd = "perl -e 'alarm 90; exec @ARGV' "
                 ++ shellQuote frontBin ++ " " ++ shellQuote mainPath
                 ++ " -o " ++ shellQuote uirPath
                 ++ " --prefix " ++ shellQuote prefixDir
                 ++ pkgFlags pkgs
                 ++ " >" ++ shellQuote (tmpDir ++ "/front.out")
                 ++ " 2>" ++ shellQuote (tmpDir ++ "/front.err")
  rcFront <- runStep frontCmd
  if rcFront /= 0
    then do
      fOut <- readFileOrEmpty (tmpDir ++ "/front.out")
      fErr <- readFileOrEmpty (tmpDir ++ "/front.err")
      _ <- runStep ("rm -rf " ++ shellQuote tmpDir)
      pure (Left ("idris-llvm-front exited " ++ show rcFront ++ ": " ++ fErr ++ fOut))
    else do
      -- 2. Backend -O3 --checked
      let optCmd = "perl -e 'alarm 90; exec @ARGV' "
                   ++ shellQuote compBin ++ " " ++ shellQuote uirPath
                   ++ " -o " ++ shellQuote optExe ++ " --checked"
                   ++ " >" ++ shellQuote (tmpDir ++ "/opt.out")
                   ++ " 2>" ++ shellQuote (tmpDir ++ "/opt.err")
      rcOpt <- runStep optCmd
      if rcOpt /= 0
        then do
          cErr <- readFileOrEmpty (tmpDir ++ "/opt.err")
          cOut <- readFileOrEmpty (tmpDir ++ "/opt.out")
          _ <- runStep ("rm -rf " ++ shellQuote tmpDir)
          pure (Left ("idris-llvm --checked exited " ++ show rcOpt ++ ": " ++ cErr ++ cOut))
        else do
          -- 3. Backend --no-opt --checked (optimization-skipping differential!)
          let nooptCmd = "perl -e 'alarm 90; exec @ARGV' "
                         ++ shellQuote compBin ++ " " ++ shellQuote uirPath
                         ++ " -o " ++ shellQuote nooptExe ++ " --no-opt --checked"
                         ++ " >" ++ shellQuote (tmpDir ++ "/noopt.out")
                         ++ " 2>" ++ shellQuote (tmpDir ++ "/noopt.err")
          rcNoopt <- runStep nooptCmd
          if rcNoopt /= 0
            then do
              cErr <- readFileOrEmpty (tmpDir ++ "/noopt.err")
              cOut <- readFileOrEmpty (tmpDir ++ "/noopt.out")
              _ <- runStep ("rm -rf " ++ shellQuote tmpDir)
              pure (Left ("idris-llvm --no-opt --checked exited " ++ show rcNoopt ++ ": " ++ cErr ++ cOut))
            else do
              -- 4. Execute both compiled binaries with identical stdin
              rcRun1 <- runStep ("perl -e 'alarm 15; exec @ARGV' " ++ shellQuote optExe
                                 ++ " <" ++ shellQuote inPath
                                 ++ " >" ++ shellQuote (tmpDir ++ "/run1.out")
                                 ++ " 2>" ++ shellQuote (tmpDir ++ "/run1.err"))
              rcRun2 <- runStep ("perl -e 'alarm 15; exec @ARGV' " ++ shellQuote nooptExe
                                 ++ " <" ++ shellQuote inPath
                                 ++ " >" ++ shellQuote (tmpDir ++ "/run2.out")
                                 ++ " 2>" ++ shellQuote (tmpDir ++ "/run2.err"))
              out1 <- readFileOrEmpty (tmpDir ++ "/run1.out")
              err1 <- readFileOrEmpty (tmpDir ++ "/run1.err")
              out2 <- readFileOrEmpty (tmpDir ++ "/run2.out")
              err2 <- readFileOrEmpty (tmpDir ++ "/run2.err")
              _ <- runStep ("rm -rf " ++ shellQuote tmpDir)
              pure (Right (MkRunOutcome rcRun1 out1 err1, MkRunOutcome rcRun2 out2 err2))

||| Pure-interface bridge calling the native compiler & checked binaries and
||| asserting 3-way `Oracle.agree`:
|||   `PureModel` == `Native -O3 --checked` == `Native --no-opt --checked`
||| with exit 0 and empty stderr (0 leaks, 0 UAF).
export
verify3WayNative : (modelStdout : String) -> (src : String) -> (stdinTxt : String) -> (pkgs : List String)
                -> Either String ()
verify3WayNative modelStdout src stdinTxt pkgs =
  case unsafePerformIO (compileAndRunBothIO src stdinTxt pkgs) of
    Left err => Left err
    Right (resOpt, resNoopt) =>
      let modelSide = MkRunOutcome 0 modelStdout ""
      in case agree (exactShow {a = RunOutcome})
                (MkSides ("PureModel", modelSide)
                         ("Native-O3-checked", resOpt)
                         [("Native-no-opt-checked", resNoopt)]) of
           Left d   => Left ("3-way oracle disagreement: " ++ show d)
           Right () => Right ()
