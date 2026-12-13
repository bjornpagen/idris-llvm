-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Packages

import Core.ParallelCheck
import Data.Buffer
import Data.List
import Data.String
import Data.Vect
import Language.JSON
import Manifest
import System
import System.Escape
import System.File
import System.File.Buffer
import System.File.Process

%default total

parent : String -> String
parent path = pack (reverse (dropWhile (/= '/') (reverse (unpack path))))

stem : String -> String
stem = pack . map (\c => if c == '.' then '/' else c) . unpack

covering
sourceUnit : String -> String -> IO RawUnit
sourceUnit src name = do
  let path = src ++ stem name ++ ".idr"
  Right text <- readFile path | Left err => die (path ++ ": " ++ show err)
  Right (declared, deps) <- pure (parseModuleSource text) | Left err => die (path ++ ": " ++ err)
  unless (declared == name) (die (path ++ ": declares " ++ declared))
  pure (MkRawUnit name ModuleUnit (length (lines text)) deps)

-- One process per nonempty verified bucket. Closing all pipes joins the
-- whole wave even when a sibling fails. Diagnostics go straight to stderr.
covering
dispatch : List (List (List String)) -> IO Bool
dispatch buckets = do
  children <- for (filter (not . null) buckets) $ \cmds =>
    popen ("(" ++ joinBy " && " (map escapeCmd cmds) ++ ") >&2") Read
  ok <- for children $ \child => case child of
    Left err => do ignore (fPutStrLn stderr (show err)); pure False
    Right file => do status <- pclose file; pure (status == 0)
  pure (all id ok)

covering
build : {n : Nat} -> UnitGraph n -> CoreBudget -> String -> List String -> String -> IO Bool
build graph budget src command dir = do
  Right plan <- pure (planParallelWaves budget graph)
    | Left err => die (show err)
  Right cert <- pure (verifyWaveIndependence graph plan)
    | Left errs => die (show errs)
  putStrLn (show cert.unitCount ++ " modules, " ++ show cert.waveCount ++ " waves, " ++
            "workers=" ++ show (pCoreCount budget) ++ ", maximum wave width " ++ show cert.maxWidth)
  execute plan.phase2Waves
  where
    bucket : WorkerBucket n -> List (List String)
    bucket b = map (\i => command ++ ["--build-dir", dir, src ++ stem (index i graph.units).name ++ ".idr"]) b.tasks

    execute : List (Wave n (pCoreCount budget)) -> IO Bool
    execute [] = pure True
    execute (w :: ws) = do
      True <- dispatch (map bucket (toList w.buckets))
        | False => do putStrLn ("failed wave " ++ show w.waveIdx); pure False
      execute ws

covering
same : String -> String -> IO Bool
same left right = do
  Right a <- createBufferFromFile left | Left _ => pure False
  Right b <- createBufferFromFile right | Left _ => pure False
  n <- rawSize a
  if n == 0 || n /= !(rawSize b) then pure False else equalBytes a b 0 n
  where
    equalBytes : Buffer -> Buffer -> Int -> Int -> IO Bool
    equalBytes a b i n =
      if i == n then pure True
      else if n - i >= 8 then do
        if !(getBits64 a i) == !(getBits64 b i) then equalBytes a b (i + 8) n else pure False
      else do
        if !(getBits8 a i) == !(getBits8 b i) then equalBytes a b (i + 1) n else pure False

covering
verify : {n : Nat} -> UnitGraph n -> String -> List String -> String -> String -> IO Bool
verify graph src command version work = do
  let one = work ++ "/one"
  let two = work ++ "/two"
  let ttc = "/ttc/" ++ version ++ "/"
  let expected = map (\u => stem u.name ++ ".ttc") (toList graph.units)
  -- Workers can share directories but never race to create them.
  let dirs = nub [root ++ ttc ++ parent f | root <- [one, two], f <- expected]
  (_, 0) <- System.Escaped.run (["mkdir", "-p"] ++ dirs) | _ => pure False
  True <- build graph (MkCoreBudget 0) src command one | False => pure False
  True <- build graph (MkCoreBudget 1) src command two | False => pure False
  oks <- for expected $ \f => do
    True <- same (one ++ ttc ++ f) (two ++ ttc ++ f)
      | False => do putStrLn ("missing, empty or different TTC: " ++ f); pure False
    pure True
  let count = length (filter id oks)
  (actual, 0) <- System.Escaped.run ["find", one, two, "-type", "f", "-name", "*.ttc"]
    | _ => pure False
  let complete = length (lines actual) == 2 * n
  unless complete (putStrLn "generated TTC count differs from the declared modules")
  putStrLn (show count ++ "/" ++ show n ++ " declared TTC files byte-identical")
  pure (complete && count == n)

stringField : String -> String -> List (String, JSON) -> String
stringField key other fields = case lookup key fields of
  Just (JString value) => value
  _ => other

export
covering
run : List String -> List String -> IO Bool
run stock [path] = do
  JObject fields <- packageInfo path | _ => pure False
  Just (JArray mods) <- pure (lookup "modules" fields) | _ => die "missing package modules"
  names <- for mods $ \m => case m of
    JString name => pure name
    _ => die "invalid package module"
  when (null names) (die "package contains no modules")
  deps <- case lookup "depends" fields of
    Nothing => pure (the (List (List String)) [])
    Just (JArray entries) => for entries $ \entry => case entry of
      JObject [(name, _)] => pure ["-p", name]
      _ => die "invalid package dependency"
    _ => die "invalid package dependencies"
  let src = parent path ++ stringField "sourcedir" "." fields ++ "/"
  units <- traverse (sourceUnit src) names
  Right (n ** graph) <- pure (buildUnitGraph units) | Left err => die (show err)
  (ver, 0) <- System.Escaped.run (stock ++ ["--ttc-version"]) | _ => die "cannot read TTC version"
  let cmd = stock ++ ["--check", "--source-dir", src] ++ concat deps ++ words (stringField "opts" "" fields)
  (tmp, 0) <- System.run "mktemp -d" | _ => die "cannot create package build directory"
  ok <- verify graph src cmd (trim ver) (trim tmp)
  (_, status) <- System.Escaped.run ["rm", "-rf", trim tmp]
  pure (ok && status == 0)
run _ _ = do ignore (fPutStrLn stderr "expected one .ipkg path"); pure False
