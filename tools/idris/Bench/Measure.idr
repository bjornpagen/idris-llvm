-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Bench.Measure

import Bench.Options
import Contracts.Process
import Data.List
import Data.Maybe
import Data.String
import Language.JSON
import System
import System.Escape
import System.File

%default covering

public export
record Session where
  constructor Game
  opts : Options
  dir, dest, timer, hash, root, tool : String

export
save : String -> String -> IO ()
save path body = do
  Right () <- writeFile path body | Left e => die (path ++ ": " ++ show e)
  pure ()

export
output : List String -> IO String
output argv = do
  (s,0) <- System.Escaped.run argv | (_,rc) => die (escapeCmd argv ++ " exit " ++ show rc)
  pure (trim s)

export
mkdir : String -> IO ()
mkdir path = ignore (output ["mkdir","-p",path])

export
folder : Session -> String -> String -> String
folder g name cid = fromMaybe g.dir g.opts.prebuilt ++ "/" ++ name ++ "/" ++
                    (if cid == "idris-llvm" then "ours" else cid)

export
input : Session -> String -> IO (Either Outcome String)
input g name = do
  let src = "bench/" ++ name ++ "/input"
  True <- exists src | False => do
    [generator,arg] <- words <$> optional (src ++ "-from")
      | _ => pure (Left (Failed "missing or invalid input"))
    True <- pure (elem generator ["fasta","json-lines"] && all isDigit (unpack arg))
      | False => pure (Left (Failed ("bad input generator for " ++ name)))
    let dir = g.dir ++ "/inputs/" ++ generator ++ "-" ++ arg
    let path = dir ++ "/out"
    False <- exists path | True => pure (Right path)
    mkdir dir
    save (dir ++ "/size") (arg ++ "\n")
    let cmd = [folder g generator "c" ++ "/prog"]
    let budget = Limit g.timer (1000000 * cast g.opts.timeout) Nothing
    let label = "input generator " ++ generator
    Right step <- invoke budget label "." (dir ++ "/size") (dir ++ "/temp") (dir ++ "/err") cmd
      | Left e => pure (Left e)
    0 <- pure step.status | n => pure (Left (Failed (label ++ " exit " ++ show n ++ " " ++ !(optional step.errors))))
    (_,0) <- System.Escaped.run ["test","-s",dir ++ "/temp"] | _ => pure (Left (Failed (label ++ " produced no data")))
    ignore (output ["mv",dir ++ "/temp",path])
    pure (Right path)
  pure (Right src)

export
elapsed : Integer -> IO Double
elapsed start = pure (cast (!(now) - start) / 1000.0)

median : List Double -> Double
median xs =
  let k : Integer = cast (length xs)
      center = drop (minus (cast (div k 2)) (if mod k 2 == 0 then 1 else 0)) (sort xs) in
  case center of
    x :: y :: _ => if mod k 2 == 0 then (x + y) / 2.0 else x
    [x] => x
    [] => 0

timed : Budget -> String -> String -> String -> IO (Either Outcome Double)
timed budget exe src dir = do
  t <- now
  Right step <- invoke budget exe "." src "/dev/null" (dir ++ "/err") [exe]
    | Left e => pure (Left e)
  dt <- elapsed t
  pure (if step.status == 0 then Right dt else Left (Failed ("exit " ++ show step.status)))

samples : Budget -> String -> String -> String -> Nat -> IO (Either Outcome (List Double))
samples _ _ _ _ Z = pure (Right [])
samples b exe src dir (S n) = do
  Right t <- timed b exe src dir | Left e => pure (Left e)
  pure (map (t ::) !(samples b exe src dir n))

failure : String -> String -> String -> JSON
failure cid state msg = JObject [("compiler",JString cid),("status",JString state),("error",JString msg)]

export
problem : String -> Outcome -> JSON
problem cid (TimedOut msg) = failure cid "timeout" msg
problem cid e = failure cid "run_fail" (snd (report e))

lookupName : String -> JSON -> String
lookupName key dataRow = case Language.JSON.Data.lookup key dataRow of
  Just (JString s) => s
  _ => ""

export
ok : JSON -> Bool
ok x = lookupName "status" x == "ok"

size : String -> IO Double
size file = do
  n :: _ <- words <$> output ["wc","-c",file] | _ => die ("unknown size: " ++ file)
  pure (cast n)

export
measure : Session -> String -> String -> String -> Maybe JSON -> IO JSON
measure g name cid src ref = do
  let bin = folder g name cid ++ "/prog"
  let dir = g.dir ++ "/runs/" ++ name ++ "/" ++ cid
  mkdir dir
  let o = g.opts
  let limit = if cid == "chez" && o.chez > 0 then o.chez else o.timeout
  let budget = Limit g.timer (1000000 * cast limit) Nothing
  let file = dir ++ "/stdout"
  let mem = dir ++ "/peak"
  let err = dir ++ "/err"
  let bad = failure cid "run_fail"
  True <- exists bin | False => pure (failure cid "build_fail" ("missing " ++ bin))
  start <- now
  Right step <- invoke budget bin "." src file err
      ["sh","-c",". tools/host.sh; peak_memory \"$@\"","memory",mem,bin]
    | Left e => pure (problem cid e)
  dt <- elapsed start
  unless (step.status == 0) (ignore (removeFile file))
  0 <- pure step.status | n => pure (bad ("exit " ++ show n ++ " " ++ !(optional err)))
  Just peak <- parsePositive {a=Integer} . trim <$> optional mem
    | Nothing => pure (bad "memory measurement missing")
  sha :: _ <- words <$> output [g.hash,file] | [] => pure (bad "missing digest")
  count <- size file
  ignore (removeFile file)
  let exact = case ref of
        Nothing => Nothing
        Just other => Just (lookupName "stdout_sha256" other == sha &&
                            Language.JSON.Data.lookup "stdout_bytes" other == Just (JNumber count))
  let facts = [("compiler",JString cid),("peak_mem_kib",JNumber (cast peak)),
               ("stdout_sha256",JString sha),("stdout_bytes",JNumber count),
               ("exact_match",maybe JNull JBoolean exact)]
  False <- pure (exact == Just False)
    | True => pure (JObject (("status",JString "mismatch") :: ("error",JString "stdout differs from C") :: facts))
  let fast = dt < cast o.slow * 1000
  let runs = if fast then o.runs else if dt >= 10000 then 1 else min 2 o.runs
  Right _ <- samples budget bin src dir (if fast then minus o.warmups 1 else 0)
    | Left e => pure (problem cid e)
  Right times <- samples budget bin src dir runs | Left e => pure (problem cid e)
  let low :: _ = sort times | [] => pure (bad "no timed runs")
  buildTime <- parseDouble . trim <$> optional (folder g name cid ++ "/build-ms")
  sz <- if cid == "chez" then pure JNull else do
          let copy = dir ++ "/stripped"
          (_,rc) <- System.Escaped.run [g.root ++ "/.toolchain/llvm/bin/llvm-strip","-o",copy,bin]
          if rc == 0 then pure (JNumber (!(size copy) / 1024)) else pure JNull
  pure $ JObject (facts ++ [("status",JString "ok"),("error",JString ""),("compile_ms",maybe JNull JNumber buildTime),
                            ("binary_kib",sz),("runs_ms",cast times),("min_ms",JNumber low),("median_ms",JNumber (median times))])
