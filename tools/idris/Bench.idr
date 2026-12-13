-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Bench

import Bench.Compile
import Bench.Measure
import Bench.Options
import Bench.Report
import Contracts.Process
import Data.List
import Data.Maybe
import Data.String
import Language.JSON
import System
import System.Escape
import System.File

%default covering

env : String -> IO String
env key = do
  Just value <- getEnv key | Nothing => die ("missing " ++ key)
  pure value

-- The workers finish and close their logs before the first timed run.
compile : Session -> List (String,String) -> IO ()
compile g [] = pure ()
compile g jobs = do
  let (batch,rest) = splitAt g.opts.jobs jobs
  workers <- for batch $ \(name,cid) => do
    let dir = folder g name cid
    mkdir dir
    let cmd = [g.tool,"bench-build",dir,name,cid,show g.opts.compile]
    Right h <- popen (escapeCmd cmd ++ " >" ++ escapeArg (dir ++ "/build.log") ++ " 2>&1") Read
      | Left err => die ("cannot launch build: " ++ show err)
    pure (dir,h)
  for_ workers $ \(dir,h) => do
    status <- pclose h
    unless (status == 0) $ do
      ignore (removeFile (dir ++ "/prog"))
      putStrLn ("build failed, see " ++ dir ++ "/build.log")
  compile g rest

directoryFor : String -> IO String
directoryFor path = do
  mkdir path
  output ["mktemp","-d",path ++ "/game.XXXXXXXX"]

-- Missing or failed baselines cannot give a matching comparison.
row : Session -> Spec -> IO (Bool,JSON)
row g (name,group,description) = do
  putStrLn ("Measuring " ++ name)
  let compilers = g.opts.compilers
  source <- input g name
  let run = \cid,ref => case source of
        Right file => measure g name cid file ref
        Left e => pure (problem cid e)
  base <- if elem "c" compilers then Just <$> run "c" Nothing else pure Nothing
  entries <- for compilers $ \cid => do
    let reference = base >>= \b => if ok b then Just b else Nothing
    result <- if cid == "c" then pure (fromMaybe JNull base) else run cid reference
    pure (cid,result)
  let path = "bench/" ++ name ++ "/"
  literal <- exists (path ++ "input")
  spec <- optional (path ++ if literal then "input" else "input-from")
  packages <- optional (path ++ "packages")
  pure (all (ok . snd) entries,JObject
       [("name",JString name),("category",JString group),("description",JString description),
        ("is_official",JBoolean (group == "official")),("packages",cast (words packages)),
        ("input_kind",JString (if literal then "literal" else "generator")),
        ("input_spec",JString (trim spec)),("results",JObject entries)])

provenance : Session -> IO JSON
provenance g = do
  let o = g.opts
  host <- output ["uname","-srm"]
  utc <- output ["date","-u","+%Y-%m-%d %H:%M UTC"]
  metric <- output ["sh","-c",". tools/host.sh; echo \"$memory_metric\""]
  infos <- if isJust o.prebuilt then pure [] else
            for o.compilers $ \cid => do info <- flags cid; pure (cid,info)
  (rev,code) <- System.run "git rev-parse HEAD 2>/dev/null"
  pure (JObject [("timestamp_utc",JString utc),("os",JString host),("memory_metric",JString metric),
                 ("git_revision",if code == 0 then JString (trim rev) else JNull),
                 ("compilers",cast o.compilers),("toolchains",JObject infos),
                 ("runs",JNumber (cast o.runs)),("warmups",JNumber (cast o.warmups)),
                 ("slow_threshold_s",JNumber (cast o.slow)),("suite",JString o.suite),
                 ("timeout_s",JNumber (cast o.timeout)),("chez_timeout_s",JNumber (cast o.chez)),
                 ("prebuilt_dir",maybe JNull JString o.prebuilt)])

session : Options -> IO Session
session opts = do
  root <- env "IDRIS_LLVM_ROOT"
  let path = if isPrefixOf "/" opts.work then opts.work else root ++ "/" ++ opts.work
  dir <- directoryFor path
  let dest = if null opts.recordDir then dir else opts.recordDir
  mkdir dest
  putStrLn ("Artifacts: " ++ dir)
  pure (Game opts dir dest !(env "IDRIS_LLVM_TIMEOUT") !(env "IDRIS_LLVM_SHA256") root !(env "IDRIS_LLVM_TOOL"))

export
run : List String -> IO Bool
run ["--help"] = do
  putStrLn "./dev bench [--suite official|unofficial|all] [--compilers idris-llvm,c,rust,chez] [--record DIR] [--prebuilt-dir DIR] [--runs N] [--jobs N] [NAME...]"
  putStrLn "./dev bench --from-json FILE [--record DIR]"
  pure True
run args = do
  let Right o = options defaults args | Left msg => die msg
  let Right specs = select o | Left msg => die msg
  g <- session o
  let html = g.dest ++ "/report.html"
  let Nothing = o.report | Just path => render path html
  jobs <- if isJust o.prebuilt then pure [] else do
    jobs <- for specs $ \(name,_,_) => do
      gen <- words <$> optional ("bench/" ++ name ++ "/input-from")
      let needs = case gen of
            [dep,_] => if elem dep ["fasta","json-lines"] then [(dep,"c")] else []
            _ => []
      pure (needs ++ map (name,) o.compilers)
    pure (nub (concat jobs))
  unless (null jobs) $ acquire (map snd jobs)
  info <- provenance g
  compile g jobs
  rows <- traverse (row g) specs
  let path = g.dest ++ "/results.json"
  let result = JObject [("schema_version",JNumber 3),("provenance",info),("benchmarks",JArray (map snd rows))]
  save path (format 2 result ++ "\n")
  rendered <- render path html
  pure (rendered && all fst rows)
