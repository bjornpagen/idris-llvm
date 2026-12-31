-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Bench.Compile

import Bench.Measure
import Contracts.Process
import Data.List
import Data.String
import Language.JSON
import System
import System.File

%default covering

data Compiler
  = Native String
  | Clang String (List String) (List String)

environment : String -> IO String
environment key = do
  Just value <- getEnv key | Nothing => die ("missing " ++ key)
  pure value

query : List String -> IO String
query args = output ([!(environment "IDRIS_LLVM_TIMEOUT"),"30"] ++ args)

tool : String -> String -> IO String
tool root action = query
  ["sh","-c","root=$1; . \"$root/tools/toolchain.sh\" && " ++ action,"bench",root]

-- Resolve the publication link once, before recording provenance. Workers
-- inherit this immutable directory even if a new stage is published.
snapshot : String
snapshot = "IDRIS_LLVM_BENCH_RELEASE"

export
acquire : IO ()
acquire = do
  root <- environment "IDRIS_LLVM_ROOT"
  path <- tool root "use_native_compiler && printf '%s' \"$release\""
  True <- setEnv snapshot path True | False => die "cannot pass compiler release to workers"
  pure ()

release : String -> List String
release dir =
  ["env","IDRIS_LLVM_RUNTIME_DIR=" ++ dir ++ "/build/dev/runtime"]

compiler : String -> String -> IO Compiler
compiler root cid = do
  let clang = root ++ "/.toolchain/llvm/bin/clang"
  case cid of
    "idris-llvm" => Native <$> environment snapshot
    "c" => do
      dir <- environment snapshot
      let driver = release dir ++ [dir ++ "/stage3/idris-llvm"]
      cpu <- query (driver ++ ["--print-cpu-flags"])
      link <- query (driver ++ ["--tool-processes=1","--print-link-flags"])
      -- The driver appends an absolute GMP archive path after all switches.
      -- The only C client requiring it is pidigits.
      pure (Clang clang (["-O3"] ++ words cpu ++ ["-ffp-contract=off"])
                  (takeWhile (isPrefixOf "-") (words link)))
    _ => die ("unknown benchmark compiler " ++ cid)

emitFlags : List String
emitFlags = ["--tool-processes=1","--no-lto-cache"]

gmp : String -> Compiler -> List String
gmp base (Clang _ _ _) = ["-I",base ++ "/include",base ++ "/lib/libgmp.a"]
gmp _ _ = []

version : String -> IO JSON
version exe = do
  line :: _ <- lines <$> query [exe,"--version"] | _ => die ("no version from " ++ exe)
  pure (JString line)

export
flags : String -> IO JSON
flags cid = do
  root <- environment "IDRIS_LLVM_ROOT"
  c <- compiler root cid
  let extra = cast {to=JSON} (gmp (root ++ "/.toolchain/sysroot/usr") c)
  case c of
    Native dir => do
      let exe = dir ++ "/stage3/idris-llvm"
      triple <- query (release dir ++ [exe,"--print-target-triple"])
      pure $ JObject [("compiler_path",JString exe),
                      ("target_triple",JString triple),("flags",cast emitFlags)]
    Clang clang opts link =>
      pure $ JObject [("clang_version",!(version clang)),("clang_path",JString clang),
                      ("c_flags",cast opts),("link_flags",cast link),("pidigits",extra)]

-- Variants share the same physical C input. Their Idris program,
-- packages, measurements and result directory belong to the requested task.
baseline : String -> String
baseline "fannkuch-linear" = "fannkuch-redux"
baseline "spectral-norm-linear" = "spectral-norm"
baseline "json-bytes" = "json-hand"
baseline "json-comb" = "json-hand"
baseline "json-linear" = "json-hand"
baseline name = name

arguments : String -> String -> Compiler -> IO (List String)
arguments root name c = do
  let src = root ++ "/bench/" ++ name
      ref = root ++ "/bench/" ++ baseline name
      pi = if name == "pidigits" then gmp (root ++ "/.toolchain/sysroot/usr") c else []
  pkgs <- words <$> optional (src ++ "/packages")
  let packages = concatMap (\p => ["-p",p]) pkgs
      input = ["--source-dir",src,src ++ "/Main.idr"]
  pure $ case c of
    Native path => release path ++ [path ++ "/stage3/idris-llvm","--prefix",path ++ "/stage3/prefix"] ++
                   emitFlags ++ packages ++ ["-o","prog"] ++ input
    Clang clang opts link => clang :: opts ++ [ref ++ "/main.c","-o","prog"] ++ link ++ pi

export
build : String -> String -> String -> String -> IO Bool
build dir name cid seconds = do
  root <- environment "IDRIS_LLVM_ROOT"
  timer <- environment "IDRIS_LLVM_TIMEOUT"
  Just secs <- pure (parsePositive seconds) | _ => die "invalid build timeout"
  mkdir dir
  ignore (output ["rm","-f",dir ++ "/prog"])
  argv <- arguments root name !(compiler root cid)
  start <- now
  result <- invoke (Limit timer secs) "compile" dir "/dev/null" (dir ++ "/compile.out") (dir ++ "/compile.err") argv
  save (dir ++ "/build-ms") (show !(elapsed start))
  let Right step = result
    | Left reason => do ignore (fPutStrLn stderr (snd (report reason))); pure False
  0 <- pure step.status | code => do
    ignore (fPutStrLn stderr ("compile exited " ++ show code ++ "\n" ++ !(diagnostic step)))
    pure False
  exists (dir ++ "/prog")
