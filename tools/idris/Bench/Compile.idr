-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Bench.Compile

import Bench.Measure
import Contracts.Process
import Data.List
import Data.String
import Language.JSON
import Manifest
import System
import System.File

%default covering

data Compiler
  = Native String
  | Clang String (List String) (List String)
  | Rust String (List String)
  | Chez String String String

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
acquire : List String -> IO ()
acquire compilers = when (elem "idris-llvm" compilers || elem "c" compilers) $ do
  root <- environment "IDRIS_LLVM_ROOT"
  path <- tool root "use_native_compiler && printf '%s' \"$IDRIS_LLVM_ROOT\""
  True <- setEnv snapshot path True | False => die "cannot pass compiler release to workers"
  pure ()

release : String -> List String
release dir =
  ["env","IDRIS_LLVM_ROOT=" ++ dir,"IDRIS_LLVM_RUNTIME_DIR=" ++ dir ++ "/build/dev/runtime"]

compiler : String -> String -> IO Compiler
compiler root cid = do
  let tc = root ++ "/.toolchain"
      clang = tc ++ "/llvm/bin/clang"
  case cid of
    "idris-llvm" => Native <$> environment snapshot
    "c" => do
      dir <- environment snapshot
      let driver = release dir ++ [dir ++ "/stage3/idris-llvm"]
      cpu <- query (driver ++ ["--print-cpu-flags"])
      link <- query (driver ++ ["--print-link-flags"])
      -- The driver appends an absolute GMP archive path after all switches.
      -- The only C client requiring it is pidigits.
      pure (Clang clang (["-O3"] ++ words cpu ++ ["-ffp-contract=off"])
                  (takeWhile (isPrefixOf "-") (words link)))
    "rust" => do
      rustc <- tool root "project_rustc"
      pure (Rust rustc ["--edition=2024","-Copt-level=3","-Ctarget-cpu=native","-Clto=fat",
                        "-Ccodegen-units=1","-Cpanic=abort","-Clinker=" ++ clang])
    "chez" => do
      info <- packageInfo (tc ++ "/idris2/src/libs/prelude/prelude.ipkg")
      Just (JString ver) <- pure (lookup "version" info) | _ => die "missing prelude version"
      let api = "/idris2-" ++ ver
      pure (Chez (tc ++ "/idris2") (tc ++ "/chez/bin/scheme")
                 (root ++ "/build/idris2-host" ++ api ++ ":" ++ tc ++ "/idris2" ++ api))
    _ => die ("unknown benchmark compiler " ++ cid)

chezFlags, emitFlags : List String
chezFlags = ["--quiet","--no-color","--cg","chez"]
emitFlags = ["--no-lto-cache"]

gmp : String -> Compiler -> List String
gmp base (Clang _ _ _) = ["-I",base ++ "/include",base ++ "/lib/libgmp.a"]
gmp base (Rust _ _) = ["-L","native=" ++ base ++ "/lib"]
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
      let back = dir ++ "/stage3/idris-llvm"
      triple <- query (release dir ++ [back,"--print-target-triple"])
      pure $ JObject [("frontend_path", JString (back ++ "-front")),("backend_path", JString back),
                      ("target_triple",JString triple),("flags",cast emitFlags)]
    Clang clang opts link =>
      pure $ JObject [("clang_version",!(version clang)),("clang_path",JString clang),
                      ("c_flags",cast opts),("link_flags",cast link),("pidigits",extra)]
    Rust rustc opts =>
      pure $ JObject [("rustc_version",!(version rustc)),("rustc_path",JString rustc),
                      ("rust_flags",cast opts),("pidigits",extra)]
    Chez stock scheme _ =>
      pure $ JObject [("idris2_version",!(version (stock ++ "/bin/idris2"))),
                      ("chez_version",!(version scheme)),("flags",cast chezFlags)]

commands : String -> String -> String -> Compiler -> IO (List (String,List String))
commands root name dir c = do
  let src = root ++ "/bench/" ++ name
      pi = if name == "pidigits" then gmp (root ++ "/.toolchain/sysroot/usr") c else []
  pkgs <- words <$> optional (src ++ "/packages")
  let packages = concatMap (\p => ["-p",p]) pkgs
      input = ["--source-dir",src,src ++ "/Main.idr"]
  pure $ case c of
    Native path =>
      let back = path ++ "/stage3/idris-llvm" in
      [("front", release path ++ [back ++ "-front","--prefix",path ++ "/prefix"] ++
                 packages ++ ["-o","prog.uir"] ++ input),
       ("compile", release path ++ [back] ++ emitFlags ++ ["prog.uir","-o","prog"])]
    Clang clang opts link =>
      [("compile", clang :: opts ++ [src ++ "/main.c","-o","prog"] ++ link ++ pi)]
    Rust rustc opts =>
      [("compile", rustc :: opts ++ [src ++ "/main.rs","-o","prog"] ++ pi)]
    Chez stock scheme paths =>
      [("compile", ["env","IDRIS2_PREFIX=" ++ stock,"IDRIS2_PACKAGE_PATH=" ++ paths,
                    "CHEZ=" ++ scheme, stock ++ "/bin/idris2"] ++ chezFlags ++ packages ++
                   ["--output-dir",dir,"-o","prog"] ++ input)]

compile : Budget -> String -> List (String,List String) -> IO Bool
compile limit dir [] = exists (dir ++ "/prog")
compile limit dir ((stage,argv) :: rest) = do
  let log = dir ++ "/" ++ stage
  Right step <- invoke limit stage dir "/dev/null" (log ++ ".out") (log ++ ".err") argv
    | Left reason => do ignore (fPutStrLn stderr (snd (report reason))); pure False
  0 <- pure step.status | code => do
    ignore (fPutStrLn stderr (stage ++ " exited " ++ show code ++ "\n" ++ !(diagnostic step)))
    pure False
  compile limit dir rest

export
build : String -> String -> String -> String -> IO Bool
build dir name cid seconds = do
  root <- environment "IDRIS_LLVM_ROOT"
  timer <- environment "IDRIS_LLVM_TIMEOUT"
  Just secs <- pure (parsePositive {a=Integer} seconds) | _ => die "invalid build timeout"
  mkdir dir
  ignore (output ["rm","-f",dir ++ "/prog"])
  jobs <- commands root name dir !(compiler root cid)
  start <- now
  ok <- compile (Limit timer (1000000 * secs) Nothing) dir jobs
  save (dir ++ "/build-ms") (show !(elapsed start))
  pure ok
