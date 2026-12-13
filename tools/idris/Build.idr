-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Build

import Data.List
import Data.List1
import Data.Maybe
import Data.String
import System
import System.Directory
import System.File
import System.Escape
import Manifest
import Language.JSON
import Native
import Wasm
import ArchiveTest
import Packages

%default covering

-- The two compilers have distinct formats for installed modules.
data Host = Seed | Native

data Product = Configure | Runtime | MetalRunner | Install Host String
             | Emitter | Frontend | Proofs | ArchiveContracts | VerifyPrefix | SelfHost | WasmClient

record Environment where
  constructor Env
  root, api, scratch, timeout, preset : String
  core : List String

stock : Environment -> String
stock cfg = cfg.root ++ "/.toolchain/idris2"

store : Environment -> Host -> String
store cfg Seed = cfg.root ++ "/build/idris2-host"
store cfg Native = cfg.root ++ "/build/idris2"

seed : Environment -> List String
seed cfg =
  let host = store cfg Seed
      base = stock cfg ++ "/" ++ cfg.api in
  ["env", "IDRIS2_PREFIX=" ++ host, "IDRIS2_DATA=" ++ base ++ "/support",
   "IDRIS2_LIBS=" ++ base ++ "/lib",
   "IDRIS2_PACKAGE_PATH=" ++ host ++ "/" ++ cfg.api ++ ":" ++ base,
   stock cfg ++ "/bin/idris2", "--quiet"]

front, emit : String
front = "compiler/front/build/exec/idris-llvm-front"
emit = "compiler/uop/build/exec/idris-llvm"

property : String -> String -> IO JSON
property key path = do
  JObject fields <- packageInfo path | _ => die path
  Just val <- pure (lookup key fields) | _ => die ("missing " ++ key ++ " in " ++ path)
  pure val

field : String -> String -> IO String
field key path = do
  JString value <- property key path | _ => die ("expected text for " ++ key ++ " in " ++ path)
  pure value

dependency : JSON -> IO String
dependency (JObject [(name,_)]) = pure name
dependency _ = die "invalid package dependency"

manifest : String -> String
manifest "idris-llvm-checker" = "compiler/checker/idris-llvm-checker.ipkg"
manifest "idris-llvm-pipeline" = "compiler/uop/idris-llvm-pipeline.ipkg"
manifest "idris-llvm-emit" = "compiler/uop/idris-llvm-emit.ipkg"
manifest "idris-llvm-device" = "compiler/uop/idris-llvm-device.ipkg"
manifest lib = "libs/" ++ lib ++ "/" ++ lib ++ ".ipkg"

setting : String -> String -> IO String
setting key def = pure (fromMaybe def !(getEnv key))

environment : IO Environment
environment = do
  Just root <- currentDir | Nothing => die "missing working directory"
  Just work <- getEnv "IDRIS_LLVM_WORK" | Nothing => die "use ./dev"
  Just clock <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "timeout missing"
  (_,0) <- System.Escaped.run [clock,"60","sh","tools/verify-pins.sh","seed"]
    | _ => die "the installed Idris compiler failed verification"
  version <- field "version" ".toolchain/idris2/src/libs/prelude/prelude.ipkg"
  JArray deps <- property "depends" (manifest "idris-llvm-pipeline") | _ => die "missing dependencies"
  core <- filter (/= "base") <$> traverse dependency deps
  preset <- setting "PRESET" "dev"
  unless (elem preset ["dev","release","lint"]) $ die ("unknown PRESET " ++ preset)
  True <- setEnv "IDRIS_LLVM_RUNTIME_DIR" (root ++ "/build/" ++ preset ++ "/runtime") True
     | False => die "cannot set runtime directory"
  pure $ Env root ("idris2-" ++ version) work clock preset core

exec : Environment -> List String -> IO ()
exec cfg argv = do
  code <- System.runProcessingOutput putStr (escapeCmd ([cfg.timeout, "3600"] ++ argv))
  unless (code == 0) $ die ("command failed (" ++ show code ++ ") " ++ escapeCmd argv)

library : Environment -> String -> IO String
library cfg "prelude" = pure (stock cfg ++ "/src/libs/prelude/prelude.ipkg")
library cfg "base" = pure (stock cfg ++ "/src/libs/base/base.ipkg")
library cfg lib = pure (manifest lib)

directory : Environment -> Host -> String -> IO String
directory cfg which lib = do
  version <- field "version" !(library cfg lib)
  pure (store cfg which ++ "/" ++ cfg.api ++ "/" ++ lib ++ "-" ++ version)

verify : String -> String -> IO ()
verify path name = do
  actual <- field "name" (path ++ "/" ++ name ++ ".ipkg")
  unless (actual == name) $
    die ("invalid package " ++ path)

-- Stage one whole package. Never merge yesterday's modules into its result.
-- An installation failure leaves the live version intact.
publish : Environment -> String -> String -> IO ()
publish cfg fresh dest = do
  let old = cfg.scratch ++ "/previous"
  prior <- exists dest
  when prior $ exec cfg ["mv",dest,old]
  (_,status) <- System.run (escapeCmd ["mv",fresh,dest])
  unless (status == 0) $ do
    when prior $ exec cfg ["mv",old,dest]
    die ("cannot install " ++ dest)
  when prior $ exec cfg ["rm","-rf",old]

install : Environment -> Host -> String -> IO ()
install cfg host name = do
  dest <- directory cfg host name
  let stage = cfg.scratch ++ "/install"
  putStrLn ("Installing " ++ dest)
  exec cfg ["mkdir","-p",stage,store cfg host ++ "/" ++ cfg.api]
  cmd <- case host of
    Seed => pure $ seed cfg ++ ["--build-dir",stage ++ "/objects","--output-dir",stage ++ "/bin","--install",manifest name]
    Native => do
      file <- if elem name ["prelude","base"]
         then do
           let local = stage ++ "/" ++ name
           exec cfg ["cp","-R",stock cfg ++ "/src/libs/" ++ name,local]
           exec cfg ["rm","-rf",local ++ "/build"]
           pure (local ++ "/" ++ name ++ ".ipkg")
         else pure (manifest name)
      pure [front, "--prefix", store cfg Native, "--install-pkg",file]
  exec cfg (["env", "DESTDIR=" ++ stage] ++ cmd)
  verify (stage ++ dest) name
  publish cfg (stage ++ dest) dest
  exec cfg ["rm","-rf",stage]

execute : Environment -> Product -> IO ()
execute cfg Configure = exec cfg ["sh","tools/verify-pins.sh","llvm","sysroot"]
execute cfg Runtime = Native.runtime cfg.root (cfg.root ++ "/build/" ++ cfg.preset ++ "/runtime") cfg.timeout (exec cfg)
execute cfg MetalRunner = Native.metal cfg.root (cfg.root ++ "/build/" ++ cfg.preset ++ "/runtime") cfg.timeout (exec cfg)
execute cfg (Install host name) = install cfg host name
execute cfg Emitter = exec cfg (seed cfg ++ ["--build","compiler/uop/idris-llvm-emit.ipkg"])
execute cfg Frontend = exec cfg (seed cfg ++ ["--build","compiler/front/idris-llvm-front.ipkg"])
execute cfg Proofs = do
  exec cfg (seed cfg ++ ["--build","compiler/uop/idris-llvm-uop.ipkg"])
  exec cfg ["compiler/uop/build/exec/uop-check"]
execute cfg ArchiveContracts = do
  True <- ArchiveTest.run [cfg.root ++ "/build/" ++ cfg.preset ++ "/runtime/libidris_rt.a"]
    | False => die "runtime archive contracts failed"
  pure ()
execute cfg VerifyPrefix = do
  for_ (["prelude","base"] ++ cfg.core ++ ["idris-hash","idris-json"]) $ \name => do
    dest <- directory cfg Native name
    verify dest name
execute cfg SelfHost = do
  code <- System.runProcessingOutput putStr "sh tools/self.sh"
  unless (code == 0) $ die "self-hosting failed"
execute cfg WasmClient = do
  True <- Wasm.run [front,emit,store cfg Native] | False => die "Wasm64 contracts failed"
  pure ()

plan : Environment -> String -> Maybe (List Product)
plan cfg target =
  let core = map (Install Seed) cfg.core
      pipe = Install Seed "idris-llvm-pipeline"
      local = map (Install Native) (["prelude","base"] ++ cfg.core ++ ["idris-hash","idris-json"])
      host = [Install Seed "idris-llvm-checker", Install Seed "idris-json", Frontend]
      both = [Configure, Runtime] ++ core ++ [pipe, Emitter] ++ host ++ local
      deps = map (Install Native) ["idris-llvm-checker","idris-llvm-pipeline"] in
  case target of
    "configure" => Just [Configure]
    "runtime" => Just [Configure, Runtime]
    "metal-run" => Just [Configure, MetalRunner]
    "devices" => Just (core ++ [pipe] ++ map (Install Seed) ["idris-llvm-emit","idris-llvm-device","idris-array-device"])
    "emit" => Just (core ++ [pipe, Emitter])
    "front" => Just (core ++ [pipe] ++ host ++ local)
    "uop-check" => Just (core ++ [Proofs])
    "check-archive" => Just [ArchiveContracts]
    "verify-prefix" => Just [VerifyPrefix]
    "build" => Just both
    "test" => Just (both ++ [Proofs,ArchiveContracts,WasmClient])
    "wasm-test" => Just (both ++ [WasmClient])
    "self-deps" => Just (core ++ [pipe] ++ host ++ local ++ deps)
    "self" => Just (both ++ deps ++ [SelfHost])
    _ => Nothing

export
hostCommand : IO (List String)
hostCommand = do
  cfg <- environment
  pure ([cfg.timeout,"300"] ++ seed cfg)

export
checkPackage : List String -> IO Bool
checkPackage args = Packages.run !hostCommand args

export
runBuild : String -> IO ()
runBuild target = do
  cfg <- environment
  Just steps <- pure (plan cfg target) | Nothing => die ("unknown target " ++ target)
  traverse_ (execute cfg) steps
