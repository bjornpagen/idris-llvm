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
import SelfPlan
import Language.JSON
import Native
import Wasm
import ArchiveTest
import Packages

%default covering

-- The installed package description omits module membership and checking
-- options. Keep these inputs and the compiler identity with its interfaces.
record Recipe where
  constructor CheckedBy
  format, inputs, sha : String

data Program = Compiler | Proofs
data Package = Library String | Executable Program

packageName : Package -> String
packageName (Library name) = name
packageName (Executable Compiler) = "idris-llvm-front"
packageName (Executable Proofs) = "idris-llvm-uop"

data Product = Configure | Runtime | MetalRunner | Seed (List String) (List Program)
             | Install String | ArchiveContracts | VerifyPrefix | SelfHost | WasmClient

record Environment where
  constructor Env
  root, api, scratch, timeout, output, previous, runtimeDir : String
  core : List String

stock : Environment -> String
stock cfg = cfg.root ++ "/.toolchain/idris2"

hostStore : Environment -> String
hostStore cfg = cfg.output ++ "/host"

nativeStore : Environment -> String
nativeStore cfg = cfg.output ++ "/prefix"

-- A fresh prefix excludes withdrawn packages and older installed versions.
seed : Environment -> List String
seed cfg =
  let host = hostStore cfg
      base = stock cfg ++ "/" ++ cfg.api in
  ["env", "IDRIS2_PREFIX=" ++ host, "IDRIS2_DATA=" ++ base ++ "/support",
   "IDRIS2_LIBS=" ++ base ++ "/lib",
   "IDRIS2_PACKAGE_PATH=" ++ host ++ "/" ++ cfg.api ++ ":" ++ base,
   stock cfg ++ "/bin/idris2", "--quiet"]

compiler : Environment -> String
compiler cfg = cfg.output ++ "/exec/idris-llvm"

property : String -> String -> IO JSON
property key path = do
  JObject fields <- packageInfo path | _ => die path
  Just val <- pure (lookup key fields) | _ => die ("missing " ++ key ++ " in " ++ path)
  pure val

textField : String -> String -> JSON -> IO String
textField path key info = do
  JObject fields <- pure info | _ => die path
  Just (JString value) <- pure (lookup key fields) | _ => die ("expected text for " ++ key ++ " in " ++ path)
  pure value

field : String -> String -> IO String
field key path = textField path key !(packageInfo path)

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
  output <- setting "IDRIS_LLVM_HOSTED" ""
  previous <- setting "IDRIS_LLVM_PREVIOUS" ""
  runtime <- setting "IDRIS_LLVM_RUNTIME_DIR" (root ++ "/build/" ++ preset ++ "/runtime")
  pure $ Env root ("idris2-" ++ version) work clock output previous runtime core

exec : Environment -> List String -> IO ()
exec cfg argv = do
  code <- System.runProcessingOutput putStr (escapeCmd ([cfg.timeout, "3600"] ++ argv))
  unless (code == 0) $ die ("command failed (" ++ show code ++ ") " ++ escapeCmd argv)

packageDir : Environment -> String -> JSON -> IO String
packageDir cfg lib info = do
  version <- textField (manifest lib) "version" info
  pure ("/" ++ cfg.api ++ "/" ++ lib ++ "-" ++ version)

verify : String -> String -> IO ()
verify path name = do
  actual <- field "name" (path ++ "/" ++ name ++ ".ipkg")
  unless (actual == name) $
    die ("invalid package " ++ path)

recipe : Environment -> List String -> IO Recipe
recipe cfg names = do
  Just sha <- getEnv "IDRIS_LLVM_SHA256" | _ => die "missing SHA-256"
  let files = ".toolchain/idris2/provenance.json" :: map manifest names
  (inputs,0) <- System.Escaped.run ([cfg.timeout,"60",sha] ++ files)
    | _ => die "cannot identify seed manifests"
  (ttc,0) <- System.Escaped.run ([cfg.timeout,"60"] ++ seed cfg ++ ["--ttc-version"])
    | _ => die "cannot identify seed interface format"
  pure (CheckedBy (trim ttc) inputs sha)

validLine : String -> Bool
validLine line =
  case words line of
    [key,_] => length key == 64 && all isHexDigit (unpack key)
    _ => False

-- Only declared modules can be local. An emitter import therefore names
-- the installed pipeline, even though their source directories coincide.
projectFile : Environment -> Sources -> IO String
projectFile cfg pkg = do
  let stage = cfg.scratch ++ "/install"
      project = stage ++ "/src"
  copySources stage (project ++ "/" ++ pkg.dir) pkg
  exec cfg ["cp",manifest pkg.name,project]
  pure (project ++ "/" ++ pkg.name ++ ".ipkg")

restore : Environment -> Recipe -> Sources -> String -> String -> IO ()
restore cfg plan pkg suffix objects = do
  let dest = cfg.previous ++ suffix
      prior = dest ++ "/.seed"
  unless (null cfg.previous) $ when !(exists prior) $ do
    Right marker <- readFile prior | Left err => die (show err)
    unless (not (null marker) && all validLine (lines marker)) $
      die ("invalid seed installation: " ++ dest)
    when (marker == plan.inputs) $ do
      let files = concatMap (\f => [f ++ ".ttc", f ++ ".ttm"]) pkg.files
      copyDeclared cfg.scratch (dest ++ "/" ++ plan.format)
                         (objects ++ "/ttc/" ++ plan.format) files

complete : Environment -> Recipe -> String -> IO ()
complete cfg plan dest = do
  let path = dest ++ "/.seed"
  Right () <- writeFile path plan.inputs | Left err => die (show err)
  exec cfg [plan.sha,"--check","--status",path]

buildSeed : Environment -> Recipe -> Package -> IO ()
buildSeed cfg plan action = do
  let name = packageName action
      stage = cfg.scratch ++ "/install"
      suffix = case action of
        Executable Compiler => "/exec"
        Executable Proofs => "/check"
        Library _ => ""
      objects = case action of
        Library _ => stage ++ "/objects"
        Executable _ => cfg.output ++ suffix
  info <- packageInfo (manifest name)
  pkg <- readSources name info
  source <- projectFile cfg pkg
  let command = seed cfg ++ ["-Xcheck-hashes","--build-dir",objects,"--output-dir",objects]
  case action of
    Library _ => do
      dir <- packageDir cfg name info
      let dest = hostStore cfg ++ dir
      restore cfg plan pkg ("/host" ++ dir) objects
      exec cfg (command ++ ["--install",source])
      verify dest name
      complete cfg plan dest
    Executable program => do
      restore cfg plan pkg (suffix ++ "/ttc") objects
      exec cfg (command ++ ["--build",source])
      case program of
        Compiler => exec cfg ["sh","tools/chez-support.sh",objects ++ "/idris-llvm_app"]
        Proofs => exec cfg [objects ++ "/uop-check"]
      complete cfg plan (objects ++ "/ttc")
  exec cfg ["rm","-rf",stage]

-- Native interfaces have a distinct wire format. Always build their
-- declared sources in an empty directory and replace the installation.
install : Environment -> String -> IO ()
install cfg name = do
  info <- packageInfo (manifest name)
  suffix <- packageDir cfg name info
  let stage = cfg.scratch ++ "/install"
      dest = nativeStore cfg ++ suffix
  source <- projectFile cfg !(readSources name info)
  exec cfg ["mkdir","-p",nativeStore cfg ++ "/" ++ cfg.api]
  exec cfg [compiler cfg,"--prefix",nativeStore cfg,"--install-pkg",source]
  verify dest name
  exec cfg ["rm","-rf",stage]

execute : Environment -> Product -> IO ()
execute cfg Configure = exec cfg ["sh","tools/verify-pins.sh","llvm","sysroot"]
execute cfg Runtime = Native.runtime cfg.root cfg.runtimeDir cfg.timeout (exec cfg)
execute cfg MetalRunner = Native.metal cfg.root cfg.runtimeDir cfg.timeout (exec cfg)
execute cfg (Seed names programs) = do
  unless (cfg.output == cfg.scratch ++ "/hosted") (die "missing private package directory")
  exec cfg ["mkdir","-p",hostStore cfg ++ "/" ++ cfg.api]
  inputs <- recipe cfg names
  traverse_ (buildSeed cfg inputs . Library) names
  for_ programs $ \program => do
    let pkg = Executable program
    (root,0) <- System.Escaped.run [cfg.timeout,"60",inputs.sha,manifest (packageName pkg)]
      | _ => die "cannot identify seed executable"
    buildSeed cfg ({ inputs $= (++ root) } inputs) pkg
execute cfg (Install name) = install cfg name
execute cfg ArchiveContracts = do
  True <- ArchiveTest.run [cfg.runtimeDir ++ "/libidris_rt.a"]
    | False => die "runtime archive contracts failed"
  pure ()
execute cfg VerifyPrefix = do
  when (null cfg.output) (die "missing hosted compiler; run ./dev build")
  for_ (["prelude","base"] ++ cfg.core ++ ["typecomb","idris-hash","idris-json"]) $ \name => do
    suffix <- packageDir cfg name !(packageInfo (manifest name))
    verify (nativeStore cfg ++ suffix) name
execute cfg SelfHost = do
  code <- System.runProcessingOutput putStr "sh tools/self.sh"
  unless (code == 0) $ die "self-hosting failed"
execute cfg WasmClient = do
  True <- Wasm.run [compiler cfg,nativeStore cfg] | False => die "Wasm64 contracts failed"
  pure ()

plan : Environment -> String -> Maybe (List Product)
plan cfg target =
  let core = cfg.core
      deps = ["typecomb","idris-hash","idris-llvm-checker","idris-llvm-pipeline","idris-llvm-emit"]
      local = map Install (["prelude","base"] ++ core ++ ["typecomb","idris-hash","idris-json"])
      hosted = core ++ deps ++ ["idris-json"]
      build = [Configure, Runtime, Seed hosted [Compiler]] ++ local in
  case target of
    "configure" => Just [Configure]
    "runtime" => Just [Configure, Runtime]
    "metal-run" => Just [Configure, Runtime, MetalRunner]
    "devices" => Just [Seed (core ++ ["idris-llvm-pipeline","idris-llvm-emit","idris-llvm-device","idris-array-device"]) []]
    "compiler" => Just build
    "uop-check" => Just [Seed core [Proofs]]
    "check-archive" => Just [ArchiveContracts]
    "verify-prefix" => Just [VerifyPrefix]
    "build" => Just build
    "test" => Just ([Configure,Runtime,Seed hosted [Compiler,Proofs]] ++ local ++ [ArchiveContracts,WasmClient])
    "wasm-test" => Just (build ++ [WasmClient])
    "self" => Just [Configure, Runtime, Seed hosted [Compiler], SelfHost]
    _ => Nothing

export
hostCommand : IO (List String)
hostCommand = do
  cfg <- environment
  when (null cfg.output) (die "missing hosted packages")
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
