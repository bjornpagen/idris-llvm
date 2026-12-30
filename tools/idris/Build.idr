-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Build

import Data.Maybe
import Data.String
import System
import System.Directory
import System.File
import Manifest
import SelfPlan
import Language.JSON
import Native
import ArchiveTest
import Packages

%default covering

data Program = Compiler | Proofs
data Package = Library String | Executable Program

packageName : Package -> String
packageName (Library name) = name
packageName (Executable Compiler) = "idris-llvm-front"
packageName (Executable Proofs) = "idris-llvm-uop"

data Product = Configure | Rust2Idris | Runtime | MetalRunner | Seed (List String) (List Program)
             | InstallClients | ArchiveContracts | VerifyPrefix | SelfHost

record Environment where
  constructor Env
  root, api, scratch, timeout, output, runtimeDir : String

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
  output <- setting "IDRIS_LLVM_HOSTED" ""
  runtime <- setting "IDRIS_LLVM_RUNTIME_DIR" (root ++ "/build/dev/runtime")
  pure $ Env root ("idris2-" ++ version) work clock output runtime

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
  (ttcs, 0) <- System.run (escapeCmd ["find", path, "-type", "f", "-name", "*.ttc", "-size", "+0c"])
    | _ => die ("cannot inspect TTCs in " ++ path)
  when (null (lines ttcs)) $
    die ("missing non-empty TTCs in " ++ path)

-- Only declared modules can be local. An emitter import therefore names
-- the installed pipeline, even though their source directories coincide.
projectFile : Environment -> Sources -> IO String
projectFile cfg pkg = do
  let stage = cfg.scratch ++ "/install"
      project = stage ++ "/src"
  copySources stage (project ++ "/" ++ pkg.dir) pkg
  exec cfg ["cp",manifest pkg.name,project]
  pure (project ++ "/" ++ pkg.name ++ ".ipkg")

-- Stock Idris would keep the interfaces of a proof whose lemma stopped being
-- total, so every module is checked in an empty directory.
buildSeed : Environment -> Package -> IO ()
buildSeed cfg action = do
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
  source <- projectFile cfg !(readSources name info)
  let command = seed cfg ++ ["--build-dir",objects,"--output-dir",objects]
  case action of
    Library _ => do
      dir <- packageDir cfg name info
      let dest = hostStore cfg ++ dir
      exec cfg (command ++ ["--install",source])
      verify dest name
    Executable program => do
      exec cfg (command ++ ["--build",source])
      case program of
        Compiler => Native.chezSupport cfg.root cfg.runtimeDir (objects ++ "/idris-llvm_app") [] (exec cfg)
        Proofs => exec cfg [objects ++ "/uop-check"]
  exec cfg ["rm","-rf",stage]

-- Native interfaces have a distinct wire format. Always build their
-- declared sources in an empty directory and replace the installation.
install : Environment -> String -> IO ()
install cfg name = do
  source <- projectFile cfg !(readSources name !(packageInfo (manifest name)))
  exec cfg [compiler cfg,"--no-lto-cache","--prefix",nativeStore cfg,"--install-pkg",source]
  exec cfg ["rm","-rf",cfg.scratch ++ "/install"]

execute : Environment -> Product -> IO ()
execute cfg Configure = exec cfg ["sh","tools/verify-pins.sh","llvm","sysroot"]
execute cfg Rust2Idris = ignore (Native.buildRust2Idris cfg.root cfg.timeout (exec cfg))
execute cfg Runtime = Native.runtime cfg.root cfg.runtimeDir cfg.timeout (exec cfg)
execute cfg MetalRunner = Native.metal cfg.root cfg.runtimeDir cfg.timeout (exec cfg)
execute cfg (Seed roots programs) = do
  unless (cfg.output == cfg.scratch ++ "/hosted") (die "missing private package directory")
  exec cfg ["mkdir","-p",hostStore cfg ++ "/" ++ cfg.api]
  let binaries = map (packageName . Executable) programs
  packages <- packageOrder (roots ++ binaries)
  let names = filter (\n => not (elem n ("prelude" :: "base" :: binaries))) (map (.name) packages)
  traverse_ (buildSeed cfg . Library) names
  traverse_ (buildSeed cfg . Executable) programs
execute cfg InstallClients = traverse_ (install cfg . (.name)) !(packageOrder clientRoots)
execute cfg ArchiveContracts = do
  True <- ArchiveTest.run [cfg.runtimeDir ++ "/libidris_rt.a"]
    | False => die "runtime archive contracts failed"
  pure ()
execute cfg VerifyPrefix = do
  when (null cfg.output) (die "missing hosted compiler; run ./dev build")
  packages <- packageOrder clientRoots
  for_ packages $ \pkg => do
    let name = pkg.name
    suffix <- packageDir cfg name !(packageInfo (manifest name))
    verify (nativeStore cfg ++ suffix) name
  -- Only the installed compiler knows which generation of each package
  -- is active. Read every declared module through one ordinary client.
  let source = cfg.scratch ++ "/VerifyPrefix.idr"
      asModule = \file => "import " ++ pack (map (\c => if c == '/' then '.' else c) (unpack file))
      header = map asModule (concatMap (.files) packages)
  Right () <- writeFile source (unlines ("module VerifyPrefix" :: header))
    | Left err => die (show err)
  exec cfg ([compiler cfg,"--prefix",nativeStore cfg,"--check"] ++
            concatMap (\pkg => ["-p",pkg.name]) packages ++ [source])
execute cfg SelfHost = do
  code <- System.runProcessingOutput putStr "sh tools/self.sh"
  unless (code == 0) $ die "self-hosting failed"

plan : String -> Maybe (List Product)
plan target =
  let build = [Configure, Rust2Idris, Runtime, Seed clientRoots [Compiler], InstallClients] in
  case target of
    "configure" => Just [Configure]
    "rust2idris" => Just [Rust2Idris]
    "runtime" => Just [Configure, Rust2Idris, Runtime]
    "metal-run" => Just [Configure, Rust2Idris, Runtime, MetalRunner]
    "devices" => Just [Seed ["idris-array-device", "idris-ml-metal"] []]
    "compiler" => Just build
    "uop-check" => Just [Seed [] [Proofs]]
    "check-archive" => Just [ArchiveContracts]
    "verify-prefix" => Just [VerifyPrefix]
    "build" => Just build
    "test" => Just [Configure,Rust2Idris,Runtime,Seed clientRoots [Compiler,Proofs],InstallClients]
    "self" => Just [Configure, Rust2Idris, Runtime, Seed clientRoots [Compiler], SelfHost]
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
  Just steps <- pure (plan target) | Nothing => die ("unknown target " ++ target)
  traverse_ (execute cfg) steps
