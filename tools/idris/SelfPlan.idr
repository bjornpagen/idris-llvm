-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module SelfPlan

import Data.List
import Data.String
import Language.JSON
import Manifest
import System
import System.Directory
import System.File

%default covering

invoke : List String -> IO ()
invoke args = do
  (_, 0) <- System.Escaped.run args
    | (out, code) => die ("command failed (" ++ show code ++ ") " ++ escapeCmd args ++ "\n" ++ out)
  pure ()

stem : String -> String
stem name = pack (map (\c => if c == '.' then '/' else c) (unpack name))

public export
record Sources where
  constructor Declared
  name, dir : String
  files, imports : List String

readSourcesFrom : (path : String) -> JSON -> IO Sources
readSourcesFrom path info = do
  Just (JString actual) <- pure (lookup "name" info) | _ => die ("missing name in " ++ path)
  Just (JArray mods) <- pure (lookup "modules" info) | _ => die ("missing modules in " ++ path)
  Just (JArray deps) <- pure (lookup "depends" info) | _ => die ("missing dependencies in " ++ path)
  let dir = case lookup "sourcedir" info of
        Just (JString src) => src
        _ => "."
  files <- for mods $ \m => case m of
    JString mod => pure (stem mod)
    _ => die ("invalid module in " ++ path)
  when (null files) (die ("empty package " ++ path))
  pure (Declared actual dir files !(traverse dependency deps))

export
readSources : String -> JSON -> IO Sources
readSources name info = do
  let path = manifest name
  pkg <- readSourcesFrom path info
  unless (pkg.name == name) (die ("wrong package in " ++ path))
  pure pkg

-- Resolve each manifest once. The active path distinguishes a cycle from
-- another edge to a previously frozen dependency.
collectWith : (String -> String) -> List String -> List Sources -> String -> IO (List Sources)
collectWith resolve path done name = do
  when (elem name path) (die ("package cycle " ++ show (reverse (name :: path))))
  if any ((== name) . (.name)) done then pure done else do
    let mpath = resolve name ++ "/" ++ name ++ ".ipkg"
    pkg <- readSourcesFrom mpath !(packageInfo mpath)
    unless (pkg.name == name) (die ("wrong package in " ++ mpath))
    prior <- foldlM (collectWith resolve (name :: path)) done pkg.imports
    pure (pkg :: prior)

-- The client libraries are public even when the compiler stops using one.
export
clientRoots : List String
clientRoots = ["idris-linear","idris-array","idris-concurrency","typecomb","idris-hash","idris-json",
               "idris-ml","idris-ml-cpu","idris-contrib"]

packageOrderWith : (String -> String) -> List String -> IO (List Sources)
packageOrderWith resolve roots = reverse <$> foldlM (collectWith resolve []) [] ("prelude" :: "base" :: roots)

export
packageOrder : List String -> IO (List Sources)
packageOrder = packageOrderWith location

-- The pipeline and emitter share a source directory. Snapshot only the
-- declared files, so a local source cannot shadow an installed dependency.
copyDeclared : String -> String -> String -> List String -> IO ()
copyDeclared dir src dest files = do
  let archive = dir ++ "/sources.tar"
  invoke ["mkdir", "-p", dest]
  invoke (["tar","-chf",archive,"-C",src] ++ files)
  invoke ["tar","-xf",archive,"-C",dest]
  invoke ["rm",archive]

expectedInterfacesOf : Sources -> String
expectedInterfacesOf pkg = unlines (sort (map (++ ".ttc") pkg.files))

||| The number of a checker built from the sources in `own`. It follows from the
||| bytes of those files, of the libraries they use and of all their manifests,
||| which name and order them, so no path or time enters it.
checkerIdentityWith : (shaCmd : List String) -> (resolve : String -> String) -> (scratch, own : String) -> IO String
checkerIdentityWith shaCmd resolve scratch own = do
  let digests : List String -> IO (List String)
      digests files = do
        (out, 0) <- System.Escaped.run (shaCmd ++ files) | _ => die "cannot identify the checker's sources"
        pure (map (substr 0 64) (lines out))
      list = scratch ++ "/checker.sha256"
      from = \pkg => if pkg.name == "idris-llvm-checker" then own else resolve pkg.name ++ "/" ++ pkg.dir
      inputs = \pkg => (resolve pkg.name ++ "/" ++ pkg.name ++ ".ipkg") :: map (\file => from pkg ++ "/" ++ file ++ ".idr") pkg.files
  Right () <- writeFile list (unlines !(digests (concatMap inputs !(packageOrderWith resolve ["idris-llvm-checker"]))))
    | Left err => die (show err)
  [digest] <- digests [list] | _ => die "cannot identify the checker"
  pure ("0x" ++ substr 0 15 digest)

export
checkerIdentity : (scratch, own : String) -> IO String
checkerIdentity scratch own = do
  Just sha <- getEnv "IDRIS_LLVM_SHA256" | _ => die "missing SHA-256"
  let cmd = words sha
  when (null cmd) (die "empty IDRIS_LLVM_SHA256")
  checkerIdentityWith cmd location scratch own

export
copySources : String -> String -> Sources -> IO ()
copySources dir dest pkg = do
  copyDeclared dir (location pkg.name ++ "/" ++ pkg.dir) dest (map (++ ".idr") pkg.files)
  when (pkg.name == "idris-llvm-checker") $ do
    identity <- checkerIdentity dir dest
    Right () <- appendFile (dest ++ "/Core/Identity.idr") ("ttcVersion = " ++ identity ++ "\n")
      | Left err => die (show err)
    pure ()

writeText : String -> String -> IO ()
writeText path body = do
  Right () <- writeFile path body | Left err => die (path ++ ": " ++ show err)
  pure ()

snapshot : String -> String -> Sources -> IO ()
snapshot dir dest pkg = do
  copySources dir dest pkg
  writeText (dir ++ "/" ++ pkg.name ++ ".interfaces") (expectedInterfacesOf pkg)

export
freeze : String -> IO ()
freeze dir = do
  True <- changeDir (dir ++ "/source") | False => die ("missing source snapshot in " ++ dir)
  let name = "idris-llvm-front"
      path = manifest name
  info <- packageInfo path
  front <- readSources name info
  Just (JString exe) <- pure (lookup "executable" info) | _ => die ("missing executable in " ++ path)
  Just (JString main) <- pure (lookup "main" info) | _ => die ("missing main in " ++ path)
  unless (elem (stem main) front.files) $ die ("undeclared main in " ++ path)
  snapshot dir (dir ++ "/src/" ++ exe) front
  let flags = concatMap (\dep => if dep == "base" then [] else ["-p",dep]) front.imports
  writeText (dir ++ "/plan") (unlines [unwords (exe :: (stem main ++ ".idr") :: flags)])
  packages <- packageOrder (front.imports ++ clientRoots)
  rows <- for packages $ \pkg => do
    let dest = dir ++ "/packages/" ++ pkg.name
    snapshot dir (dest ++ "/" ++ pkg.dir) pkg
    invoke ["cp", manifest pkg.name, dest]
    pure pkg.name
  writeText (dir ++ "/packages.plan") (unlines rows)
  -- TTC locations omit package roots. Keep each declared root beside
  -- the copied modules so moved snapshots still resolve their sources.
  let roots = map (\pkg => if pkg.dir == "." then pkg.name else pkg.name ++ "/" ++ pkg.dir) packages
  writeText (dir ++ "/packages/source-roots") (unlines roots)
  unless !(exists "tests/packet-boundary") (die "missing tests/packet-boundary")
  invoke ["cp", "-R", "tests/packet-boundary", dir ++ "/witness"]

baseName : String -> String
baseName p = case break (== '/') (reverse (unpack p)) of
  (revBase, _) => pack (reverse revBase)

subDir : String -> String -> String
subDir base rel = if rel == "" || rel == "." then base else base ++ "/" ++ rel

copyPkg : String -> String -> String -> String -> Maybe String -> IO ()
copyPkg workDir ipkg sroot dst mExpected = do
  pkg <- readSourcesFrom ipkg !(packageInfo ipkg)
  copyDeclared workDir (subDir sroot pkg.dir) (subDir dst pkg.dir) (map (++ ".idr") pkg.files)
  invoke ["cp", "-L", ipkg, dst ++ "/" ++ baseName ipkg]
  maybe (pure ()) (\outPath => writeText outPath (expectedInterfacesOf pkg)) mExpected

parseMaps : List String -> IO (List (String, String))
parseMaps [] = pure []
parseMaps ("--map" :: kv :: rest) = case break (== '=') (unpack kv) of
  (k, '=' :: v) => ((pack k, pack v) ::) <$> parseMaps rest
  _ => die ("invalid --map argument: " ++ kv)
parseMaps (arg :: _) = die ("unexpected argument: " ++ arg)

main : IO ()
main = do
  _ :: args <- getArgs | [] => die "usage: self-plan copy-pkg|interfaces|checker-identity ..."
  case args of
    ["copy-pkg", workDir, ipkg, sroot, dst] => copyPkg workDir ipkg sroot dst Nothing
    ["copy-pkg", workDir, ipkg, sroot, dst, outPath] => copyPkg workDir ipkg sroot dst (Just outPath)
    ["interfaces", ipkg, outPath] => do
      pkg <- readSourcesFrom ipkg !(packageInfo ipkg)
      writeText outPath (expectedInterfacesOf pkg)
    ("checker-identity" :: scratch :: own :: rest) => do
      maps <- parseMaps rest
      Just sha <- getEnv "IDRIS_LLVM_SHA256" | Nothing => die "missing IDRIS_LLVM_SHA256"
      let cmd = words sha
      when (null cmd) (die "empty IDRIS_LLVM_SHA256")
      putStrLn !(checkerIdentityWith cmd (\name => maybe (location name) id (lookup name maps)) scratch own)
    _ => die "usage: self-plan copy-pkg WORK IPKG SROOT DST [EXPECTED] | interfaces IPKG EXPECTED | checker-identity SCRATCH OWN [--map PKG=DIR]..."
