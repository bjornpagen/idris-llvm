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

export
readSources : String -> JSON -> IO Sources
readSources name info = do
  let path = manifest name
  Just (JString actual) <- pure (lookup "name" info) | _ => die ("missing name in " ++ path)
  unless (actual == name) (die ("wrong package in " ++ path))
  Just (JArray mods) <- pure (lookup "modules" info) | _ => die ("missing modules in " ++ path)
  Just (JArray deps) <- pure (lookup "depends" info) | _ => die ("missing dependencies in " ++ path)
  let dir = case lookup "sourcedir" info of
        Just (JString src) => src
        _ => "."
  files <- for mods $ \m => case m of
    JString mod => pure (stem mod)
    _ => die ("invalid module in " ++ path)
  when (null files) (die ("empty package " ++ path))
  pure (Declared name dir files !(traverse dependency deps))

-- Resolve each manifest once. The active path distinguishes a cycle from
-- another edge to a previously frozen dependency.
collect : List String -> List Sources -> String -> IO (List Sources)
collect path done name = do
  when (elem name path) (die ("package cycle " ++ show (reverse (name :: path))))
  if any ((== name) . (.name)) done then pure done else do
    pkg <- readSources name !(packageInfo (manifest name))
    prior <- foldlM (collect (name :: path)) done pkg.imports
    pure (pkg :: prior)

-- The client libraries are public even when the compiler stops using one.
export
clientRoots : List String
clientRoots = ["idris-linear","idris-array","idris-concurrency","typecomb","idris-hash","idris-json"]

export
packageOrder : List String -> IO (List Sources)
packageOrder roots = reverse <$> foldlM (collect []) [] ("prelude" :: "base" :: roots)

-- The pipeline and emitter share a source directory. Snapshot only the
-- declared files, so a local source cannot shadow an installed dependency.
export
copyDeclared : String -> String -> String -> List String -> IO ()
copyDeclared dir src dest files = do
  let archive = dir ++ "/sources.tar"
  invoke ["mkdir", "-p", dest]
  invoke (["tar","-chf",archive,"-C",src] ++ files)
  invoke ["tar","-xf",archive,"-C",dest]
  invoke ["rm",archive]

||| The number of a checker built from the sources in `own`. It follows from the
||| bytes of those files, of the libraries they use and of all their manifests,
||| which name and order them, so no path or time enters it.
export
checkerIdentity : (scratch, own : String) -> IO String
checkerIdentity scratch own = do
  Just sha <- getEnv "IDRIS_LLVM_SHA256" | _ => die "missing SHA-256"
  let digests : List String -> IO (List String)
      digests files = do
        (out, 0) <- System.Escaped.run (sha :: files) | _ => die "cannot identify the checker's sources"
        pure (map (substr 0 64) (lines out))
      list = scratch ++ "/checker.sha256"
      from = \pkg => if pkg.name == "idris-llvm-checker" then own else location pkg.name ++ "/" ++ pkg.dir
      inputs = \pkg => manifest pkg.name :: map (\file => from pkg ++ "/" ++ file ++ ".idr") pkg.files
  Right () <- writeFile list (unlines !(digests (concatMap inputs !(packageOrder ["idris-llvm-checker"]))))
    | Left err => die (show err)
  [digest] <- digests [list] | _ => die "cannot identify the checker"
  pure ("0x" ++ substr 0 15 digest)

export
copySources : String -> String -> Sources -> IO ()
copySources dir dest pkg = do
  copyDeclared dir (location pkg.name ++ "/" ++ pkg.dir) dest (map (++ ".idr") pkg.files)
  when (pkg.name == "idris-llvm-checker") $ do
    identity <- checkerIdentity dir dest
    Right () <- appendFile (dest ++ "/Core/Identity.idr") ("ttcVersion = " ++ identity ++ "\n")
      | Left err => die (show err)
    pure ()

snapshot : String -> String -> Sources -> IO ()
snapshot dir dest pkg = do
  copySources dir dest pkg
  Right () <- writeFile (dir ++ "/" ++ pkg.name ++ ".interfaces")
                         (unlines (sort (map (++ ".ttc") pkg.files)))
    | Left err => die (show err)
  pure ()

writePlan : String -> List String -> IO ()
writePlan path rows = do
  Right () <- writeFile path (unlines rows) | Left err => die (show err)
  pure ()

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
  writePlan (dir ++ "/plan") [unwords (exe :: (stem main ++ ".idr") :: flags)]
  packages <- packageOrder (front.imports ++ clientRoots)
  rows <- for packages $ \pkg => do
    let dest = dir ++ "/packages/" ++ pkg.name
    snapshot dir (dest ++ "/" ++ pkg.dir) pkg
    invoke ["cp", manifest pkg.name, dest]
    pure pkg.name
  writePlan (dir ++ "/packages.plan") rows
