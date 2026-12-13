-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module SelfPlan

import Data.String
import Language.JSON
import Manifest
import System
import System.File

%default covering

invoke : List String -> IO ()
invoke args = do
  (_, 0) <- System.Escaped.run args
    | (_, code) => die ("command failed (" ++ show code ++ ") " ++ escapeCmd args)
  pure ()

source : String -> String
source name = pack (map (\c => if c == '.' then '/' else c) (unpack name)) ++ ".idr"

-- A local source hides an installed TTC. Freeze exactly the declared
-- modules and pass direct dependencies in their manifest order.
export
freeze : String -> IO ()
freeze dir = do
  let pkg = "compiler/front"
      path = pkg ++ "/idris-llvm-front.ipkg"
  info <- packageInfo path
  Just (JString exe) <- pure (lookup "executable" info) | _ => die ("missing executable in " ++ path)
  Just (JString main) <- pure (lookup "main" info) | _ => die ("missing main in " ++ path)
  Just (JString src) <- pure (lookup "sourcedir" info) | _ => die ("missing sourcedir in " ++ path)
  Just (JArray mods) <- pure (lookup "modules" info) | _ => die ("missing modules in " ++ path)
  Just (JArray deps) <- pure (lookup "depends" info) | _ => die ("missing dependencies in " ++ path)
  files <- for mods $ \m => case m of
    JString name => pure (source name)
    _ => die ("invalid module in " ++ path)
  unless (elem (source main) files) $ die ("undeclared main in " ++ path)
  flags <- for deps $ \d => case d of
    JObject [(name,_)] => pure (if name == "base" then [] else ["-p",name])
    _ => die ("invalid dependency in " ++ path)
  let dest = dir ++ "/src/" ++ exe
      archive = dir ++ "/sources.tar"
  invoke ["mkdir",dest]
  invoke (["tar","-chf",archive,"-C",pkg ++ "/" ++ src] ++ files)
  invoke ["tar","-xf",archive,"-C",dest]
  invoke ["rm",archive]
  let plan = unwords (exe :: source main :: concat flags)
  Right () <- writeFile (dir ++ "/plan") (plan ++ "\n") | Left err => die (show err)
  pure ()
