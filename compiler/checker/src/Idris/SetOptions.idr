-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.SetOptions

import Core.Binary
import Core.Directory
import Core.Unify
import Libraries.Utils.Path
import Libraries.Data.List.Extra

import Idris.CommandLine
import Idris.Package.Types
import Idris.Parser
import Idris.Pretty
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.Syntax
import Idris.Version

import Data.List1
import Data.String
import Libraries.Utils.String

import System
import System.Directory
import System.File

%default total

||| The package a directory's name says it holds, and at which version: the
||| part after the last "-", where that reads as one. For backwards
||| compatibility a name without a version, hyphenated or not, is all name.
packageNamed : (dirName : String) -> (String, Maybe PkgVersion)
packageNamed dirName =
   case unsnoc $ split (== '-') dirName of
     (init@(_ :: _), last) =>
       case traverse parseNatural (split (== '.') last) of
         Just v  => (concat $ intersperse "-" init, Just (MkPkgVersion v))
         Nothing => (dirName, Nothing)
     _ => (dirName, Nothing)

||| Get a list of all the candidate directories that match a package spec
||| in a given path. Return an empty list on file error (e.g. path not existing)
|||
||| Only package's with build artifacts for the correct TTC version for the
||| compiler will be considered: a directory is opened for them only once its
||| name has matched.
candidateDirs :
    Ref Ctxt Defs =>
    String -> PkgVersionBounds -> String ->
    Core (List PackageDir)
candidateDirs pkgName bounds dname =
  catMaybes <$> (traverse check =<< coreLift (either (const []) id <$> listDir dname))
  where
    check : String -> Core (Maybe PackageDir)
    check dirName = do
      let (name, version) = packageNamed dirName
          dir = dname </> dirName
          True = name == pkgName && inBounds version bounds
            | False => pure Nothing
      False <- coreLift $ exists (dir </> show ttcVersion)
        | True => pure (Just (MkPackageDir name version dir))
      let pkgVersion = maybe "unversioned" (\v => "version \{show v} of") version
      recordWarning $ GenericWarn EmptyFC $
             """
             Found \{pkgVersion} package \{name} installed with no compatible binaries for the current Idris2 compiler.

             Reinstall \{name} with the current Idris2 compiler to resolve the issue.
             """
      pure Nothing

||| Find all package directories matching
||| the given package name and version bounds. Results
||| will be sorted with the latest package version first.
|||
||| All package _search paths_ will be searched for package
||| _directories_ that fit the requested critera.
|||
||| Only packages with build artifacts for the correct TTC version for the
||| compiler will be considered.
export
findPkgDirs :
    Ref Ctxt Defs =>
    String ->
    PkgVersionBounds ->
    Core (List PackageDir)
findPkgDirs p bounds = do
  localdir <- pkgLocalDirectory

  -- Get candidate directories from the local package directory
  locFiles <- candidateDirs p bounds localdir
  -- Look in all the package paths too
  d <- getDirs
  pkgFiles <- traverse (candidateDirs p bounds . show) d.package_search_paths

  -- If there's anything locally, use that and ignore the global ones
  let allFiles = if isNil locFiles
                    then concat pkgFiles
                    else locFiles
  -- Sort in reverse order of version number
  pure $ sortBy (\x, y => compare y.version x.version) allFiles

||| Add the package with the given name in one of the known package paths, at
||| the highest version within the bounds. None there is an error, unless
||| missing packages are ignored.
export
addPkgDir : {auto c : Ref Ctxt Defs} ->
            String -> PkgVersionBounds -> Core ()
addPkgDir p bounds = do
    [] <- findPkgDirs p bounds
        | pkg :: _ => addPackageDir pkg
    unless (!getSession).ignoreMissingPkg $
      throw (CantFindPackage (p ++ " (" ++ show bounds ++ ")"))

--------------------------------------------------------------------------------
--          Processing Options
--------------------------------------------------------------------------------

||| A package's options, each set in the session before its modules are
||| checked.
export
preOptions : {auto c : Ref Ctxt Defs} -> List CLOpt -> Core ()
preOptions [] = pure ()
preOptions (NoPrelude :: opts)
    = do setSession ({ noprelude := True } !getSession)
         preOptions opts
preOptions (PkgPath p :: opts)
    = do addPkgDir p anyBounds
         preOptions opts
preOptions (SourceDir d :: opts)
    = do setSourceDir (Just d)
         preOptions opts
preOptions (BuildDir d :: opts)
    = do setBuildDir d
         preOptions opts
preOptions (OutputDir d :: opts)
    = do setOutputDir (Just d)
         preOptions opts
preOptions (Timing tm :: opts)
    = do setLogTimings (fromMaybe 10 tm)
         preOptions opts
preOptions (IgnoreMissingIPKG :: opts)
    = do setSession ({ ignoreMissingPkg := True } !getSession)
         preOptions opts
preOptions (Logging n :: opts)
    = do setSession ({ logEnabled := True,
                       logLevel $= insertLogLevel n } !getSession)
         preOptions opts
preOptions (WarningsAsErrors :: opts)
    = do updateSession ({ warningsAsErrors := True })
         preOptions opts
preOptions (IgnoreShadowingWarnings :: opts)
    = do updateSession ({ showShadowingWarning := False })
         preOptions opts
preOptions (Total :: opts)
    = do updateSession ({ totalReq := Total })
         preOptions opts
