-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.SetOptions

import Core.Binary
import Core.Context
import Core.Directory
import Core.Options
import System.Path

import Idris.CommandLine
import Idris.Package.Types

import Data.List1
import Data.String

import System.Directory
import System.File

%default total

parseStrictNat : String -> Maybe Nat
parseStrictNat s = case unpack s of
  [] => Nothing
  cs => go 0 cs
  where
    go : Nat -> List Char -> Maybe Nat
    go acc [] = Just acc
    go acc (c :: rest) =
      if c >= '0' && c <= '9'
        then go (acc * 10 + cast (ord c - ord '0')) rest
        else Nothing

||| The package a directory's name says it holds, and at which version: the
||| part after the last "-", where that reads as one. For backwards
||| compatibility a name without a version, hyphenated or not, is all name.
packageNamed : (dirName : String) -> (String, Maybe PkgVersion)
packageNamed dirName =
   case unsnoc $ split (== '-') dirName of
     (init@(_ :: _), last) =>
       case traverse parseStrictNat (split (== '.') last) of
         Just v  => (concat $ intersperse "-" init, Just (MkPkgVersion v))
         Nothing => (dirName, Nothing)
     _ => (dirName, Nothing)

||| Get a list of all the candidate directories that match a package spec
||| in a given path. Treat only `FileNotFound` (missing search path) as empty;
||| report unreadable or invalid directories as `FileErr`.
|||
||| Only packages with build artifacts for the correct TTC version for the
||| compiler will be considered: a directory is opened for them only once its
||| name has matched.
candidateDirs :
    Ref Ctxt Defs =>
    String -> PkgVersionBounds -> String ->
    Core (List PackageDir)
candidateDirs pkgName bounds dname = do
  entries <- case !(coreLift (listDir dname)) of
    Right xs => pure xs
    Left FileNotFound => pure []
    Left err => throw (FileErr dname err)
  catMaybes <$> traverse check entries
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

  -- Only local packages are used if present; deduplicate normalized paths
  -- and reject distinct providers sharing the effective version.
  let rawFiles = if isNil locFiles then concat pkgFiles else locFiles
      effVer = fromMaybe defaultVersion
      deduped = nubBy (\x, y => cleanPath x.dir == cleanPath y.dir) rawFiles
      sorted = sortBy (\x, y => compare (effVer y.version) (effVer x.version) <+>
                                compare (cleanPath x.dir) (cleanPath y.dir)) deduped
  case findDupProvider effVer sorted of
    Just (a, b) =>
      throw (GenericMsg EmptyFC ("ambiguous package " ++ p ++
                                 ": found distinct providers " ++
                                 cleanPath a.dir ++ " and " ++ cleanPath b.dir))
    Nothing => pure sorted
  where
    findDupProvider : (Maybe PkgVersion -> PkgVersion) -> List PackageDir -> Maybe (PackageDir, PackageDir)
    findDupProvider effVer (x :: y :: rest) =
      if effVer x.version == effVer y.version && cleanPath x.dir /= cleanPath y.dir
        then Just (x, y) else findDupProvider effVer (y :: rest)
    findDupProvider _ _ = Nothing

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

preOpt : {auto c : Ref Ctxt Defs} -> CLOpt -> Core ()
preOpt NoPrelude = updateSession ({ noprelude := True })
preOpt (PkgPath p) = addPkgDir p anyBounds
preOpt (SourceDir d) = setSourceDir (Just d)
preOpt (BuildDir d) = setBuildDir d
preOpt (OutputDir d) = setOutputDir (Just d)
preOpt (Timing tm) = updateSession ({ logTimings := Just (fromMaybe 10 tm) })
preOpt IgnoreMissingIPKG = updateSession ({ ignoreMissingPkg := True })
preOpt (Logging n) = updateSession ({ logEnabled := True, logLevel $= insertLogLevel n })
preOpt WarningsAsErrors = updateSession ({ warningsAsErrors := True })
preOpt IgnoreShadowingWarnings = updateSession ({ showShadowingWarning := False })
preOpt Total = updateSession ({ totalReq := Total })

||| A package's options, each set in the session before its modules are checked.
export
preOptions : {auto c : Ref Ctxt Defs} -> List CLOpt -> Core ()
preOptions = traverse_ preOpt
