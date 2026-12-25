-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Package.Types

import Core.Core
import Core.FC
import Core.Name.Namespace
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Idris.Version

%default total

------------------------------------------------------------------------------
-- Versions

public export
data PkgVersion = MkPkgVersion (List1 Nat)

export
Show PkgVersion where
  show (MkPkgVersion vs) = showSep "." (map show (forget vs))

export
Eq PkgVersion where
  MkPkgVersion p == MkPkgVersion q = p == q

export
Ord PkgVersion where
  -- list ordering gives us what we want
  compare (MkPkgVersion p) (MkPkgVersion q) = compare p q

------------------------------------------------------------------------------
-- Version Bounds

-- Each bound is met with or without equality
public export
record PkgVersionBounds where
  constructor MkPkgVersionBounds
  lowerBound : Maybe PkgVersion
  lowerInclusive : Bool -- >= if true
  upperBound : Maybe PkgVersion
  upperInclusive : Bool -- <= if true

export
Show PkgVersionBounds where
  show p = if noBounds then "any" else concat . intersperse " && " $ catMaybes [lowerBounds, upperBounds]

    where

      noBounds : Bool
      noBounds = isNothing p.lowerBound && isNothing p.upperBound

      lowerBounds : Maybe String
      lowerBounds = p.lowerBound <&> \v => (if p.lowerInclusive then ">= " else "> ") ++ show v

      upperBounds : Maybe String
      upperBounds = p.upperBound <&> \v => (if p.upperInclusive then "<= " else "< ") ++ show v

export
anyBounds : PkgVersionBounds
anyBounds = MkPkgVersionBounds Nothing True Nothing True

export %inline
defaultVersion : PkgVersion
defaultVersion = MkPkgVersion $ 0 ::: []

export
inBounds : Maybe PkgVersion -> PkgVersionBounds -> Bool
inBounds mv bounds
   = let v = fromMaybe defaultVersion mv in
     maybe True (\v' => if bounds.lowerInclusive
                           then v >= v'
                           else v > v') bounds.lowerBound &&
     maybe True (\v' => if bounds.upperInclusive
                           then v <= v'
                           else v < v') bounds.upperBound

namespace Version
  ||| Check if a Version is within the bounds of a PkgVersionBounds.
  |||
  ||| In addition to comparing major, minor, and patch version numbers,
  ||| a Version with a tag is always considered larger than one with the
  ||| same major, minor, and patch numbers but no tag.
  |||
  ||| Therefore, Version 0.1.0-abcd will be within the bounds >0.1.0 && <0.2.0.
  ||| Similarly, Version 0.2.0-abcd will be _outside_ the bounds
  ||| >0.1.0 && <=0.2.0.
  export
  inBounds : Version -> PkgVersionBounds -> Bool
  inBounds (MkVersion (maj, min, patch) tag) bounds
     = let v = MkPkgVersion (maj ::: [min, patch]) in
       maybe True (\v' => if bounds.lowerInclusive
                             then v >= v'
                             else v > v' || (v == v' && tag /= Nothing)) bounds.lowerBound &&
       maybe True (\v' => if bounds.upperInclusive
                             then v < v' || (v == v' && tag == Nothing)
                             else v < v') bounds.upperBound

------------------------------------------------------------------------------
-- Dependencies

public export
record Depends where
  constructor MkDepends
  pkgname : String
  pkgbounds : PkgVersionBounds

------------------------------------------------------------------------------
-- Package description

public export
record PkgDesc where
  constructor MkPkgDesc
  name : String
  version : Maybe PkgVersion
  langversion : Maybe PkgVersionBounds
  depends : List Depends -- packages to add to search path
  modules : List (ModuleIdent, String) -- modules to install (namespace, filename)
  mainmod : Maybe (ModuleIdent, String) -- main file (i.e. file to load at REPL)
  executable : Maybe String
  options : Maybe (FC, String)
  sourcedir : Maybe String
  datadir : Maybe String
  builddir : Maybe String
  outputdir : Maybe String
  ||| Package scripts, in declaration order, with their locations.
  unsupported : SnocList (FC, CheckerRefusal)

export
initPkgDesc : String -> PkgDesc
initPkgDesc pname
    = MkPkgDesc pname Nothing Nothing
                [] []
                Nothing Nothing Nothing Nothing Nothing Nothing Nothing
                [<]

||| The description an installed package keeps, as the `.ipkg` reader takes it.
export
installedDesc : PkgDesc -> String
installedDesc pkg = unlines $ "package \{pkg.name}" :: catMaybes
    [ ("version = " ++) . show <$> pkg.version
    , guard (not (null pkg.depends)) $> "depends = " ++ joinBy ", " (map dependency pkg.depends) ]
  where
    dependency : Depends -> String
    dependency (MkDepends name (MkPkgVersionBounds Nothing _ Nothing _)) = name
    dependency (MkDepends name bounds) = "\{name} \{show bounds}"
