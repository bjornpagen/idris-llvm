-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Options

import Core.Core
import public Core.Options.Log
import Core.Trace
import Core.TT

import Libraries.Utils.Path
import Idris.Package.Types
import Idris.Syntax.Pragmas

import Data.List
import Data.Maybe
import Data.String

%default total

%prefix_record_projections off

||| A package the build added: its name and version, as its directory names
||| them (a directory may name no version), and the directory.
public export
record PackageDir where
  constructor MkPackageDir
  name : String
  version : Maybe PkgVersion
  dir : String

||| Where the search found a module's TTC: the build directory, a package
||| the build added, or a directory named for imports. What a reader of a
||| module's origin needs, recorded when the TTC is found, so no reader
||| takes a path apart to learn it.
public export
data Found = InBuild | InPackage PackageDir | InExtraDir String

||| A package the build added as a reader is told it: the package, at the
||| version its directory names, and the directory.
export
Show PackageDir where
  show p = p.name ++ maybe "" (\v => "-" ++ show v) p.version ++ " at " ++ show p.dir

%prefix_record_projections on

public export
record Dirs where
  constructor MkDirs
  source_dir : Maybe String -- source directory, relative to working directory
  build_dir : String -- build directory, relative to working directory
  depends_dir : String -- local dependencies directory, relative to working directory
  output_dir : Maybe String -- output directory, relative to working directory
  prefix_dir : String -- installation prefix, for finding data files (e.g. run time support)
  extra_dirs : List String -- places to look for import files
  package_search_paths : List Path -- paths at which to look for packages
  package_dirs : List (PackageDir, String) -- the packages the build added, each with its folder of modules

public export
record PairNames where
  constructor MkPairNs
  pairType : Name
  fstName : Name
  sndName : Name

public export
record RewriteNames where
  constructor MkRewriteNs
  equalType : Name
  rewriteName : Name

public export
record PrimNames where
  constructor MkPrimNs
  fromIntegerName : Maybe Name
  fromStringName : Maybe Name
  fromCharName : Maybe Name
  fromDoubleName : Maybe Name
  fromTTImpName : Maybe Name
  fromNameName : Maybe Name
  fromDeclsName : Maybe Name

export
primNamesToList : PrimNames -> List Name
primNamesToList (MkPrimNs i s c d t n dl) = catMaybes [i,s,c,d,t,n,dl]

-- Other options relevant to the current session (so not to be saved in a TTC)
public export
record ElabDirectives where
  constructor MkElabDirectives
  lazyActive : Bool
  unboundImplicits : Bool
  totality : TotalReq
  nfThreshold : Nat
  --
  -- produce traditional (prefix) record projections,
  -- in addition to postfix (dot) projections
  -- default: yes
  prefixRecordProjections : Bool

||| Time already charged to nested details, and the per-category count
||| and exclusive microseconds of details too short to emit individually.
public export
TraceDetails : Type
TraceDetails = IORef (Integer, List (String, Nat, Integer))

public export
record Session where
  constructor MkSessionOpts
  noprelude : Bool
  totalReq : TotalReq
  ignoreMissingPkg : Bool -- a missing package is no error

  -- Troubleshooting
  logEnabled : Bool -- do we check logging flags at all? This is 'False' until
                    -- any logging is enabled.
  logLevel : LogLevels
  logTimings : Maybe Nat -- log level, higher means more details
  sessionTracer : TimeTracer
  traceDetails : Maybe TraceDetails

  -- Warnings
  warningsAsErrors : Bool
  showShadowingWarning : Bool
  -- Verified Rust package key for TTC invalidation
  nativeSourceKey : Maybe String

public export
record PPrinter where
  constructor MkPPOpts
  showImplicits : Bool
  showMachineNames : Bool
  showFullEnv : Bool
  fullNamespace : Bool

public export
record Options where
  constructor MkOptions
  dirs : Dirs
  printing : PPrinter
  session : Session
  elabDirectives : ElabDirectives
  pairnames : Maybe PairNames
  rewritenames : Maybe RewriteNames
  primnames : PrimNames
  extensions : List LangExt

defaultDirs : Dirs
defaultDirs = MkDirs Nothing "build" "depends" Nothing
                     "/usr/local" ["."] [] []

defaultPPrint : PPrinter
defaultPPrint = MkPPOpts
    { showImplicits = False
    , showMachineNames = False
    , showFullEnv = True
    , fullNamespace = False
    }

defaultSession : Session
defaultSession = MkSessionOpts False CoveringOnly False False
                               defaultLogLevel Nothing TracerOff Nothing False True Nothing

defaultElab : ElabDirectives
defaultElab = MkElabDirectives True True CoveringOnly 25 True

||| The options a module is checked from: what the session chose, and
||| nothing a source file sets.
export
sessionOptions : Dirs -> PPrinter -> Session -> Options
sessionOptions dirs printing session
    = MkOptions dirs printing session ({ totality := session.totalReq } defaultElab) Nothing Nothing
        (MkPrimNs Nothing Nothing Nothing Nothing Nothing Nothing Nothing) []

export
defaults : Core Options
defaults = pure (sessionOptions defaultDirs defaultPPrint defaultSession)

export
setPair : (pairType : Name) -> (fstn : Name) -> (sndn : Name) ->
          Options -> Options
setPair ty f s = { pairnames := Just (MkPairNs ty f s) }

export
setRewrite : (eq : Name) -> (rwlemma : Name) -> Options -> Options
setRewrite eq rw = { rewritenames := Just (MkRewriteNs eq rw) }

export
setExtension : LangExt -> Options -> Options
setExtension e = { extensions $= (e ::) }
