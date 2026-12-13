-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Package

import Core.Directory
import Core.Unify

import Data.DPair
import Data.Maybe
import Data.SortedMap
import Data.String

import Parser.Package
import System
import System.Directory
import System.File

import Libraries.Data.StringMap
import Libraries.Data.WithDefault
import Libraries.Utils.Path
import Libraries.Text.PrettyPrint.Prettyprinter.Render.String

import Idris.CommandLine
import Idris.Error
import Idris.ModTree
import Idris.Pretty
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.SetOptions
import Idris.Syntax
import Idris.Version

import public Idris.Package.Types

%default covering

installDir : PkgDesc -> String
installDir p = name p
            ++ "-"
            ++ show (fromMaybe (MkPkgVersion (0 ::: [])) (version p))

data DescField  : Type where
  PVersion      : FC -> PkgVersion -> DescField
  PLangVersions : FC -> PkgVersionBounds -> DescField
  PVersionDep   : FC -> String -> DescField
  -- A field that describes the package to a person (its authors, its
  -- licence, ...): read, since prelude's and base's packages write them,
  -- and its text dropped, since nothing here shows a package.
  PDescribes    : DescField
  PDepends      : List Depends -> DescField
  -- A module the package names, as written: `addField` interns it.
  PModules      : List (FC, List1 String) -> DescField
  PMainMod      : FC -> List1 String -> DescField
  PExecutable   : String -> DescField
  POpts         : FC -> String -> DescField
  PSourceDir    : FC -> String -> DescField
  PDataDir      : FC -> String -> DescField
  PBuildDir     : FC -> String -> DescField
  POutputDir    : FC -> String -> DescField
  -- Dependency metadata may mention scripts. Only a script on the
  -- package being built is a request to execute it.
  PUnsupported  : FC -> CheckerRefusal -> DescField

-- A property written with a value, with the evidence that it is one.
assignedProperty : Rule (Subset Property (\p => propertyForm p = Assigned))
assignedProperty = pkgTerminal "Expected property" $
                     \case
                       PropertyWord p => assigned p
                       _ => Nothing
  where
    assigned : (p : Property) -> Maybe (Subset Property (\q => propertyForm q = Assigned))
    assigned p with (propertyForm p) proof written
      _ | Assigned = Just (Element p written)
      _ | Heading = Nothing
      _ | Bounded = Nothing

-- The property written with bounds.
langVersionProperty : Rule ()
langVersionProperty = pkgTerminal "Expected property langversion" $
                        \case
                          PropertyWord PropLangVersion => Just ()
                          _ => Nothing

-- A field: its property read once, as the lexer's kind, then what that
-- property is written with.
total
field : String -> Rule DescField
field fname =
  pkgAlt
    (\xs =>
      let start = pkgLoc xs in
      case langVersionProperty xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 () =>
          case pkgMustWork (langversions r1) of
            PkgErr f e => PkgErr f e
            PkgOk {rest = r2} sp2 lvs =>
              PkgOk (stepAdd sp1 sp2) (PLangVersions (fcFrom start (pkgLoc r2)) lvs))
    (\xs =>
      let start = pkgLoc xs in
      case assignedProperty xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 (Element p written) =>
          case pkgMustWork (valueOf p written start r1) of
            PkgErr f e => PkgErr f e
            PkgOk sp2 v => PkgOk (stepAdd sp1 sp2) v)
  where
    data Bound = LT PkgVersion Bool | GT PkgVersion Bool

    fcFrom : (Int, Int) -> (Int, Int) -> FC
    fcFrom start end = MkFC (PhysicalPkgSrc fname) start end

    boundOp : Rule () -> (PkgVersion -> List Bound) -> Rule (List Bound)
    boundOp op mk xs =
      case op xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 () =>
          case pkgSepBy1 dot' integerLit r1 of
            PkgErr f e => PkgErr f e
            PkgOk sp2 vs => PkgOk (stepAdd sp1 sp2) (mk (MkPkgVersion (fromInteger <$> vs)))

    bound : Rule (List Bound)
    bound =
      pkgAlt (boundOp lte (\v => [LT v True])) $
      pkgAlt (boundOp gte (\v => [GT v True])) $
      pkgAlt (boundOp lt  (\v => [LT v False])) $
      pkgAlt (boundOp gt  (\v => [GT v False])) $
             (boundOp eqop (\v => [LT v True, GT v True]))

    mkBound : List Bound -> PkgVersionBounds -> EmptyRule PkgVersionBounds
    mkBound (LT b i :: bs) pkgbs xs =
      maybe (mkBound bs ({ upperBound := Just b, upperInclusive := i } pkgbs) xs)
            (\_ => pkgFail "Dependency already has an upper bound" xs)
            pkgbs.upperBound
    mkBound (GT b i :: bs) pkgbs xs =
      maybe (mkBound bs ({ lowerBound := Just b, lowerInclusive := i } pkgbs) xs)
            (\_ => pkgFail "Dependency already has a lower bound" xs)
            pkgbs.lowerBound
    mkBound [] pkgbs _ = PkgOk StepSame pkgbs

    langversions : EmptyRule PkgVersionBounds
    langversions xs =
      case pkgSepBy andop bound xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 bs =>
          case mkBound (concat bs) anyBounds r1 of
            PkgErr f e => PkgErr f e
            PkgOk sp2 v => PkgOk (stepAdd sp1 sp2) v

    depends : Rule Depends
    depends xs =
      case packageName xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 name =>
          case pkgSepBy andop bound r1 of
            PkgErr f e => PkgErr f e
            PkgOk {rest = r2} sp2 bs =>
              case mkBound (concat bs) anyBounds r2 of
                PkgErr f e => PkgErr f e
                PkgOk sp3 bnds => PkgOk (stepAdd (stepAdd sp1 sp2) sp3) (MkDepends name bnds)

    str : (FC -> String -> DescField) -> (start : (Int, Int)) -> Rule DescField
    str fieldConstructor start xs =
      case equals xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 () =>
          case stringLit r1 of
            PkgErr f e => PkgErr f e
            PkgOk {rest = r2} sp2 s =>
              PkgOk (stepAdd sp1 sp2) (fieldConstructor (fcFrom start (pkgLoc r2)) s)

    describes : FC -> String -> DescField
    describes _ _ = PDescribes

    script : (p : Property) -> (0 _ : IsScript p) -> FC -> String -> DescField
    script p isScript fc _ = PUnsupported fc (Script p isScript)

    valueOf : (p : Property) -> (0 _ : propertyForm p = Assigned) -> (start : (Int, Int)) -> Rule DescField
    valueOf PropPackage Refl _ _ impossible
    valueOf PropLangVersion Refl _ _ impossible
    valueOf PropAuthors _ start xs = str describes start xs
    valueOf PropMaintainers _ start xs = str describes start xs
    valueOf PropLicense _ start xs = str describes start xs
    valueOf PropBrief _ start xs = str describes start xs
    valueOf PropReadme _ start xs = str describes start xs
    valueOf PropHomepage _ start xs = str describes start xs
    valueOf PropSourceLoc _ start xs = str describes start xs
    valueOf PropBugTracker _ start xs = str describes start xs
    valueOf PropOptions _ start xs = str POpts start xs
    valueOf PropOpts _ start xs = str POpts start xs
    valueOf PropSourceDir _ start xs = str PSourceDir start xs
    valueOf PropDataDir _ start xs = str PDataDir start xs
    valueOf PropBuildDir _ start xs = str PBuildDir start xs
    valueOf PropOutputDir _ start xs = str POutputDir start xs
    valueOf PropPrebuild _ start xs = str (script PropPrebuild BeforeBuild) start xs
    valueOf PropPostbuild _ start xs = str (script PropPostbuild AfterBuild) start xs
    valueOf PropPreinstall _ start xs = str (script PropPreinstall BeforeInstall) start xs
    valueOf PropPostinstall _ start xs = str (script PropPostinstall AfterInstall) start xs
    valueOf PropPreclean _ start xs = str (script PropPreclean BeforeClean) start xs
    valueOf PropPostclean _ start xs = str (script PropPostclean AfterClean) start xs
    valueOf PropVersion _ start xs =
      case equals xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 () =>
          case pkgAltEither stringLit (pkgSepBy1 dot' integerLit) r1 of
            PkgErr f e => PkgErr f e
            PkgOk {rest = r2} sp2 vs =>
              let fc = fcFrom start (pkgLoc r2) in
              case vs of
                Left v   => PkgOk (stepAdd sp1 sp2) (PVersionDep fc v)
                Right ns => PkgOk (stepAdd sp1 sp2) (PVersion fc (MkPkgVersion (fromInteger <$> ns)))
    valueOf PropDepends _ _ xs =
      case equals xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 () =>
          case sep depends r1 of
            PkgErr f e => PkgErr f e
            PkgOk sp2 ds => PkgOk (stepAdd sp1 sp2) (PDepends ds)
    valueOf PropModules _ _ xs =
      case equals xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 () =>
          case sep (\ys =>
                     let s = pkgLoc ys in
                     case moduleIdent ys of
                       PkgErr f e => PkgErr f e
                       PkgOk {rest = r2} spM m => PkgOk spM (fcFrom s (pkgLoc r2), m)) r1 of
            PkgErr f e => PkgErr f e
            PkgOk sp2 ms => PkgOk (stepAdd sp1 sp2) (PModules ms)
    valueOf PropMain _ _ xs =
      case equals xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 () =>
          let s = pkgLoc r1 in
          case moduleIdent r1 of
            PkgErr f e => PkgErr f e
            PkgOk {rest = r2} sp2 m => PkgOk (stepAdd sp1 sp2) (PMainMod (fcFrom s (pkgLoc r2)) m)
    valueOf PropExecutable _ start xs =
      case equals xs of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r1} sp1 () =>
          case pkgAlt stringLit packageName r1 of
            PkgErr f e => PkgErr f e
            PkgOk sp2 e => PkgOk (stepAdd sp1 sp2) (PExecutable e)

total
parsePkgDesc : String -> Rule (String, List DescField)
parsePkgDesc fname xs =
  case packageHeading xs of
    PkgErr f e => PkgErr f e
    PkgOk {rest = r1} sp1 () =>
      case packageName r1 of
        PkgErr f e => PkgErr f e
        PkgOk {rest = r2} sp2 name =>
          case pkgMany (field fname) r2 of
            PkgErr f e => PkgErr f e
            PkgOk {rest = r3} sp3 fields =>
              case r3 of
                MkLocated EndOfInput _ :: _ => PkgOk {rest = r3} (stepAdd (stepAdd sp1 sp2) sp3) (name, fields)
                MkLocated (DotSepIdent _ nm) _ :: _ => pkgFail "Unrecognised property \{show nm}" r3
                MkLocated (PropertyWord p) _ :: _ => pkgFail "Unrecognised property \{show (propertySpelling p)}" r3
                _ => pkgFail "Expected end of file" r3

data ParsedMods : Type where

data MainMod : Type where

-- A module's identifier becomes a name here, where the package description
-- is read: the grammar that met it cannot intern it.
internModule : {auto c : Ref Ctxt Defs} ->
               (FC, List1 String) -> Core (FC, ModuleIdent)
internModule (fc, parts)
    = do ids <- traverse intern (forget parts)
         pure (fc, nsAsModuleIdent (nsOf ids))

addField : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           {auto p : Ref ParsedMods (List (FC, ModuleIdent))} ->
           {auto m : Ref MainMod (Maybe (FC, ModuleIdent))} ->
           DescField -> PkgDesc -> Core PkgDesc
addField (PVersion fc n)       pkg = pure $ { version := Just n } pkg
addField (PLangVersions fc bs) pkg = pure $ { langversion := Just bs } pkg
addField (PVersionDep fc n)   pkg
    = do emitWarning (Deprecated fc "version numbers must now be of the form x.y.z" Nothing)
         pure pkg
addField PDescribes          pkg = pure pkg
addField (PDepends ds)       pkg = pure $ { depends := ds } pkg
-- we can't resolve source files for modules without knowing the source directory,
-- so we save them for the second pass
addField (PModules ms)       pkg = do put ParsedMods !(traverse internModule ms)
                                      pure pkg
addField (PMainMod loc n)    pkg = do put MainMod (Just !(internModule (loc, n)))
                                      pure pkg
addField (PExecutable e)     pkg = pure $ { executable := Just e } pkg
addField (POpts fc e)        pkg = pure $ { options := Just (fc, e) } pkg
addField (PSourceDir fc a)   pkg = pure $ { sourcedir := Just a } pkg
addField (PDataDir fc a)     pkg = pure $ { datadir := Just a } pkg
addField (PBuildDir fc a)    pkg = pure $ { builddir := Just a } pkg
addField (POutputDir fc a)   pkg = pure $ { outputdir := Just a } pkg
addField (PUnsupported fc r) pkg = pure $ { unsupported $= (:< (fc, r)) } pkg

addFields : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            (setSrc : Bool) ->
            List DescField -> PkgDesc -> Core PkgDesc
addFields setSrc xs desc = do
  p <- newRef ParsedMods []
  m <- newRef MainMod Nothing
  added <- go {p} {m} xs desc
  when setSrc $ setSourceDir (sourcedir added)
  ms <- get ParsedMods
  mmod <- get MainMod
  pure $
    { modules := !(traverse toSource ms)
    , mainmod := !(traverseOpt toSource mmod)
    } added
  where
    toSource : (FC, ModuleIdent) -> Core (ModuleIdent, String)
    toSource (loc, ns) = pure (ns, !(nsToSource loc ns))
    go : {auto p : Ref ParsedMods (List (FC, ModuleIdent))} ->
         {auto m : Ref MainMod (Maybe (FC, ModuleIdent))} ->
         List DescField -> PkgDesc -> Core PkgDesc
    go [] dsc = pure dsc
    go (x :: xs) dsc = go xs !(addField x dsc)

-- A dependency contributes only metadata. Reject any hook requested by
-- the root package before compiling or installing its modules.
refuseUnsupported : PkgDesc -> Core ()
refuseUnsupported pkg = case pkg.unsupported <>> [] of
  [] => pure ()
  (fc, r) :: _ => throw (Unsupported fc r)

parsePkgFile : {auto c : Ref Ctxt Defs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               (setSrc : Bool) -> -- parse package file as a dependency
               String -> Core PkgDesc
parsePkgFile setSrc file = do
    Right (pname, fs) <- coreLift $ parseFile file (parsePkgDesc file)
        | Left err => do
              Right res <- coreLift (readFile file)
                | _ => throw err
              setCurrentElabSource res
              doc <- perror err
              throw (UserError (render doc))
    addFields setSrc fs (initPkgDesc pname)

--------------------------------------------------------------------------------
--          Dependency Resolution
--------------------------------------------------------------------------------

record Candidate where
  constructor MkCandidate
  name      : String
  version   : Maybe PkgVersion
  directory : String

toCandidate : (name : String) -> (String,Maybe PkgVersion) -> Candidate
toCandidate name (dir,v) = MkCandidate name v dir

record ResolutionError where
  constructor MkRE
  decisions : List Candidate
  depends   : Depends
  version   : Maybe PkgVersion

prepend : Candidate -> ResolutionError -> ResolutionError
prepend p = { decisions $= (p ::)}

reason : Maybe PkgVersion -> String
reason Nothing  = "no matching version is installed."
reason (Just x) = "only found version \{show x} which is out of bounds."

printResolutionError : ResolutionError -> String
printResolutionError (MkRE ds d v) = go [<] ds
  where go : SnocList String -> List Candidate -> String
        go ss []        =
          let pre        := "Required \{d.pkgname} \{show d.pkgbounds} but"
              failure    := "\{pre} \{reason v}"
              candidates := case ss of
                               [<] => ""
                               ss  => " Resolved transitive dependencies: " ++ (fastConcat $ intersperse "; " $ cast ss) ++ "."
           in failure ++ candidates
        go ss (c :: cs) =
          let v := fromMaybe defaultVersion c.version
           in go (ss :< "\{c.name}-\{show v}") cs

data ResolutionRes : Type where
  Resolved : List PackageDir -> ResolutionRes
  Failed   : List ResolutionError -> ResolutionRes

printErrs : (pkgDirs : List String) -> PkgDesc -> List ResolutionError -> String
printErrs pkgDirs x es =
  let errors := unlines $ "Failed to resolve the dependencies for \{x.name}:"
                          :: map (indent 2 . printResolutionError) es
      dirs   := unlines $ "Searched for packages in:"
                          :: map (indent 2) pkgDirs
  in """
     \{errors}
     \{dirs}
     For more details on what packages Idris2 can locate, run `idris2 --list-packages`
     """

-- try all possible resolution paths, keeping the first
-- that works
tryAll :  List Candidate
       -> (Candidate -> Core ResolutionRes)
       -> Core ResolutionRes
tryAll ps f = go [<] ps
  where go :  SnocList ResolutionError
           -> List Candidate
           -> Core ResolutionRes
        go se []        = pure (Failed $ se <>> [])
        go se (x :: xs) = do
          Failed errs <- f x | Resolved res => pure (Resolved res)
          go (se <>< map (prepend x) errs) xs

pkgDirs :
    {auto c : Ref Ctxt Defs} ->
    Core (List String)
pkgDirs = do
  localdir <- pkgLocalDirectory
  d <- getDirs
  pure (localdir ::  (show <$> d.package_search_paths))

||| Add all dependencies (transitively) from the given package file into the
||| context so modules from each is accessible during compilation.
addDeps :
    {auto c : Ref Ctxt Defs} ->
    {auto s : Ref Syn SyntaxInfo} ->
    {auto o : Ref ROpts REPLOpts} ->
    PkgDesc ->
    Core ()
addDeps pkg = do
  Resolved allPkgs <- getTransitiveDeps pkg.depends empty
    | Failed errs => throw $ GenericMsg EmptyFC (printErrs !pkgDirs pkg errs)
  log "package.depends" 10 $ "all depends: \{show allPkgs}"
  traverse_ addPackageDir allPkgs
  traverse_ addDataDir ((\pkg => pkg.dir </> "data") <$> allPkgs)
  where
    -- Note: findPkgDir throws an error if a package is not found
    -- *unless* --ignore-missing-ipkg is enabled
    -- therefore, if findPkgDir returns Nothing, skip the package
    --
    -- We use a backtracking algorithm here: If several versions of
    -- a package are installed, we must try all, which are are
    -- potentially in bounds, because their set of dependencies
    -- might be different across versions and not all of them
    -- might lead to a resolvable situation.
    getTransitiveDeps :
        List Depends ->
        (done : StringMap (Maybe PkgVersion)) ->
        Core ResolutionRes
    getTransitiveDeps [] done = do
      ms <- for (StringMap.toList done) $
        \(pkg, mv) => findPkgDir pkg (exactBounds mv)
      pure . Resolved $ catMaybes ms

    getTransitiveDeps (dep :: deps) done =
      case lookup dep.pkgname done of
        Just mv =>
          if inBounds mv dep.pkgbounds
            -- already resolved dependency is in bounds
            -- so we keep it and resolve remaining deps
            then getTransitiveDeps deps done
            -- the resolved dependency does not satisfy the
            -- current bounds. we return an error and backtrack
            else pure (Failed [MkRE [] dep $ mv <|> Just defaultVersion])
        Nothing => do
          log "package.depends" 50 "adding new dependency: \{dep.pkgname} (\{show dep.pkgbounds})"
          pkgDirs <- findPkgDirs dep.pkgname dep.pkgbounds
          let candidates := toCandidate dep.pkgname <$> pkgDirs

          case candidates of
            [] => do
              defs <- get Ctxt
              if defs.options.session.ignoreMissingPkg
                -- this corresponds to what `findPkgDir` does in
                -- case of `ignoreMissingPkg` being set to `True`
                then getTransitiveDeps deps done
                else pure (Failed [MkRE [] dep Nothing])

            _  => tryAll candidates $ \(MkCandidate name mv pkgDir) => do
              let pkgFile = pkgDir </> name <.> "ipkg"
              True <- coreLift $ exists pkgFile
                | False => getTransitiveDeps deps (insert name mv done)
              pkg <- parsePkgFile False pkgFile
              getTransitiveDeps
                (pkg.depends ++ deps)
                (insert pkg.name pkg.version done)

--------------------------------------------------------------------------------
--          Processing Options
--------------------------------------------------------------------------------

processOptions : {auto c : Ref Ctxt Defs} ->
                 Maybe (FC, String) -> Core ()
processOptions Nothing = pure ()
processOptions (Just (fc, opts))
    = do let Right clopts = getOpts (words opts)
                | Left err => throw (GenericMsg fc err)
         preOptions clopts

||| Emit captured warnings from inner scope and clear them
||| afterwards (to avoid emitting them in some unrelated
||| codepath later).
withWarnings : Ref Ctxt Defs =>
               Ref Syn SyntaxInfo =>
               Ref ROpts REPLOpts =>
               Core a -> Core a
withWarnings op = do o <- catch op $ \err =>
                           do emit
                              throw err
                     emit
                     pure o
  where
    emit : Core ()
    emit = do
      ignore emitWarnings
      update Ctxt { warnings := [] }

assertIdrisCompatibility : PkgDesc -> Core ()
assertIdrisCompatibility pkg
    = do let Just requiredBounds = pkg.langversion
           | Nothing => pure ()
         unless (inBounds version requiredBounds) $
           throw (GenericMsg emptyFC "\{pkg.name} requires Idris2 \{show requiredBounds} but the installed version of Idris2 is \{show Version.version}.")

||| A checked main in the current context, with its output path resolved
||| after all package options have taken effect.
public export
record PackageProgram where
  constructor MkPackageProgram
  entry : ModuleIdent
  sourceFile : String
  destination : String

packageModules : PkgDesc -> List (ModuleIdent, String)
packageModules pkg = maybe pkg.modules (:: pkg.modules) pkg.mainmod

export
buildPackage : {auto c : Ref Ctxt Defs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               String -> Core () -> Core (PkgDesc, Maybe PackageProgram)
buildPackage file bindings = do
  let Just (dir, filename) = splitParent file
    | Nothing => throw (UserError "Expected an .ipkg file")
  unless (isSuffixOf ".ipkg" filename) $ throw (UserError "Expected an .ipkg file")
  unless (dir == "") (setWorkingDir dir)
  pkg <- parsePkgFile True filename
  refuseUnsupported pkg
  assertIdrisCompatibility pkg
  whenJust pkg.builddir setBuildDir
  whenJust pkg.datadir addDataDir
  setOutputDir pkg.outputdir
  processOptions pkg.options
  withWarnings $ addDeps pkg
  bindings
  case pkg.executable of
    Nothing => do
      buildAll (packageModules pkg)
      pure (pkg, Nothing)
    Just exe => do
      let Just (entry, source) = pkg.mainmod
        | Nothing => throw (UserError "A package executable requires a main module")
      dirs <- getDirs
      let out = fromMaybe (dirs.build_dir </> "exec") dirs.output_dir
      buildMain entry source pkg.modules
      Right _ <- coreLift (mkdirAll out) | Left err => throw (FileErr out err)
      cwd <- getWorkingDir
      pure (pkg, Just (MkPackageProgram entry (cwd </> source) (cwd </> out </> exe)))

-- An executable may also list its main among the exported modules. Only
-- the first occurrence of a module contributes an installed interface.
install : PkgDesc -> String -> String -> String -> Core ()
install pkg src libDir ttcDir = do
  Right _ <- coreLift (mkdirAll libDir) | Left err => throw (FileErr libDir err)
  let names = foldl (\m, (n, _) => SortedMap.insert n () m) SortedMap.empty (packageModules pkg)
  traverse_ (copyInterface . fst) (SortedMap.toList names)
  let pkgFile = libDir </> pkg.name <.> "ipkg"
  coreLift $ putStrLn $ "Installing package file for \{pkg.name} to \{libDir}"
  let metadata = the (PkgDesc -> PkgDesc)
                    { depends := pkg.depends, version := pkg.version } (initPkgDesc pkg.name)
  let pkgStr = String.renderString $ layoutUnbounded $ pretty metadata
  Right () <- coreLift (writeFile pkgFile pkgStr) | Left err => throw (FileErr pkgFile err)
  pure ()
  where
    copyInterface : ModuleIdent -> Core ()
    copyInterface ns = do
      let file = ModuleIdent.toPath ns <.> "ttc"
      let source = src </> file
      let dest = ttcDir </> file
      let Just (dir, _) = splitParent dest | Nothing => throw (UserError ("Invalid path " ++ dest))
      Right _ <- coreLift (mkdirAll dir) | Left err => throw (FileErr dir err)
      coreLift (putStrLn ("Installing " ++ source ++ " to " ++ dir))
      Right _ <- coreLift (copyFile source dest) | Left (err, _) => throw (FileErr dest err)
      pure ()

-- Resolve paths in the package directory. The driver publishes the
-- interfaces only after a successful link, outside the checker session.
export
prepareInstall : {auto c : Ref Ctxt Defs} -> PkgDesc -> Core (Core ())
prepareInstall pkg = do
  build <- ttcBuildDirectory
  let lib = installDir pkg
  stage <- fromMaybe "" <$> coreLift (getEnv "DESTDIR")
  cwd <- getWorkingDir
  dest <- libInstallDirectory lib
  ttc <- ttcInstallDirectory lib
  pure (install pkg (cwd </> build) (stage ++ dest) (stage ++ ttc))
