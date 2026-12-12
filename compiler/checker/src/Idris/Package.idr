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
import Libraries.Data.StringTrie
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
  POpts         : FC -> String -> DescField
  PSourceDir    : FC -> String -> DescField
  PDataDir      : FC -> String -> DescField
  PBuildDir     : FC -> String -> DescField
  POutputDir    : FC -> String -> DescField
  -- A field the checker refuses where it is written (a script, an
  -- executable): read, since a dependency's description may write one,
  -- and refused only for the package handled (`refuseUnsupported`).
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
            PkgOk {rest = r2} sp2 e => PkgOk (stepAdd sp1 sp2) (PUnsupported (fcFrom start (pkgLoc r2)) (Executable e))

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

-- A package's scripts run shell commands around the build, and its
-- executable asks for a code generator; this compiler does neither when it
-- handles a package. A package that writes any of them is refused, at the
-- first it writes, before anything is built, installed or cleaned, rather
-- than handled without it. A dependency's description is read for its
-- dependencies alone, as upstream reads it, so what it writes is not
-- refused.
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

prepareCompilation : {auto c : Ref Ctxt Defs} ->
                     {auto s : Ref Syn SyntaxInfo} ->
                     {auto o : Ref ROpts REPLOpts} ->
                     PkgDesc ->
                     Core (List Error)
prepareCompilation pkg =
  do
    processOptions (options pkg)
    withWarnings $ addDeps pkg

    let toBuild = maybe (modules pkg) (:: modules pkg) (mainmod pkg)
    buildAll toBuild

assertIdrisCompatibility : PkgDesc -> Core ()
assertIdrisCompatibility pkg
    = do let Just requiredBounds = pkg.langversion
           | Nothing => pure ()
         unless (inBounds version requiredBounds) $
           throw (GenericMsg emptyFC "\{pkg.name} requires Idris2 \{show requiredBounds} but the installed version of Idris2 is \{show Version.version}.")

export
build : {auto c : Ref Ctxt Defs} ->
        {auto s : Ref Syn SyntaxInfo} ->
        {auto o : Ref ROpts REPLOpts} ->
        PkgDesc ->
        Core (List Error)
build pkg
    = do assertIdrisCompatibility pkg
         prepareCompilation pkg

installBuildArtifactFrom : String -> String -> String -> ModuleIdent -> Core ()

installBuildArtifactFrom file_extension builddir destdir ns
    = do let filename_trunk = ModuleIdent.toPath ns
         let filename = builddir </> filename_trunk <.> file_extension

         let modPath  = reverse $ map (.text) $ fromMaybe [] $ tail' $ unsafeUnfoldModuleIdent ns
         let destNest = joinPath modPath
         let destPath = destdir </> destNest
         let destFile = destdir </> filename_trunk <.> file_extension

         Right _ <- coreLift $ mkdirAll $ destPath
             | Left err => throw $ InternalError $ unlines
                             [ "Can't make directories " ++ show modPath
                             , show err ]
         coreLift $ putStrLn $ "Installing " ++ filename ++ " to " ++ destPath
         Right _ <- coreLift $ copyFile filename destFile
             | Left err => throw $ InternalError $ unlines
                             [ "Can't copy file " ++ filename ++ " to " ++ destPath
                             , show err ]

         pure ()

installFrom : {auto o : Ref ROpts REPLOpts} ->
              {auto c : Ref Ctxt Defs} ->
              String -> String -> ModuleIdent -> Core ()
installFrom builddir destdir ns = installBuildArtifactFrom "ttc" builddir destdir ns

absoluteInstallDir : (relativeInstallDir : String) -> Core String
absoluteInstallDir relativeInstallDir = do
  mdestdir <- coreLift $ getEnv "DESTDIR"
  let destdir = fromMaybe "" mdestdir
  pure $ destdir ++ relativeInstallDir

-- Install all the built modules in prefix/package/
-- We've already built and checked for success, so if any don't exist that's
-- an internal error.
install : {auto c : Ref Ctxt Defs} ->
          {auto o : Ref ROpts REPLOpts} ->
          PkgDesc ->
          Core ()
install pkg
    = do build <- ttcBuildDirectory
         let lib = installDir pkg
         libTargetDir <- absoluteInstallDir =<< libInstallDirectory lib
         ttcTargetDir <- absoluteInstallDir =<< ttcInstallDirectory lib

         let toInstall = maybe (modules pkg)
                               (:: modules pkg)
                               (mainmod pkg)
         wdir <- getWorkingDir
         -- Make the package installation directory
         Right _ <- coreLift $ mkdirAll libTargetDir
             | Left err => throw $ InternalError $ unlines
                             [ "Can't make directory " ++ libTargetDir
                             , show err ]

         traverse_ (installFrom (wdir </> build) ttcTargetDir . fst) toInstall

         -- install package file
         let pkgFile = libTargetDir </> pkg.name <.> "ipkg"
         coreLift $ putStrLn $ "Installing package file for \{pkg.name} to \{libTargetDir}"

         let pkgStr = String.renderString $ layoutUnbounded $ pretty $ savePkgMetadata pkg
         log "package.depends" 25 $ "  package file:\n\{pkgStr}"
         Right () <- coreLift $ writeFile pkgFile pkgStr
             | Left err => throw (FileErr pkgFile err)
         pure ()
  where
    savePkgMetadata : PkgDesc -> PkgDesc
    savePkgMetadata pkg =
      the (PkgDesc -> PkgDesc)
      { depends := pkg.depends
      , version := pkg.version
      } $ initPkgDesc pkg.name

clean : {auto c : Ref Ctxt Defs} ->
        PkgDesc ->
        Core ()
clean pkg
    = do let pkgmods = maybe
                         (map fst (modules pkg))
                         (\m => fst m :: map fst (modules pkg))
                         (mainmod pkg)
         let toClean : List (List String, String)
               = mapMaybe (artifact . unsafeUnfoldModuleIdent) pkgmods
         srcdir <- getWorkingDir
         -- ttcBuildDirectory is already where the TTCs are (build/ttc/<TTC
         -- version>); upstream appends another "ttc" and so removes nothing.
         bdir <- ttcBuildDirectory
         let builddir = srcdir </> bdir
         -- the usual pair syntax breaks with `No such variable a` here for some reason
         let pkgTrie : StringTrie (List String)
                     = foldl (\trie, ksv =>
                                let ks = Builtin.fst ksv
                                    v = Builtin.snd ksv
                                  in
                                insertWith (reverse ks) (maybe [v] (v::)) trie) empty toClean
         -- The fold takes its monad and monoid as one pair; Core's monad is
         -- named, so it is given, and unit's monoid found.
         foldWithKeysM @{(Monad.CORE, %search)} (deleteFolder builddir)
                       (\ks => map concat . traverse (deleteBin builddir ks))
                       pkgTrie
         deleteFolder builddir []
  where
    -- Where a module's build artifact is, as file path parts: the
    -- directories of its namespace, innermost first, and its own name.
    artifact : List Ident -> Maybe (List String, String)
    artifact [] = Nothing
    artifact (x :: xs) = Just (map (.text) xs, x.text)

    delete : String -> Core ()
    delete path = do Right () <- coreLift $ removeFile path
                       | Left err => pure ()
                     coreLift $ putStrLn $ "Removed: " ++ path

    deleteFolder : String -> List String -> Core ()
    deleteFolder builddir ns = delete $ builddir </> joinPath ns

    deleteBin : String -> List String -> String -> Core ()
    deleteBin builddir ns mod
        = do let ttFile = builddir </> joinPath ns </> mod
             delete $ ttFile <.> "ttc"
-- The package path given is no package file's.
notPackageFile : String -> Core a
notPackageFile file
    = do coreLift $ putStrLn ("Packages must have an '.ipkg' extension: " ++ show file ++ ".")
         coreLift (exitWith (ExitFailure 1))

||| A package command, on the package file given: building and checking a
||| package are one, since a package's modules are checked and nothing is
||| generated from them.
export
processPackage : {auto c : Ref Ctxt Defs} ->
                 {auto s : Ref Syn SyntaxInfo} ->
                 {auto o : Ref ROpts REPLOpts} ->
                 PkgCommand -> (file : String) -> Core ()
processPackage cmd file
    = withCtxt . withSyn . withROpts $
          do -- A path with no last part (empty, or a root) names no file,
             -- so no package file: it has no '.ipkg' extension either.
             let Just (dir, filename) = splitParent file
                 | Nothing => notPackageFile file
             let True = isSuffixOf ".ipkg" filename
                 | _ => notPackageFile file
             unless (dir == "") (setWorkingDir dir)
             pkg <- parsePkgFile True filename
             refuseUnsupported pkg
             whenJust (builddir pkg) setBuildDir
             whenJust (datadir pkg) addDataDir
             setOutputDir (outputdir pkg)
             case cmd of
                  Build => built pkg
                  Install => do built pkg
                                install pkg
                  Typecheck => built pkg
                  Clean => clean pkg
  where
    built : PkgDesc -> Core ()
    built pkg = do [] <- build pkg
                     | errs => coreLift (exitWith (ExitFailure 1))
                   pure ()
