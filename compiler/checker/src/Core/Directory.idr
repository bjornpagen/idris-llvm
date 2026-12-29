-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Directory

import Core.Binary
import Core.Context.Log
import Core.Options
import Data.String

import Idris.Package.Types

import Parser.Unlit

import Hash.KT128
import Hash.KT128.Raw
import Libraries.Utils.Path

import System.Directory
import System.File

%default total

------------------------------------------------------------------------
-- Package directories

export
pkgGlobalDirectory : {auto c : Ref Ctxt Defs} -> Core String
pkgGlobalDirectory =
  do d <- getDirs
     pure (prefix_dir d </> "idris2-" ++ show idrisVersion)

export
pkgLocalDirectory : {auto c : Ref Ctxt Defs} -> Core String
pkgLocalDirectory =
  do d <- getDirs
     Just srcdir <- coreLift currentDir
       | Nothing => throw (InternalError "Can't get current directory")
     pure $ srcdir </> depends_dir d

------------------------------------------------------------------------
-- TTC directories

export
ttcBuildDirectory : {auto c : Ref Ctxt Defs} -> Core String
ttcBuildDirectory = pure ((!getDirs).build_dir </> "ttc" </> show ttcVersion)

export
ttcInstallDirectory : {auto c : Ref Ctxt Defs} -> String -> Core String
ttcInstallDirectory lib = pure (!pkgGlobalDirectory </> lib </> show ttcVersion)

-- The file that numbers a package's current folder of modules is read here alone,
-- so a build sees one install. A package laid out by hand has that folder instead,
-- which a host may read as one empty line.
export
addPackageDir : {auto c : Ref Ctxt Defs} -> PackageDir -> Core ()
addPackageDir pkg =
  do let at = pkg.dir </> show ttcVersion
     ttc <- either (const at) (concat . (at ::) . map ("." ++) . filter (/= "") . map trim . snd) <$> coreLift (readFilePage 0 (limit 1) at)
     update Ctxt { options->dirs->package_dirs $= ((pkg, ttc) ::) . filter (\p => (fst p).dir /= pkg.dir) }

||| Whether two `Found` origins denote the same build dir, package install, or extra dir.
export
sameFound : Found -> Found -> Bool
sameFound InBuild InBuild = True
sameFound (InPackage p) (InPackage q) =
  p.name == q.name && p.version == q.version && p.dir == q.dir
sameFound (InExtraDir a) (InExtraDir b) = a == b
sameFound _ _ = False

-- The directories an installed module's TTC is searched for in, each with
-- what finding one there says of it.
extraSearchDirectories : {auto c : Ref Ctxt Defs} -> Core (List (String, Found))
extraSearchDirectories =
  do d <- getDirs
     pure (map (\x => (x </> show ttcVersion, InExtraDir x)) (extra_dirs d)
           ++ map (\(p, ttc) => (ttc, InPackage p)) (package_dirs d))

------------------------------------------------------------------------

||| List of valid extensions in Idris as strings.
|||
||| Extensions have a leading "." separator *and* may include multiple extensions to support literate mode extensions for the form ".org.idr".
|||
listOfExtensionsStr : List String
listOfExtensionsStr = listOfExtensionsLiterate ++ [".idr"]

||| Applies the following properties of relative directory construction:
||| X / .  = X
||| X / .. = .    where X =/= ..
collapseSpecialDirs : SnocList Body -> SnocList Body
collapseSpecialDirs path@(xs :< ParentDir) =
  case collapseSpecialDirs xs of
    xs :< CurDir   => xs
    xs :< Normal _ => xs
    _ => path
collapseSpecialDirs (xs :< CurDir) = collapseSpecialDirs xs
collapseSpecialDirs (xs :< Normal n) = collapseSpecialDirs xs :< Normal n
collapseSpecialDirs [<] = [<]

||| Given a path, removes trailing separators and current directory identifiers, '.'.
cleanPath : String -> String
cleanPath = show . the (Path -> Path) { hasTrailSep := False, body $= collapseSpecialDirs } . parse

-- Return the name of the first file available in the list
-- Used in LSP.
firstAvailable : {auto c : Ref Ctxt Defs} ->
                 List String -> Core (Maybe String)
firstAvailable [] = pure Nothing
firstAvailable (f :: fs)
    = do log "import.file" 30 $ "Attempting to read " ++ f
         Right ok <- coreLift $ openFile f Read
               | Left err => firstAvailable fs
         coreLift $ closeFile ok
         pure (Just f)

-- The TTC of a module the project holds no source of, which is installed.
-- The build directory is not searched: a TTC there of such a module is left
-- from a source since removed. If two distinct installed paths hold different
-- bytes for the same module name, reject the ambiguity instead of shadowing.
export
installedFile : {auto c : Ref Ctxt Defs} ->
                FC -> ModuleIdent -> ModuleNumber -> Core CheckedFile
installedFile loc ns m = do
  dirs <- extraSearchDirectories
  hits <- collectFound (ModuleIdent.toPath ns <.> "ttc") dirs []
  case hits of
    [] => throw (ModuleNotFound loc ns)
    [only] => pure only
    (first :: rest) => do
      d0 <- fileDigest first.file
      checkSame first d0 rest
      pure first
  where
    fileDigest : TTCSource -> Core Digest
    fileDigest (InSession _ img) = do
      Just sl <- coreLift (slice img.buf 0 img.used)
        | Nothing => throw (InternalError "invalid in-session TTC slice")
      coreLift (hashRawSlices [sl])
    fileDigest (OnDisk path) = do
      Right bin <- coreLift (readFromFile path)
        | Left err => throw (FileErr path err)
      Just sl <- coreLift (slice bin.buf 0 bin.used)
        | Nothing => throw (InternalError ("cannot slice TTC " ++ path))
      coreLift (hashRawSlices [sl])

    checkSame : CheckedFile -> Digest -> List CheckedFile -> Core ()
    checkSame _ _ [] = pure ()
    checkSame first d0 (cand :: more) =
      if sourcePath first.file == sourcePath cand.file && sameFound first.foundIn cand.foundIn
        then checkSame first d0 more
        else if not (sameFound first.foundIn cand.foundIn)
          then throw (GenericMsg loc ("ambiguous installed module " ++ show ns ++
                                      ": found in distinct origins " ++ sourcePath first.file ++
                                      " and " ++ sourcePath cand.file))
          else do
            dc <- fileDigest cand.file
            if dc == d0
              then checkSame first d0 more
              else throw (GenericMsg loc ("ambiguous installed module " ++ show ns ++
                                          ": found in both " ++ sourcePath first.file ++
                                          " and " ++ sourcePath cand.file))

    collectFound : String -> List (String, Found) -> List CheckedFile -> Core (List CheckedFile)
    collectFound _ [] acc = pure (reverse acc)
    collectFound file ((dir, w) :: dirs) acc
        = do let path = cleanPath (dir </> file)
             Right ok <- coreLift $ openFile path Read
               | Left _ => do
                   let InPackage p = w | _ => collectFound file dirs acc
                   True <- coreLift (exists dir)
                     | False => throw (GenericMsg loc "package \{p.name} was replaced during this build, or is damaged: \{dir} is gone")
                   collectFound file dirs acc
             coreLift $ closeFile ok
             collectFound file dirs (MkCheckedFile (OnDisk path) w m :: acc)

||| The source of a module of the project, by the path its name gives,
||| relative to the working directory; none for a module the project holds
||| no source of, which is a package's or no one's. Essential: a module is
||| the project's or it is not.
export
projectSource : {auto c : Ref Ctxt Defs} -> ModuleIdent -> Core (Maybe String)
projectSource ns
    = do d <- getDirs
         let fnameBase = cleanPath $ fromMaybe "" (source_dir d) </> ModuleIdent.toPath ns
         firstAvailable (map ((fnameBase ++)) listOfExtensionsStr)

-- Given a namespace, return the path to the source module relative
-- to the working directory, where a module named must be the project's.
export
nsToSource : {auto c : Ref Ctxt Defs} ->
             FC -> ModuleIdent -> Core String
nsToSource loc ns = projectSource ns >>= maybe (throw (ModuleNotFound loc ns)) pure

-- A directory as the system names it: entered, and its name read back
-- (`currentDir`), as `getWorkingDir` names the working directory, which
-- is entered again after. One that cannot be entered keeps the name it
-- was given: no file in it can be read either, which the reader reports.
-- Essential: entering a directory is the one way the system names it, and
-- the process has one working directory, which this leaves as it was.
systemNamed : String -> Core String
systemNamed dir = do
  Just here <- coreLift currentDir
    | Nothing => pure dir
  True <- coreLift (changeDir dir)
    | False => pure dir
  named <- coreLift currentDir
  setWorkingDir here
  pure (fromMaybe dir named)

-- A file's path with the directory it is in as the system names it.
inSystemNamed : String -> Core String
inSystemNamed path = case splitParent path of
  Just (dir, file) => (</> file) <$> systemNamed dir
  Nothing => pure path

||| Compare a declared root and the project winner in the same directory.
||| Keep the filename and extension so a new shadow is still observable.
export
sameProjectSource : String -> String -> Core Bool
sameProjectSource a b =
  if a == b then pure True else do
    wd <- getWorkingDir
    let here = \s => cleanPath (wd </> s)
    pure (here a == here b)

-- Given a filename in the working directory + source directory, return the correct
-- namespace for it. Its parts are a file's path, so they become identifiers
-- here, where the path enters the compiler. An absolute filename is
-- compared with the working directory, whose name is the system's
-- (`getWorkingDir`), so both sides' directories are named by the system
-- first: a path can reach a directory through a link (macOS's /var and
-- /tmp are links), and only the system's names of one directory are one
-- text.
mbPathToNS : {auto c : Ref Ctxt Defs} ->
             String -> Maybe String -> String -> Core (Maybe ModuleIdent)
mbPathToNS wdir sdir fname = do
  let sdir = fromMaybe "" sdir
  (base, file) <- if isAbsolute fname
                    then [| MkPair (systemNamed (wdir </> sdir)) (inSystemNamed fname) |]
                    else pure (sdir, fname)
  case (Path.dropBase `on` cleanPath) base file of
       Nothing => pure Nothing
       Just rel => do parts <- traverse intern (splitPath (Path.dropExtensions rel))
                      pure (Just (nsAsModuleIdent (nsOf parts)))

corePathToNS : {auto c : Ref Ctxt Defs} ->
               String -> Maybe String -> String -> Core ModuleIdent
corePathToNS wdir sdir fname = do
  let err = UserError $
          "Source file "
       ++ show (cleanPath fname)
       ++ " is not in the source directory "
       ++ show (cleanPath (wdir </> fromMaybe "" sdir))
  Just ns <- mbPathToNS wdir sdir fname
    | Nothing => throw err
  pure ns

export
ctxtPathToNS : {auto c : Ref Ctxt Defs} -> String -> Core ModuleIdent
ctxtPathToNS fname = do
  defs <- get Ctxt
  corePathToNS !getWorkingDir defs.options.dirs.source_dir fname

dirExists : String -> IO Bool
dirExists dir = do Right d <- openDir dir
                       | Left _ => pure False
                   closeDir d
                   pure True

-- Create a directory and each one it is in that does not exist. A
-- directory that exists is done at once. Otherwise each prefix of the
-- path's body is created, outermost first, and one that exists already
-- (`FileExists`) is passed: creating asks nothing of a directory but that
-- it can be searched, where testing that one exists would need it to be
-- readable. The walk is over the body.
export
mkdirAll : String -> IO (Either FileError ())
mkdirAll dir = if !(dirExists dir) then pure (Right ()) else create path.body
  where
    path : Path
    path = parse dir

    create : SnocList Body -> IO (Either FileError ())
    create [<] = pure (Right ())
    create here@(above :< _)
        = do Right () <- create above
               | Left err => pure (Left err)
             Left FileExists <- createDir (show (MkPath path.hasRoot here False))
               | made => pure made
             pure (Right ())

-- Given a namespace (i.e. a module name), make the build directory for the
-- corresponding ttc file
export
makeBuildDirectory : {auto c : Ref Ctxt Defs} ->
                     ModuleIdent -> Core ()
makeBuildDirectory ns
    = do bdir <- ttcBuildDirectory
         let ns = reverse $ fromMaybe [] $ tail' $ unsafeUnfoldModuleIdent ns -- first item is file name
         let ndir = joinPath (map (.text) ns)
         Right _ <- coreLift $ mkdirAll (bdir </> ndir)
            | Left err => throw (FileErr (bdir </> ndir) err)
         pure ()

-- The file of a module's build with the given extension, under the build
-- directory at the module's path: for a caller that holds the module, which
-- names it once.
export
moduleFileName : {auto c : Ref Ctxt Defs} ->
                 ModuleIdent -> String -> Core String
moduleFileName ns ext
    = do let fname = ModuleIdent.toPath ns <.> ext
         bdir <- ttcBuildDirectory
         pure $ bdir </> fname
