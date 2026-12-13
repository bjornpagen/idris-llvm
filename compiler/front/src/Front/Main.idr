-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Command-line driver for `idris-llvm-front`.
|||
||| Type-checks an Idris 2 module via `compiler/checker`,
||| lowers the strict monomorphic subset to `UOp.Wire.UIRModule`, and writes
||| a target-bound compilation request. Planning runs in the consuming process.
module Front.Main

import Core.Context
import Core.Core
import Core.Directory
import Core.FC
import Core.InitPrimitives
import Core.Name.Namespace
import Core.Options
import Data.Buffer
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Front.Contract
import Front.Diag
import Front.Holes
import Front.Lower
import Front.Lower.Audit
import Idris.CommandLine
import Idris.Error
import Idris.ModTree
import Idris.Package
import Idris.Package.Types
import Idris.REPL.Common
import Idris.REPL.Opts
import Idris.SetOptions
import Idris.Syntax
import Libraries.Utils.Path
import Linear.Bytes
import System
import System.Directory
import System.File
import System.File.Buffer
import UOp.Arena
import UOp.Codec
import UOp.Contract
import UOp.Op
import UOp.Request
import UOp.Rust
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default covering

data Product = Executable | LibraryCode | InterfaceOnly | CheckOnly | PackageCmd PkgCommand String
data Action = ActCompile String String | ActInterface String | ActCheck String | ActBuildPkg PkgCommand String

record CliConfig where
  constructor MkCliConfig
  product      : Product
  inputFile, outputFile, sourceDir, prefixDir : Maybe String
  pkgPaths, packages, rustPackages : List String
  noPrelude, dumpUir, totalDefault, traceLower : Bool
  hwTarget     : HwTarget

defaultConfig : CliConfig
defaultConfig = MkCliConfig Executable Nothing Nothing Nothing Nothing [] [] [] False False False False (targetHardware (resolveHost TgtHost))

parseHwTarget : String -> Maybe HwTarget
parseHwTarget "metal-m6" = Just targetMetalM6
parseHwTarget "ptx-sm86" = Just targetPtxSm86
parseHwTarget name = targetHardware . resolveHost <$> parseCpuTargetId name

parseCli : List String -> Either String (Action, CliConfig)
parseCli args = do
  cfg <- go args defaultConfig
  action <- case (cfg.product, cfg.inputFile, cfg.outputFile) of
    (PackageCmd cmd path, Nothing, Nothing) => Right (ActBuildPkg cmd path)
    (PackageCmd _ _, _, _) => Left "a package action takes only a package file"
    (_, Nothing, _) => Left "missing input .idr file"
    (CheckOnly, Just inp, Nothing) => Right (ActCheck inp)
    (CheckOnly, _, Just _) => Left "--check does not produce an output file"
    (InterfaceOnly, Just inp, Nothing) => Right (ActInterface inp)
    (InterfaceOnly, _, Just _) => Left "--interface writes binary IDRC to stdout only"
    (_, Just inp, Just out) => Right (ActCompile inp out)
    (_, _, Nothing) => Left "missing -o <output.uir>"
  pure (action, cfg)
  where
    select : Product -> List String -> CliConfig -> Either String CliConfig
    go : List String -> CliConfig -> Either String CliConfig
    go [] cfg = Right cfg
    go ("--interface" :: r) c           = select InterfaceOnly r c
    go ("--check" :: r) c               = select CheckOnly r c
    go ("-c" :: r) c                    = select CheckOnly r c
    go ("--library" :: r) c             = select LibraryCode r c
    go ("-o" :: out :: r) c             = go r ({ outputFile := Just out } c)
    go ("--dump-uir" :: r) c            = go r ({ dumpUir := True } c)
    go ("--no-prelude" :: r) c          = go r ({ noPrelude := True } c)
    go ("--total" :: r) c               = go r ({ totalDefault := True } c)
    go ("--trace" :: r) c               = go r ({ traceLower := True } c)
    go ("--target" :: t :: r) c         = case parseHwTarget t of
                                            Just hw => go r ({ hwTarget := hw } c)
                                            Nothing => Left ("unknown target: " ++ t)
    go ("--source-dir" :: d :: r) c     = go r ({ sourceDir := Just d } c)
    go ("--prefix" :: d :: r) c         = go r ({ prefixDir := Just d } c)
    go ("--package-path" :: d :: r) c   = go r ({ pkgPaths $= (++ [d]) } c)
    go ("--rust-package" :: d :: r) c   = go r ({ rustPackages $= (++ [d]) } c)
    go ("-p" :: p :: r) c               = go r ({ packages $= (++ [p]) } c)
    go ("--package" :: p :: r) c        = go r ({ packages $= (++ [p]) } c)
    go ("--install-pkg" :: p :: r) c    = select (PackageCmd Install p) r c
    go ("--build-pkg" :: p :: r) c      = select (PackageCmd Build p) r c
    go (arg :: r) c =
      if isPrefixOf "--target=" arg then go ("--target" :: substr 9 (length arg) arg :: r) c
      else if isPrefixOf "-" arg then Left ("unknown option: " ++ arg)
      else case c.inputFile of Nothing => go r ({ inputFile := Just arg } c); Just _ => Left ("multiple input files given: " ++ arg)

    select mode args cfg = case cfg.product of
      Executable => go args ({product := mode} cfg)
      _ => Left "select exactly one checking, compilation or package action"

fillBuf : Buffer -> Int -> List Bits8 -> IO ()
fillBuf _ _ []            = pure ()
fillBuf buf idx (b :: bs) = setBits8 buf idx b >> fillBuf buf (idx + 1) bs

send : List Bits8 -> Core ()
send bytes = do
  let n = cast {to = Int} (length bytes)
  Just buf <- coreLift (newBuffer n)
    | Nothing => throw (InternalError "could not allocate interface buffer")
  coreLift (fillBuf buf 0 bytes)
  Right () <- coreLift (writeBufferData stdout buf 0 n)
    | Left (e, _) => throw (FileErr "stdout" e)
  pure ()

-- Keep only the current wire record as a list. Grow one packed buffer
-- before opening the file so allocation errors leave the destination alone.
writeModule : HwTarget -> String -> String -> Maybe Contract -> UIRModule -> IO (Either String ())
writeModule hw source path contract mod = do
  let request = encodeRequestHeader hw source mod
  let header = case contract of
        Nothing => request
        Just api => let image = renderContract Release api in
          libraryMagic ++ encodeNat (length image) ++ image ++ request
  let size = cast {to = Int} (length header)
  Just buf <- newBuffer size | Nothing => failed size
  fillBuf buf 0 header
  writeFns buf size size mod.fns
  where
    failed : Int -> IO (Either String ())
    failed n = pure (Left ("failed to allocate " ++ show n ++ "-byte output buffer"))

    writeFns : Buffer -> Int -> Int -> List FnGraph -> IO (Either String ())
    writeFns buf _ used [] = do
      Right () <- writeBufferToFile path buf used
        | Left (ferr, _) => pure (Left ("failed writing " ++ path ++ ": " ++ show ferr))
      pure (Right ())
    writeFns buf cap used (fg :: rest) = do
      let body = encodeFnBody fg
      let end = used + cast (length body)
      if end < used then failed end else do
        let size = if end > cap then max end (cap + cap) else cap
        Just dst <- the (IO (Maybe Buffer)) (if size == cap then pure (Just buf) else resizeBuffer buf size)
          | Nothing => failed size
        fillBuf dst used body
        writeFns dst size end rest

dumpModuleAscii : UIRModule -> String
dumpModuleAscii m =
  "; entry @" ++ m.entryName ++ "\n" ++ concatMap showSum m.sums ++ concatMap printFn m.fns
  where
    showSum : (Nat, List (List Ty)) -> String
    showSum (sid, ctors) =
      "sum #" ++ show sid ++ " = "
      ++ joinBy " | " (map (\fs => "(" ++ joinBy ", " (map show fs) ++ ")") ctors) ++ "\n"

addPkgIfPresent : {auto c : Ref Ctxt Defs} -> String -> Core ()
addPkgIfPresent pkgName = do
  case !(findPkgDirs pkgName anyBounds) of
    ((dir, ver) :: _) => addPackageDir (MkPackageDir pkgName ver dir)
    []                => pure ()

configurePkgPaths : {auto c : Ref Ctxt Defs} -> CliConfig -> Core ()
configurePkgPaths cfg = do
  whenJust cfg.prefixDir $ \dir => setPrefix dir >> pkgGlobalDirectory >>= addPackageSearchPath
  traverse_ addPackageSearchPath cfg.pkgPaths

errorToRefusal : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                 {auto o : Ref ROpts REPLOpts} -> CliConfig -> Error -> Core FrontErr
errorToRefusal cfg err = do
  txt <- Idris.Error.errorText err
  let loc = fcToLoc (fromMaybe EmptyFC (getErrorLoc err))
  pure $ ErrDiag $ case err of
    Unsupported fc _    => MkDiag RefUnsupported txt (fcToLoc fc) "remove the unsupported construct"
    ModuleNotFound fc _ => MkDiag (if elem "contrib" cfg.packages then RefProgram else RefElaboration) txt (fcToLoc fc) "ensure all imported modules are available"
    _                   => MkDiag RefElaboration txt loc "fix the Idris 2 type or elaboration error"

withSession : REPLOpts -> ({auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} -> Core a) -> Core a
withSession opts act = do c <- newRef Ctxt !initDefs; s <- newRef Syn initSyntax; o <- newRef ROpts opts; act

prepare : {auto c : Ref Ctxt Defs} -> CliConfig -> String -> Core ModuleIdent
prepare cfg inputPath = do
    configurePkgPaths cfg
    when cfg.noPrelude $ updateSession { noprelude := True }
    when cfg.totalDefault $ updateSession { totalReq := Total }
    when (not cfg.noPrelude) $ addPkgIfPresent "prelude" >> addPkgIfPresent "base"
    traverse_ (\p => if p == "contrib" then addPkgIfPresent p else addPkgDir p anyBounds) cfg.packages
    let (dir, fname) = case cfg.sourceDir of
          Just sdir => (sdir, inputPath)
          Nothing   => fromMaybe (".", inputPath) (splitParent inputPath)
    setWorkingDir dir
    ctxtPathToNS fname

-- Use an isolated package context so a generated primitive cannot grant
-- permission for an extern pragma in an application module.
compileBinding : CliConfig -> String -> RustPackage -> Core ()
compileBinding cfg dir pkg = withSession (defaultOpts ErrorLvl) $ do
  configurePkgPaths cfg
  addPkgIfPresent "prelude"
  addPkgIfPresent "base"
  parts <- traverse intern (forget (Data.String.split (== '.') pkg.rootModule))
  let root = nsAsModuleIdent (nsOf parts)
  setSourceDir (Just pkg.sourceRoot)
  setBuildDir dir
  file <- nsToSource EmptyFC root
  [] <- buildAll [(root, file)] | e :: _ => throw e
  pure ()

rustBindings : {auto c : Ref Ctxt Defs} -> CliConfig -> Core (List RustLeaf)
rustBindings cfg = do
  packages <- traverse load cfg.rustPackages
  Right leaves <- pure (rustLeaves packages) | Left msg => throw (GenericMsg EmptyFC msg)
  traverse_ buildBinding packages
  pure leaves
  where
    load : String -> Core RustPackage
    load dir = do
      let desc = dir </> "native" </> "imports.r2i"
      Right buf <- coreLift (createBufferFromFile desc) | Left err => throw (FileErr desc err)
      bytes <- coreLift (bufferData' buf)
      Right pkg <- pure (decodeRustPackage cfg.hwTarget dir bytes)
        | Left msg => throw (GenericMsg EmptyFC msg)
      pure pkg

    buildBinding : RustPackage -> Core ()
    buildBinding pkg = do
      dirs <- getDirs
      let dir = dirs.build_dir </> "rust" </> pkg.digest
      compileBinding cfg dir pkg
      addPackageDir (MkPackageDir pkg.rootModule Nothing (dir </> "ttc"))

readSource : List String -> IO (Either FileError SourceBytes)
readSource acc = do
  if !(fEOF stdin)
    then Right <$> stringBytes (fastConcat (reverse acc))
    else do
      Right s <- fGetLine stdin | Left e => pure (Left e)
      readSource (s :: acc)

-- Checking a draft neither publishes a TTC nor asks the backend for a
-- representable entry point. The checker still checks every declaration.
checkDraft : CliConfig -> String -> Core (Either FrontErr ())
checkDraft cfg input = withSession (defaultOpts ErrorLvl) $
  catch (do
    origin <- prepare cfg input
    ignore (rustBindings cfg)
    Right bytes <- coreLift (fileBytes input) | Left err => throw (FileErr input err)
    let report : GoalReporter
        report = \fc, name, locals, ty => do
          goal <- showGoal fc name locals ty
          coreLift (putStrLn goal)
    ignore (checkSource (Just report) origin input bytes)
    pure (Right ()))
    (\err => Left <$> errorToRefusal cfg err)

-- Describe the parsed root while its names and locations are still in
-- scope. Both products then audit the full graph, including private imports.
loadContract : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               ModuleIdent -> String -> SourceBytes -> Core (Contract, List String)
loadContract origin input bytes = do
  checked <- checkSource Nothing origin input bytes
  contract <- describe origin checked.declarations
  let dependencies = checked.dependencies
  checked.reload
  pure (contract, dependencies)

-- Errors and spans are delivered on the same channel as a successful
-- projection. A failed elaboration cannot publish a stale signature.
checkInterface : CliConfig -> String -> Core (Either FrontErr ())
checkInterface cfg input = withSession (defaultOpts ErrorLvl) $ do
  origin <- prepare cfg input
  catch (do
    ignore (rustBindings cfg)
    Right bytes <- coreLift (readSource []) | Left err => throw (FileErr input err)
    (contract, dependencies) <- loadContract origin input bytes
    let (_, gd) = head (roots contract)
    -- Audit errors carry a location in the text but no editor span.
    Right () <- auditSource origin gd | Left err => throw (GenericMsg EmptyFC (formatFrontErr err))
    Right () <- auditAfterLower origin gd | Left err => throw (GenericMsg EmptyFC (formatFrontErr err))
    send (renderContract (Editor dependencies) contract)
    pure (Right ()))
    (\err => do
      msg <- Idris.Error.errorText err
      send (diagnostic origin (fromMaybe EmptyFC (getErrorLoc err)) msg)
      pure (Left (ErrIO msg)))

compileFile : CliConfig -> String -> String -> Core (Either FrontErr ())
compileFile cfg inputPath outputPath = withSession (defaultOpts ErrorLvl) $
  catch (do
    mainMod <- prepare cfg inputPath
    setBuildDir (outputPath ++ ".idris-build")
    imports <- rustBindings cfg
    (entry, contract) <- case cfg.product of
      LibraryCode => do
        Right bytes <- coreLift (fileBytes inputPath) | Left err => throw (FileErr inputPath err)
        (api, _) <- loadContract mainMod inputPath bytes
        let ((name, _) ::: rest) = roots api
        pure (Library name (map fst rest), Just api)
      _ => do
        Reloaded _ <- Idris.ModTree.buildMain mainMod inputPath
          | NotBuilt (e ::: _) => throw e
        pure (Program, Nothing)
    Right mod <- lowerModule entry mainMod cfg.traceLower imports | Left ferr => pure (Left ferr)
    when cfg.dumpUir $ coreLift (putStr (dumpModuleAscii mod))
    Right () <- coreLift (writeModule cfg.hwTarget inputPath outputPath contract mod)
      | Left ioMsg => pure (Left (ErrIO ioMsg))
    pure (Right ()))
    (\err => Left <$> errorToRefusal cfg err)

runPkgAction : CliConfig -> PkgCommand -> String -> Core (Either FrontErr ())
runPkgAction cfg cmd pkgFile = withSession (defaultOpts InfoLvl) $ do
  configurePkgPaths cfg; when (not cfg.noPrelude) $ addPkgIfPresent "prelude"
  Idris.Package.processPackage cmd pkgFile; pure (Right ())

resolveOutputPath : String -> IO String
resolveOutputPath p = if isAbsolute p then pure p else maybe p (</> p) <$> currentDir

-- The checker enters the source or package directory after parsing the CLI.
-- Explicit paths belong to the caller. Only compilation probes a local prefix.
resolvePkgPaths : CliConfig -> IO CliConfig
resolvePkgPaths cfg = do
  paths <- traverse resolveOutputPath cfg.pkgPaths
  rust <- traverse resolveOutputPath cfg.rustPackages
  pref <- case (cfg.prefixDir, cfg.product) of
    (Just p, _) => Just <$> resolveOutputPath p
    (Nothing, PackageCmd _ _) => pure Nothing
    (Nothing, _) => do
      Just cwd <- currentDir | Nothing => pure Nothing
      let cand = cwd </> "build" </> "idris2"
      okDir <- exists cand
      pure (if okDir then Just cand else Nothing)
  pure ({ prefixDir := pref, pkgPaths := paths, rustPackages := rust } cfg)

usageText : String
usageText = "usage: idris-llvm-front [--library] <input.idr> -o <output.uir> [--target <triple>] [--dump-uir] [--no-prelude] [--prefix <dir>] [--package-path <dir>] [-p <pkg>] [--rust-package <dir>] [--total]\n       idris-llvm-front --check <input.idr> [--source-dir <dir>] [-p <pkg>] [--rust-package <dir>] [--total]\n       idris-llvm-front --interface <input.idr> [--source-dir <dir>] < source.idr > interface.idrc\n       idris-llvm-front --install-pkg <pkg.ipkg> --prefix <dir>"

frontErrExit : FrontErr -> ExitCode
frontErrExit (ErrDiag _) = ExitFailure 3; frontErrExit (ErrUsage _) = ExitFailure 2; frontErrExit (ErrIO _) = ExitFailure 1

packageError : Error -> String
packageError err = "fatal: package build failed: " ++ case err of
  FileErr path cause => path ++ ": " ++ show cause
  _ => show (getErrorLoc err)

runCoreAction : Core (Either FrontErr ()) -> (Error -> String) -> ExitCode -> IO ()
runCoreAction act fmtErr errCode =
  coreRun act
    (\err => ignore (fPutStrLn stderr (fmtErr err)) >> exitWith errCode)
    (\case
      Right ()  => pure ()
      Left ferr => ignore (fPutStrLn stderr (formatFrontErr ferr)) >> exitWith (frontErrExit ferr))

main : IO ()
main = do
  cliArgs <- drop 1 <$> getArgs
  case parseCli cliArgs of
    Left msg => ignore (fPutStrLn stderr ("usage error: " ++ msg ++ "\n" ++ usageText)) >> exitWith (ExitFailure 2)
    Right (action, parsed) => do
      cfg <- resolvePkgPaths parsed
      case action of
        ActBuildPkg cmd pkgFile =>
          runCoreAction (runPkgAction cfg cmd pkgFile) packageError (ExitFailure 1)
        ActCheck inp => do
          absInp <- resolveOutputPath inp
          runCoreAction (checkDraft cfg absInp) packageError (ExitFailure 3)
        ActInterface inp => do
          absInp <- resolveOutputPath inp
          runCoreAction (checkInterface cfg absInp) packageError (ExitFailure 3)
        ActCompile inp out => do
          absInp <- resolveOutputPath inp
          absOut <- resolveOutputPath out
          runCoreAction (compileFile cfg absInp absOut)
            (\err => "unsupported (elaboration): checker error at " ++ show (getErrorLoc err)) (ExitFailure 3)
