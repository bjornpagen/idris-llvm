-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The checker releases its context before planning. A request is written
||| only for explicit export or a requested self-hosting capture.
module Front.Main

import Core.Context
import Core.Context.Log
import Core.Core
import Core.Directory
import Core.FC
import Core.Name.Namespace
import Core.Options
import Data.Buffer
import Data.DPair
import Data.IORef
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Front.Contract
import Front.Diag
import Front.Holes
import Front.Lower
import Front.Lower.Audit
import Front.Lower.Call
import Front.Lower.State
import Front.Prims.Hooks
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
import Typecomb.Core.Cursor
import UOp.Emit.Delivery
import UOp.Emit.Driver
import UOp.Emit.TimeTrace
import UOp.Rust
import UOp.Typed

%default covering

send : List Bits8 -> Core ()
send bytes = do
  let n = cast {to = Int} (length bytes)
  Just buf <- coreLift (newBuffer n)
    | Nothing => throw (InternalError "could not allocate interface buffer")
  coreLift (fillBuf buf 0 bytes)
  Right () <- coreLift (writeBufferData stdout buf 0 n)
    | Left (e, _) => throw (FileErr "stdout" e)
  pure ()

addPkgIfPresent : {auto c : Ref Ctxt Defs} -> String -> Core ()
addPkgIfPresent pkgName = whenJust (head' !(findPkgDirs pkgName anyBounds)) addPackageDir

-- Both standard libraries may be absent while bootstrapping. Disabling
-- the implicit Prelude import still allows explicit imports from either.
configureLibraries : {auto c : Ref Ctxt Defs} -> SourceOptions -> Core ()
configureLibraries cfg = do
  whenJust cfg.prefixDir $ \dir => setPrefix dir.text >> pkgGlobalDirectory >>= addPackageSearchPath
  traverse_ addPackageSearchPath cfg.pkgPaths
  addPkgIfPresent "prelude"
  addPkgIfPresent "base"

configureInput : {auto c : Ref Ctxt Defs} -> SourceOptions -> Core ()
configureInput cfg = do
  configureLibraries cfg
  when cfg.noPrelude $ updateSession { noprelude := True }
  when cfg.totalDefault $ updateSession { totalReq := Total }
  traverse_ (\p => if p == "contrib" then addPkgIfPresent p else addPkgDir p anyBounds) cfg.packages

errorToRefusal : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                 {auto o : Ref ROpts REPLOpts} -> SourceOptions -> Error -> Core FrontErr
errorToRefusal cfg err = do
  txt <- Idris.Error.errorText err
  -- The search passes over a package that another build checked, with a warning.
  update Ctxt { warnings := [] }
  traverse_ (\p => findPkgDirs p anyBounds) ("prelude" :: "base" :: cfg.packages)
  defs <- get Ctxt
  let refused = \k => refuse k (fromMaybe EmptyFC (getErrorLoc err)) txt
      stale = mapMaybe (\case GenericWarn EmptyFC text => Just text; _ => Nothing) (reverse defs.warnings)
      missing = \other => if null stale then other else joinBy "\n" stale
  pure $ case err of
    Unsupported _ _    => refused RefUnsupported "remove the unsupported construct"
    ModuleNotFound _ _ => refused (if elem "contrib" cfg.packages then RefProgram else RefElaboration) (missing "ensure all imported modules are available")
    CantFindPackage _  => refused RefElaboration (missing "install it, or name its directory with --package-path")
    _                  => refused RefElaboration "fix the Idris 2 type or elaboration error"

prepare : {auto c : Ref Ctxt Defs} -> SourceOptions -> String -> Core ModuleIdent
prepare cfg inputPath = do
    configureInput cfg
    let (dir, fname) = case cfg.sourceDir of
          Just dir => (dir.text, inputPath)
          Nothing   => fromMaybe (".", inputPath) (splitParent inputPath)
    setWorkingDir dir
    ctxtPathToNS fname

-- Each root has its own checker. A generated binding cannot grant
-- permission for an extern pragma in the application.
freshChecker : TimeTracer -> VerbosityLvl ->
               ({auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} -> Core a) -> Core a
freshChecker tracer level run = do
  c <- newRef Ctxt !initDefs
  updateSession { sessionTracer := tracer }
  s <- newRef Syn initSyntax
  o <- newRef ROpts (defaultOpts level)
  run

compileBinding : TimeTracer -> SourceOptions -> String -> RustPackage -> Core ()
compileBinding tracer cfg dir pkg = freshChecker tracer ErrorLvl $ do
  configureLibraries cfg
  parts <- traverse intern (forget (Data.String.split (== '.') pkg.rootModule))
  let root = nsAsModuleIdent (nsOf parts)
  setSourceDir (Just pkg.sourceRoot)
  setBuildDir dir
  file <- nsToSource EmptyFC root
  buildAll [(root, file)]

rustBindings : {auto c : Ref Ctxt Defs} -> BuildInputs -> Core ()
rustBindings inputs = whenJust inputs.bindings $ \native => do
  -- Record the verified Rust package key on the checker session so every
  -- module's KT128 BuildKey invalidates automatically when a provider changes.
  updateSession ({ nativeSourceKey := Just native.sourceKey })
  dirs <- getDirs
  when (isNothing dirs.output_dir) $ setOutputDir (Just (dirs.build_dir </> "exec"))
  setBuildDir (dirs.build_dir </> "bindings" </> native.sourceKey)
  traverse_ buildBinding native.providers
  where
    buildBinding : RustPackage -> Core ()
    buildBinding pkg = do
      dirs <- getDirs
      let dir = rustBuildDir dirs.build_dir pkg.digest
      session <- getSession
      compileBinding session.sessionTracer inputs.options dir pkg
      addPackageDir (MkPackageDir pkg.rootModule Nothing (dir </> "ttc"))

readSource : List String -> IO (Either FileError SourceBuf)
readSource acc = do
  if !(fEOF stdin)
    then Right <$> sourceFromString (fastConcat (reverse acc))
    else do
      Right s <- fGetLine stdin | Left e => pure (Left e)
      readSource (s :: acc)

-- Checking a draft neither publishes a TTC nor asks the backend for a
-- representable entry point. The checker still checks every declaration.
checkDraft : TimeTracer -> BuildInputs -> String -> Core (Either FrontErr ())
checkDraft tracer inputs input = freshChecker tracer ErrorLvl $ do
  catch (do
    origin <- prepare inputs.options input
    rustBindings inputs
    Right bytes <- coreLift (sourceFromFile input) | Left err => throw (FileErr input err)
    let report : GoalReporter
        report = \fc, name, locals, ty => do
          goal <- showGoal fc name locals ty
          coreLift (putStrLn goal)
    ignore $ traceCore "front.elaborate" "front" [("file", input)] (checkSource (Just report) origin input bytes)
    pure (Right ()))
    (\err => Left <$> errorToRefusal inputs.options err)

-- The exported operations and their owners belong to the same reloaded world.
loadContract : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
               {auto o : Ref ROpts REPLOpts} ->
               ModuleIdent -> String -> SourceBuf -> Core (w : CheckedWorld ** (Contract w, List String))
loadContract origin input bytes = do
  checked <- checkSource Nothing origin input bytes
  world <- checked.reload
  contract <- describe world checked.declarations
  pure (world ** (contract, checked.dependencies))

-- Errors and spans are delivered on the same channel as a successful
-- projection. A failed elaboration cannot publish a stale signature.
checkInterface : TimeTracer -> BuildInputs -> String -> Core (Either FrontErr ())
checkInterface tracer inputs input = freshChecker tracer ErrorLvl $ do
  origin <- prepare inputs.options input
  catch (do
    rustBindings inputs
    Right bytes <- coreLift (readSource []) | Left err => throw (FileErr input err)
    (world ** (contract, dependencies)) <- traceCore "front.elaborate" "front" [("file", input)]
                                          (loadContract origin input bytes)
    let gd = opDef (fst (head (rootDecls contract)))
        root = worldRoot world
    audited <- bindL (auditSource root gd) (const (auditAfterLower root gd))
    -- Audit errors carry a location in the text but no editor span.
    send (case audited of
            Left err => diagnostic origin EmptyFC (formatFrontErr err)
            Right () => renderContract (Editor dependencies) contract)
    pure audited)
    (\err => do
      send (diagnostic origin (fromMaybe EmptyFC (getErrorLoc err)) !(Idris.Error.errorText err))
      Left <$> errorToRefusal inputs.options err)

checkProduct : SourceProduct -> SourceProduct -> String -> Either FrontErr ()
checkProduct PublicLibrary MainProgram path =
  Left (refuseAt RefLibrary (MkLoc path 1 1) "the selected target has no public library ABI"
          "use --target=wasm64-unknown-unknown with --library")
checkProduct MainProgram PublicLibrary path =
  Left (refuseAt RefProgram (MkLoc path 1 1) "wasm64 requires public operations"
          "compile a library with --library or select a native target")
checkProduct _ _ _ = Right ()

lowerSource : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
              (inputs : BuildInputs) -> String -> (w : CheckedWorld ** Entry w) ->
              Core (Either FrontErr (Exists (Translation inputs)))
lowerSource inputs path (world ** entry) = traceCore "front.lower" "front" [] $ do
  result <- bindL (issueProviders inputs world) (lowerModule inputs world entry path)
  pure (map (Evidence world) result)

compileFile : TimeTracer -> (inputs : BuildInputs) -> SourceProduct -> String -> String ->
              Core (Either FrontErr (Exists (Translation inputs)))
compileFile tracer inputs product inputPath buildDir = freshChecker tracer ErrorLvl $ do
  catch (do
    Right () <- pure (checkProduct product (targetProduct inputs.profile) inputPath)
      | Left err => pure (Left err)
    mainMod <- prepare inputs.options inputPath
    setBuildDir buildDir
    rustBindings inputs
    entry <- traceCore "front.elaborate" "front" [("file", inputPath)] $
             the (Core (w : CheckedWorld ** Entry w)) $ case product of
      PublicLibrary => do
        Right bytes <- coreLift (sourceFromFile inputPath) | Left err => throw (FileErr inputPath err)
        (w ** (api, _)) <- loadContract mainMod inputPath bytes
        pure (w ** Library api)
      MainProgram => map (\w => (w ** Program)) (Idris.ModTree.buildMain mainMod inputPath [])
    lowerSource inputs inputPath entry)
    (\err => Left <$> errorToRefusal inputs.options err)

-- Only the lowered program and resolved installation paths survive the
-- session. The linker runs in the caller's directory, as for source files.
compilePackage : TimeTracer -> PackageAction -> BuildInputs ->
                 Core (Either FrontErr (Maybe (i : BuildInputs ** Exists (Translation i)), List String, Core ()))
compilePackage tracer cmd inputs = freshChecker tracer InfoLvl $ do
  let file = inputs.command.inputPath
  catch (withCtxt $ do
    configureInput inputs.options
    (pkg, program) <- traceCore "front.build_package" "front" [("pkg", file)] (buildPackage file (rustBindings inputs))
    install <- case cmd of
      BuildPackage => pure (pure ())
      InstallPackage => prepareInstall pkg
    sources <- case tracer of
      TracerOff => pure []
      TracerOn {} => do
        dir <- getWorkingDir
        pure (map (\(_, src) => dir </> src) (maybe pkg.modules (:: pkg.modules) pkg.mainmod))
    let publish = traceCore "front.publish_pkg" "front" [] install
    case program of
      Nothing => pure (Right (Nothing, sources, publish))
      Just app => do
        let out = namedOutput app.destination inputs
        map (\source => (Just (out ** source), sources, publish)) <$>
          lowerSource out app.sourceFile (app.world ** Program))
    (\err => Left <$> errorToRefusal inputs.options err)

resolveOutputPath : String -> IO String
resolveOutputPath p = if isAbsolute p then pure p else maybe p (</> p) <$> currentDir

-- The checker enters the source or package directory after parsing the CLI.
-- Explicit paths belong to the caller. Only compilation probes a local prefix.
resolvePkgPaths : Bool -> SourceOptions -> IO SourceOptions
resolvePkgPaths probe cfg = do
  paths <- traverse resolveOutputPath cfg.pkgPaths
  pref <- case cfg.prefixDir of
    Just p => fileName <$> resolveOutputPath p.text
    Nothing => if not probe then pure Nothing else do
      Just cwd <- currentDir | Nothing => pure Nothing
      let cand = cwd </> "build" </> "idris2"
      okDir <- exists cand
      pure (if okDir then fileName cand else Nothing)
  pure ({ prefixDir := pref, pkgPaths := paths } cfg)

frontErrExit : FrontErr -> ExitCode
frontErrExit (ErrDiag _) = ExitFailure 3; frontErrExit (ErrInternal _ _) = ExitFailure 1

packageError : Error -> String
packageError err = "fatal: package build failed: " ++ case err of
  FileErr path cause => path ++ ": " ++ show cause
  UserError text => text
  _ => show (getErrorLoc err)

-- Preserve the checker's diagnostic and status through the build boundary.
checked : (Error -> String) -> ExitCode -> Core (Either FrontErr a) -> Build a
checked render code act = MkEitherT $ coreRun act
  (\err => pure (Left (CheckerFailed code (render err))))
  (pure . mapFst (\err => CheckerFailed (frontErrExit err) (formatFrontErr err)))

-- The checker can fail while still in the source directory. Pin the trace
-- to the caller, but only publish it after all destinations are distinct.
beginTrace : CompileCli -> Build TimeTracer
beginTrace cli = case cli.timeTrace of
  Nothing => pure TracerOff
  Just path => if isAbsolute path.text then startTracer (Just path) else do
    Just cwd <- currentDir | Nothing => throwE (NoPlace StartDirectory)
    startTracer (fileName (cwd ++ "/" ++ path.text))

-- Package checking discovers both source paths and the executable name.
-- Until all outputs are distinct, even an error trace could replace an input.
completeTrace : CompileCli -> (TimeTracer -> Build (Build ())) -> Build ()
completeTrace cli prepare = do
  tracer <- beginTrace cli
  Right action <- tryError (prepare tracer)
    | Left err => do
        case tracer of
          TracerOff => pure ()
          TracerOn _ started ref => do
            finished <- nowMicros
            spans <- readIORef ref
            writeIORef ref []
            ignore (fPutStrLn stderr ("time-trace: withheld before output validation (error, "
                    ++ show (max 0 (finished - started)) ++ " us, " ++ show (length spans) ++ " spans)"))
        throwE err
  result <- tryError action
  finishTraceWith tracer (either (const False) (const True) result)
  liftEither result

buildSource : TimeTracer -> SourceProduct -> (inputs : BuildInputs) -> (0 paths : Outputs inputs) -> String -> Build ()
buildSource tracer product inputs paths path = do
  let cli = inputs.command
  Just cwd <- currentDir | Nothing => throwE (NoPlace StartDirectory)
  let out = if cli.outputPath == "" || cli.outputPath == "-" then "a.out" else cli.outputPath
  buildDir <- liftIO (resolveOutputPath (out ++ ".idris-build"))
  source <- checked (\e => "unsupported (elaboration): checker error at " ++ show (getErrorLoc e)) (ExitFailure 3)
                    (compileFile tracer inputs product path buildDir)
  True <- changeDir cwd | False => throwE (NoPlace OutputDirectory)
  runModuleTraced tracer inputs paths source

perform : CliAction -> Build ()
perform (ActQuery q tid) = runQuery q tid
perform (ActPackage opts cmd cli) = completeTrace cli $ \tracer => do
  cfg <- liftIO (resolvePkgPaths False opts)
  inputs <- loadInputs cli cfg
  (program, sources, publish) <- checked packageError (ExitFailure 3) (compilePackage tracer cmd inputs)
  deliver <- case program of
    Nothing => inspectOutputs cli sources $> the (Build ()) (pure ())
    Just (out ** source) => do
      paths <- distinctOutputs out sources
      pure (runModuleTraced tracer out paths source)
  pure $ do
    deliver
    checked packageError (ExitFailure 1) (Right <$> publish)
perform (ActSource opts command cli) = completeTrace cli $ \tracer => do
  cfg <- liftIO (resolvePkgPaths True opts)
  path <- liftIO (resolveOutputPath cli.inputPath)
  inputs <- loadInputs cli cfg
  let inspect : Core (Either FrontErr ()) -> Build (Build ())
      inspect act = inspectOutputs cli [] $> checked packageError (ExitFailure 3) act
  case command of
    CheckDraft => inspect (checkDraft tracer inputs path)
    DescribeAPI => inspect (checkInterface tracer inputs path)
    Lower product => do
      paths <- distinctOutputs inputs []
      pure (buildSource tracer product inputs paths path)

main : IO ()
main = do
  args <- drop 1 <$> getArgs
  case parseCli args of
    Left wrong => ignore (fPutStrLn stderr ("usage error: " ++ show wrong ++ "\n" ++ usageText)) >> exitWith (ExitFailure 2)
    Right action => runBuild (perform action)
