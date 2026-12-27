-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The checker releases its context before planning. A request is written
||| only for explicit export or a requested self-hosting capture.
module Front.Main

import Core.Context
import Core.Core
import Core.Directory
import Core.FC
import Core.Name.Namespace
import Core.Options
import Data.Buffer
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Front
import Front.Contract
import Front.Diag
import Front.Holes
import Front.Lower
import Front.Lower.Audit
import Front.Lower.Call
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
import UOp.Arena
import UOp.Codec
import UOp.Contract
import UOp.Emit.Driver
import UOp.Emit.TimeTrace
import UOp.Op
import UOp.Request
import UOp.Rust
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default covering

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
capture : RequestUse -> (hw : HwTarget) -> String -> (source : SourceGraph hw imports) -> Build ()
capture use hw path source = do
  Because _ <- liftEither (mapFst (NotWritable path) (captureProof hw source))
  let header = encodeRequestHeader hw source
  let size = cast {to = Int} (length header)
  Just buf <- newBuffer size | Nothing => throwE (NoSpace size)
  liftIO (fillBuf buf 0 header)
  writeFns (moduleBodies source.input.mod) buf size size source.input.mod.fns
  where
    match : Buffer -> Buffer -> Int -> Build ()
    match buf expected end = when (end > 0) $ do
      let i = end - 1
      x <- getBits8 buf i
      y <- getBits8 expected i
      unless (x == y) (throwE (StaleRequest path))
      match buf expected i

    writeFns : Bodies -> Buffer -> Int -> Int -> List FnGraph -> Build ()
    writeFns _ buf _ used [] = case use of
      Save => onFile (WriteRequest path) (mapFst fst <$> writeBufferToFile path buf used)
      Revalidate => do
        expected <- onFile (OpenRequest path) (createBufferFromFile path)
        unless (!(rawSize expected) == used) (throwE (StaleRequest path))
        match buf expected used
    writeFns bodies buf cap used (fg :: rest) = do
      let body = encodeFnBody bodies fg
          end = used + cast (length body)
          size = if end > cap then max end (cap + cap) else cap
      when (end < used) (throwE (NoSpace end))
      Just dst <- the (Build (Maybe Buffer)) (if size == cap then pure (Just buf) else resizeBuffer buf size)
        | Nothing => throwE (NoSpace size)
      liftIO (fillBuf dst used body)
      writeFns bodies dst size end rest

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

-- Use an isolated package context so a generated primitive cannot grant
-- permission for an extern pragma in an application module.
compileBinding : SourceOptions -> String -> RustPackage -> Core ()
compileBinding cfg dir pkg = do
  c <- newRef Ctxt !initDefs
  s <- newRef Syn initSyntax
  o <- newRef ROpts (defaultOpts ErrorLvl)
  configureLibraries cfg
  parts <- traverse intern (forget (Data.String.split (== '.') pkg.rootModule))
  let root = nsAsModuleIdent (nsOf parts)
  setSourceDir (Just pkg.sourceRoot)
  setBuildDir dir
  file <- nsToSource EmptyFC root
  buildAll [(root, file)]

rustBindings : {auto c : Ref Ctxt Defs} -> SourceOptions -> BuildInputs -> Core ()
rustBindings cfg inputs = whenJust inputs.bindings $ \native => do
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
      compileBinding cfg dir pkg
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
checkDraft : SourceOptions -> BuildInputs -> String -> Core (Either FrontErr ())
checkDraft cfg inputs input = do
  c <- newRef Ctxt !initDefs
  s <- newRef Syn initSyntax
  o <- newRef ROpts (defaultOpts ErrorLvl)
  catch (do
    origin <- prepare cfg input
    rustBindings cfg inputs
    Right bytes <- coreLift (sourceFromFile input) | Left err => throw (FileErr input err)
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
               ModuleIdent -> String -> SourceBuf -> Core (Contract, List String, CheckedWorld)
loadContract origin input bytes = do
  checked <- checkSource Nothing origin input bytes
  contract <- describe origin checked.declarations
  world <- checked.reload
  pure (contract, checked.dependencies, world)

-- Errors and spans are delivered on the same channel as a successful
-- projection. A failed elaboration cannot publish a stale signature.
checkInterface : SourceOptions -> BuildInputs -> String -> Core (Either FrontErr ())
checkInterface cfg inputs input = do
  c <- newRef Ctxt !initDefs
  s <- newRef Syn initSyntax
  o <- newRef ROpts (defaultOpts ErrorLvl)
  origin <- prepare cfg input
  catch (do
    rustBindings cfg inputs
    Right bytes <- coreLift (readSource []) | Left err => throw (FileErr input err)
    (contract, dependencies, _) <- loadContract origin input bytes
    let (_, gd) = head (roots contract)
    audited <- auditSource origin gd >>= either (pure . Left) (const (auditAfterLower origin gd))
    -- Audit errors carry a location in the text but no editor span.
    send (case audited of
            Left err => diagnostic origin EmptyFC (formatFrontErr err)
            Right () => renderContract (Editor dependencies) contract)
    pure audited)
    (\err => do
      send (diagnostic origin (fromMaybe EmptyFC (getErrorLoc err)) !(Idris.Error.errorText err))
      Left <$> errorToRefusal cfg err)

checkProduct : SourceProduct -> SourceProduct -> String -> Either FrontErr ()
checkProduct PublicLibrary MainProgram path =
  Left (refuseAt RefLibrary (MkLoc path 1 1) "the selected target has no public library ABI"
          "use --target=wasm64-unknown-unknown with --library")
checkProduct MainProgram PublicLibrary path =
  Left (refuseAt RefProgram (MkLoc path 1 1) "wasm64 requires public operations"
          "compile a library with --library or select a native target")
checkProduct _ _ _ = Right ()

beginSpan : TimeTracer -> Core Integer
beginSpan TracerOff = pure 0
beginSpan _         = coreLift nowMicros

endSpan : TimeTracer -> String -> String -> List (String, String) -> Integer -> Core ()
endSpan TracerOff _ _ _ _ = pure ()
endSpan tr name cat detail t0 = do
  t1 <- coreLift nowMicros
  coreLift (recordSpanUs tr name cat t0 t1 detail)

lowerSource : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> TimeTracer -> SourceOptions -> Execution ->
              (inputs : BuildInputs) -> Entry -> CheckedWorld -> String -> Core (Either FrontErr (SourceGraph inputs.profile.hw inputs.leaves))
lowerSource tracer cfg intent inputs entry world path = do
  tLow <- beginSpan tracer
  result <- lowerModule entry world path cfg.traceLower intent inputs.profile.hw inputs.leaves
  endSpan tracer "front.lower" "front" [] tLow
  pure result

compileFile : TimeTracer -> SourceOptions -> Execution -> (inputs : BuildInputs) -> SourceProduct -> String -> String ->
              Core (Either FrontErr (SourceGraph inputs.profile.hw inputs.leaves))
compileFile tracer cfg intent inputs product inputPath buildDir = do
  c <- newRef Ctxt !initDefs
  s <- newRef Syn initSyntax
  o <- newRef ROpts (defaultOpts ErrorLvl)
  catch (do
    Right () <- pure (checkProduct product (targetProduct inputs.profile) inputPath)
      | Left err => pure (Left err)
    mainMod <- prepare cfg inputPath
    setBuildDir buildDir
    rustBindings cfg inputs
    tElab <- beginSpan tracer
    (entry, world) <- case product of
      PublicLibrary => do
        Right bytes <- coreLift (sourceFromFile inputPath) | Left err => throw (FileErr inputPath err)
        (api, _, w) <- loadContract mainMod inputPath bytes
        pure (Library api, w)
      MainProgram => (Program,) <$> Idris.ModTree.buildMain mainMod inputPath []
    endSpan tracer "front.elaborate" "front" [("file", inputPath)] tElab
    lowerSource tracer cfg intent inputs entry world inputPath)
    (\err => Left <$> errorToRefusal cfg err)

-- Only the lowered program and resolved installation paths survive the
-- session. The linker runs in the caller's directory, as for source files.
compilePackage : TimeTracer -> SourceOptions -> Execution -> PackageAction -> String -> (inputs : BuildInputs) ->
                 Core (Either FrontErr (Maybe (String, SourceGraph inputs.profile.hw inputs.leaves), Core ()))
compilePackage tracer cfg intent cmd file inputs = do
  c <- newRef Ctxt !initDefs
  s <- newRef Syn initSyntax
  o <- newRef ROpts (defaultOpts InfoLvl)
  catch (withCtxt $ do
    configureInput cfg
    tPkg <- beginSpan tracer
    (pkg, program) <- buildPackage file (rustBindings cfg inputs)
    endSpan tracer "front.build_package" "front" [("pkg", file)] tPkg
    publish <- case cmd of
      BuildPackage => pure (pure ())
      InstallPackage => prepareInstall pkg
    case program of
      Nothing => pure (Right (Nothing, publish))
      Just app => map (\source => (Just (app.destination, source), publish)) <$>
                    lowerSource tracer cfg intent inputs Program app.world app.sourceFile)
    (\err => Left <$> errorToRefusal cfg err)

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

-- The checker reports its own failures, and nothing of the build has started.
checked : (Error -> String) -> ExitCode -> Core (Either FrontErr a) -> Build a
checked render code act = liftIO $ coreRun act (stop code . render)
  (either (\e => stop (frontErrExit e) (formatFrontErr e)) pure)
  where
    stop : ExitCode -> String -> IO b
    stop status text = ignore (fPutStrLn stderr text) >> exitWith status

buildSource : SourceOptions -> SourceProduct -> Delivery -> CompileCli -> BuildInputs -> String -> Build ()
buildSource cfg product delivery cli inputs path = do
  tracer <- startTracer cli.timeTrace
  Just cwd <- currentDir | Nothing => throwE (NoPlace StartDirectory)
  let out = if cli.outputPath == "" || cli.outputPath == "-" then "a.out" else cli.outputPath
  buildDir <- liftIO (resolveOutputPath (out ++ ".idris-build"))
  source <- checked (\e => "unsupported (elaboration): checker error at " ++ show (getErrorLoc e)) (ExitFailure 3)
              (compileFile tracer cfg (execution cli cfg inputs) inputs product path buildDir)
  True <- changeDir cwd | False => throwE (NoPlace OutputDirectory)
  case delivery of
    RequestOnly => capture Save inputs.profile.hw cli.outputPath source
    GenerateCode request => do
      for_ request $ \(use, file) => capture use inputs.profile.hw file.text source
      when cfg.dumpUir $ putStr (printModuleAscii source.input.mod)
      runModuleTraced tracer cli inputs source
  finishTracer tracer

perform : CliAction -> Build ()
perform (ActQuery q tid) = runQuery q tid
perform (ActPackage opts cmd cli) = do
  tracer <- startTracer cli.timeTrace
  cfg <- liftIO (resolvePkgPaths False opts)
  inputs <- loadInputs cli
  (program, publish) <- checked packageError (ExitFailure 3)
                          (compilePackage tracer cfg (execution cli cfg inputs) cmd cli.inputPath inputs)
  for_ program $ \(out, source) => do
    when cfg.dumpUir $ putStr (printModuleAscii source.input.mod)
    runModuleTraced tracer ({ outputPath := out } cli) inputs source
  checked packageError (ExitFailure 1)
    (do tP <- beginSpan tracer; publish; endSpan tracer "front.publish_pkg" "front" [] tP; pure (Right ()))
  finishTracer tracer
perform (ActSource opts command cli) = do
  cfg <- liftIO (resolvePkgPaths True opts)
  path <- liftIO (resolveOutputPath cli.inputPath)
  inputs <- loadInputs cli
  case command of
    CheckDraft => checked packageError (ExitFailure 3) (checkDraft cfg inputs path)
    DescribeAPI => checked packageError (ExitFailure 3) (checkInterface cfg inputs path)
    Lower product delivery => buildSource cfg product delivery cli inputs path

main : IO ()
main = do
  args <- drop 1 <$> getArgs
  case parseCli args of
    Left wrong => ignore (fPutStrLn stderr ("usage error: " ++ show wrong ++ "\n" ++ usageText)) >> exitWith (ExitFailure 2)
    Right action => runBuild (perform action)
