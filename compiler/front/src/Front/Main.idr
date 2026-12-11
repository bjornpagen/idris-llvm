-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Command-line driver for `idris-llvm-front`.
|||
||| Type-checks an Idris 2 module via `compiler/checker` (`Idris.Host`),
||| lowers the strict monomorphic subset to `UOp.Wire.UIRModule`, and writes
||| exact raw `UIRM\x01` binary bytes via `Data.Buffer` + `System.File.Buffer`.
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
import Front.Diag
import Front.Lower
import Idris.CommandLine
import Idris.Error
import Idris.Host
import Idris.ModTree
import Idris.Package
import Idris.Package.Types
import Idris.REPL.Common
import Idris.REPL.Opts
import Idris.SetOptions
import Idris.Syntax
import Libraries.Utils.Path
import System
import System.Directory
import System.File
import System.File.Buffer
import UOp.Arena
import UOp.Codec
import UOp.Op
import UOp.Pass.Perceus
import UOp.Pass.Pipeline
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default covering

data Action = ActCompile String String | ActBuildPkg PkgCommand String

record CliConfig where
  constructor MkCliConfig
  action       : Maybe Action
  inputFile, outputFile, sourceDir, prefixDir : Maybe String
  pkgPaths, packages : List String
  noPrelude, dumpUir, verifyUir, totalDefault, traceLower, rawUir, skipRewrite : Bool
  hwTarget     : HwTarget

defaultConfig : CliConfig
defaultConfig = MkCliConfig Nothing Nothing Nothing Nothing Nothing [] [] False False True False False False False targetAppleM6

parseHwTarget : String -> Maybe HwTarget
parseHwTarget "apple-m6"        = Just targetAppleM6
parseHwTarget "host"            = Just targetAppleM6
parseHwTarget "arm64-linux-16k" = Just targetAppleM6
parseHwTarget "arm64-linux-4k"  = Just targetAppleM6
parseHwTarget "zen3"            = Just targetZen3
parseHwTarget "x86_64-linux-4k" = Just targetZen3
parseHwTarget "metal-m6"        = Just targetMetalM6
parseHwTarget "ptx-sm86"        = Just targetPtxSm86
parseHwTarget _                 = Nothing

parseCli : List String -> Either String CliConfig
parseCli args = go args defaultConfig
  where
    go : List String -> CliConfig -> Either String CliConfig
    go [] cfg = case cfg.action of
      Just _  => Right cfg
      Nothing => case (cfg.inputFile, cfg.outputFile) of
        (Just inp, Just out) => Right ({ action := Just (ActCompile inp out) } cfg)
        (Nothing, _) => Left "missing input .idr file"; (_, Nothing) => Left "missing -o <output.uir>"
    go ("-o" :: out :: r) c             = go r ({ outputFile := Just out } c)
    go ("--dump-uir" :: r) c            = go r ({ dumpUir := True } c)
    go ("--no-verify" :: r) c           = go r ({ verifyUir := False } c)
    go ("--no-prelude" :: r) c          = go r ({ noPrelude := True } c)
    go ("--total" :: r) c               = go r ({ totalDefault := True } c)
    go ("--trace" :: r) c               = go r ({ traceLower := True } c)
    go ("--raw-uir" :: r) c             = go r ({ rawUir := True } c)
    go ("--skip-rewrite" :: r) c        = go r ({ skipRewrite := True } c)
    go ("--target" :: t :: r) c         = case parseHwTarget t of
                                            Just hw => go r ({ hwTarget := hw } c)
                                            Nothing => Left ("unknown target: " ++ t)
    go ("--source-dir" :: d :: r) c     = go r ({ sourceDir := Just d } c)
    go ("--prefix" :: d :: r) c         = go r ({ prefixDir := Just d } c)
    go ("--package-path" :: d :: r) c   = go r ({ pkgPaths $= (++ [d]) } c)
    go ("-p" :: p :: r) c               = go r ({ packages $= (++ [p]) } c)
    go ("--package" :: p :: r) c        = go r ({ packages $= (++ [p]) } c)
    go ("--install-pkg" :: p :: r) c    = go r ({ action := Just (ActBuildPkg Install p) } c)
    go ("--build-pkg" :: p :: r) c      = go r ({ action := Just (ActBuildPkg Build p) } c)
    go (arg :: r) c =
      if isPrefixOf "--target=" arg then
        let t = substr 9 (length arg) arg in
        case parseHwTarget t of
          Just hw => go r ({ hwTarget := hw } c)
          Nothing => Left ("unknown target: " ++ t)
      else if isPrefixOf "-" arg then Left ("unknown option: " ++ arg)
      else case c.inputFile of Nothing => go r ({ inputFile := Just arg } c); Just _ => Left ("multiple input files given: " ++ arg)

writeBytesRaw : String -> List Bits8 -> IO (Either String ())
writeBytesRaw path bytes = do
  let len = cast {to = Int} (length bytes)
  Just buf <- newBuffer len
    | Nothing => pure (Left ("failed to allocate " ++ show len ++ "-byte output buffer"))
  fillBuf buf 0 bytes
  Right () <- writeBufferToFile path buf len
    | Left (ferr, _) => pure (Left ("failed writing " ++ path ++ ": " ++ show ferr))
  pure (Right ())
  where
    fillBuf : Buffer -> Int -> List Bits8 -> IO ()
    fillBuf _ _ []            = pure ()
    fillBuf buf idx (b :: bs) = setBits8 buf idx b >> fillBuf buf (idx + 1) bs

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
  txt <- host.errorText err
  let loc = fcToLoc (fromMaybe EmptyFC (getErrorLoc err))
  pure $ ErrDiag $ case err of
    Unsupported fc _    => MkDiag RefUnsupported txt (fcToLoc fc) "remove the unsupported construct"
    ModuleNotFound fc _ => MkDiag (if elem "contrib" cfg.packages then RefProgram else RefElaboration) txt (fcToLoc fc) "ensure all imported modules are available"
    _                   => MkDiag RefElaboration txt loc "fix the Idris 2 type or elaboration error"

withSession : REPLOpts -> ({auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} -> Core a) -> Core a
withSession opts act = do c <- newRef Ctxt !initDefs; s <- newRef Syn initSyntax; o <- newRef ROpts opts; act

compileFile : CliConfig -> String -> String -> Core (Either FrontErr ())
compileFile cfg inputPath outputPath = withSession (defaultOpts ErrorLvl) $
  catch (do
    configurePkgPaths cfg
    when cfg.noPrelude $ updateSession { noprelude := True }
    when cfg.totalDefault $ updateSession { totalReq := Total }
    when (not cfg.noPrelude) $ addPkgIfPresent "prelude" >> addPkgIfPresent "base"
    traverse_ (\p => if p == "contrib" then addPkgIfPresent p else addPkgDir p anyBounds) cfg.packages
    let (dir, fname) = case cfg.sourceDir of
          Just sdir => let pref = sdir ++ "/" in (sdir, if isPrefixOf pref inputPath then pack (drop (length pref) (unpack inputPath)) else inputPath)
          Nothing   => fromMaybe (".", inputPath) (splitParent inputPath)
    setWorkingDir dir; setBuildDir (maybe "." fst (splitParent outputPath) </> ".idris-build")
    mainMod <- ctxtPathToNS fname
    case !(host.buildMain mainMod fname) of
      NotBuilt (e ::: _) => Left <$> errorToRefusal cfg e
      Reloaded _ => do
        Right mod0 <- lowerModule mainMod cfg.verifyUir cfg.traceLower | Left ferr => pure (Left ferr)
        let optRes : Either FrontErr UIRModule
            optRes = if cfg.rawUir then Right mod0 else
              case runMiddleEndOpts cfg.skipRewrite cfg.hwTarget mod0 of
                Right res               => Right res.postTail.mod
                Left (ErrRefusal ref)   => Left (ErrDiag (MkDiag RefUniqueness ref.what (MkLoc inputPath 0 0) ref.guidance))
                Left perr               => Left (ErrIO ("middle-end failed: " ++ show perr))
        Right mod <- pure optRes | Left ferr => pure (Left ferr)
        when cfg.dumpUir $ coreLift (putStr (dumpModuleAscii mod))
        Right () <- coreLift (writeBytesRaw outputPath (encodeModule mod)) | Left ioMsg => pure (Left (ErrIO ioMsg))
        pure (Right ()))
    (\err => Left <$> errorToRefusal cfg err)

runPkgAction : CliConfig -> PkgCommand -> String -> Core (Either FrontErr ())
runPkgAction cfg cmd pkgFile = withSession (defaultOpts InfoLvl) $ do
  configurePkgPaths cfg; when (not cfg.noPrelude) $ addPkgIfPresent "prelude"
  host.processPackage cmd pkgFile; pure (Right ())

resolveOutputPath : String -> IO String
resolveOutputPath p = if isAbsolute p then pure p else maybe p (</> p) <$> currentDir

usageText : String
usageText = "usage: idris-llvm-front <input.idr> -o <output.uir> [--dump-uir] [--no-prelude] [--prefix <dir>] [--package-path <dir>] [-p <pkg>] [--total] [--no-verify]\n       idris-llvm-front --install-pkg <pkg.ipkg> --prefix <dir>"

frontErrExit : FrontErr -> ExitCode
frontErrExit (ErrDiag _) = ExitFailure 3; frontErrExit (ErrUsage _) = ExitFailure 2; frontErrExit (ErrIO _) = ExitFailure 1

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
    Right cfg => case cfg.action of
      Nothing => ignore (fPutStrLn stderr usageText) >> exitWith (ExitFailure 2)
      Just (ActBuildPkg cmd pkgFile) =>
        runCoreAction (runPkgAction cfg cmd pkgFile)
          (\err => "fatal: package build failed: " ++ show (getErrorLoc err)) (ExitFailure 1)
      Just (ActCompile inp out) => do
        absInp <- resolveOutputPath inp
        absOut <- resolveOutputPath out
        absPkgPaths <- traverse resolveOutputPath cfg.pkgPaths
        mPref <- case cfg.prefixDir of
          Just p  => Just <$> resolveOutputPath p
          Nothing => do
            Just cwd <- currentDir | Nothing => pure Nothing
            let cand = cwd </> "build" </> "idris2"
            okDir <- exists cand
            pure (if okDir then Just cand else Nothing)
        let cfg0 = { prefixDir := mPref, pkgPaths := absPkgPaths } cfg
        runCoreAction (compileFile cfg0 absInp absOut)
          (\err => "unsupported (elaboration): checker error at " ++ show (getErrorLoc err)) (ExitFailure 3)
