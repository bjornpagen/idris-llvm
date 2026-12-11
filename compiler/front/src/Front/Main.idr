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
import UOp.Typed
import UOp.Types
import UOp.Wire

%default covering

data Action = ActCompile String String | ActBuildPkg PkgCommand String

record CliConfig where
  constructor MkCliConfig
  action       : Maybe Action
  inputFile    : Maybe String
  outputFile   : Maybe String
  sourceDir    : Maybe String
  prefixDir    : Maybe String
  pkgPaths     : List String
  packages     : List String
  noPrelude    : Bool
  dumpUir      : Bool
  verifyUir    : Bool
  totalDefault : Bool
  traceLower   : Bool

defaultConfig : CliConfig
defaultConfig = MkCliConfig Nothing Nothing Nothing Nothing Nothing [] [] False False True False False

parseCli : List String -> Either String CliConfig
parseCli args = go args defaultConfig
  where
    finish : CliConfig -> Either String CliConfig
    finish cfg = case cfg.action of
      Just _  => Right cfg
      Nothing => case (cfg.inputFile, cfg.outputFile) of
        (Just inp, Just out) => Right ({ action := Just (ActCompile inp out) } cfg)
        (Nothing, _)         => Left "missing input .idr file"
        (_, Nothing)         => Left "missing -o <output.uir>"

    go : List String -> CliConfig -> Either String CliConfig
    go [] cfg = finish cfg
    go ("-o" :: out :: rest) cfg             = go rest ({ outputFile := Just out } cfg)
    go ("--dump-uir" :: rest) cfg            = go rest ({ dumpUir := True } cfg)
    go ("--no-verify" :: rest) cfg           = go rest ({ verifyUir := False } cfg)
    go ("--no-prelude" :: rest) cfg          = go rest ({ noPrelude := True } cfg)
    go ("--total" :: rest) cfg               = go rest ({ totalDefault := True } cfg)
    go ("--trace" :: rest) cfg               = go rest ({ traceLower := True } cfg)
    go ("--source-dir" :: dir :: rest) cfg   = go rest ({ sourceDir := Just dir } cfg)
    go ("--prefix" :: dir :: rest) cfg       = go rest ({ prefixDir := Just dir } cfg)
    go ("--package-path" :: dir :: rest) cfg = go rest ({ pkgPaths $= (++ [dir]) } cfg)
    go ("-p" :: pkg :: rest) cfg             = go rest ({ packages $= (++ [pkg]) } cfg)
    go ("--package" :: pkg :: rest) cfg      = go rest ({ packages $= (++ [pkg]) } cfg)
    go ("--install-pkg" :: p :: rest) cfg    = go rest ({ action := Just (ActBuildPkg Install p) } cfg)
    go ("--build-pkg" :: p :: rest) cfg      = go rest ({ action := Just (ActBuildPkg Build p) } cfg)
    go (arg :: rest) cfg =
      if isPrefixOf "-" arg then Left ("unknown option: " ++ arg)
      else case cfg.inputFile of
        Nothing => go rest ({ inputFile := Just arg } cfg)
        Just _  => Left ("multiple input files given: " ++ arg)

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

configureSession : {auto c : Ref Ctxt Defs} -> CliConfig -> Core ()
configureSession cfg = do
  configurePkgPaths cfg
  when cfg.noPrelude $ updateSession { noprelude := True }
  when cfg.totalDefault $ updateSession { totalReq := Total }
  when (not cfg.noPrelude) $ addPkgIfPresent "prelude" >> addPkgIfPresent "base"
  traverse_ (\p => if p == "contrib" then addPkgIfPresent p else addPkgDir p anyBounds) cfg.packages

errorToRefusal : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                 {auto o : Ref ROpts REPLOpts} -> CliConfig -> Error -> Core FrontErr
errorToRefusal cfg err = do
  txt <- host.errorText err
  let loc = fcToLoc (fromMaybe EmptyFC (getErrorLoc err))
  case err of
    Unsupported fc _ => pure (ErrDiag (MkDiag RefUnsupported txt (fcToLoc fc) "remove the unsupported construct"))
    ModuleNotFound fc _ =>
      let kind = if elem "contrib" cfg.packages then RefProgram else RefElaboration in
      pure (ErrDiag (MkDiag kind txt (fcToLoc fc) "ensure all imported modules are available"))
    _ => pure (ErrDiag (MkDiag RefElaboration txt loc "fix the Idris 2 type or elaboration error"))

compileFile : CliConfig -> String -> String -> Core (Either FrontErr ())
compileFile cfg inputPath outputPath = do
  defs0 <- initDefs
  c <- newRef Ctxt defs0
  s <- newRef Syn initSyntax
  o <- newRef ROpts (defaultOpts ErrorLvl)
  catch runCompile (\err => Left <$> errorToRefusal cfg err)
  where
    runCompile : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                 {auto o : Ref ROpts REPLOpts} -> Core (Either FrontErr ())
    runCompile = do
      configureSession cfg
      let (dir, fname) = case cfg.sourceDir of
            Just sdir =>
              let pref = sdir ++ "/"
                  rel  = if isPrefixOf pref inputPath then pack (drop (length pref) (unpack inputPath)) else inputPath
              in (sdir, rel)
            Nothing => fromMaybe (".", inputPath) (splitParent inputPath)
      setWorkingDir dir
      setBuildDir (maybe "." fst (splitParent outputPath) </> ".idris-build")
      mainMod <- ctxtPathToNS fname
      case !(host.buildMain mainMod fname) of
        NotBuilt (e ::: _) => Left <$> errorToRefusal cfg e
        Reloaded _ => do
          Right mod <- lowerModule mainMod cfg.verifyUir cfg.traceLower | Left ferr => pure (Left ferr)
          when cfg.dumpUir $ coreLift (putStr (dumpModuleAscii mod))
          Right () <- coreLift (writeBytesRaw outputPath (encodeModule mod)) | Left ioMsg => pure (Left (ErrIO ioMsg))
          pure (Right ())

runPkgAction : CliConfig -> PkgCommand -> String -> Core (Either FrontErr ())
runPkgAction cfg cmd pkgFile = do
  defs0 <- initDefs
  c <- newRef Ctxt defs0
  s <- newRef Syn initSyntax
  o <- newRef ROpts (defaultOpts InfoLvl)
  configurePkgPaths cfg
  when (not cfg.noPrelude) $ addPkgIfPresent "prelude"
  host.processPackage cmd pkgFile
  pure (Right ())

resolveOutputPath : String -> IO String
resolveOutputPath p =
  if isAbsolute p then pure p else maybe p (</> p) <$> currentDir

usageText : String
usageText =
  "usage: idris-llvm-front <input.idr> -o <output.uir> [--dump-uir] [--no-prelude] "
  ++ "[--prefix <dir>] [--package-path <dir>] [-p <pkg>] [--total] [--no-verify]\n"
  ++ "       idris-llvm-front --install-pkg <pkg.ipkg> --prefix <dir>"

frontErrExit : FrontErr -> ExitCode
frontErrExit (ErrDiag _)  = ExitFailure 3
frontErrExit (ErrUsage _) = ExitFailure 2
frontErrExit (ErrIO _)    = ExitFailure 1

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
