-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Drop-in pure-Idris CLI driver for the LLVM 24 codegen backend (`idris-llvm`).
||| Decodes canonical `UIRM\x01` / `UIR\x01` binary modules, runs proof-carrying
||| target-aware ADT layout analysis, partitions functions into deterministic
||| size-balanced CGUs via `UOp.Emit.LLVM.Shard`, emits LLVM 24 IR via
||| `UOp.Emit.LLVM.Module`, and drives parallel ThinLTO + stack-size verification
||| + `lld` linking via `UOp.Emit.Driver`.
module UOp.Emit.Main

import Data.Buffer
import Data.List
import Data.Maybe
import Data.String
import System
import System.Directory
import System.File
import System.File.Buffer
import UOp.Arena
import UOp.Codec
import UOp.Emit.Analysis
import UOp.Emit.Driver
import UOp.Emit.LLVM.Types
import UOp.Emit.LLVM.Drop
import UOp.Emit.LLVM.Shard
import UOp.Emit.LLVM.Module
import UOp.Emit.Wasm
import UOp.Module
import UOp.Op
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default covering

failExit : String -> IO a
failExit msg = do
  ignore (fPutStrLn stderr ("idris-llvm: error: " ++ msg))
  exitWith (ExitFailure 1)

readBufBytes : Buffer -> Int -> List Bits8 -> IO (List Bits8)
readBufBytes buf i acc =
  if i < 0 then pure acc
  else do
    b <- getBits8 buf i
    readBufBytes buf (i - 1) (b :: acc)

readBinaryFile : String -> IO (Either String (List Bits8))
readBinaryFile path = do
  Right buf <- createBufferFromFile path
    | Left err => pure (Left ("cannot open input file '" ++ path ++ "': " ++ show err))
  sz <- rawSize buf
  bs <- readBufBytes buf (sz - 1) []
  pure (Right bs)

-- A single graph may refer to callees outside its input. A module is closed.
data Input = Single FnGraph | Whole UIRModule | Library (List Bits8) UIRModule

decodeAnyUIR : List Bits8 -> Either String Input
decodeAnyUIR bs@(0x55 :: 0x49 :: 0x52 :: 0x4D :: 0x01 :: _) = Whole <$> decodeModule bs
decodeAnyUIR bs@(0x55 :: 0x49 :: 0x52 :: 0x01 :: _) = Single <$> decodeFn bs
decodeAnyUIR _ = Left "bad UIR/UIRM magic header (expected binary UIRM\\x01 or UIR\\x01)"

printModuleAscii : UIRModule -> String
printModuleAscii m =
  "; entry @" ++ m.entryName ++ "\n"
  ++ concatMap showSum m.sums
  ++ concatMap printFn m.fns
  where
    showSum : (Nat, List (List Ty)) -> String
    showSum (sid, ctors) =
      "sum #" ++ show sid ++ " = "
      ++ joinBy " | " (map (\fs => "(" ++ joinBy ", " (map show fs) ++ ")") ctors) ++ "\n"

parentDir : String -> Maybe String
parentDir p =
  let rev = dropWhile (== '/') (reverse (unpack p))
  in case break (== '/') rev of
       (_, [])        => Nothing
       (_, _ :: rest) =>
         let up = pack (reverse rest)
         in Just (if up == "" then "/" else up)

basenameOfPath : String -> String
basenameOfPath "" = "a.out"
basenameOfPath p  =
  case reverse (unpack p) of
    [] => "a.out"
    cs => case pack (reverse (fst (break (== '/') cs))) of
            "" => "a.out"
            nm => nm

findRepoRootFrom : Nat -> String -> IO (Maybe String)
findRepoRootFrom Z _ = pure Nothing
findRepoRootFrom (S k) dir = do
  ok <- exists (dir ++ "/.toolchain/llvm/bin/clang")
  if ok
    then pure (Just dir)
    else case parentDir dir of
      Nothing => pure Nothing
      Just up => if up == dir then pure Nothing else findRepoRootFrom k up

discoverRoot : IO String
discoverRoot = do
  mEnv <- getEnv "IDRIS_LLVM_ROOT"
  case mEnv of
    Just r => if r /= "" then pure r else walkCwd
    Nothing => walkCwd
  where
    walkCwd : IO String
    walkCwd = do
      Just cwd <- currentDir | Nothing => pure "."
      mFound <- findRepoRootFrom 16 cwd
      case mFound of
        Just r  => pure r
        Nothing => do
          argv0 <- head' <$> getArgs
          case argv0 >>= parentDir of
            Just exeDir => fromMaybe cwd <$> findRepoRootFrom 16 exeDir
            Nothing     => pure cwd

discoverRuntimeDir : String -> IO String
discoverRuntimeDir root = do
  mEnv <- getEnv "IDRIS_LLVM_RUNTIME_DIR"
  case mEnv of
    Just d => if d /= "" then pure d else probe
    Nothing => probe
  where
    complete : String -> IO Bool
    complete dir = do
      True <- exists (dir ++ "/libidris_rt.a") | False => pure False
      True <- exists (dir ++ "/idris_rt.thin.o") | False => pure False
      exists (dir ++ "/idris-llvm-jobs")

    probe : IO String
    probe = do
      let devDir = root ++ "/build/dev/runtime"
          relDir = root ++ "/build/release/runtime"
      okDev <- complete devDir
      if okDev
        then pure devDir
        else do
          okRel <- complete relDir
          pure (if okRel then relDir else devDir)

discoverToolchain : IO ToolchainPaths
discoverToolchain = do
  root  <- discoverRoot
  rtDir <- discoverRuntimeDir root
  let tc0    = defaultToolchainPaths root
      gmpDef = root ++ "/.toolchain/sysroot/usr/lib/libgmp.a"
  hasGmp <- exists gmpDef
  pure ({ runtimeArchive := rtDir ++ "/libidris_rt.a"
        , runtimeBitcode := rtDir ++ "/idris_rt.thin.o"
        , jobsBin := rtDir ++ "/idris-llvm-jobs"
        , runtimeCheckedArchive := rtDir ++ "/libidris_rt_checked.a"
        , gmpArchive := if hasGmp then Just gmpDef else Nothing
        } tc0)

-- Output sent to stdout must not borrow a filename beside the input. Two
-- compilers can read the same module, including from a read-only directory.
stdoutTemp : IO String
stdoutTemp = do
  (path, 0) <- System.run "mktemp"
    | _ => failExit "cannot create temporary output"
  pure (trim path)

writeTextOrStdout : String -> String -> IO ()
writeTextOrStdout path content =
  if path == "" || path == "-"
    then putStr content
    else do
      Right () <- writeFile path content
        | Left err => failExit ("cannot write '" ++ path ++ "': " ++ show err)
      pure ()

runQuery : QueryKind -> TargetId -> IO ()
runQuery QueryHelp _ = putStr usageText
runQuery QueryCpuFlags tid = putStrLn (cpuFlagsForTarget (resolveTargetProfile tid))
runQuery QueryTargetTriple tid = putStrLn (resolveTargetProfile tid).hw.triple
runQuery QueryLinkFlags tid = do
  tc <- discoverToolchain
  let tp     = resolveTargetProfile tid
      gmpSuf = if tp.arch == ArchWasm64 then "" else maybe "" (\g => " " ++ g) tc.gmpArchive
  putStrLn (linkFlagsForTarget tp ++ gmpSuf)

verifyInputMod : Phase -> Input -> Either VerifyError ()
verifyInputMod ph (Single fg) = ignore $ verifyFn ph emptyTypeEnv [graphSignature fg] fg
verifyInputMod ph (Whole m) = ignore (checkLinked ph m.sums m.fns)
verifyInputMod ph (Library _ m) = ignore (checkLinked ph m.sums m.fns)

trimTrailingSlashes : String -> String
trimTrailingSlashes s =
  let cs = reverse (dropWhile (== '/') (reverse (unpack s)))
  in case cs of
       [] => "/"
       _  => pack cs

resolveLtoCacheDir : LtoCachePolicy -> IO (Maybe String)
resolveLtoCacheDir LtoCacheDisabled = pure Nothing
resolveLtoCacheDir (LtoCacheDir d)  = pure (Just (trimTrailingSlashes (trim d)))
resolveLtoCacheDir LtoCacheDefault  = do
  mTmp <- getEnv "TMPDIR"
  let base = case mTmp of
               Just t  => if trim t /= "" then trimTrailingSlashes (trim t) else "/tmp"
               Nothing => "/tmp"
  pure (Just (base ++ "/idris-llvm-lto-cache"))

-- The linker assigns unlisted stack diagnostics to the entry unit. Include
-- generated symbols so a cache hit on a leaf recovers its actual frames.
releaseNames : ReleaseGroup -> List String
releaseNames g = concatMap names g.members
  where
    names : SumLayoutInfo -> List String
    names si = sumReleaseName si.sumId ::
      (if isJust g.stepGroup then [sumSccStepName si.sumId] else [])

attachShardFns : List CguShard -> List (Nat, String) -> List EmittedShard
attachShardFns [] [] = []
attachShardFns (sh :: shs) ((sid, ir) :: irs) =
  let names = map (\(_, fg) => fg.fnName) sh.fnEntries ++ concatMap releaseNames sh.releases
  in MkEmittedShard sid names ir :: attachShardFns shs irs
attachShardFns _ ((sid, ir) :: irs) =
  MkEmittedShard sid [] ir :: attachShardFns [] irs
attachShardFns _ [] = []

runCompile : CompileCli -> IO ()
runCompile cli = do
  let tp = resolveTargetProfile cli.targetId
  Right rawBytes <- readBinaryFile cli.inputPath
    | Left err => failExit err
  let decoded = case tp.arch of
                  ArchWasm64 => uncurry Library <$> decodeLibrary rawBytes
                  _ => decodeAnyUIR rawBytes
  Right input <- pure decoded
    | Left err => failExit ("decode failed: " ++ err)
  when (cli.verifyInput || tp.arch == ArchWasm64) $ do
    let ph = if cli.emit == EmitMetal || cli.emit == EmitPtx then PhPreDefunc else PhPostFrames
    case verifyInputMod ph input of
      Left verr => failExit ("verify failed: " ++ show verr)
      Right _   => pure ()
  let mod = case input of
              Single fg => MkUIRModule fg.fnName [] [fg]
              Whole m => m
              Library _ m => m
      layouts = UOp.Emit.Analysis.computeLayouts mod tp.hw
  when cli.dumpLayout $
    ignore (fPutStr stderr (dumpLayoutTable layouts))
  case cli.emit of
    EmitUir => writeTextOrStdout cli.outputPath (printModuleAscii mod)
    EmitMetal => failExit "Metal emission is handled by UOp.Emit.Metal (use --emit=llvm/obj/asm/exe here)"
    EmitPtx => failExit "PTX emission is handled by UOp.Emit.PTX (use --emit=llvm/obj/asm/exe here)"
    _ => do
      let wantStdout  = (cli.emit == EmitLlvm || cli.emit == EmitAsm)
                        && (cli.outputPath == "" || cli.outputPath == "-")
          progName    = if wantStdout then "a.out" else basenameOfPath cli.outputPath
          emitOpts    = MkLlvmEmitOptions tp cli.checkedRuntime cli.optimize
                          (tp.hw.backend == BackendPTX) progName
          forceSingle = cli.emit /= EmitExe || tp.hw.backend == BackendPTX || tp.arch == ArchWasm64
          plan        = partitionModule mod (releaseGroups layouts emitOpts) cli.cguPolicy forceSingle
      shards <- case input of
        Library contract _ => do
          when cli.checkedRuntime $ failExit "the native checked runtime cannot be linked into wasm64"
          Right ir <- pure (emitWasm mod layouts emitOpts contract)
            | Left err => failExit err
          pure [(the Nat 0, ir)]
        _ => either failExit pure (emitLlvmShards mod layouts emitOpts plan)
      case (wantStdout && cli.emit == EmitLlvm && not cli.optimize, shards) of
        (True, (_, ir0) :: _) => putStr ir0
        _ => do
          tc       <- discoverToolchain
          cacheDir <- resolveLtoCacheDir cli.ltoCache
          actualOut <- if wantStdout then stdoutTemp else pure cli.outputPath
          let emittedShards = attachShardFns plan.shards shards
              drvOpts       = MkDriverOptions tp cli.emit cli.optimize cli.checkedRuntime
                                cli.enableLto cacheDir progName actualOut tc False
          Right res <- runLlvmPipeline mod emittedShards drvOpts
            | Left err => do
                when wantStdout $ ignore (removeFile actualOut)
                failExit err
          when cli.showStats $
            ignore (fPutStr stderr (describeTargetProfile tp
                     ++ "llvm: cgu=" ++ show plan.cguCount
                     ++ (if tp.arch == ArchWasm64 then "" else " " ++ show res.stackReport) ++ "\n"))
          when wantStdout $ do
            txt <- readFile actualOut
            ignore (removeFile actualOut)
            case txt of
              Left err => failExit ("cannot read temp output: " ++ show err)
              Right s => putStr s

main : IO ()
main = do
  args <- drop 1 <$> getArgs
  case parseCli args of
    Left err               => failExit err
    Right (ActQuery q tid) => runQuery q tid
    Right (ActCompile cli) => runCompile cli
