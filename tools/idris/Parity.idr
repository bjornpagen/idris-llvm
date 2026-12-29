-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone Stage-2 vs Stage-3 self-host parity verifier.
||| Compares compiler binary, UIRM request, `.idris-build`, and installed TTC
||| prefix across stages, refuses symlinks, empty files, and multi-hardlinks
||| (or shared inodes across stages), and isolates the earliest failed phase
||| from `phases.tsv`. A compiler payload is accepted only when one bounded
||| header read positively classifies an ordinary executable file as a native
||| executable of the selected supported platform.
module Parity

import Data.Buffer
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import System
import System.Directory
import System.Escape
import System.File
import System.File.Buffer

%default covering

-- The native executable formats of the four supported host platforms.
data NativeFormat = MachOArm64 | ElfX64 | ElfArm64

formatName : NativeFormat -> String
formatName MachOArm64 = "Mach-O arm64"
formatName ElfX64 = "ELF x86-64"
formatName ElfArm64 = "ELF aarch64"

-- The names are LlvmToolchainInfo.platform_kind, so Bazel passes its own.
platformFormat : String -> Maybe NativeFormat
platformFormat "apple" = Just MachOArm64
platformFormat "linux_x64" = Just ElfX64
platformFormat "linux_arm4" = Just ElfArm64
platformFormat "linux_arm16" = Just ElfArm64
platformFormat _ = Nothing

hostFormat : IO (Maybe NativeFormat)
hostFormat = do
  (out, rc) <- System.run (escapeCmd ["uname", "-sm"])
  pure $ case (rc, words out) of
    (0, ["Darwin", "arm64"]) => Just MachOArm64
    (0, ["Linux", "x86_64"]) => Just ElfX64
    (0, ["Linux", "aarch64"]) => Just ElfArm64
    _ => Nothing

-- The longest header any format needs. Never more is read.
headerBytes : Int
headerBytes = 64

readHeader : String -> IO (Maybe (List Bits8))
readHeader path = do
  Right h <- openFile path Read | Left _ => pure Nothing
  Just buf <- newBuffer headerBytes | Nothing => closeFile h $> Nothing
  got <- readBufferData h buf 0 headerBytes
  closeFile h
  case got of
    Left _ => pure Nothing
    Right n => Just <$> traverse (getBits8 buf) (take (cast n) [0 .. headerBytes - 1])

fieldIs : List Bits8 -> Nat -> List Bits8 -> Bool
fieldIs bs off want = take (length want) (drop off bs) == want

elfMachine : NativeFormat -> List Bits8
elfMachine ElfX64 = [0x3E, 0x00]
elfMachine _ = [0xB7, 0x00]

-- Mach-O: 64-bit magic, CPU_TYPE_ARM64, MH_EXECUTE, full 32-byte header.
-- ELF: ELFCLASS64, little-endian, version 1, ET_EXEC or PIE ET_DYN, the
-- platform's machine, full 64-byte header.
classifyHeader : NativeFormat -> List Bits8 -> Bool
classifyHeader MachOArm64 bs =
  length bs >= 32 && fieldIs bs 0 [0xCF, 0xFA, 0xED, 0xFE]
    && fieldIs bs 4 [0x0C, 0x00, 0x00, 0x01] && fieldIs bs 12 [0x02, 0x00, 0x00, 0x00]
classifyHeader fmt bs =
  length bs >= 64 && fieldIs bs 0 [0x7F, 0x45, 0x4C, 0x46, 0x02, 0x01, 0x01]
    && (fieldIs bs 16 [0x02, 0x00] || fieldIs bs 16 [0x03, 0x00])
    && fieldIs bs 18 (elfMachine fmt)

findSelf : List String -> String -> IO Bool
findSelf preds path = do
  (out, rc) <- System.run (escapeCmd (["find", path, "-maxdepth", "0"] ++ preds))
  pure (rc == 0 && not (null (trim out)))

ordinaryFile : List String
ordinaryFile = ["-type", "f", "-links", "1", "-size", "+0c"]

checkNative : NativeFormat -> String -> String -> IO (List String)
checkNative fmt label path = do
  True <- findSelf (ordinaryFile ++ ["-perm", "-u+x"]) path
    | False => pure ["expected ordinary unlinked non-empty executable file (" ++ label ++ "): " ++ path]
  hdr <- readHeader path
  pure $ if maybe False (classifyHeader fmt) hdr then []
         else ["not a " ++ formatName fmt ++ " executable (" ++ label ++ "): " ++ path]

checkRegularFile : String -> String -> IO (List String)
checkRegularFile label path = do
  ok <- findSelf ordinaryFile path
  pure $ if ok then [] else ["expected non-empty regular unlinked file (" ++ label ++ "): " ++ path]

checkTtcTree : String -> String -> IO (List String)
checkTtcTree label path = do
  True <- findSelf ["-type", "d"] path | False => pure ["expected directory (" ++ label ++ "): " ++ path]
  (ttcOut, ttcRc) <- System.run (escapeCmd ["find", path, "-type", "f", "-name", "*.ttc", "-size", "+0c"])
  pure $ if ttcRc == 0 && not (null (trim ttcOut)) then []
         else ["missing non-empty .ttc files (" ++ label ++ "): " ++ path]

checkNoLinksOrEmpty : String -> IO (List String)
checkNoLinksOrEmpty path = do
  (out, rc) <- System.run (escapeCmd
    ["find", path, "!", "-type", "d", "!", "(", "-type", "f", "-links", "1", "-size", "+0c", ")"])
  pure $ if rc /= 0 then [path ++ ": find failed"]
         else map ("linked, non-regular, or empty: " ++) (filter (not . null) (lines out))

diffTrees : String -> String -> IO (List String)
diffTrees a b = do
  (out, rc) <- System.run (escapeCmd ["diff", "-rq", a, b])
  pure $ if rc == 0 && null (trim out)
           then []
           else case filter (not . null) (lines out) of
             [] => ["diff failed (exit " ++ show rc ++ "): " ++ a ++ " vs " ++ b]
             ls => ls

-- Detect identical inodes across stage2 and stage3 trees so hardlinked files
-- can never masquerade as independent parity builds.
checkDisjointInodes : String -> String -> IO (List String)
checkDisjointInodes a b = do
  -- Probe before walking. GNU stat -f prints filesystem information even
  -- when the BSD format argument makes it fail. Inodes are device-local.
  let script = "if stat -c '%d:%i' . >/dev/null 2>&1; then fmt=-c; else fmt=-f; fi; " ++
               "find \"$1\" \"$2\" -type f -exec stat \"$fmt\" '%d:%i' {} +"
  (out, rc) <- System.run (escapeCmd ["sh", "-c", script, "_", a, b])
  pure $ if rc /= 0
           then ["inode check failed"]
           else dups (sort (filter (not . null) (lines out)))
  where
    dups : List String -> List String
    dups (x :: y :: rest) =
      if x == y
        then ("shared inode between stage2 and stage3: " ++ x) :: dups (dropWhile (== x) rest)
        else dups (y :: rest)
    dups _ = []

checkPairPaths : String -> String -> String -> IO (List String)
checkPairPaths label a b = do
  eA <- exists a
  eB <- exists b
  case not eA || not eB of
    True => pure ["missing parity output (" ++ label ++ "): " ++ (if not eA then a else b)]
    False => do
      linksA <- checkNoLinksOrEmpty a
      linksB <- checkNoLinksOrEmpty b
      diffs <- diffTrees a b
      inodes <- checkDisjointInodes a b
      pure (linksA ++ linksB ++ diffs ++ inodes)

record StageArtifacts where
  constructor MkStageArtifacts
  compiler, uirm, buildDir, prefixDir : String

stageInRun : String -> String -> StageArtifacts
stageInRun runDir stage =
  let base = runDir ++ "/" ++ stage ++ "/"
  in MkStageArtifacts (base ++ "idris-llvm") (base ++ "idris-llvm.uirm") (base ++ "idris-llvm.idris-build") (base ++ "prefix")

-- The single four-component comparison behind every entry point.
checkStages : NativeFormat -> StageArtifacts -> StageArtifacts -> IO (List String)
checkStages fmt a b = concat <$> for parts check
  where
    parts : List (String, StageArtifacts -> String, String -> String -> IO (List String))
    parts = [ ("compiler", (.compiler), checkNative fmt), ("request", (.uirm), checkRegularFile)
            , ("idris-build", (.buildDir), checkTtcTree), ("prefix", (.prefixDir), checkTtcTree) ]
    check : (String, StageArtifacts -> String, String -> String -> IO (List String)) -> IO (List String)
    check (label, pick, side) = do
      sa <- side label (pick a)
      sb <- side label (pick b)
      pair <- checkPairPaths label (pick a) (pick b)
      pure (sa ++ sb ++ pair)

earliestFailure : String -> IO (Maybe String)
earliestFailure phasesPath = do
  Right txt <- readFile phasesPath | Left _ => pure Nothing
  pure (go (drop 1 (lines txt)))
  where
    go : List String -> Maybe String
    go [] = Nothing
    go (row :: rest) = case forget (split (== '\t') row) of
      (stage :: step :: _ :: outcome :: status :: _) =>
        if outcome /= "exited" || status /= "0"
          then Just (stage ++ "/" ++ step ++ " (" ++ outcome ++ " exit " ++ status ++ ")")
          else go rest
      _ => go rest

reportFaults : String -> List String -> IO Bool
reportFaults okMsg [] = putStrLn okMsg $> True
reportFaults _ faults = do
  for_ faults (\f => ignore (fPutStrLn stderr ("parity fault: " ++ f)))
  pure False

checkRun : NativeFormat -> String -> IO Bool
checkRun fmt runDir = do
  faults <- checkStages fmt (stageInRun runDir "stage2") (stageInRun runDir "stage3")
  ok <- reportFaults ("parity-check: stage2 == stage3 (" ++ runDir ++ ")") faults
  unless ok $
    whenJust !(earliestFailure (runDir ++ "/phases.tsv")) $ \first =>
      ignore (fPutStrLn stderr ("earliest failed phase: " ++ first))
  pure ok

fillBytes : Buffer -> Int -> List Bits8 -> IO ()
fillBytes _ _ [] = pure ()
fillBytes buf i (b :: bs) = setBits8 buf i b >> fillBytes buf (i + 1) bs

-- Fixtures are written directly, as ordinary files with an explicit mode.
writeBytes : String -> String -> List Bits8 -> IO ()
writeBytes mode path bytes = do
  let n = cast {to = Int} (length bytes)
  Just buf <- newBuffer n | Nothing => pure ()
  fillBytes buf 0 bytes
  ignore (writeBufferToFile path buf n)
  ignore (System.run (escapeCmd ["chmod", mode, path]))

machOFixture : Bits8 -> List Bits8
machOFixture tag =
  [0xCF, 0xFA, 0xED, 0xFE, 0x0C, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00]
  ++ replicate 16 0 ++ [tag]

elfX64Fixture : Bits8 -> List Bits8
elfX64Fixture tag =
  [0x7F, 0x45, 0x4C, 0x46, 0x02, 0x01, 0x01] ++ replicate 9 0 ++ [0x03, 0x00, 0x3E, 0x00]
  ++ replicate 44 0 ++ [tag]

textFixture : List Bits8
textFixture = map (cast . ord) (unpack "build failed\n")

selfTest : IO Bool
selfTest = do
  let base = fromMaybe "/tmp" !(getEnv "TMPDIR")
  (raw, 0) <- System.run (escapeCmd ["mktemp", "-d", base ++ "/parity-selftest.XXXXXX"])
    | _ => ignore (fPutStrLn stderr "parity-check --self-test: mktemp failed") $> False
  let dir = trim raw
      s2 = stageInRun dir "stage2"
      s3 = stageInRun dir "stage3"
      fmt = MachOArm64
      ok : String -> Bool -> IO Bool
      ok = \name, cond => do
        unless cond $ ignore (fPutStrLn stderr ("parity-check --self-test FAIL: " ++ name))
        pure cond
      accepts : String -> IO (List String) -> IO Bool
      accepts = \name, act => act >>= ok name . null
      rejects : String -> IO (List String) -> IO Bool
      rejects = \name, act => act >>= ok name . not . null
      payloads : String -> List Bits8 -> List Bits8 -> IO ()
      payloads = \mode, p2, p3 => writeBytes mode s2.compiler p2 >> writeBytes mode s3.compiler p3
      stages : IO (List String)
      stages = checkStages fmt s2 s3
  _ <- System.run (escapeCmd ["mkdir", "-p", s2.prefixDir, s3.prefixDir, s2.buildDir ++ "/ttc", s3.buildDir ++ "/ttc",
                               dir ++ "/stage2/empty-dir", dir ++ "/stage3/empty-dir"])
  for_ [s2, s3] $ \s => do
    _ <- writeFile s.uirm "same"
    _ <- writeFile (s.buildDir ++ "/ttc/Main.ttc") "ttc"
    writeFile (s.prefixDir ++ "/Pkg.ttc") "pfx"
  payloads "755" (machOFixture 7) (machOFixture 7)
  r1 <- accepts "equal-native-stages-pass" stages
  writeBytes "755" (dir ++ "/elf") (elfX64Fixture 1)
  r2 <- accepts "elf-classified-for-its-own-platform" (checkNative ElfX64 "elf" (dir ++ "/elf"))
  payloads "644" textFixture textFixture
  r3 <- rejects "equal-text-payloads-rejected" stages
  payloads "755" textFixture textFixture
  r4 <- rejects "executable-text-payloads-rejected" stages
  payloads "755" (take 8 (machOFixture 7)) (take 8 (machOFixture 7))
  r5 <- rejects "truncated-header-rejected" stages
  payloads "755" (elfX64Fixture 7) (elfX64Fixture 7)
  r6 <- rejects "wrong-format-rejected" stages
  payloads "644" (machOFixture 7) (machOFixture 7)
  r7 <- rejects "non-executable-native-rejected" stages
  payloads "755" (machOFixture 7) (machOFixture 8)
  r8 <- rejects "changed-compiler-output-rejected" stages
  payloads "755" (machOFixture 7) (machOFixture 7)
  _ <- writeFile (s3.buildDir ++ "/ttc/Main.ttc") "ttc-changed"
  r9 <- rejects "changed-idris-build-ttc-rejected" stages
  _ <- writeFile (s3.buildDir ++ "/ttc/Main.ttc") "ttc"
  r10 <- accepts "restored-stages-pass" stages
  r11 <- rejects "empty-idris-build-rejected"
           (checkStages fmt ({ buildDir := dir ++ "/stage2/empty-dir" } s2) ({ buildDir := dir ++ "/stage3/empty-dir" } s3))
  r12 <- rejects "missing-prefix-rejected"
           (checkStages fmt ({ prefixDir := dir ++ "/stage2/absent" } s2) ({ prefixDir := dir ++ "/stage3/absent" } s3))
  _ <- System.run (escapeCmd ["sh", "-c", ": > \"$1/stage2/empty\" && : > \"$1/stage3/empty\"", "_", dir])
  r13 <- rejects "empty-files-rejected" (checkPairPaths "empty" (dir ++ "/stage2/empty") (dir ++ "/stage3/empty"))
  r14 <- rejects "nonzero-diff-empty-stdout-rejected" (diffTrees (dir ++ "/stage2/no-such-file") (dir ++ "/stage3/no-such-file"))
  _ <- writeFile (dir ++ "/phases.tsv")
         "stage\tstep\tprogram\toutcome\tstatus\nstage1\tbase\tx\texited\t0\nstage2\tcompile\tx\texited\t3\n"
  r15 <- ok "earliest-failure" . (== Just "stage2/compile (exited exit 3)") =<< earliestFailure (dir ++ "/phases.tsv")
  _ <- System.run (escapeCmd ["rm", "-rf", dir])
  let results = [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15]
      passed = all id results
  when passed (putStrLn ("parity-check --self-test: " ++ show (length results) ++ "/" ++ show (length results) ++ " passed"))
  pure passed

usage : IO Bool
usage = reportFaults "" ["usage: parity-check [--platform apple|linux_x64|linux_arm4|linux_arm16] " ++
  "(RUN_DIR | --classify-native PATH | --compare-artifacts S2_BIN S3_BIN S2_UIRM S3_UIRM S2_BUILD S3_BUILD S2_PFX S3_PFX) " ++
  "| --self-test"]

dispatch : NativeFormat -> List String -> IO Bool
dispatch fmt ["--classify-native", path] =
  reportFaults ("parity-check: " ++ formatName fmt ++ " executable (" ++ path ++ ")") =<< checkNative fmt "payload" path
dispatch fmt ["--compare-artifacts", s2Bin, s3Bin, s2Uirm, s3Uirm, s2Build, s3Build, s2Pfx, s3Pfx] =
  reportFaults "parity-check: stage2 == stage3 (artifacts)" =<<
    checkStages fmt (MkStageArtifacts s2Bin s2Uirm s2Build s2Pfx) (MkStageArtifacts s3Bin s3Uirm s3Build s3Pfx)
dispatch fmt [runDir] = if isPrefixOf "-" runDir then usage else checkRun fmt runDir
dispatch _ _ = usage

export
run : List String -> IO Bool
run ["--self-test"] = selfTest
run ("--platform" :: kind :: rest) = case platformFormat kind of
  Just fmt => dispatch fmt rest
  Nothing => reportFaults "" ["unsupported platform " ++ kind]
run args = case !hostFormat of
  Just fmt => dispatch fmt args
  Nothing => reportFaults "" ["unsupported host for native payload classification"]

covering
main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  True <- run args | False => exitFailure
  pure ()
