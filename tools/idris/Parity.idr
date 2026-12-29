-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone Stage-2 vs Stage-3 self-host parity verifier.
||| Compares compiler binary, UIRM request, `.idris-build`, and installed TTC
||| prefix across stages, refuses symlinks, empty files, and multi-hardlinks
||| (or shared inodes across stages), and isolates the earliest failed phase
||| from `phases.tsv`.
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

record StageArtifacts where
  constructor MkStageArtifacts
  compiler, uirm, buildDir, prefixDir : String

stageInRun : String -> String -> StageArtifacts
stageInRun runDir stage =
  let base = runDir ++ "/" ++ stage ++ "/"
  in MkStageArtifacts (base ++ "idris-llvm") (base ++ "idris-llvm.uirm") (base ++ "idris-llvm.idris-build") (base ++ "prefix")

checkNoLinksOrEmpty : String -> IO (List String)
checkNoLinksOrEmpty path = do
  (out, rc) <- System.run (escapeCmd
    ["find", path, "!", "-type", "d", "!", "(", "-type", "f", "-links", "1", "-size", "+0c", ")"])
  pure $ if rc /= 0 then [path ++ ": find failed"]
         else map ("linked, non-regular, or empty: " ++) (filter (not . null) (lines out))

checkRegularFile : String -> String -> IO (List String)
checkRegularFile label path = do
  (out, rc) <- System.run (escapeCmd ["find", path, "-maxdepth", "0", "-type", "f", "-links", "1", "-size", "+0c"])
  pure $ if rc == 0 && not (null (trim out)) then []
         else ["expected non-empty regular unlinked file (" ++ label ++ "): " ++ path]

checkTtcTree : String -> String -> IO (List String)
checkTtcTree label path = do
  (dirOut, dirRc) <- System.run (escapeCmd ["find", path, "-maxdepth", "0", "-type", "d"])
  case dirRc == 0 && not (null (trim dirOut)) of
    False => pure ["expected directory (" ++ label ++ "): " ++ path]
    True => do
      (ttcOut, ttcRc) <- System.run (escapeCmd ["find", path, "-type", "f", "-name", "*.ttc", "-size", "+0c"])
      pure $ if ttcRc == 0 && not (null (trim ttcOut)) then []
             else ["missing non-empty .ttc files (" ++ label ++ "): " ++ path]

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
  let script = "find \"$1\" \"$2\" -type f -exec stat -f '%i' {} + 2>/dev/null " ++
               "|| find \"$1\" \"$2\" -type f -printf '%i\\n'"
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

isShellLauncher : String -> IO Bool
isShellLauncher path = do
  Right buf <- createBufferFromFile path | Left _ => pure False
  sz <- rawSize buf
  if sz < 2 then pure False else do
    b0 <- getBits8 buf 0
    b1 <- getBits8 buf 1
    pure (b0 == 0x23 && b1 == 0x21)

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

checkNativePayload : String -> String -> IO (List String)
checkNativePayload s2Bin s3Bin = do
  l2 <- isShellLauncher s2Bin
  l3 <- isShellLauncher s3Bin
  let launcherFaults =
        (if l2 then ["stage2 payload is a shell launcher, not a native binary: " ++ s2Bin] else [])
        ++ (if l3 then ["stage3 payload is a shell launcher, not a native binary: " ++ s3Bin] else [])
  fileA <- checkRegularFile "compiler" s2Bin
  fileB <- checkRegularFile "compiler" s3Bin
  binFaults <- checkPairPaths "compiler" s2Bin s3Bin
  pure (launcherFaults ++ fileA ++ fileB ++ binFaults)

checkStages : StageArtifacts -> StageArtifacts -> IO (List String)
checkStages a b = do
  binFaults <- checkNativePayload a.compiler b.compiler
  uirmA <- checkRegularFile "request" a.uirm
  uirmB <- checkRegularFile "request" b.uirm
  uirmFaults <- checkPairPaths "request" a.uirm b.uirm
  bldA <- checkTtcTree "idris-build" a.buildDir
  bldB <- checkTtcTree "idris-build" b.buildDir
  bldFaults <- checkPairPaths "idris-build" a.buildDir b.buildDir
  pfxA <- checkTtcTree "prefix" a.prefixDir
  pfxB <- checkTtcTree "prefix" b.prefixDir
  pfxFaults <- checkPairPaths "prefix" a.prefixDir b.prefixDir
  pure (binFaults ++ uirmA ++ uirmB ++ uirmFaults ++ bldA ++ bldB ++ bldFaults ++ pfxA ++ pfxB ++ pfxFaults)

reportFaults : String -> List String -> IO Bool
reportFaults okMsg [] = putStrLn okMsg $> True
reportFaults _ faults = do
  for_ faults (\f => ignore (fPutStrLn stderr ("parity fault: " ++ f)))
  pure False

checkRun : String -> IO Bool
checkRun runDir = do
  faults <- checkStages (stageInRun runDir "stage2") (stageInRun runDir "stage3")
  ok <- reportFaults ("parity-check: stage2 == stage3 (" ++ runDir ++ ")") faults
  unless ok $
    whenJust !(earliestFailure (runDir ++ "/phases.tsv")) $ \first =>
      ignore (fPutStrLn stderr ("earliest failed phase: " ++ first))
  pure ok

selfTest : IO Bool
selfTest = do
  let base = fromMaybe "/tmp" !(getEnv "TMPDIR")
  (raw, 0) <- System.run (escapeCmd ["mktemp", "-d", base ++ "/parity-selftest.XXXXXX"])
    | _ => ignore (fPutStrLn stderr "parity-check --self-test: mktemp failed") $> False
  let dir = trim raw
  let ok : String -> Bool -> IO Bool
      ok = \name, cond => do
        when (not cond) $ ignore (fPutStrLn stderr ("parity-check --self-test FAIL: " ++ name))
        pure cond
      s2 = stageInRun dir "stage2"
      s3 = stageInRun dir "stage3"
  _ <- System.run (escapeCmd ["mkdir", "-p",
    dir ++ "/stage2/prefix", dir ++ "/stage3/prefix",
    dir ++ "/stage2/idris-llvm.idris-build/ttc", dir ++ "/stage3/idris-llvm.idris-build/ttc",
    dir ++ "/stage2/empty-dir", dir ++ "/stage3/empty-dir"])
  _ <- System.run (escapeCmd ["sh", "-c", "printf ok > \"$1/stage2/idris-llvm\" && printf ok > \"$1/stage3/idris-llvm\"", "_", dir])
  r1 <- ok "equal-files-pass" . null =<< checkPairPaths "compiler" s2.compiler s3.compiler
  _ <- System.run (escapeCmd ["sh", "-c", "printf diff > \"$1/stage3/idris-llvm\"", "_", dir])
  r2 <- ok "different-files-fail" . not . null =<< checkPairPaths "compiler" s2.compiler s3.compiler
  _ <- System.run (escapeCmd ["rm", "-f", s3.compiler])
  _ <- System.run (escapeCmd ["ln", s2.compiler, s3.compiler])
  r3 <- ok "hardlink-fails" . not . null =<< checkPairPaths "compiler" s2.compiler s3.compiler
  _ <- System.run (escapeCmd ["rm", "-f", s3.compiler])
  _ <- System.run (escapeCmd ["ln", "-s", s2.compiler, s3.compiler])
  r4 <- ok "symlink-fails" . not . null =<< checkPairPaths "compiler" s2.compiler s3.compiler
  _ <- System.run (escapeCmd ["rm", "-f", s3.compiler])
  _ <- System.run (escapeCmd ["sh", "-c", ": > \"$1/stage2/empty\" && : > \"$1/stage3/empty\"", "_", dir])
  r5 <- ok "empty-fails" . not . null =<< checkPairPaths "empty" (dir ++ "/stage2/empty") (dir ++ "/stage3/empty")
  _ <- writeFile (dir ++ "/phases.tsv")
         "stage\tstep\tprogram\toutcome\tstatus\nstage1\tbase\tx\texited\t0\nstage2\tcompile\tx\texited\t3\n"
  r6 <- ok "earliest-failure" . (== Just "stage2/compile (exited exit 3)") =<< earliestFailure (dir ++ "/phases.tsv")
  _ <- System.run (escapeCmd ["sh", "-c",
    "printf '#!/bin/sh\\n' > \"$1/stage2/launch\" && printf '#!/bin/sh\\n' > \"$1/stage3/launch\" && " ++
    "printf 'same' > \"$1/stage2/idris-llvm.uirm\" && printf 'same' > \"$1/stage3/idris-llvm.uirm\" && " ++
    "printf 'ttc' > \"$1/stage2/idris-llvm.idris-build/ttc/Main.ttc\" && printf 'ttc' > \"$1/stage3/idris-llvm.idris-build/ttc/Main.ttc\" && " ++
    "printf 'pfx' > \"$1/stage2/prefix/Pkg.ttc\" && printf 'pfx' > \"$1/stage3/prefix/Pkg.ttc\" && " ++
    "printf '\\177ELF2' > \"$1/stage2/bin\" && printf '\\177ELF3' > \"$1/stage3/bin\" && " ++
    "printf '\\177ELF2' > \"$1/stage2/idris-llvm\" && printf '\\177ELF2' > \"$1/stage3/idris-llvm\"", "_", dir])
  r7a <- checkStages ({ compiler := dir ++ "/stage2/launch" } s2) ({ compiler := dir ++ "/stage3/launch" } s3)
  r7b <- checkNativePayload (dir ++ "/stage2/launch") (dir ++ "/stage3/launch")
  r7 <- ok "launcher-payload-rejected" (not (null r7a) && not (null r7b))
  r8 <- ok "changed-stage3-payload-rejected" . not . null =<<
          checkStages ({ compiler := dir ++ "/stage2/bin" } s2) ({ compiler := dir ++ "/stage3/bin" } s3)
  r9 <- ok "nonzero-diff-empty-stdout-rejected" . not . null =<<
          diffTrees (dir ++ "/stage2/no-such-file") (dir ++ "/stage3/no-such-file")
  r10a <- ok "equal-four-component-stages-pass" . null =<< checkStages s2 s3
  _ <- System.run (escapeCmd ["sh", "-c", "printf 'ttc-changed' > \"$1/stage3/idris-llvm.idris-build/ttc/Main.ttc\"", "_", dir])
  r10b <- ok "changed-idris-build-ttc-rejected" . not . null =<< checkStages s2 s3
  _ <- System.run (escapeCmd ["sh", "-c", "printf 'ttc' > \"$1/stage3/idris-llvm.idris-build/ttc/Main.ttc\"", "_", dir])
  r11a <- checkStages ({ buildDir := dir ++ "/stage2/empty-dir" } s2) ({ buildDir := dir ++ "/stage3/empty-dir" } s3)
  r11b <- checkStages ({ prefixDir := dir ++ "/stage2/empty-dir" } s2) ({ prefixDir := dir ++ "/stage3/empty-dir" } s3)
  r11 <- ok "missing-ttc-trees-rejected" (not (null r11a) && not (null r11b))
  _ <- System.run (escapeCmd ["rm", "-rf", dir])
  let passed = all id [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10a, r10b, r11]
  when passed (putStrLn "parity-check --self-test: 11/11 passed")
  pure passed

export
run : List String -> IO Bool
run ["--self-test"] = selfTest
run ["--compare-artifacts", s2Bin, s3Bin, s2Uirm, s3Uirm, s2Build, s3Build, s2Pfx, s3Pfx] =
  reportFaults "parity-check: stage2 == stage3 (artifacts)" =<<
    checkStages (MkStageArtifacts s2Bin s2Uirm s2Build s2Pfx)
                (MkStageArtifacts s3Bin s3Uirm s3Build s3Pfx)
run [runDir] = checkRun runDir
run _ = do
  ignore (fPutStrLn stderr "usage: parity-check RUN_DIR | --self-test | --compare-artifacts S2_BIN S3_BIN S2_UIRM S3_UIRM S2_BUILD S3_BUILD S2_PFX S3_PFX")
  pure False

covering
main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  True <- run args | False => exitFailure
  pure ()
