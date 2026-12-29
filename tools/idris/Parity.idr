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

otherTargets : List String
otherTargets = ["idris-llvm.uirm", "idris-llvm.idris-build", "prefix"]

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
  if not eA || not eB
    then pure ["missing parity output (" ++ label ++ "): " ++ (if not eA then a else b)]
    else do
      linksA <- checkNoLinksOrEmpty a
      linksB <- checkNoLinksOrEmpty b
      diffs <- diffTrees a b
      inodes <- checkDisjointInodes a b
      pure (linksA ++ linksB ++ diffs ++ inodes)

checkPair : String -> String -> String -> IO (List String)
checkPair runDir relA relB = checkPairPaths relA (runDir ++ "/" ++ relA) (runDir ++ "/" ++ relB)

checkNativePayload : String -> String -> IO (List String)
checkNativePayload s2Bin s3Bin = do
  l2 <- isShellLauncher s2Bin
  l3 <- isShellLauncher s3Bin
  let launcherFaults =
        (if l2 then ["stage2 payload is a shell launcher, not a native binary: " ++ s2Bin] else [])
        ++ (if l3 then ["stage3 payload is a shell launcher, not a native binary: " ++ s3Bin] else [])
  binFaults <- checkPairPaths "compiler" s2Bin s3Bin
  pure (launcherFaults ++ binFaults)

checkArtifacts : (s2Bin, s3Bin, s2Uirm, s3Uirm, s2Pfx, s3Pfx : String) -> IO (List String)
checkArtifacts s2Bin s3Bin s2Uirm s3Uirm s2Pfx s3Pfx = do
  binFaults <- checkNativePayload s2Bin s3Bin
  uirmFaults <- checkPairPaths "request" s2Uirm s3Uirm
  pfxFaults <- checkPairPaths "prefix" s2Pfx s3Pfx
  pure (binFaults ++ uirmFaults ++ pfxFaults)

reportFaults : String -> List String -> IO Bool
reportFaults okMsg [] = putStrLn okMsg $> True
reportFaults _ faults = do
  for_ faults (\f => ignore (fPutStrLn stderr ("parity fault: " ++ f)))
  pure False

checkRun : String -> IO Bool
checkRun runDir = do
  binFaults <- checkNativePayload (runDir ++ "/stage2/idris-llvm") (runDir ++ "/stage3/idris-llvm")
  otherFaults <- concat <$> traverse (\name => checkPair runDir ("stage2/" ++ name) ("stage3/" ++ name)) otherTargets
  ok <- reportFaults ("parity-check: stage2 == stage3 (" ++ runDir ++ ")") (binFaults ++ otherFaults)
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
  _ <- System.run (escapeCmd ["mkdir", "-p", dir ++ "/stage2/prefix", dir ++ "/stage3/prefix"])
  _ <- System.run (escapeCmd ["sh", "-c", "printf ok > \"$1/stage2/idris-llvm\" && printf ok > \"$1/stage3/idris-llvm\"", "_", dir])
  r1 <- ok "equal-files-pass" . null =<< checkPair dir "stage2/idris-llvm" "stage3/idris-llvm"
  _ <- System.run (escapeCmd ["sh", "-c", "printf diff > \"$1/stage3/idris-llvm\"", "_", dir])
  r2 <- ok "different-files-fail" . not . null =<< checkPair dir "stage2/idris-llvm" "stage3/idris-llvm"
  _ <- System.run (escapeCmd ["rm", "-f", dir ++ "/stage3/idris-llvm"])
  _ <- System.run (escapeCmd ["ln", dir ++ "/stage2/idris-llvm", dir ++ "/stage3/idris-llvm"])
  r3 <- ok "hardlink-fails" . not . null =<< checkPair dir "stage2/idris-llvm" "stage3/idris-llvm"
  _ <- System.run (escapeCmd ["rm", "-f", dir ++ "/stage3/idris-llvm"])
  _ <- System.run (escapeCmd ["ln", "-s", dir ++ "/stage2/idris-llvm", dir ++ "/stage3/idris-llvm"])
  r4 <- ok "symlink-fails" . not . null =<< checkPair dir "stage2/idris-llvm" "stage3/idris-llvm"
  _ <- System.run (escapeCmd ["rm", "-f", dir ++ "/stage3/idris-llvm"])
  _ <- System.run (escapeCmd ["sh", "-c", ": > \"$1/stage2/empty\" && : > \"$1/stage3/empty\"", "_", dir])
  r5 <- ok "empty-fails" . not . null =<< checkPair dir "stage2/empty" "stage3/empty"
  _ <- writeFile (dir ++ "/phases.tsv")
         "stage\tstep\tprogram\toutcome\tstatus\nstage1\tbase\tx\texited\t0\nstage2\tcompile\tx\texited\t3\n"
  r6 <- ok "earliest-failure" . (== Just "stage2/compile (exited exit 3)") =<< earliestFailure (dir ++ "/phases.tsv")
  _ <- System.run (escapeCmd ["sh", "-c",
    "printf '#!/bin/sh\\n' > \"$1/stage2/launch\" && printf '#!/bin/sh\\n' > \"$1/stage3/launch\" && " ++
    "printf 'same' > \"$1/stage2/u\" && printf 'same' > \"$1/stage3/u\" && " ++
    "printf 'pfx' > \"$1/stage2/prefix/p\" && printf 'pfx' > \"$1/stage3/prefix/p\" && " ++
    "printf '\\177ELF2' > \"$1/stage2/bin\" && printf '\\177ELF3' > \"$1/stage3/bin\"", "_", dir])
  r7a <- checkArtifacts (dir ++ "/stage2/launch") (dir ++ "/stage3/launch")
                        (dir ++ "/stage2/u") (dir ++ "/stage3/u")
                        (dir ++ "/stage2/prefix") (dir ++ "/stage3/prefix")
  r7b <- checkNativePayload (dir ++ "/stage2/launch") (dir ++ "/stage3/launch")
  r7 <- ok "launcher-payload-rejected" (not (null r7a) && not (null r7b))
  r8 <- ok "changed-stage3-payload-rejected" . not . null =<<
          checkArtifacts (dir ++ "/stage2/bin") (dir ++ "/stage3/bin")
                         (dir ++ "/stage2/u") (dir ++ "/stage3/u")
                         (dir ++ "/stage2/prefix") (dir ++ "/stage3/prefix")
  r9 <- ok "nonzero-diff-empty-stdout-rejected" . not . null =<<
          diffTrees (dir ++ "/stage2/no-such-file") (dir ++ "/stage3/no-such-file")
  _ <- System.run (escapeCmd ["rm", "-rf", dir])
  let passed = all id [r1, r2, r3, r4, r5, r6, r7, r8, r9]
  when passed (putStrLn "parity-check --self-test: 9/9 passed")
  pure passed

export
run : List String -> IO Bool
run ["--self-test"] = selfTest
run ["--compare-artifacts", s2Bin, s3Bin, s2Uirm, s3Uirm, s2Pfx, s3Pfx] =
  reportFaults "parity-check: stage2 == stage3 (artifacts)" =<<
    checkArtifacts s2Bin s3Bin s2Uirm s3Uirm s2Pfx s3Pfx
run [runDir] = checkRun runDir
run _ = do
  ignore (fPutStrLn stderr "usage: parity-check RUN_DIR | --self-test | --compare-artifacts S2_BIN S3_BIN S2_UIRM S3_UIRM S2_PFX S3_PFX")
  pure False

covering
main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  True <- run args | False => exitFailure
  pure ()
