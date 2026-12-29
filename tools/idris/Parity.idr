-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone Stage-2 vs Stage-3 self-host parity verifier.
||| Compares compiler binary, UIRM request, `.idris-build`, and installed TTC
||| prefix across stages, refuses symlinks, empty files, and multi-hardlinks
||| (or shared inodes across stages), and isolates the earliest failed phase
||| from `phases.tsv`.
module Parity

import Data.List
import Data.List1
import Data.Maybe
import Data.String
import System
import System.Directory
import System.Escape
import System.File

%default covering

parityTargets : List String
parityTargets = ["idris-llvm", "idris-llvm.uirm", "idris-llvm.idris-build", "prefix"]

checkNoLinksOrEmpty : String -> IO (List String)
checkNoLinksOrEmpty path = do
  (out, rc) <- System.run (escapeCmd
    ["find", path, "!", "-type", "d", "!", "(", "-type", "f", "-links", "1", "-size", "+0c", ")"])
  pure $ if rc /= 0 then [path ++ ": find failed"]
         else map ("linked, non-regular, or empty: " ++) (filter (not . null) (lines out))

diffTrees : String -> String -> IO (List String)
diffTrees a b = do
  (out, rc) <- System.run (escapeCmd ["diff", "-rq", a, b])
  pure $ if rc == 0 && null (trim out) then []
         else filter (not . null) (lines out)

-- Detect identical inodes across stage2 and stage3 trees so hardlinked files
-- can never masquerade as independent parity builds.
checkDisjointInodes : String -> String -> IO (List String)
checkDisjointInodes a b = do
  let script = "find \"$1\" \"$2\" -type f -exec stat -f '%i' {} + 2>/dev/null " ++
               "|| find \"$1\" \"$2\" -type f -printf '%i\\n'"
  (out, rc) <- System.run (escapeCmd ["sh", "-c", script, "_", a, b])
  if rc /= 0 then pure ["inode check failed"]
  else let ids = sort (filter (not . null) (lines out))
       in pure (dups ids)
  where
    dups : List String -> List String
    dups (x :: y :: rest) =
      if x == y then ("shared inode between stage2 and stage3: " ++ x) :: dups (dropWhile (== x) rest)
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

checkPair : String -> String -> String -> IO (List String)
checkPair runDir relA relB = do
  let a = runDir ++ "/" ++ relA
      b = runDir ++ "/" ++ relB
  eA <- exists a
  eB <- exists b
  if not eA || not eB
    then pure ["missing parity output: " ++ (if not eA then relA else relB)]
    else do
      linksA <- checkNoLinksOrEmpty a
      linksB <- checkNoLinksOrEmpty b
      diffs <- diffTrees a b
      inodes <- checkDisjointInodes a b
      pure (linksA ++ linksB ++ diffs ++ inodes)

checkRun : String -> IO Bool
checkRun runDir = do
  faults <- concat <$> traverse (\name => checkPair runDir ("stage2/" ++ name) ("stage3/" ++ name)) parityTargets
  if null faults
    then putStrLn ("parity-check: stage2 == stage3 (" ++ runDir ++ ")") $> True
    else do
      for_ faults (\f => ignore (fPutStrLn stderr ("parity fault: " ++ f)))
      whenJust !(earliestFailure (runDir ++ "/phases.tsv")) $ \first =>
        ignore (fPutStrLn stderr ("earliest failed phase: " ++ first))
      pure False

selfTest : IO Bool
selfTest = do
  let base = fromMaybe "/tmp" !(getEnv "TMPDIR")
  (raw, 0) <- System.run (escapeCmd ["mktemp", "-d", base ++ "/parity-selftest.XXXXXX"])
    | _ => ignore (fPutStrLn stderr "parity-check --self-test: mktemp failed") $> False
  let dir = trim raw
  let ok = \name, cond => do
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
  _ <- System.run (escapeCmd ["rm", "-rf", dir])
  let passed = all id [r1, r2, r3, r4, r5, r6]
  when passed (putStrLn "parity-check --self-test: 6/6 passed")
  pure passed

export
run : List String -> IO Bool
run ["--self-test"] = selfTest
run [runDir] = checkRun runDir
run _ = do
  ignore (fPutStrLn stderr "usage: parity-check RUN_DIR | --self-test")
  pure False

covering
main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  True <- run args | False => exitFailure
  pure ()
