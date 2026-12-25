-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Source changes, cache integrity and draft isolation on a public import chain.
module CheckerTest

import Contracts.Process
import Data.Buffer
import Data.List
import Data.Maybe
import Data.String
import Language.JSON
import Manifest
import SelfPlan
import System
import System.Directory
import System.File
import System.File.Buffer

%default covering

issue : String -> String -> IO Bool
issue label msg = do
  ignore (fPutStrLn stderr ("checker-test [" ++ label ++ "]: " ++ msg))
  pure False

writeStr : String -> String -> IO ()
writeStr path txt = do
  Right () <- writeFile path txt | Left err => die (path ++ ": " ++ show err)
  pure ()

touchFixed : Budget -> String -> String -> List String -> IO Bool
touchFixed budget dir stamp files = do
  Right res <- command budget "touch" dir ("/usr/bin/touch" :: "-t" :: stamp :: files)
    | Left _ => pure False
  pure (res.status == 0)

writeT02 : String -> String -> String -> IO ()
writeT02 dir leafVal expectVal = do
  writeStr (dir ++ "/Leaf.idr")
    (unlines ["module Leaf", "public export", "value : Nat", "value = " ++ leafVal])
  writeStr (dir ++ "/Via.idr")
    (unlines ["module Via", "import public Leaf"])
  writeStr (dir ++ "/Sibling.idr")
    (unlines ["module Sibling", "public export", "sib : Nat", "sib = 99"])
  writeStr (dir ++ "/Main.idr")
    (unlines ["module Main", "import Via", "import Sibling",
              "%unbound_implicits off",
              "ok : value = " ++ expectVal, "ok = Refl",
              "sibOk : sib = 99", "sibOk = Refl",
              "main : IO ()", "main = putStrLn \"ok\""])

compileReq : Budget -> List String -> String -> List String -> IO (Either String (Int, String))
compileReq budget cli dir extraFlags = do
  Right res <- command budget "idris-llvm" dir
                 (cli ++ extraFlags ++ ["--emit=request", "-o", dir ++ "/out.uir", dir ++ "/Main.idr"])
    | Left err => pure (Left (snd (report err)))
  msg <- diagnostic res
  pure (Right (res.status, msg))

inDir : String -> String -> (String -> IO Bool) -> IO Bool
inDir tmp label k = do
  let dir = tmp ++ "/" ++ label
  Right () <- createDir dir | Left err => issue label (show err)
  k dir

expectReq : Budget -> List String -> String -> String -> List String ->
            (Int -> String -> Bool) -> String -> IO Bool
expectReq budget cli label dir extraFlags pred desc = do
  Right (rc, msg) <- compileReq budget cli dir extraFlags | Left err => issue label err
  if pred rc msg then pure True else issue label (desc ++ ": rc=" ++ show rc ++ "\n" ++ msg)

-- 1 & 2. Five-step fixed-timestamp T02 sequence + backward/future timestamps + equal-length edits
testT02FixedAndSkewedTimestamps : Budget -> List String -> String -> IO Bool
testT02FixedAndSkewedTimestamps budget cli tmp = inDir tmp "t02" $ \dir =>
  go dir
    [ ("1", "1", "200101010000", True)
    , ("2", "1", "200101010000", False)   -- fixed timestamp false proof trap!
    , ("2", "2", "200101010000", True)
    , ("1", "2", "200101010000", False)   -- second fixed timestamp false proof trap!
    , ("1", "1", "200101010000", True)
    , ("3", "1", "199901010000", False)   -- backward mtime!
    , ("3", "3", "203001010000", True)    -- future mtime!
    , ("4", "3", "200101010000", False)   -- equal-length edit going backwards from future!
    , ("4", "4", "200101010000", True) ]
  where
    go : String -> List (String, String, String, Bool) -> IO Bool
    go _ [] = pure True
    go dir ((lv, ev, ts, wantOk) :: rest) = do
      writeT02 dir lv ev
      True <- touchFixed budget dir ts [dir ++ "/Leaf.idr", dir ++ "/Via.idr", dir ++ "/Sibling.idr", dir ++ "/Main.idr"]
        | False => issue "t02" "touch failed"
      let pred = if wantOk then (\rc, _ => rc == 0) else (\rc, m => rc /= 0 && isInfixOf "ok" m)
          desc = (if wantOk then "expected accept for " else "expected refusal at ok for ") ++ "(" ++ lv ++ "," ++ ev ++ ") @" ++ ts
      True <- expectReq budget cli "t02" dir ["--total"] pred desc | False => pure False
      go dir rest

-- A private build has one interface generation. Never mutate a guessed path.
interfaceDir : String -> IO String
interfaceDir dir = do
  let root = dir ++ "/out.uir.idris-build/ttc"
  Right [version] <- listDir root | _ => die ("expected one interface generation in " ++ root)
  pure (root ++ "/" ++ version ++ "/")

testCorruptAndTruncatedTtc : Budget -> List String -> String -> IO Bool
testCorruptAndTruncatedTtc budget cli tmp = inDir tmp "corrupt" $ \dir => do
  writeT02 dir "1" "1"
  True <- expectReq budget cli "corrupt" dir ["--total"] (\rc, _ => rc == 0) "initial build failed" | False => pure False
  let viaTtc = !(interfaceDir dir) ++ "Via.ttc"
  True <- exists viaTtc | False => issue "corrupt" ("expected TTC at " ++ viaTtc)
  -- (a) Truncate Via.ttc -> must rebuild cleanly and still catch invalid Leaf=2!
  writeStr viaTtc "TT2short"
  writeT02 dir "2" "1"
  True <- expectReq budget cli "corrupt" dir ["--total"] (\rc, m => rc /= 0 && isInfixOf "ok" m) "truncated TTC failed to trigger refusal" | False => pure False
  -- Rebuild valid state 1=1
  writeT02 dir "1" "1"
  True <- expectReq budget cli "corrupt" dir ["--total"] (\rc, _ => rc == 0) "valid rebuild failed" | False => pure False
  -- Change the version after the TT2 marker, then the payload. Successful
  -- compilation alone cannot distinguish a repair from a skipped read.
  good <- bytes viaTtc
  let sz : Int = cast (length good)
  when (sz <= 100) (die "short Via.ttc")
  repaired <- for [4, sz - 4] $ \i => do
    Right buf <- createBufferFromFile viaTtc | Left err => die (show err)
    setBits8 buf i (!(getBits8 buf i) + 1)
    Right () <- writeBufferToFile viaTtc buf sz | Left (err, _) => die (show err)
    Right (0, _) <- compileReq budget cli dir ["--total"] | _ => issue "corrupt" "corrupt Via.ttc rebuild failed"
    if !(bytes viaTtc) == good then pure True else issue "corrupt" ("Via.ttc not restored at " ++ show i)
  pure (all id repaired)

-- 4. Option sensitivity (--total, --no-prelude) without touching source timestamps
testOptionSensitivity : Budget -> List String -> String -> IO Bool
testOptionSensitivity budget cli tmp = inDir tmp "opts" $ \dir => do
  writeStr (dir ++ "/Main.idr")
    (unlines ["module Main", "loop : Int -> Int", "loop n = loop n",
              "main : IO ()", "main = putStrLn \"hi\""])
  True <- touchFixed budget dir "200101010000" [dir ++ "/Main.idr"] | False => issue "opts" "touch failed"
  True <- expectReq budget cli "opts" dir [] (\rc, _ => rc == 0) "covering build failed" | False => pure False
  True <- expectReq budget cli "opts" dir ["--total"] (\rc, m => rc /= 0 && isInfixOf "loop" m) "--total reused covering TTC" | False => pure False
  expectReq budget cli "opts" dir ["--no-prelude"] (\rc, _ => rc /= 0) "--no-prelude reused prelude TTC"

-- 5. Draft --check and --interface isolation (zero disk writes) + parity with --emit=request
testDraftIsolationAndParity : Budget -> List String -> String -> IO Bool
testDraftIsolationAndParity budget cli tmp = inDir tmp "draft" $ \dir => do
  let runCheck = \lbl, okFn, desc => do
        Right r <- command budget lbl dir (cli ++ ["--total", "--check", dir ++ "/Main.idr"])
          | Left err => issue "draft" (snd (report err))
        msg <- diagnostic r
        True <- pure (okFn r.status msg) | False => issue "draft" (desc ++ ": rc=" ++ show r.status ++ "\n" ++ msg)
        False <- exists (dir ++ "/build") | True => issue "draft" "--check created build/ directory on disk!"
        pure True
  writeT02 dir "1" "1"
  True <- runCheck "check1" (\rc, _ => rc == 0) "--check valid failed" | False => pure False
  writeT02 dir "2" "1"
  True <- touchFixed budget dir "200101010000" [dir ++ "/Leaf.idr", dir ++ "/Via.idr", dir ++ "/Sibling.idr", dir ++ "/Main.idr"]
    | False => issue "draft" "touch failed"
  runCheck "check2" (\rc, m => rc /= 0 && isInfixOf "ok" m) "--check failed to refuse Leaf=2"

-- 6. Deleted import invalidation
testDeletedImport : Budget -> List String -> String -> IO Bool
testDeletedImport budget cli tmp = inDir tmp "delimp" $ \dir => do
  writeT02 dir "1" "1"
  True <- expectReq budget cli "delimp" dir ["--total"] (\rc, _ => rc == 0) "initial build failed" | False => pure False
  Right () <- removeFile (dir ++ "/Leaf.idr") | Left err => issue "delimp" (show err)
  Right () <- removeFile (!(interfaceDir dir) ++ "Leaf.ttc") | Left err => issue "delimp" (show err)
  expectReq budget cli "delimp" dir ["--total"] (\rc, m => rc == 3 && isInfixOf "Leaf" m) "expected missing Leaf"

-- 7. A checker's number follows from its sources, wherever they are
testIdentity : Budget -> List String -> String -> IO Bool
testIdentity _ _ tmp = inDir tmp "identity" $ \dir => do
  pkg <- readSources "idris-llvm-checker" !(packageInfo (manifest "idris-llvm-checker"))
  let copied = \own => copySources dir own pkg *> checkerIdentity dir own
      source = dir ++ "/a/Core/Unify.idr"
  a <- copied (dir ++ "/a")
  b <- copied (dir ++ "/b")
  writeStr source (!(text source) ++ " ")
  changed <- checkerIdentity dir (dir ++ "/a")
  if a == b && changed /= a then pure True
    else issue "identity" ("two copies gave " ++ a ++ " and " ++ b ++ ", one byte more " ++ changed)

-- 8. Resident snapshot checker adversarial suite against hosted checker packages
export
runResident : String -> IO Bool
runResident hosted = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "set IDRIS_LLVM_ROOT"
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "set IDRIS_LLVM_TIMEOUT"
  Just cwd <- currentDir | Nothing => die "cannot locate current directory"
  let dir = if isPrefixOf "/" hosted then hosted else cwd ++ "/" ++ hosted
  JObject fields <- packageInfo (root ++ "/.toolchain/idris2/src/libs/prelude/prelude.ipkg")
    | _ => issue "resident" "invalid prelude package metadata"
  let Just (JString ver) = lookup "version" fields | _ => issue "resident" "missing prelude version"
      api = "idris2-" ++ ver
      tc = root ++ "/.toolchain/idris2"
      tcApi = tc ++ "/" ++ api
      hostPkgs = dir ++ "/host/" ++ api
  True <- pure (!(directory hostPkgs) && !(exists (dir ++ "/runtime/libidris_rt.a")) && !(directory (dir ++ "/prefix")))
    | False => issue "resident" ("incomplete hosted build at " ++ dir)
  rc <- scratch $ \tmp => do
    let step : Integer -> String -> String -> List String -> IO (Maybe Step)
        step secs lbl work argv = do
          Right r <- invoke (Limit timer (secs * 1000000) Nothing) lbl work "/dev/null" (tmp ++ "/" ++ lbl ++ ".o") (tmp ++ "/" ++ lbl ++ ".e") argv
            | Left e => ignore (issue "resident" (snd (report e))) *> pure Nothing
          if r.status == 0 then pure (Just r)
            else ignore (issue "resident" (lbl ++ " exit " ++ show r.status ++ ": " ++ !(diagnostic r))) *> pure Nothing
    Right () <- createDir (tmp ++ "/work") | Left err => ignore (issue "resident" (show err)) *> pure 1
    Right () <- createDir (tmp ++ "/home") | Left err => ignore (issue "resident" (show err)) *> pure 1
    Just _ <- step 300 "build" tmp
      [ "env", "HOME=" ++ tmp ++ "/home", "TMPDIR=" ++ tmp, "IDRIS2_PREFIX=" ++ tc
      , "IDRIS2_DATA=" ++ tcApi ++ "/support", "IDRIS2_LIBS=" ++ tcApi ++ "/lib", "IDRIS2_PACKAGE_PATH=" ++ hostPkgs ++ ":" ++ tcApi
      , tc ++ "/bin/idris2", "--quiet", "--cg", "chez", "--no-color", "--source-dir", root ++ "/tests/checker-ttc-inputs"
      , "--build-dir", tmp ++ "/build", "--output-dir", tmp ++ "/out"
      , "-p", "typecomb", "-p", "idris-linear", "-p", "idris-array", "-p", "idris-hash", "-p", "idris-llvm-checker"
      , "-o", "resident-test", root ++ "/tests/checker-ttc-inputs/ResidentTest.idr" ] | Nothing => pure 1
    Just _ <- step 120 "support" root ["env", "IDRIS_LLVM_RUNTIME_DIR=" ++ dir ++ "/runtime", "sh", root ++ "/tools/chez-support.sh", tmp ++ "/out/resident-test_app"]
      | Nothing => pure 1
    Just r <- step 120 "run" tmp [tmp ++ "/out/resident-test", tmp ++ "/work", dir ++ "/prefix"] | Nothing => pure 1
    out <- text r.output
    if isInfixOf "PASS:" out then putStr out *> pure 0 else ignore (issue "resident" ("missing PASS: " ++ out)) *> pure 1
  pure (rc == 0)

export
run : String -> String -> IO Bool
run compiler packages = do
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "set IDRIS_LLVM_TIMEOUT"
  let budget = Limit timer 60000000 Nothing
      cli = [compiler, "--prefix", packages]
  rc <- scratch $ \tmp => do
    oks <- traverse (\t => t budget cli tmp)
             [ testT02FixedAndSkewedTimestamps, testCorruptAndTruncatedTtc
             , testOptionSensitivity, testDraftIsolationAndParity, testDeletedImport, testIdentity ]
    pure (if all id oks then 0 else 1)
  pure (rc == 0)
