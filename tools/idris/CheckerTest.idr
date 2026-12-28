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

-- 1. Backward and future timestamps, and equal-length edits. checker-ttc-inputs holds them fixed.
testT02FixedAndSkewedTimestamps : Budget -> List String -> String -> IO Bool
testT02FixedAndSkewedTimestamps budget cli tmp = inDir tmp "t02" $ \dir =>
  go dir
    [ ("1", "1", "200101010000", True)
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

-- The outer arrow keeps newtype discovery from forcing choose before positivity.
-- Prime reaches slot as a declaration. Main must see its completed body.
testReopenedPositivity : Budget -> List String -> String -> IO Bool
testReopenedPositivity budget cli tmp = do
  results <- for [("cold", []), ("primed", ["import Prime"])] $ \(label, imports) => do
    good <- check (label ++ "-result") imports "Nat -> Main.Probe" (\rc, _ => rc == 0)
    bad <- check (label ++ "-argument") imports "Main.Probe -> Nat"
             (\rc, msg => rc == 3 && isInfixOf "Probe" msg && isInfixOf "not strictly positive" msg)
    pure (good && bad)
  pure (all id results)
  where
    check : String -> List String -> String -> (Int -> String -> Bool) -> IO Bool
    check label imports body verdict = inDir tmp label $ \dir => do
      writeStr (dir ++ "/Decl.idr") $ unlines
        ["module Decl", "public export total", "slot : Type",
         "public export", "choose : Bool -> Type", "choose False = Nat", "choose True = Decl.slot",
         "public export", "field : Bool -> Type", "field b = choose b"]
      writeStr (dir ++ "/Prime.idr") $ unlines
        ["module Prime", "import Decl", "data Warm : Type where", "  MkWarm : (Nat -> Decl.field False) -> Warm"]
      writeStr (dir ++ "/Main.idr") $ unlines $
        ["module Main"] ++ imports ++ ["import Decl", "public export", "data Probe : Type where",
         "  MkProbe : (Nat -> Decl.field True) -> Probe", "Decl.slot = " ++ body, "main : IO ()", "main = pure ()"]
      expectReq budget cli label dir ["--total"] verdict body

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

-- A warm request must do real freeze work, even when no module needs rechecking.
traceArgs : String -> String -> String -> Maybe JSON
traceArgs raw status phase = do
  JArray events <- parse raw >>= lookup "traceEvents" | _ => Nothing
  summary <- args "total" events
  True <- pure (lookup "status" summary == Just (JString status)) | _ => Nothing
  args phase events
  where
    args : String -> List JSON -> Maybe JSON
    args name events = do
      let [ev] = filter (\e => lookup "name" e == Just (JString name)) events | _ => Nothing
      JString "X" <- lookup "ph" ev | _ => Nothing
      JNumber _ <- lookup "ts" ev | _ => Nothing
      JNumber _ <- lookup "dur" ev | _ => Nothing
      lookup "args" ev

testTimeTrace : Budget -> List String -> String -> IO Bool
testTimeTrace budget cli tmp = inDir tmp "trace" $ \dir => do
  let request = expectReq budget cli "trace" dir
      trace = \path => ["--total", "--time-trace=" ++ dir ++ "/" ++ path]
      output = dir ++ "/out.uir"
      accepted : Int -> String -> Bool
      accepted = \rc, _ => rc == 0
  writeT02 dir "1" "1"
  True <- request ["--total"] accepted "initial build" | False => pure False
  original <- bytes output
  source <- bytes (dir ++ "/Main.idr")
  writeStr output "must be replaced"
  True <- request (trace "ok.json") accepted "warm build" | False => pure False
  True <- pure (not (null original) && !(bytes output) == original) | _ => issue "trace" "request changed"
  Just work <- pure (traceArgs !(text (dir ++ "/ok.json")) "ok" "checker.freeze")
    | _ => issue "trace" "missing successful freeze"
  Just (S _) <- pure (count work "typeDecodes") | _ => issue "trace" "no type decodes"
  True <- pure (all (isJust . count work) ["searches","coverageTrees","definitionRuns","constraintJoinWork"])
    | _ => issue "trace" "missing freeze counters"
  refused <- for ["Main.idr","out.uir"] $ \path =>
    request (trace ("./" ++ path)) (\rc, m => rc == 1 && isInfixOf "overlapping compiler paths" m) path
  True <- pure (all id refused) | _ => pure False
  True <- pure (!(bytes (dir ++ "/Main.idr")) == source && !(bytes output) == original)
    | _ => issue "trace" "alias overwrote input or output"
  writeT02 dir "1" "2"
  rejected <- for [["--total"], trace "bad.json"] $ \flags =>
    request flags (\rc, m => rc == 3 && isInfixOf "right hand side of ok" m) "bad proof"
  True <- pure (all id rejected) | _ => pure False
  Just err <- pure (traceArgs !(text (dir ++ "/bad.json")) "error" "front.elaborate")
    | _ => issue "trace" "missing failed elaboration"
  if lookup "outcome" err == Just (JString "throw") then pure True else issue "trace" "lost checker error"
  where
    count : JSON -> String -> Maybe Nat
    count work key = do
      JString n <- lookup key work | _ => Nothing
      parsePositive n

export
run : String -> String -> IO Bool
run compiler packages = do
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "set IDRIS_LLVM_TIMEOUT"
  let budget = Limit timer 60
      cli = [compiler, "--prefix", packages]
  rc <- scratch $ \tmp => do
    oks <- traverse (\t => t budget cli tmp)
             [ testT02FixedAndSkewedTimestamps, testCorruptAndTruncatedTtc
             , testOptionSensitivity, testReopenedPositivity, testDraftIsolationAndParity
             , testDeletedImport, testIdentity, testTimeTrace ]
    when (all id oks) $ putStrLn (show (length oks) ++ " checks hold")
    pure (if all id oks then 0 else 1)
  pure (rc == 0)
