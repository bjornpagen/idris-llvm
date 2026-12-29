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
import System.Escape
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

-- Absorbed from tests/checker-ttc-inputs/run: hole ordering, warm/cold fixed
-- timestamps, package graph coherence, foreign TTC rejection, same-path reinstall,
-- indexed layout replay/tamper (including 66 KiB big.uir), erased middle index,
-- and handle -1 wire spelling.
mkDirs : String -> IO ()
mkDirs p = do
  (_, 0) <- System.Escaped.run ["mkdir", "-p", p] | (out, _) => die ("mkdir -p " ++ p ++ ": " ++ out)
  pure ()

mvPath : String -> String -> IO ()
mvPath src dst = do
  (_, 0) <- System.Escaped.run ["mv", src, dst] | (out, _) => die ("mv " ++ src ++ " " ++ dst ++ ": " ++ out)
  pure ()

startsWithDigit : String -> Bool
startsWithDigit s = case unpack s of
  (c :: _) => isDigit c
  [] => False

replaceOnce : String -> String -> String -> Maybe String
replaceOnce needle repl hay = go (unpack needle) (unpack hay) ""
  where
    starts : List Char -> List Char -> Maybe (List Char)
    starts [] ys = Just ys
    starts (_ :: _) [] = Nothing
    starts (x :: xs) (y :: ys) = if x == y then starts xs ys else Nothing
    go : List Char -> List Char -> String -> Maybe String
    go _ [] _ = Nothing
    go ns cs@(c :: rest) acc = case starts ns cs of
      Just after => Just (acc ++ repl ++ pack after)
      Nothing => go ns rest (acc ++ singleton c)

mutateSet : String -> String -> Int -> IO ()
mutateSet src pfx flipIdx = do
  Right buf <- createBufferFromFile src | Left err => die (src ++ ": " ++ show err)
  sz <- rawSize buf
  when (sz <= flipIdx) (die ("mutateSet index out of range for " ++ src))
  Right () <- writeBufferToFile (pfx ++ ".trunc.uir") buf (sz - 1) | Left (e, _) => die (show e)
  Just ext <- newBuffer (sz + 1) | Nothing => die "cannot allocate suffix buffer"
  copyData buf 0 sz ext 0
  setBits8 ext sz 0
  Right () <- writeBufferToFile (pfx ++ ".suffix.uir") ext (sz + 1) | Left (e, _) => die (show e)
  b <- getBits8 buf flipIdx
  setBits8 buf flipIdx (b + 1)
  Right () <- writeBufferToFile (pfx ++ ".flip.uir") buf sz | Left (e, _) => die (show e)
  pure ()

findNamedFile : String -> String -> IO (Maybe String)
findNamedFile dir target = do
  Right entries <- listDir dir | Left _ => pure Nothing
  go entries
  where
    go : List String -> IO (Maybe String)
    go [] = pure Nothing
    go (e :: es) = do
      let p = dir ++ "/" ++ e
      if e == target
        then pure (Just p)
        else do
          Right d <- openDir p | Left _ => go es
          closeDir d
          case !(findNamedFile p target) of
            Just found => pure (Just found)
            Nothing => go es

inputsCompile : Budget -> String -> String -> List String -> IO (Int, String)
inputsCompile budget compiler cwd args = do
  Right r <- command budget "idris-llvm" cwd (compiler :: args) | Left e => die (snd (report e))
  msg <- diagnostic r
  pure (r.status, msg)

mustOk : Budget -> String -> String -> List String -> IO String
mustOk budget compiler cwd args = do
  (rc, msg) <- inputsCompile budget compiler cwd args
  unless (rc == 0) (die ("unexpected exit " ++ show rc ++ " for " ++ unwords args ++ "\n" ++ msg))
  pure msg

refuseMatch : Budget -> String -> String -> List Int -> String -> List String -> IO Bool
refuseMatch budget compiler cwd okCodes needle args = do
  (rc, msg) <- inputsCompile budget compiler cwd args
  if elem rc okCodes && isInfixOf needle msg
    then pure True
    else issue "checker-inputs" ("expected " ++ show okCodes ++ " matching " ++ show needle ++ ", got " ++ show rc ++ "\n" ++ msg)

testHoleOrder : Budget -> String -> String -> String -> IO Bool
testHoleOrder budget compiler prefixDir tmp = do
  let mainPath = tmp ++ "/Main.idr"
  writeStr mainPath $ unlines
    [ "module Main", "namespace Inner", "  Size : Type", "  early : Size", "  early = ?whole"
    , "  Size = Nat", "  middle : Nat", "  middle = 1", "%default total"
    , "data At : (0 _ : Void) -> Type", "Any : {0 n : Void} -> Type", "Any {n} = At n"
    , "right : (w : At ?onRight) -> (f : Nat -> At _) -> f 3 = w -> Nat"
    , "left : (w : At ?onLeft) -> (f : Nat -> At _) -> w = f 3 -> Nat"
    , "omitted : (w : At ?leftOut) -> (f : Nat -> Any) -> f 3 = w -> Nat"
    , "0 wrong : Z = S Z", "wrong = void Main.onRight", "main : IO ()", "main = pure () where"
    , "  inner : (w : At ?within) -> (f : Nat -> At _) -> f 3 = w -> Nat" ]
  msg <- mustOk budget compiler tmp ["--prefix", prefixDir, "--check", mainPath]
  putStr (unlines (filter (isPrefixOf "?") (lines msg)))
  pure True

testFixedPairs : Budget -> String -> String -> String -> IO Bool
testFixedPairs budget compiler prefixDir tmp = do
  let step : String -> String -> String -> String -> IO Bool
      step variant mode v1 v2 = do
        let dir = tmp ++ "/" ++ variant ++ "/" ++ mode
        mkDirs dir
        writeStr (dir ++ "/Leaf.idr") (unlines ["module Leaf", "public export", "value : Nat", "value = " ++ v1])
        let (viaLines, mainHead, subject, action) : (List String, List String, String, String) = case variant of
              "direct" => (["module Via", "import public Leaf"], ["module Main", "import Via", "%unbound_implicits off"],
                           "value", "putStrLn \"ok\"")
              _ => (["module Via", "import public Leaf", "public export", "same : Nat", "same = value"],
                    ["module Main", "import Via"], "Via.same", "printLn same")
        writeStr (dir ++ "/Via.idr") (unlines viaLines)
        writeStr (dir ++ "/Main.idr") (unlines (mainHead ++ ["ok : " ++ subject ++ " = " ++ v2, "ok = Refl", "main : IO ()", "main = " ++ action]))
        True <- touchFixed budget dir "200101010000" [dir ++ "/Leaf.idr", dir ++ "/Via.idr", dir ++ "/Main.idr"]
          | False => issue "fixed" "touch failed"
        out <- if mode == "cold" then do
                 (p, 0) <- System.Escaped.run ["mktemp", "-d", tmp ++ "/cold.XXXXXX"] | _ => die "mktemp failed"
                 pure (trim p)
               else pure dir
        (rc, msg) <- inputsCompile budget compiler tmp ["--prefix", prefixDir, "--total", "--emit=request", "-o", out ++ "/out.uir", dir ++ "/Main.idr"]
        if rc == 0 && v1 == v2
          then putStrLn (variant ++ " " ++ mode ++ " " ++ v1 ++ " " ++ v2 ++ " accepted") $> True
          else if rc == 3 && v1 /= v2 && isInfixOf "While processing right hand side of ok" msg
            then putStrLn (variant ++ " " ++ mode ++ " " ++ v1 ++ " " ++ v2 ++ " refused(ok)") $> True
            else issue "fixed" ("unexpected " ++ variant ++ " " ++ mode ++ " " ++ v1 ++ " " ++ v2 ++ " exit " ++ show rc ++ "\n" ++ msg)
  oks <- for ["direct", "via-same"] $ \variant =>
    for ["warm", "cold"] $ \mode =>
      for [("1", "1"), ("2", "1"), ("2", "2"), ("1", "2"), ("1", "1")] $ \(a, b) =>
        step variant mode a b
  pure (all id (concat (concat oks)))

testPackageCoherence : Budget -> String -> String -> String -> String -> String -> IO Bool
testPackageCoherence budget compiler prefixDir stdlib version tmp = do
  let installPkg : String -> List String -> IO ()
      installPkg pfx args = ignore (mustOk budget compiler tmp (["--prefix", pfx, "--package-path", stdlib] ++ args))
      client : String -> List String -> IO (Int, String)
      client prod args = inputsCompile budget compiler tmp
        (["--prefix", tmp ++ "/" ++ prod, "--package-path", stdlib, "--package-path", tmp ++ "/b/" ++ version] ++ args)
      rejectStale : String -> List String -> IO Bool
      rejectStale prod args = do
        (rc, msg) <- client prod args
        if elem rc [1, 3] && isInfixOf "stale interface Laws" msg && isInfixOf "Actions" msg
          then pure True
          else issue "stale" ("expected stale interface Laws/Actions, got " ++ show rc ++ "\n" ++ msg)
  for_ ["x", "y"] $ \arg => do
    mkDirs (tmp ++ "/" ++ arg)
    writeStr (tmp ++ "/" ++ arg ++ "/Actions.idr")
      (unlines ["module Actions", "%default total", "public export", "pick : Int -> Int -> Int", "pick x y = " ++ arg])
    writeStr (tmp ++ "/" ++ arg ++ "/a.ipkg")
      (unlines ["package actions", "version = 0.1.0", "depends = base", "modules = Actions"])
    installPkg (tmp ++ "/" ++ arg) ["--install-pkg", tmp ++ "/" ++ arg ++ "/a.ipkg"]
  mkDirs (tmp ++ "/laws")
  writeStr (tmp ++ "/laws/Laws.idr")
    (unlines ["module Laws", "import public Actions", "%default total", "export", "0 rule : (x,y : Int) -> pick x y = x", "rule x y = Refl"])
  writeStr (tmp ++ "/laws/Facade.idr") "module Facade\nimport public Laws\n"
  writeStr (tmp ++ "/laws/b.ipkg")
    (unlines ["package laws", "version = 0.1.0", "depends = base, actions", "modules = Laws, Facade"])
  installPkg (tmp ++ "/b") ["--package-path", tmp ++ "/x/" ++ version, "--install-pkg", tmp ++ "/laws/b.ipkg"]
  for_ ["warm", "cold"] $ \mode => do
    mkDirs (tmp ++ "/" ++ mode)
    writeStr (tmp ++ "/" ++ mode ++ "/Proof.idr")
      (unlines ["module Proof", "import Laws", "%default total", "export", "0 valid : pick 9 0 = the Int 9", "valid = Refl"])
    writeStr (tmp ++ "/" ++ mode ++ "/c.ipkg")
      (unlines ["package receipt", "version = 0.1.0", "depends = base, actions, laws", "modules = Proof"])
    writeStr (tmp ++ "/" ++ mode ++ "/Deep.idr")
      (unlines ["module Deep", "import Facade", "0 ok : pick 9 0 = the Int 9", "ok = Refl"])
    writeStr (tmp ++ "/" ++ mode ++ "/deep.ipkg")
      (unlines ["package deep", "version = 0.1.0", "depends = base, actions, laws", "modules = Deep"])
  writeStr (tmp ++ "/cold/Claim.idr")
    (unlines ["module Claim", "import Laws", "%default total", "0 claim : the Int 0 = the Int 9", "claim = rule 9 0"])
  -- Open goals in installed package interface.
  mkDirs (tmp ++ "/producer")
  mkDirs (tmp ++ "/readers")
  writeStr (tmp ++ "/producer/openvalue.ipkg")
    (unlines ["package openvalue", "version = 0.1.0", "depends = base", "modules = Producer"])
  goalOks <- for ["?missing", "S Z"] $ \answer => do
    writeStr (tmp ++ "/producer/Producer.idr")
      (unlines ["module Producer", "%default total", "public export", "value : Nat", "value = " ++ answer])
    installPkg (tmp ++ "/lib") ["--install-pkg", tmp ++ "/producer/openvalue.ipkg"]
    for ["Producer.value", "Z", "S Z"] $ \rhs => do
      writeStr (tmp ++ "/readers/Reader.idr")
        (unlines ["module Reader", "import Producer", "%default total", "0 proofOfValue : Producer.value = " ++ rhs, "proofOfValue = Refl"])
      let args = ["--prefix", tmp ++ "/lib", "--package-path", stdlib, "-p", "openvalue", "--check", tmp ++ "/readers/Reader.idr"]
      if rhs == "Producer.value" || rhs == answer
        then ignore (mustOk budget compiler tmp args) $> True
        else refuseMatch budget compiler tmp [3] "While processing right hand side of proofOfValue" args
  writeStr (tmp ++ "/readers/Same.idr")
    (unlines ["module Same", "%default total", "value : Nat", "value = ?missing", "0 proofOfValue : Same.value = Z", "proofOfValue = Refl"])
  localOk <- refuseMatch budget compiler tmp [3] "While processing right hand side of proofOfValue"
    ["--prefix", prefixDir, "--check", tmp ++ "/readers/Same.idr"]
  ignore (client "x" ["--build-pkg", tmp ++ "/warm/c.ipkg"])
  ignore (client "x" ["--build-pkg", tmp ++ "/warm/deep.ipkg"])
  s1 <- rejectStale "y" ["--build-pkg", tmp ++ "/warm/deep.ipkg"]
  s2 <- rejectStale "y" ["--build-pkg", tmp ++ "/cold/deep.ipkg"]
  (0, _) <- client "x" ["--build-pkg", tmp ++ "/warm/deep.ipkg"] | _ => issue "pkg" "warm deep rebuild failed"
  (0, _) <- client "x" ["-p", "actions", "-p", "laws", "--check", tmp ++ "/warm/Proof.idr"] | _ => issue "pkg" "Proof check failed"
  s3 <- rejectStale "y" ["--build-pkg", tmp ++ "/warm/c.ipkg"]
  s4 <- rejectStale "y" ["--build-pkg", tmp ++ "/cold/c.ipkg"]
  s5 <- rejectStale "y" ["-p", "actions", "-p", "laws", "--check", tmp ++ "/cold/Claim.idr"]
  (0, _) <- client "x" ["--build-pkg", tmp ++ "/warm/c.ipkg"] | _ => issue "pkg" "warm c rebuild failed"
  (0, secondLog) <- client "x" ["--build-pkg", tmp ++ "/warm/c.ipkg"] | _ => issue "pkg" "second warm c failed"
  noRebuild <- if isInfixOf "Building" secondLog then issue "pkg" "checked an unchanged package again" else pure True
  -- Foreign TTC directory rename and byte-11 corruption.
  let actionsDir = tmp ++ "/x/" ++ version ++ "/actions-0.1.0"
      foreignCheck : String -> IO Bool
      foreignCheck needle = do
        (rc1, m1) <- client "x" ["--build-pkg", tmp ++ "/warm/c.ipkg"]
        (rc2, m2) <- client "x" ["-p", "actions", "-p", "laws", "--check", tmp ++ "/warm/Proof.idr"]
        pure (rc1 == 3 && isInfixOf needle m1 && rc2 == 3 && isInfixOf needle m2)
  Right actEntries <- listDir actionsDir | Left err => issue "foreign" (show err)
  let hashDirs = filter startsWithDigit actEntries
  for_ hashDirs $ \h => mvPath (actionsDir ++ "/" ++ h) (actionsDir ++ "/9" ++ h)
  fDirOk <- foreignCheck "Reinstall actions"
  for_ hashDirs $ \h => mvPath (actionsDir ++ "/9" ++ h) (actionsDir ++ "/" ++ h)
  Just actionsTtc <- findNamedFile actionsDir "Actions.ttc" | Nothing => issue "foreign" "missing Actions.ttc"
  Right goodBuf <- createBufferFromFile actionsTtc | Left err => issue "foreign" (show err)
  sz <- rawSize goodBuf
  Right () <- writeBufferToFile (tmp ++ "/Actions.ttc") goodBuf sz | Left (e, _) => issue "foreign" (show e)
  setBits8 goodBuf 11 255
  Right () <- writeBufferToFile actionsTtc goodBuf sz | Left (e, _) => issue "foreign" (show e)
  (rcH1, mH1) <- client "x" ["--build-pkg", tmp ++ "/warm/c.ipkg"]
  (rcH2, mH2) <- client "x" ["-p", "actions", "-p", "laws", "--check", tmp ++ "/warm/Proof.idr"]
  let fHeadOk = rcH1 == 3 && isInfixOf "actions-0.1.0" mH1 && isInfixOf "another build" mH1
                && rcH2 == 3 && isInfixOf "actions-0.1.0" mH2 && isInfixOf "another build" mH2
  Right origBuf <- createBufferFromFile (tmp ++ "/Actions.ttc") | Left err => issue "foreign" (show err)
  Right () <- writeBufferToFile actionsTtc origBuf sz | Left (e, _) => issue "foreign" (show e)
  (0, _) <- client "x" ["--build-pkg", tmp ++ "/warm/c.ipkg"] | _ => issue "foreign" "restore rebuild failed"
  installPkg (tmp ++ "/x") ["--install-pkg", tmp ++ "/y/a.ipkg"]
  refreshedOk <- rejectStale "x" ["--build-pkg", tmp ++ "/warm/c.ipkg"]
  pure (all id (concat goalOks ++ [localOk, s1, s2, s3, s4, s5, noRebuild, fDirOk, fHeadOk, refreshedOk]))

testLayoutReplay : Budget -> String -> String -> String -> String -> String -> IO Bool
testLayoutReplay budget compiler prefixDir stdlib version tmp = do
  let installPkg : String -> List String -> IO ()
      installPkg pfx args = ignore (mustOk budget compiler tmp (["--prefix", pfx, "--package-path", stdlib] ++ args))
  for_ ["old", "new"] $ \rev => do
    let a = tmp ++ "/" ++ rev
        b = tmp ++ "/" ++ rev ++ "-b"
        (field, val, pat) = if rev == "new" then ("Bool -> ", "False ", "_ ") else ("", "", "")
    mkDirs a
    mkDirs b
    writeStr (a ++ "/Sequence.idr") $ unlines
      [ "module Sequence", "%default total", "public export", "data Packet : Type -> Nat -> Type where"
      , "  Empty : Packet a Z", "  Cons : {0 k : Nat} -> a -> " ++ field ++ "Packet a k -> Packet a (S k)"
      , "export", "sample : Bool -> Packet Bool 1", "sample x = Cons x " ++ val ++ "Empty" ]
    writeStr (a ++ "/a.ipkg") "package family\nversion = 0.1.0\ndepends = base\nmodules = Sequence\n"
    installPkg a ["--install-pkg", a ++ "/a.ipkg"]
    writeStr (b ++ "/Observe.idr") $ unlines
      [ "module Observe", "import public Sequence", "%default total", "export"
      , "first : Packet a (S n) -> a", "first (Cons x " ++ pat ++ "_) = x" ]
    writeStr (b ++ "/b.ipkg") "package consumer\nversion = 0.1.0\ndepends = base, family\nmodules = Observe\n"
    installPkg b ["--package-path", a ++ "/" ++ version, "--install-pkg", b ++ "/b.ipkg"]
  let layoutArgs : String -> String -> String -> List String
      layoutArgs p1 p2 tgt =
        ["--prefix", tmp ++ "/" ++ p1, "--package-path", stdlib, "--package-path", tmp ++ "/" ++ p2 ++ "-b/" ++ version,
         "-p", "family", "-p", "consumer", "--checked", "--tool-processes=1", "--save-request=" ++ tgt ++ "." ++ p1 ++ ".uir",
         "-o", tgt, tmp ++ "/Main.idr"]
      replayArgs : String -> String -> String -> String -> String -> List String -> List String
      replayArgs pref cons req src tgt extra =
        ["--prefix", tmp ++ "/" ++ pref, "--package-path", stdlib, "--package-path", tmp ++ "/" ++ cons ++ "-b/" ++ version]
        ++ extra ++ ["--checked", "--tool-processes=1", "--replay-request=" ++ req, "-o", tgt, src]
      runTrue : String -> IO Bool
      runTrue exe = do
        Right r <- invoke (Limit budget.timer 10) "run_checked" tmp "/dev/null" (tmp ++ "/actual") (tmp ++ "/errors") [exe]
          | Left e => issue "replay" (snd (report e))
        pure (r.status == 0 && !(text r.errors) == "" && !(text r.output) == "True\n")
      assertSame : String -> String -> String -> IO Bool
      assertSame mode before path =
        if mode == "warm"
          then pure (!(bytes before) == !(bytes path))
          else not <$> exists path
      seedOut : String -> String -> String -> IO ()
      seedOut mode before path =
        if mode == "warm"
          then do
            Right () <- copyFile before path | Left err => die (show err)
            pure ()
          else ignore (removeFile path)
  writeStr (tmp ++ "/Main.idr") "module Main\nimport Observe\nmain : IO ()\nmain = printLn (first (sample True))\n"
  writeStr (tmp ++ "/Other.idr") "module Main\nimport Observe\nmain : IO ()\nmain = printLn (first (sample False))\n"
  let warmTgt = tmp ++ "/warm/program"
      before = tmp ++ "/before"
      saved = warmTgt ++ ".old.uir"
      staleMsg = "request differs from the current checked translation"
  ignore (mustOk budget compiler tmp (layoutArgs "old" "old" warmTgt))
  True <- runTrue warmTgt | False => issue "replay" "initial run_checked failed"
  Right () <- copyFile warmTgt before | Left err => issue "replay" (show err)
  standaloneOk <- refuseMatch budget compiler tmp [2] "supply the Idris source and --replay-request"
    ["--checked", "--tool-processes=1", "-o", tmp ++ "/cold/standalone", saved]
  noStandalone <- not <$> exists (tmp ++ "/cold/standalone")
  mutateSet saved (tmp ++ "/saved") 8
  let bigSrc = tmp ++ "/Big.idr"
      bigOut = tmp ++ "/big.out"
      bigUir = tmp ++ "/big.uir"
      bigStr = fastConcat (replicate 660 (pack (replicate 100 'a')))
  writeStr bigSrc ("module Main\nmain : IO ()\nmain = putStrLn \"" ++ bigStr ++ "\"\n")
  ignore (mustOk budget compiler tmp ["--prefix", prefixDir, "--checked", "--tool-processes=1", "--save-request=" ++ bigUir, "-o", bigOut, bigSrc])
  mutateSet bigUir (tmp ++ "/big") 65536
  modeOks <- for ["warm", "cold"] $ \mode => do
    let tgt = tmp ++ "/" ++ mode ++ "/program"
        bigTgt = tmp ++ "/" ++ mode ++ "/big.out"
    seedOut mode before tgt
    ignore (mustOk budget compiler tmp (replayArgs "old" "old" saved (tmp ++ "/Main.idr") tgt ["-p", "family", "-p", "consumer"]))
    r1 <- runTrue tgt
    when (mode == "cold") (ignore (removeFile tgt))
    let rej : List Int -> String -> String -> String -> String -> String -> List String -> IO Bool
        rej codes reason p1 p2 req src extra = do
          ok <- refuseMatch budget compiler tmp codes reason (replayArgs p1 p2 req src tgt extra)
          unch <- assertSame mode before tgt
          pure (ok && unch)
    c1 <- rej [3] "stale interface Observe" "new" "old" saved (tmp ++ "/Main.idr") ["-p", "family", "-p", "consumer"]
    c2 <- rej [1] staleMsg "new" "new" saved (tmp ++ "/Main.idr") ["-p", "family", "-p", "consumer"]
    c3 <- rej [3] "" "old" "old" saved (tmp ++ "/Main.idr") ["-p", "family"]
    c4 <- rej [1, 3] "" "old" "old" saved (tmp ++ "/Main.idr") ["-p", "family", "-p", "consumer", "--rewrite-rule", "Observe.first"]
    c5 <- rej [1] staleMsg "old" "old" saved (tmp ++ "/Other.idr") ["-p", "family", "-p", "consumer"]
    muts <- for ["trunc", "suffix", "flip"] $ \bad =>
      rej [1] staleMsg "old" "old" (tmp ++ "/saved." ++ bad ++ ".uir") (tmp ++ "/Main.idr") ["-p", "family", "-p", "consumer"]
    seedOut mode bigOut bigTgt
    ignore (mustOk budget compiler tmp ["--prefix", prefixDir, "--checked", "--tool-processes=1", "--replay-request=" ++ bigUir, "-o", bigTgt, bigSrc])
    when (mode == "cold") (ignore (removeFile bigTgt))
    bigMuts <- for ["flip", "trunc", "suffix"] $ \bad => do
      ok <- refuseMatch budget compiler tmp [1] staleMsg
        ["--prefix", prefixDir, "--checked", "--tool-processes=1", "--replay-request=" ++ tmp ++ "/big." ++ bad ++ ".uir", "-o", bigTgt, bigSrc]
      unch <- assertSame mode bigOut bigTgt
      pure (ok && unch)
    layBad <- refuseMatch budget compiler tmp [3] "stale interface Observe" (layoutArgs "new" "old" tgt)
    noNewUir <- not <$> exists (tgt ++ ".new.uir")
    layUnch <- assertSame mode before tgt
    ignore (mustOk budget compiler tmp (layoutArgs "new" "new" tgt))
    r2 <- runTrue tgt
    pure (all id (r1 :: c1 :: c2 :: c3 :: c4 :: c5 :: layBad :: noNewUir :: layUnch :: r2 :: (muts ++ bigMuts)))
  pure (standaloneOk && noStandalone && all id modeOks)

testErasedIndexAndNullHandle : Budget -> String -> String -> String -> String -> IO Bool
testErasedIndexAndNullHandle budget compiler prefixDir dir tmp = do
  seqTxt <- text (dir ++ "/../packet-boundary/A/src/Sequence.idr")
  let Just s1 = replaceOnce "module Sequence" "module Main" seqTxt | Nothing => issue "erased" "missing module Sequence"
      Just s2 = replaceOnce "{0 k : Nat} -> a -> Packet a k" "a -> {0 k : Nat} -> Packet a k" s1
        | Nothing => issue "erased" "missing Packet field order"
  writeStr (tmp ++ "/Main.idr") (s2 ++ "\nmain : IO ()\nmain = putStrLn (pack (forget (remember (unpack !getLine))))\n")
  graph <- mustOk budget compiler tmp ["--prefix", prefixDir, "--no-opt", "--dump-uir", "--emit=request", "-o", tmp ++ "/index.uir", tmp ++ "/Main.idr"]
  let ls = lines graph
      isSum : String -> Bool
      isSum l = case words l of
        ("sum" :: _) => True
        _ => False
      isCon : String -> Bool
      isCon l = case words l of
        (_ :: _ :: "con" :: _) => True
        _ => False
      sumCount = length (filter isSum ls)
      conCount = length (filter isCon ls)
  True <- pure (sumCount == 1 && conCount == 1)
    | False => issue "erased" ("expected sum=1 con=1, got " ++ show sumCount ++ "/" ++ show conCount)
  writeStr (tmp ++ "/Main.idr") "module Main\nimport System.File\nmain : IO ()\nmain = ignore (readFile \"none\")\n"
  ignore (mustOk budget compiler tmp ["--prefix", prefixDir, "--emit=request", "-o", tmp ++ "/null.uir", tmp ++ "/Main.idr"])
  pure True

export
runInputs : String -> String -> String -> IO Bool
runInputs compiler packages dir = do
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "set IDRIS_LLVM_TIMEOUT"
  Right entries <- listDir packages | Left err => die (show err)
  let [version] = filter (isPrefixOf "idris2-") entries | _ => die ("expected one idris2-* in " ++ packages)
      stdlib = packages ++ "/" ++ version
      budget = Limit timer 90
  rc <- scratch $ \tmp => do
    oks <- traverse id
      [ testHoleOrder budget compiler packages tmp
      , testFixedPairs budget compiler packages tmp
      , testPackageCoherence budget compiler packages stdlib version tmp
      , testLayoutReplay budget compiler packages stdlib version tmp
      , testErasedIndexAndNullHandle budget compiler packages dir tmp ]
    pure (if all id oks then 0 else 1)
  pure (rc == 0)
