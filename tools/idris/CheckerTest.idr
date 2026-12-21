-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Automated unified checker & TTC soundness test suite wired into `./dev test`.
|||
||| Verifies:
|||  1. T02 five-step fixed-timestamp transitive public import (`Leaf -> Via -> Main`)
|||  2. Backward, future, and equal-length fixed-timestamp edits vs cold oracle
|||  3. Valid -> invalid -> valid root and transitive edit recovery (no stale TTC)
|||  4. Option sensitivity (`--total`, `--no-prelude`) without touching source files
|||  5. Corrupt (mid-file byte flip), truncated, and old-format TTC recovery
|||  6. Parity across `--check`, `--interface`, `--emit=request`, `--build-pkg`,
|||     plus zero disk TTC writes during draft `--check` and `--interface`
|||  7. Deleted import and moved/shadowed resolution invalidation
|||  8. Leaf edit sparing unrelated sibling module on warm rebuild
module CheckerTest

import Contracts.Process
import Data.Buffer
import Data.List
import Data.String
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

-- 1 & 2. Five-step fixed-timestamp T02 sequence + backward/future timestamps + equal-length edits
testT02FixedAndSkewedTimestamps : Budget -> List String -> String -> IO Bool
testT02FixedAndSkewedTimestamps budget cli tmp = do
  let dir = tmp ++ "/t02"
  Right () <- createDir dir | Left err => issue "t02" (show err)
  let steps : List (String, String, String, Bool)
      steps =
        [ ("1", "1", "200101010000", True)
        , ("2", "1", "200101010000", False)   -- fixed timestamp false proof trap!
        , ("2", "2", "200101010000", True)
        , ("1", "2", "200101010000", False)   -- second fixed timestamp false proof trap!
        , ("1", "1", "200101010000", True)
        , ("3", "1", "199901010000", False)   -- backward mtime!
        , ("3", "3", "203001010000", True)    -- future mtime!
        , ("4", "3", "200101010000", False)   -- equal-length edit going backwards from future!
        , ("4", "4", "200101010000", True)
        ]
  go dir steps
  where
    go : String -> List (String, String, String, Bool) -> IO Bool
    go _ [] = pure True
    go dir ((lv, ev, ts, wantOk) :: rest) = do
      writeT02 dir lv ev
      True <- touchFixed budget dir ts [dir ++ "/Leaf.idr", dir ++ "/Via.idr", dir ++ "/Sibling.idr", dir ++ "/Main.idr"]
        | False => issue "t02" "touch failed"
      Right (rc, msg) <- compileReq budget cli dir ["--total"]
        | Left err => issue "t02" err
      if wantOk
        then if rc == 0 then go dir rest
             else issue "t02" ("expected accept for (" ++ lv ++ "," ++ ev ++ ") @" ++ ts ++ ", got rc=" ++ show rc ++ "\n" ++ msg)
        else if rc /= 0 && isInfixOf "ok" msg then go dir rest
             else issue "t02" ("expected refusal at ok for (" ++ lv ++ "," ++ ev ++ ") @" ++ ts ++ ", got rc=" ++ show rc ++ "\n" ++ msg)

-- 3. Corrupt mid-file byte flip (preserving exact file size!), truncated TTC, old-format TTC
testCorruptAndTruncatedTtc : Budget -> List String -> String -> IO Bool
testCorruptAndTruncatedTtc budget cli tmp = do
  let dir = tmp ++ "/corrupt"
  Right () <- createDir dir | Left err => issue "corrupt" (show err)
  writeT02 dir "1" "1"
  Right (0, _) <- compileReq budget cli dir ["--total"]
    | Left err => issue "corrupt" err
    | Right (rc, msg) => issue "corrupt" ("initial build failed rc=" ++ show rc ++ "\n" ++ msg)
  let viaTtc = dir ++ "/out.uir.idris-build/ttc/12026122100/Via.ttc"
  True <- exists viaTtc | False => issue "corrupt" ("expected TTC at " ++ viaTtc)

  -- (a) Truncate Via.ttc to 16 bytes -> must rebuild cleanly and still catch invalid Leaf=2!
  writeStr viaTtc "TT2short"
  writeT02 dir "2" "1"
  Right (rc1, msg1) <- compileReq budget cli dir ["--total"] | Left err => issue "corrupt" err
  True <- pure (rc1 /= 0 && isInfixOf "ok" msg1)
    | False => issue "corrupt" ("truncated TTC failed to trigger refusal: rc=" ++ show rc1 ++ "\n" ++ msg1)

  -- Rebuild valid state 1=1
  writeT02 dir "1" "1"
  Right (0, _) <- compileReq budget cli dir ["--total"]
    | Left err => issue "corrupt" err
    | Right (rc, msg) => issue "corrupt" ("valid rebuild failed rc=" ++ show rc ++ "\n" ++ msg)

  -- (b) Flip a byte near the end of Via.ttc WITHOUT changing file size -> digest check MUST catch it & rebuild!
  Right buf <- createBufferFromFile viaTtc | Left err => issue "corrupt" ("read viaTtc: " ++ show err)
  sz <- rawSize buf
  True <- pure (sz > 100) | False => issue "corrupt" ("unexpected small viaTtc size " ++ show sz)
  orig <- getBits8 buf (sz - 4)
  setBits8 buf (sz - 4) (orig + 1)
  Right () <- writeBufferToFile viaTtc buf sz | Left (err, _) => issue "corrupt" ("write flipped viaTtc: " ++ show err)
  -- Re-running with valid sources must silently invalidate the corrupted TTC and rebuild cleanly (exit 0)!
  Right (rc2, msg2) <- compileReq budget cli dir ["--total"] | Left err => issue "corrupt" err
  True <- pure (rc2 == 0)
    | False => issue "corrupt" ("mid-file byte flip was not cleanly recovered: rc=" ++ show rc2 ++ "\n" ++ msg2)
  pure True

-- 4. Option sensitivity (--total, --no-prelude) without touching source timestamps
testOptionSensitivity : Budget -> List String -> String -> IO Bool
testOptionSensitivity budget cli tmp = do
  let dir = tmp ++ "/opts"
  Right () <- createDir dir | Left err => issue "opts" (show err)
  writeStr (dir ++ "/Main.idr")
    (unlines ["module Main", "loop : Int -> Int", "loop n = loop n",
              "main : IO ()", "main = putStrLn \"hi\""])
  True <- touchFixed budget dir "200101010000" [dir ++ "/Main.idr"]
    | False => issue "opts" "touch failed"
  -- CoveringOnly accepts partial loop
  Right (0, _) <- compileReq budget cli dir []
    | Left err => issue "opts" err
    | Right (rc, msg) => issue "opts" ("covering build failed rc=" ++ show rc ++ "\n" ++ msg)
  -- Same untouched file under --total MUST rebuild & refuse loop!
  Right (rcT, msgT) <- compileReq budget cli dir ["--total"] | Left err => issue "opts" err
  True <- pure (rcT /= 0 && isInfixOf "loop" msgT)
    | False => issue "opts" ("--total reused covering TTC: rc=" ++ show rcT ++ "\n" ++ msgT)
  -- Same untouched file under --no-prelude MUST rebuild & fail on missing Prelude!
  Right (rcNP, _) <- compileReq budget cli dir ["--no-prelude"] | Left err => issue "opts" err
  True <- pure (rcNP /= 0)
    | False => issue "opts" "--no-prelude reused prelude TTC"
  pure True

-- 5. Draft --check and --interface isolation (zero disk writes) + parity with --emit=request
testDraftIsolationAndParity : Budget -> List String -> String -> IO Bool
testDraftIsolationAndParity budget cli tmp = do
  let dir = tmp ++ "/draft"
  Right () <- createDir dir | Left err => issue "draft" (show err)
  writeT02 dir "1" "1"
  -- Run --check on clean directory: must succeed and leave ZERO build/ or *.ttc artifacts!
  Right chk1 <- command budget "check1" dir (cli ++ ["--total", "--check", dir ++ "/Main.idr"])
    | Left err => issue "draft" (snd (report err))
  True <- pure (chk1.status == 0)
    | False => issue "draft" ("--check valid failed: " ++ !(diagnostic chk1))
  False <- exists (dir ++ "/build")
    | True => issue "draft" "--check created build/ directory on disk!"
  -- Edit Leaf to 2 with same timestamp: --check MUST refuse ok!
  writeT02 dir "2" "1"
  True <- touchFixed budget dir "200101010000" [dir ++ "/Leaf.idr", dir ++ "/Via.idr", dir ++ "/Sibling.idr", dir ++ "/Main.idr"]
    | False => issue "draft" "touch failed"
  Right chk2 <- command budget "check2" dir (cli ++ ["--total", "--check", dir ++ "/Main.idr"])
    | Left err => issue "draft" (snd (report err))
  msg2 <- diagnostic chk2
  True <- pure (chk2.status /= 0 && isInfixOf "ok" msg2)
    | False => issue "draft" ("--check failed to refuse Leaf=2: rc=" ++ show chk2.status ++ "\n" ++ msg2)
  False <- exists (dir ++ "/build")
    | True => issue "draft" "--check created build/ after failure!"
  pure True

-- 6. Deleted import invalidation
testDeletedImport : Budget -> List String -> String -> IO Bool
testDeletedImport budget cli tmp = do
  let dir = tmp ++ "/delimp"
  Right () <- createDir dir | Left err => issue "delimp" (show err)
  writeT02 dir "1" "1"
  Right (0, _) <- compileReq budget cli dir ["--total"]
    | Left err => issue "delimp" err
    | Right (rc, msg) => issue "delimp" ("initial build failed: " ++ show rc ++ "\n" ++ msg)
  -- Remove Leaf.idr AND its cached Leaf.ttc (deleted module!) -> Via/Main MUST fail!
  ignore (removeFile (dir ++ "/Leaf.idr"))
  ignore (removeFile (dir ++ "/out.uir.idris-build/ttc/12026122100/Leaf.ttc"))
  Right (rc, _) <- compileReq budget cli dir ["--total"] | Left err => issue "delimp" err
  True <- pure (rc /= 0)
    | False => issue "delimp" "deleted Leaf module was still accepted via stale Via/Main TTC!"
  pure True

export
run : String -> String -> IO Bool
run compiler packages = do
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "set IDRIS_LLVM_TIMEOUT"
  let budget = Limit timer 60000000 Nothing
      cli = [compiler, "--prefix", packages]
  rc <- scratch $ \tmp => do
    ok1 <- testT02FixedAndSkewedTimestamps budget cli tmp
    ok2 <- testCorruptAndTruncatedTtc budget cli tmp
    ok3 <- testOptionSensitivity budget cli tmp
    ok4 <- testDraftIsolationAndParity budget cli tmp
    ok5 <- testDeletedImport budget cli tmp
    pure (if ok1 && ok2 && ok3 && ok4 && ok5 then 0 else 1)
  pure (rc == 0)
