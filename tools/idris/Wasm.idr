-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Wasm

import Contracts.Process
import Data.Bits
import Data.Buffer
import Data.List
import Data.String
import System
import System.Directory
import System.File
import System.File.Buffer

%default total

-- The hex transport keeps embedded NULs and invalid UTF-8 outside host
-- strings. One byte count on the wire is two hex digits here.
byte : Integer -> String
byte i = pack [digit ((i `shiftR` 4) .&. 15), digit (i .&. 15)]
  where
    digit : Integer -> Char
    digit n = chr ((if n < 10 then 48 else 87) + cast n)

little : Nat -> Integer -> String
little 0 value = ""
little (S n) value = byte value ++ little n (value `shiftR` 8)

word : Integer -> String
word = little 4

size : String -> Nat
size bytes = length bytes `div` 2

blob : String -> String
blob bytes = word (cast (size bytes)) ++ bytes

data Reply = Success String | Refusal String | Malformed

record Call where
  constructor Send
  method : Nat
  payload : List String
  expected : Reply

invalid : List String
invalid = ["80", "c080", "eda080", "f4908080", "f09d84"]

packed : List Call
packed = concatMap samples [0..33] ++ sample "000000" 1 ++ sample (word 5) 3 ++ sample "0000000000" 4
         ++ map settle [5..12]
  where
    sample : String -> Integer -> List Call
    sample input err =
      [Send 0 [blob input] (Success (blob input)),
       Send 1 [blob input] (if err == 0 then Success input else Refusal (word err))]

    samples : Nat -> List Call
    samples n =
      let block = fastConcat (replicate n "61") in
      concatMap (\suffix => sample (blob (block ++ suffix)) 0) ["00", "c3a9", "e69687", "f09fa680"] ++
      concatMap (\suffix => sample (blob (block ++ suffix)) 2) invalid

    -- The lengths take every remainder modulo a word.
    settle : Nat -> Call
    settle n = Send 2 [blob (fastConcat (replicate n "61"))] (Success (word (1000000 * cast (S n))))

-- Include every proper prefix of the nested list and the entire deep spine.
nested : List Call
nested =
  let depth : Nat = 16384
      spine = fastConcat (replicate depth (word 2)) ++ fastConcat (replicate (S depth) (word 0))
      treeList = word 1 ++ spine in
  concatMap title ["", "ceb100f09fa680", fastConcat (replicate 65 "61")] ++
  map (\mode => Send 0 [word 1, "01", word 0, mode, "0000"] Malformed) ["02", "01" ++ word 3] ++
  [Send 0 [spine] (Refusal "01"), Send 1 [treeList] (Success treeList),
   Send 2 [word (cast depth)] (Refusal "01"), Send 2 [word 0] (Success (word 0))]
  where
    item : String -> Bool -> String -> List Call
    item value enabled mode =
      let leaf = word 1 ++ (if enabled then "01" else "00") ++ value ++ mode ++ "7fee"
          xs = fastConcat [word 3, word 0, leaf, word 2, leaf, word 0] in
      Send 0 [leaf] (if enabled then Success value else Refusal "00") ::
      Send 1 [xs] (Success xs) ::
      map (\n => Send 1 [substr 0 (2 * n) xs] Malformed) [0 .. minus (size xs) 1]

    title : String -> List Call
    title name = concatMap (\enabled => concatMap (item (blob name) enabled)
                    ("00" :: map (("01" ++) . word) [0,1,2])) [False,True]

-- Probe both sides of the immediate and limb boundaries.
integers : List Call
integers = concatMap sample [0, 1, half - 1, half, 2 * half - 1]
  where
    half : Integer
    half = 1 `shiftL` 63

    render : Integer -> Nat -> Integer -> Call
    render offset power start =
      let value = show ((start `shiftL` power) - offset)
          decimal = fastConcat (map (byte . cast . ord) (unpack value)) in
      Send 1 [little 2 (cast power), little 8 start, little 8 offset] (Success (blob decimal))

    sample : Integer -> List Call
    sample n = Send 0 [little 8 n] (Success (little 8 (max 0 (n - 1)))) ::
               concatMap (\p => map (render n p) [-half, -1, 0, 1, half - 1])
                         [0, 1, 61, 62, 63, 64, 65, 127, 128, 129, 512]

-- Each call is also tried truncated, extended and with an invalid tag.
-- Payload pieces share large blocks across calls at the same width.
admissions : List Call
admissions = concatMap widths ([0..48] ++ [65535, 65536])
  where
    test : String -> String -> String -> List Call
    test enabled wanted login =
      let ok = enabled == "01" && wanted == login
          body = [enabled, wanted, login] in
      [Send 0 body (if ok then Success wanted else Refusal wanted),
       Send 0 [enabled, wanted, substr 0 (minus (length login) 2) login] Malformed,
       Send 0 (body ++ ["00"]) Malformed,
       Send 0 ["02", wanted, login] Malformed]

    widths : Nat -> List Call
    widths n =
      let ascii = fastConcat (replicate n "61")
          alternative = blob (ascii ++ "62")
          valid = map (\s => blob (ascii ++ s)) ["", "00", "c3a9", "e59091", "f09d849e"] in
      concatMap (\w => concatMap (\e => test e w w ++ test e w alternative) ["00", "01"]) valid ++
      map (\s => let bad = blob (ascii ++ s) in Send 0 ["01", bad, bad] Malformed) invalid

data Protocol = Invoke | Lifecycle

lifecycle : Protocol -> List String
lifecycle Invoke = []
lifecycle Lifecycle = ["0", "0", "2", "0", "2", "0", "0"]

positive : String -> Bool
positive s = maybe False (> 0) (parseInteger {a=Integer} s)

observed : Protocol -> Reply -> List String -> Bool
observed mode expected (handle :: input :: status :: output :: len :: payload :: probes) =
  handle /= "0" && positive input && probes == lifecycle mode &&
    case expected of
      Success reply => status == "0" && same reply
      Refusal reply => status == "1" && same reply
      Malformed => status == "2" && output == "0" && len == "0"
  where
    same : String -> Bool
    same reply = payload == "x" ++ reply && len == show (size reply) && positive output
observed _ _ _ = False

issue : String -> IO Bool
issue msg = do
  ignore (fPutStrLn stderr ("wasm-library: " ++ msg))
  pure False

send : File -> List Call -> IO Bool
send f [] = pure True
send f (c :: cs) = do
  Right () <- fPutStrLn f (fastConcat (show c.method :: " " :: c.payload))
    | Left err => issue (show err)
  send f cs

verify : File -> Protocol -> Nat -> List Call -> IO Bool
verify f mode i [] = do
  Right line <- fGetLine f | Left err => issue (show err)
  if null line then pure True else issue "unexpected extra result"
verify f mode i (c :: cs) = do
  Right line <- fGetLine f | Left err => issue (show err)
  True <- pure (observed mode c.expected (words line))
    | False => issue ("unexpected response to call " ++ show i ++ ", method " ++
                      show c.method ++ ": " ++ substr 0 120 line)
  verify f mode (S i) cs

checkTranscript : File -> Protocol -> List Call -> IO Bool
checkTranscript f Invoke calls = verify f Invoke 1 calls
checkTranscript f Lifecycle calls = do
  Right header <- fGetLine f | Left err => issue (show err)
  let "0" :: "1" :: "bigint" :: "0" :: "0" :: names = words header
    | _ => issue ("unexpected imports, section count, memory type or invalid handle: " ++ header)
  True <- pure (sort names == ["begin", "end", "input", "length", "memory", "output", "run"])
    | False => issue ("unexpected exports " ++ show names)
  verify f Lifecycle 1 calls

%default covering

record Driver where
  constructor Toolchain
  compiler, packages, fixture, tmp : String
  budget : Budget

target : List String
target = ["--target", "wasm64-unknown-unknown"]

execute : Driver -> List String -> IO (Either Outcome Step)
execute d args = invoke d.budget "wasm-library" d.tmp "/dev/null"
                  (d.tmp ++ "/out") (d.tmp ++ "/err") args

compile : Driver -> List String -> IO (Either Outcome Step)
compile d args = execute d (d.compiler :: target ++ args)

replayWith : Driver -> List String -> String -> IO (Either Outcome Step)
replayWith d srcArgs reqPath =
  compile d (srcArgs ++ ["--replay-request=" ++ reqPath, "-o", "library.wasm"])

-- Lifecycle checks save the canonical request and immediately verify a cold
-- replay with the exact source and package environment before executing Wasm.
build : Driver -> Protocol -> List String -> IO (Either Outcome Step)
build d Invoke args = compile d (args ++ ["-o", "library.wasm"])
build d Lifecycle args = do
  Right req <- compile d (args ++ ["--save-request=library.uir", "-o", "library.wasm"])
    | Left err => pure (Left err)
  if req.status /= 0 then pure (Right req) else do
    ignore (removeFile (d.tmp ++ "/library.wasm"))
    replayWith d args "library.uir"

libArgs : Driver -> String -> List String
libArgs d src = ["--prefix", d.packages, "--library", src]

library : Driver -> String -> List String -> Protocol -> List Call -> IO Bool
library d name extra mode calls = do
  Right wasm <- build d mode (libArgs d (d.fixture ++ "/" ++ name ++ ".idr") ++ extra)
    | Left e => issue (snd (report e))
  0 <- pure wasm.status | _ => issue !(diagnostic wasm)
  Right stream <- openFile (d.tmp ++ "/calls") WriteTruncate | Left e => issue (show e)
  sent <- send stream calls
  closeFile stream
  True <- pure sent | False => pure False
  let flags = case mode of
        Invoke => []
        Lifecycle => ["lifecycle"]
  Right result <- execute d (["node", d.fixture ++ "/check.mjs"] ++ flags)
    | Left e => issue (snd (report e))
  0 <- pure result.status | _ => issue !(text result.errors)
  Right answers <- openFile result.output Read | Left e => issue (show e)
  ok <- checkTranscript answers mode calls
  closeFile answers
  when ok $ putStrLn ("[PASS] " ++ name ++ " (" ++ show (length calls) ++ " calls)")
  pure ok

data ReplayMode = Cold | Warm

staleMsg : String
staleMsg = "request differs from the current checked translation"

fillBuf : Buffer -> Int -> List Bits8 -> IO ()
fillBuf _ _ [] = pure ()
fillBuf b i (x :: xs) = setBits8 b i x >> fillBuf b (i + 1) xs

writeBytes : String -> List Bits8 -> IO Bool
writeBytes path contents = do
  let n : Int = cast (length contents)
  Just b <- newBuffer n | Nothing => issue "cannot allocate envelope"
  fillBuf b 0 contents
  Right () <- writeBufferToFile path b n | Left _ => issue ("cannot write " ++ path)
  pure True

prepareOut : Driver -> ReplayMode -> Maybe (List Bits8) -> IO (Maybe String)
prepareOut d Cold _         = let out = d.tmp ++ "/library.wasm" in ignore (removeFile out) $> Just out
prepareOut d Warm (Just bs) = do
  let out = d.tmp ++ "/library.wasm"
  ok <- writeBytes out bs
  pure (if ok then Just out else Nothing)
prepareOut d Warm Nothing   = pure (Just (d.tmp ++ "/library.wasm"))

flipByte : Nat -> List Bits8 -> List Bits8
flipByte k bs = case splitAt k bs of
  (pre, b :: post) => pre ++ xor b 1 :: post
  _                => bs

rejectStandalone : Driver -> IO Bool
rejectStandalone d = do
  let out = d.tmp ++ "/standalone.wasm"
  ignore (removeFile out)
  Right res <- compile d ["library.uir", "-o", "standalone.wasm"] | Left e => issue (snd (report e))
  False <- exists out | True => issue "standalone saved input published output"
  msg <- text res.errors
  if res.status == 2 && isInfixOf "supply the Idris source and --replay-request" msg
    then pure True else issue ("expected standalone refusal: " ++ msg)

allM : (a -> IO Bool) -> List a -> IO Bool
allM _ [] = pure True
allM f (x :: xs) = do
  True <- f x | False => pure False
  allM f xs

rejectReplay : Driver -> ReplayMode -> List String -> List Bits8 -> String -> List Bits8 -> IO Bool
rejectReplay d mode srcArgs beforeWasm reqName contents = do
  Just out <- prepareOut d mode (Just beforeWasm) | Nothing => pure False
  True <- writeBytes (d.tmp ++ "/" ++ reqName) contents | False => pure False
  Right res <- replayWith d srcArgs reqName | Left e => issue (snd (report e))
  msg <- text res.errors
  if not (res.status > 0 && res.status < 128 && isInfixOf staleMsg msg)
    then issue ("expected clean rejection: " ++ msg)
    else case mode of
      Cold => map not (exists out)
      Warm => do
        True <- exists out | False => issue "warm invalid replay deleted existing module"
        (== beforeWasm) <$> bytes out

checkPositiveReplay : Driver -> ReplayMode -> List String -> String -> IO Bool
checkPositiveReplay d mode srcArgs reqName = do
  Just out <- prepareOut d mode Nothing | Nothing => pure False
  Right res <- replayWith d srcArgs reqName | Left e => issue (snd (report e))
  if res.status == 0 && !(exists out) then pure True
    else issue ("expected positive replay for " ++ reqName ++ ": " ++ !(diagnostic res))

checkSecondChunk : Driver -> IO Bool
checkSecondChunk d = do
  let bigSrc = d.tmp ++ "/BigChunk.idr"
      bigArgs = libArgs d bigSrc
      payload = fastConcat (replicate 66000 "a")
      source = unlines ["module BigChunk", "%default total", "export",
                        "big : Bool -> String", "big b = if b then \"" ++ payload ++ "\" else \"\""]
  Right () <- writeFile bigSrc source | Left err => issue (show err)
  Right saved <- compile d (bigArgs ++ ["--save-request=big.uir", "-o", "library.wasm"])
    | Left e => issue (snd (report e))
  0 <- pure saved.status | _ => issue !(diagnostic saved)
  bigImg <- bytes (d.tmp ++ "/big.uir")
  True <- pure (length bigImg > 65536) | False => issue "BigChunk request did not exceed 65536 bytes"
  bigWasm <- bytes (d.tmp ++ "/library.wasm")
  True <- checkPositiveReplay d Cold bigArgs "big.uir" | False => pure False
  let mutated = [ flipByte 65536 bigImg
                , flipByte (minus (length bigImg) 1) bigImg
                , take (minus (length bigImg) 1) bigImg
                , bigImg ++ [0] ]
  allM (\(m, bs) => rejectReplay d m bigArgs bigWasm "big-bad.uir" bs)
    [(m, bs) | m <- [Cold, Warm], bs <- mutated]

envelope : Driver -> List String -> IO Bool
envelope d admitArgs = do
  image <- bytes (d.tmp ++ "/library.uir")
  section <- bytes (d.tmp ++ "/section")
  True <- pure (isPrefixOf [73,68,82,67,1,0] section && isSuffixOf [12,1,12,0] section)
    | False => issue "unexpected IDRC header or reply"
  let start = length (takeWhile (not . isPrefixOf section) (tails image))
  True <- pure (start >= 6 && start < length image) | False => issue "misplaced contract"
  beforeWasm <- bytes (d.tmp ++ "/library.wasm")
  True <- rejectStandalone d | False => pure False
  let end = start + length section
      nestedArgs = libArgs d (d.fixture ++ "/Nested.idr")
      (before, _ :: after) = splitAt (minus end 4) image | _ => issue "missing reply"
      badCases = [ (admitArgs, drop end image)
                 , (admitArgs, take start image)
                 , (admitArgs, take (minus (length image) 1) image)
                 , (admitArgs, image ++ [0])
                 , (admitArgs, flipByte 8 image)
                 , (admitArgs, before ++ 3 :: after)
                 , (nestedArgs, image) ]
  True <- allM (\(m, (args, bs)) => rejectReplay d m args beforeWasm "bad.uir" bs)
            [(m, c) | m <- [Cold, Warm], c <- badCases]
    | False => pure False
  True <- allM (\m => checkPositiveReplay d m admitArgs "library.uir") [Cold, Warm]
    | False => pure False
  checkSecondChunk d

check : Driver -> IO Bool
check d = do
  True <- library d "Bytes" ["-p", "idris-array"] Invoke packed | False => pure False
  True <- library d "Nested" [] Invoke nested | False => pure False
  True <- library d "Integers" [] Invoke integers | False => pure False
  True <- library d "Admit" [] Lifecycle admissions | False => pure False
  envelope d (libArgs d (d.fixture ++ "/Admit.idr"))

export
run : List String -> IO Bool
run [compiler, packages] = do
  Just cwd <- currentDir | Nothing => issue "missing current directory"
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => issue "missing IDRIS_LLVM_TIMEOUT"
  (== 0) <$> scratch (\tmp => do
    let path = \s => if isPrefixOf "/" s then s else cwd ++ "/" ++ s
    ok <- check (Toolchain (path compiler) (path packages) (cwd ++ "/tests/wasm-library")
                 tmp (Limit timer 30))
    pure (if ok then 0 else 1))
run _ = issue "expected compiler and package prefix"
