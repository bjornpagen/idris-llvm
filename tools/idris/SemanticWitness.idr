-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified pure-Idris A/B/C semantic witness suite.
||| Replaces `tests/packet-boundary/{spec.py,oracle.py}`,
||| `RuntimeTest.runPacketBoundary`, and `CheckerTest.{testLayoutReplay,testErasedIndexAndNullHandle}`
||| with one checked client exercising both `--checked` and release builds and
||| verifying Stage-2 and Stage-3 compilers against identical semantic contracts.
module SemanticWitness

import Contracts.Check
import Contracts.Process
import Data.Buffer
import Data.Either
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import System
import System.Directory
import System.Escape
import System.File
import System.File.Buffer

%default covering

-- ---------------------------------------------------------------------------
-- 1. Independent pure-Idris shortlex Packet byte specification (replaces spec.py)
-- ---------------------------------------------------------------------------

binaryWords : Nat -> List String
binaryWords Z = [""]
binaryWords (S k) =
  let tails = binaryWords k
  in map ("0" ++) tails ++ map ("1" ++) tails

repeatStr : Nat -> String -> String
repeatStr n s = fastConcat (replicate n s)

specKeys : List String
specKeys =
  concatMap binaryWords [0, 1, 2, 3, 4, 5]
  ++ [repeatStr 3 "10", repeatStr 4 "01" ++ "0", repeatStr 8 "10" ++ "1", repeatStr 32 "10"]

flipBits : String -> String
flipBits = pack . map (\c => if c == '0' then '1' else '0') . unpack

swapFirstTwo : String -> String
swapFirstTwo s = case unpack s of
  (a :: b :: rest) => pack (b :: a :: rest)
  xs => pack xs

specRow : String -> String -> String
specRow key word =
  let cs = unpack word
      first = case cs of (a :: _) => singleton a; [] => "-"
      second = case cs of (_ :: b :: _) => singleton b; _ => "-"
      splitView = case cs of
        (a :: rest) => singleton a ++ ":" ++ pack rest
        [] => "E"
      copy = flipBits word
      nested = "/" ++ joinBy "/" [word, copy, word, word]
  in joinBy "|" [key, show (length cs), first, second, splitView, word, copy, word, word, word, nested] ++ "\n"

mutationsOf : String -> List String
mutationsOf xs = [reverse xs, swapFirstTwo xs, flipBits xs]

firstDiffByte : String -> String -> Maybe Nat
firstDiffByte want got = go 0 (unpack want) (unpack got)
  where
    go : Nat -> List Char -> List Char -> Maybe Nat
    go _ [] [] = Nothing
    go i (a :: as) (b :: bs) = if a == b then go (S i) as bs else Just i
    go i _ _ = Just i

compareText : String -> String -> String -> Either String ()
compareText label want got =
  if want == got then Right ()
  else case firstDiffByte want got of
    Nothing => Right ()
    Just i => Left (label ++ " mismatch at char " ++ show i
                    ++ " expected " ++ show (substr i 40 want)
                    ++ ", got " ++ show (substr i 40 got))

checkSpec : String -> String -> Either String (List String)
checkSpec actual probes = do
  let expected = fastConcat (map (\k => specRow k k) specKeys)
      wantProbes = fastConcat (concatMap (\k => map (specRow k) (mutationsOf k)) specKeys)
  compareText "package trace" expected actual
  compareText "wrong-view behavior" wantProbes probes
  let probeLines = lines probes
      diffInfo : Int -> String -> Either String String
      diffInfo off name =
        let pick : Int -> List String -> List String
            pick _ [] = []
            pick idx (l :: ls) =
              if mod idx 3 == off then (l ++ "\n") :: pick (idx + 1) ls else pick (idx + 1) ls
            gotRows = pick 0 probeLines
            bad = mapMaybe (\(k, g) => if specRow k k /= g then Just k else Nothing) (zip specKeys gotRows)
        in case bad of
          (firstBad :: _) => Right (name ++ " differs on " ++ show (length bad) ++ " rows, first '" ++ firstBad ++ "'")
          [] => Left ("mutation " ++ name ++ " failed to differ from original trace")
  rRev <- diffInfo 0 "reverse"
  rSwp <- diffInfo 1 "swap"
  rInv <- diffInfo 2 "invert"
  let totalPos = sum (map length specKeys)
      header = "original " ++ show (length specKeys) ++ " rows, "
               ++ show totalPos ++ " positions, " ++ show (stringByteLength expected) ++ " bytes"
  Right [header, rRev, rSwp, rInv]

-- ---------------------------------------------------------------------------
-- 2. Pure-Idris UIR + LLVM cost & symbol oracle (replaces oracle.py)
-- ---------------------------------------------------------------------------

record UirFn where
  constructor MkUirFn
  name     : String
  calls    : List String
  allocs   : Nat
  guards   : Nat
  switches : Nat

record UirSummary where
  constructor MkUirSummary
  totalCalls    : Nat
  totalAllocs   : Nat
  totalGuards   : Nat
  totalSwitches : Nat

record LlvmFn where
  constructor MkLlvmFn
  name    : String
  calls   : List String
  phis    : Nat
  allocas : Nat

record LlvmSummary where
  constructor MkLlvmSummary
  totalCalls   : Nat
  totalPhis    : Nat
  totalAllocas : Nat

stripPrefixMaybe : String -> String -> Maybe String
stripPrefixMaybe pfx s =
  if isPrefixOf pfx s then Just (substr (length pfx) (length s) s) else Nothing

containsToken : String -> String -> Bool
containsToken tok line = elem tok (words line)

parseUirFunctions : String -> Either String (List (String, UirFn))
parseUirFunctions txt = do
  (revFns, cur, names) <- foldlM step ([], Nothing, SM.empty) (lines txt)
  case cur of
    Just _ => Left "incomplete UIR function definition"
    Nothing =>
      if null revFns then Left "missing UIR definitions"
      else Right $ map (\(fid, fn) =>
        (fid, { calls := map (\t => fromMaybe t (SM.lookup t names)) fn.calls } fn)) (reverse revFns)
  where
    step : (List (String, UirFn), Maybe (String, UirFn), SortedMap String String) ->
           String -> Either String (List (String, UirFn), Maybe (String, UirFn), SortedMap String String)
    step (acc, cur, names) line =
      case words line of
        ("fn" :: fid :: rawName :: "->" :: _) =>
          if isJust (SM.lookup fid names) then Left ("duplicate UIR definition " ++ fid)
          else let nm = fromMaybe rawName (stripPrefixMaybe "@" rawName)
               in Right (acc, Just (fid, MkUirFn nm [] 0 0 0), SM.insert fid nm names)
        _ => if line == "}" then
               case cur of
                 Just pair => Right (pair :: acc, Nothing, names)
                 Nothing => Right (acc, Nothing, names)
             else case cur of
               Nothing => Right (acc, Nothing, names)
               Just (fid, fn) =>
                 case words (trim line) of
                   (lhs :: "=" :: op :: ops) =>
                     if isPrefixOf "v" lhs then
                       let fn1 = case op of
                             "call"      => case ops of (t :: _) => { calls $= (t ::) } fn; _ => fn
                             "tail_call" => case ops of (t :: _) => { calls $= (t ::) } fn; _ => fn
                             "con"       => { allocs $= S } fn
                             "guard"     => { guards $= S } fn
                             "switch"    => { switches $= S } fn
                             _           => fn
                       in Right (acc, Just (fid, fn1), names)
                     else Right (acc, Just (fid, fn), names)
                   _ => Right (acc, Just (fid, fn), names)

summarizeUir : List (String, UirFn) -> UirSummary
summarizeUir = foldl add (MkUirSummary 0 0 0 0) . map snd
  where
    add : UirSummary -> UirFn -> UirSummary
    add s f = MkUirSummary (s.totalCalls + length f.calls) (s.totalAllocs + f.allocs)
                           (s.totalGuards + f.guards) (s.totalSwitches + f.switches)

extractAtSymbol : String -> Maybe String
extractAtSymbol s =
  let (_, rest) = break (== '@') s
  in case unpack rest of
    ('@' :: '"' :: cs) =>
      let (sym, tail) = break (== '"') cs
      in case tail of
        ('"' :: _) => if null sym then Nothing else Just (pack sym)
        _ => Nothing
    ('@' :: cs) =>
      let (sym, _) = break (\c => c == '(' || c == ' ' || c == '\t' || c == ',') cs
      in if null sym then Nothing else Just (pack sym)
    _ => Nothing

parseLlvmFunctions : String -> Either String (List LlvmFn)
parseLlvmFunctions txt = do
  (revFns, cur, seen) <- foldlM step ([], Nothing, SS.empty) (lines txt)
  case cur of
    Just _ => Left "incomplete LLVM function definition"
    Nothing => if null revFns then Left "missing LLVM definitions" else Right (reverse revFns)
  where
    step : (List LlvmFn, Maybe LlvmFn, SortedSet String) -> String ->
           Either String (List LlvmFn, Maybe LlvmFn, SortedSet String)
    step (acc, cur, seen) line =
      if isPrefixOf "define " line then
        case extractAtSymbol line of
          Nothing => Right (acc, cur, seen)
          Just nm =>
            if SS.contains nm seen then Left ("duplicate LLVM definition " ++ nm)
            else Right (acc, Just (MkLlvmFn nm [] 0 0), SS.insert nm seen)
      else if isPrefixOf "}" line then
        case cur of
          Just fn => Right (fn :: acc, Nothing, seen)
          Nothing => Right (acc, Nothing, seen)
      else case cur of
        Nothing => Right (acc, Nothing, seen)
        Just fn =>
          let fn1 = if containsToken "call" line then
                      case extractAtSymbol line of
                        Just callee => { calls $= (callee ::) } fn
                        Nothing => fn
                    else fn
              fn2 = if containsToken "phi" line then { phis $= S } fn1 else fn1
              fn3 = if containsToken "alloca" line then { allocas $= S } fn2 else fn2
          in Right (acc, Just fn3, seen)

summarizeLlvm : List LlvmFn -> LlvmSummary
summarizeLlvm = foldl add (MkLlvmSummary 0 0 0)
  where
    add : LlvmSummary -> LlvmFn -> LlvmSummary
    add s f = MkLlvmSummary (s.totalCalls + length f.calls) (s.totalPhis + f.phis) (s.totalAllocas + f.allocas)

data Retention = Kept | Elided

requireCall : Retention -> String -> String -> String -> String -> Either String ()
requireCall retention label uirTxt llvmTxt needle = do
  uFns <- parseUirFunctions uirTxt
  lFns <- parseLlvmFunctions llvmTxt
  let hit = any (isInfixOf needle)
      found = any (\(_, f) => hit f.calls) uFns || any (\f => hit f.calls) lFns
  case retention of
    Kept => unless found $ Left (label ++ ": expected surviving call matching '" ++ needle ++ "'")
    Elided => when found $ Left (label ++ ": expected elision of '" ++ needle ++ "'")

checkDistinctSymbols : String -> String -> String -> Either String ()
checkDistinctSymbols llvmTxt sa sb = do
  lFns <- parseLlvmFunctions llvmTxt
  let ha = filter (isInfixOf sa) (map (.name) lFns)
      hb = filter (isInfixOf sb) (map (.name) lFns)
      overlap = filter (\x => elem x hb) ha
  unless (not (null ha) && not (null hb) && null overlap) $
    Left ("symbols for '" ++ sa ++ "' and '" ++ sb ++ "' are missing or collapsed")

checkCostRelation : String -> String -> String -> String -> String -> String -> Either String ()
checkCostRelation bUir bLlvm pUir pLlvm rUir rLlvm = do
  bu <- summarizeUir <$> parseUirFunctions bUir
  bl <- summarizeLlvm <$> parseLlvmFunctions bLlvm
  pu <- summarizeUir <$> parseUirFunctions pUir
  pl <- summarizeLlvm <$> parseLlvmFunctions pLlvm
  ru <- summarizeUir <$> parseUirFunctions rUir
  rl <- summarizeLlvm <$> parseLlvmFunctions rLlvm
  unless (pu.totalAllocs <= bu.totalAllocs
          && pu.totalGuards <= bu.totalGuards
          && pu.totalSwitches <= bu.totalSwitches
          && pl.totalAllocas <= bl.totalAllocas
          && pl.totalPhis <= bl.totalPhis) $
    Left ("PacketRoundTrip exceeded ListBaseline cost: packet allocs=" ++ show pu.totalAllocs
          ++ " baseline allocs=" ++ show bu.totalAllocs)
  unless (ru.totalAllocs > bu.totalAllocs || rl.totalCalls > bl.totalCalls || ru.totalCalls > bu.totalCalls) $
    Left "RealCopy was not strictly costlier than ListBaseline"
  Right ()

-- ---------------------------------------------------------------------------
-- 3. Private-equation cold/warm/rollback/repair + .uirm replay check
-- ---------------------------------------------------------------------------

writeStr : String -> String -> IO ()
writeStr path content = do
  Right () <- writeFile path content | Left err => die (path ++ ": " ++ show err)
  pure ()

replaceOnce : String -> String -> String -> Maybe String
replaceOnce old new input = go [] (unpack old) (unpack input)
  where
    match : List Char -> List Char -> Maybe (List Char)
    match [] rest = Just rest
    match (_ :: _) [] = Nothing
    match (a :: as) (b :: bs) = if a == b then match as bs else Nothing
    go : List Char -> List Char -> List Char -> Maybe String
    go _ _ [] = Nothing
    go acc pat rest@(c :: cs) = case match pat rest of
      Just after => Just (pack (reverse acc) ++ new ++ pack after)
      Nothing => go (c :: acc) pat cs

failMsg : String -> IO Bool
failMsg msg = ignore (fPutStrLn stderr ("semantic-witness: FAIL: " ++ msg)) $> False

runStep : Budget -> String -> String -> String -> List String -> IO (Either String Step)
runStep budget label cwd tmp args = do
  Right r <- invoke budget label cwd "/dev/null" (tmp ++ "/step.out") (tmp ++ "/step.err") args
    | Left e => pure (Left (snd (report e)))
  pure (Right r)

mustOk : Budget -> String -> String -> String -> List String -> IO Bool
mustOk budget label cwd tmp args = do
  Right r <- runStep budget label cwd tmp args | Left e => failMsg (label ++ ": " ++ e)
  if r.status == 0 then pure True else failMsg (label ++ " exit " ++ show r.status ++ "\n" ++ !(diagnostic r))

runExpect : Budget -> String -> String -> String -> List String -> IO (Either String String)
runExpect budget label cwd logPrefix args = do
  Right r <- invoke budget label cwd "/dev/null" (logPrefix ++ ".out") (logPrefix ++ ".err") args
    | Left e => pure (Left (snd (report e)))
  if r.status == 0 && !(text r.errors) == ""
    then Right <$> text r.output
    else pure (Left (label ++ ": " ++ !(diagnostic r)))

toolchainFlags : String -> IO (List String)
toolchainFlags runtimeDir = do
  mLlvm <- getEnv "IDRIS_LLVM_LLVM_BIN"
  mGmp <- getEnv "IDRIS_LLVM_GMP"
  pure (["--runtime-dir=" ++ runtimeDir]
        ++ maybe [] (\b => ["--llvm-bin=" ++ b]) mLlvm
        ++ maybe [] (\g => ["--gmp=" ++ g]) mGmp)

mkDirs : String -> IO ()
mkDirs p = do
  (_, 0) <- System.run (escapeCmd ["mkdir", "-p", p]) | (out, _) => die ("mkdir -p " ++ p ++ ": " ++ out)
  pure ()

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

refuseReplay : Budget -> String -> String -> String -> List Int -> String -> List String -> IO Bool
refuseReplay budget label cwd tmp okCodes needle args = do
  Right r <- runStep budget label cwd tmp args | Left e => failMsg (label ++ ": " ++ e)
  msg <- diagnostic r
  if elem r.status okCodes && (null needle || isInfixOf needle msg)
    then pure True
    else failMsg (label ++ ": expected exit " ++ show okCodes ++ " matching " ++ show needle
                  ++ ", got " ++ show r.status ++ "\n" ++ msg)

refuseUnchanged : Budget -> String -> String -> String -> String -> String -> String ->
                  List Int -> String -> List String -> IO Bool
refuseUnchanged budget mode label cwd tmp before target okCodes needle args = do
  ok <- refuseReplay budget label cwd tmp okCodes needle args
  unch <- assertSame mode before target
  unless unch (ignore (failMsg (label ++ ": output modified on refusal")))
  pure (ok && unch)

staleRequestMsg : String
staleRequestMsg = "request differs from the current checked translation"

checkPrivateEquationReplay : Budget -> String -> List String -> String -> Bool -> String -> String -> IO Bool
checkPrivateEquationReplay budget compiler tcFlags stdlib isChecked tmp dir = do
  let modeFlags = if isChecked then ["--checked"] else []
      base = tmp ++ "/priv"
      pfx = base ++ "/pfx"
      privMain = base ++ "/PrivCheck.idr"
      savedReq = base ++ "/saved.uirm"
      origExe = base ++ "/prog"
      before = base ++ "/before"
      freshExe = base ++ "/replay/prog"
      repairedExe = base ++ "/prog.repaired"
      install : String -> List String -> IO Bool
      install lbl args = mustOk budget lbl tmp tmp ([compiler, "--prefix", pfx, "--package-path", stdlib] ++ tcFlags ++ args)
      writeSeqWith : String -> String -> String -> IO ()
      writeSeqWith dest tagVal offVal = do
        seqSrc <- text (dir ++ "/A/src/Sequence.idr")
        let s1 = fromMaybe seqSrc (replaceOnce "privateTag = 17" ("privateTag = " ++ tagVal) seqSrc)
            s2 = fromMaybe s1 (replaceOnce "secretOffset = 3" ("secretOffset = " ++ offVal) s1)
        writeStr dest s2
      replayArgs : String -> List String
      replayArgs tgt =
        [compiler, "--prefix", pfx, "--package-path", stdlib, "-p", "packet-family", "-p", "packet-consumer"]
        ++ tcFlags ++ modeFlags ++ ["--tool-processes=1", "--replay-request=" ++ savedReq, "-o", tgt, privMain]
      runMainWith : String -> String -> List String -> IO (Either String String)
      runMainWith lbl exe extra = do
        True <- mustOk budget lbl tmp tmp
          ([compiler, "--prefix", pfx, "--package-path", stdlib, "-p", "packet-family", "-p", "packet-consumer"]
           ++ tcFlags ++ modeFlags ++ extra ++ ["--tool-processes=1", "-o", exe, privMain])
          | False => pure (Left (lbl ++ " compile failed"))
        runExpect budget (lbl ++ ".run") tmp exe [exe]
  mkDirs (base ++ "/A/src")
  mkDirs (base ++ "/warm")
  mkDirs (base ++ "/cold")
  ignore (System.run (escapeCmd ["cp", "-R", dir ++ "/A/packet-family.ipkg", base ++ "/A/"]))
  ignore (System.run (escapeCmd ["cp", "-R", dir ++ "/B", base ++ "/B"]))
  writeStr privMain "module PrivCheck\nimport Observe\nmain : IO ()\nmain = printLn observedTag\n"
  writeSeqWith (base ++ "/A/src/Sequence.idr") "17" "3"
  True <- install "priv.cold.A" ["--install-pkg", base ++ "/A/packet-family.ipkg"] | False => pure False
  True <- install "priv.cold.B" ["--install-pkg", base ++ "/B/packet-consumer.ipkg"] | False => pure False
  Right out1 <- runMainWith "priv.cold" origExe ["--save-request=" ++ savedReq]
    | Left e => failMsg ("private cold build: " ++ e)
  True <- pure (out1 == "20\n") | False => failMsg ("private cold output: " ++ out1)
  Right () <- copyFile origExe before | Left err => failMsg ("private backup failed: " ++ show err)
  -- The basename is embedded in the executable's diagnostics. Only its
  -- directory may change when replaying the same translation.
  mkDirs (base ++ "/replay")
  let renamed = base ++ "/replay/renamed"
  True <- refuseReplay budget "priv.renamed" tmp tmp [1] staleRequestMsg (replayArgs renamed)
    | False => pure False
  False <- exists renamed | True => failMsg "renamed replay wrote an executable"
  False <- exists freshExe | True => failMsg "private replay destination unexpectedly existed"
  Right outReplay <- runMainWith "priv.replay" freshExe ["--replay-request=" ++ savedReq]
    | Left e => failMsg ("private replay failed: " ++ e)
  True <- exists freshExe | False => failMsg "private replay did not write fresh executable"
  True <- pure (outReplay == "20\n") | False => failMsg ("private replay output mismatch: " ++ outReplay)
  -- Mixed A2/B1: mutate private equation in A and reinstall only A (may fail before replay).
  writeSeqWith (base ++ "/A/src/Sequence.idr") "29" "9"
  True <- install "priv.mut.A" ["--install-pkg", base ++ "/A/packet-family.ipkg"] | False => pure False
  mixedOks <- for ["warm", "cold"] $ \mode => do
    let tgt = base ++ "/" ++ mode ++ "/prog"
    seedOut mode before tgt
    refuseUnchanged budget mode ("priv.mixed." ++ mode) tmp tmp before tgt [1, 3] "" (replayArgs tgt)
  True <- pure (all id mixedOks) | False => pure False
  -- Coherent A2/B2: replay old A1/B1 request against unchanged client source -> rc 1, mismatch, unchanged/absent output.
  True <- install "priv.repair.B" ["--install-pkg", base ++ "/B/packet-consumer.ipkg"] | False => pure False
  cohOks <- for ["warm", "cold"] $ \mode => do
    let tgt = base ++ "/" ++ mode ++ "/prog"
    seedOut mode before tgt
    refuseUnchanged budget mode ("priv.coherent-stale." ++ mode) tmp tmp before tgt [1] staleRequestMsg (replayArgs tgt)
  True <- pure (all id cohOks) | False => pure False
  -- Positive repaired build (coherent A2/B2) to a fresh destination.
  False <- exists repairedExe | True => failMsg "private repaired destination unexpectedly existed"
  Right out2 <- runMainWith "priv.repaired" repairedExe []
    | Left e => failMsg ("private repaired build: " ++ e)
  True <- exists repairedExe | False => failMsg "private repaired build did not write fresh executable"
  True <- pure (out2 == "38\n") | False => failMsg ("private repaired output: " ++ out2)
  pure True

-- Absorbed from 0d951885 CheckerTest.testLayoutReplay (all controls preserved, no --no-opt).
checkLayoutReplay : Budget -> String -> String -> List String -> String -> String -> Bool -> String -> IO Bool
checkLayoutReplay budget compiler packages tcFlags stdlib version isChecked tmp = do
  let modeFlags = if isChecked then ["--checked"] else []
      lay = tmp ++ "/layout"
      installPkg : String -> List String -> IO Bool
      installPkg pfx args = mustOk budget "layout.install" lay lay ([compiler, "--prefix", pfx, "--package-path", stdlib] ++ tcFlags ++ args)
      mustLayout : String -> List String -> IO Bool
      mustLayout lbl args = mustOk budget lbl lay lay (compiler :: args)
  mkDirs (lay ++ "/warm")
  mkDirs (lay ++ "/cold")
  installOks <- for ["old", "new"] $ \rev => do
    let a = lay ++ "/" ++ rev
        b = lay ++ "/" ++ rev ++ "-b"
        (field, val, pat) = if rev == "new" then ("Bool -> ", "False ", "_ ") else ("", "", "")
    mkDirs a
    mkDirs b
    writeStr (a ++ "/Sequence.idr") $ unlines
      [ "module Sequence", "%default total", "public export", "data Packet : Type -> Nat -> Type where"
      , "  Empty : Packet a Z", "  Cons : {0 k : Nat} -> a -> " ++ field ++ "Packet a k -> Packet a (S k)"
      , "export", "sample : Bool -> Packet Bool 1", "sample x = Cons x " ++ val ++ "Empty" ]
    writeStr (a ++ "/a.ipkg") "package family\nversion = 0.1.0\ndepends = base\nmodules = Sequence\n"
    okA <- installPkg a ["--install-pkg", a ++ "/a.ipkg"]
    writeStr (b ++ "/Observe.idr") $ unlines
      [ "module Observe", "import public Sequence", "%default total", "export"
      , "first : Packet a (S n) -> a", "first (Cons x " ++ pat ++ "_) = x" ]
    writeStr (b ++ "/b.ipkg") "package consumer\nversion = 0.1.0\ndepends = base, family\nmodules = Observe\n"
    okB <- installPkg b ["--package-path", a ++ "/" ++ version, "--install-pkg", b ++ "/b.ipkg"]
    pure (okA && okB)
  True <- pure (all id installOks) | False => pure False
  let layoutArgs : String -> String -> String -> List String
      layoutArgs p1 p2 tgt =
        ["--prefix", lay ++ "/" ++ p1, "--package-path", stdlib, "--package-path", lay ++ "/" ++ p2 ++ "-b/" ++ version,
         "-p", "family", "-p", "consumer"] ++ tcFlags ++ modeFlags
        ++ ["--tool-processes=1", "--save-request=" ++ tgt ++ "." ++ p1 ++ ".uir", "-o", tgt, lay ++ "/Main.idr"]
      replayArgs : String -> String -> String -> String -> String -> List String -> List String
      replayArgs pref cons req src tgt extra =
        ["--prefix", lay ++ "/" ++ pref, "--package-path", stdlib, "--package-path", lay ++ "/" ++ cons ++ "-b/" ++ version]
        ++ extra ++ tcFlags ++ modeFlags ++ ["--tool-processes=1", "--replay-request=" ++ req, "-o", tgt, src]
      runTrue : String -> String -> IO Bool
      runTrue lbl exe = do
        Right out <- runExpect (Limit budget.timer 10) lbl lay (lay ++ "/actual") [exe]
          | Left e => failMsg e
        if out == "True\n" then pure True else failMsg (lbl ++ ": expected True, got " ++ show out)
  let writeMain : Bool -> IO ()
      writeMain = \value => writeStr (lay ++ "/Main.idr")
        ("module Main\nimport Observe\nmain : IO ()\nmain = printLn (first (sample " ++ show value ++ "))\n")
  writeMain True
  let warmTgt = lay ++ "/warm/program"
      before = lay ++ "/before"
      saved = warmTgt ++ ".old.uir"
  True <- mustLayout "layout.save.old" (layoutArgs "old" "old" warmTgt) | False => pure False
  True <- runTrue "layout.init" warmTgt | False => pure False
  Right () <- copyFile warmTgt before | Left err => failMsg ("layout backup failed: " ++ show err)
  standaloneOk <- refuseReplay budget "layout.standalone" lay lay [2] "supply the Idris source and --replay-request"
    ([compiler] ++ tcFlags ++ modeFlags ++ ["--tool-processes=1", "-o", lay ++ "/cold/standalone", saved])
  noStandalone <- not <$> exists (lay ++ "/cold/standalone")
  mutateSet saved (lay ++ "/saved") 8
  -- Stream-boundary >64 KiB request control (byte 65536).
  let bigSrc = lay ++ "/Big.idr"
      bigOut = lay ++ "/big.out"
      bigUir = lay ++ "/big.uir"
      bigStr = fastConcat (replicate 660 (pack (replicate 100 'a')))
  writeStr bigSrc ("module Big\nmain : IO ()\nmain = putStrLn \"" ++ bigStr ++ "\"\n")
  True <- mustLayout "layout.big.save"
    (["--prefix", packages] ++ tcFlags ++ modeFlags ++ ["--tool-processes=1", "--save-request=" ++ bigUir, "-o", bigOut, bigSrc])
    | False => pure False
  mutateSet bigUir (lay ++ "/big") 65536
  modeOks <- for ["warm", "cold"] $ \mode => do
    let tgt = lay ++ "/" ++ mode ++ "/program"
        bigTgt = lay ++ "/" ++ mode ++ "/big.out"
    seedOut mode before tgt
    when (mode == "cold") $ do
      False <- exists tgt | True => die "layout cold destination unexpectedly existed"
      pure ()
    True <- mustLayout ("layout.replay.ok." ++ mode) (replayArgs "old" "old" saved (lay ++ "/Main.idr") tgt ["-p", "family", "-p", "consumer"])
      | False => pure False
    r1 <- runTrue ("layout.replay.run." ++ mode) tgt
    when (mode == "cold") (ignore (removeFile tgt))
    let rej : String -> List Int -> String -> String -> String -> String -> String -> List String -> IO Bool
        rej lbl codes reason p1 p2 req src extra =
          refuseUnchanged budget mode (lbl ++ "." ++ mode) lay lay before tgt codes reason
            (compiler :: replayArgs p1 p2 req src tgt extra)
    -- Mixed A2/B1 (may fail before replay with stale-interface rc 3).
    c1 <- rej "layout.mixed" [3] "stale interface Observe" "new" "old" saved (lay ++ "/Main.idr") ["-p", "family", "-p", "consumer"]
    -- Coherent A2/B2 replaying old A1/B1 request against unchanged client source -> rc 1 + mismatch.
    c2 <- rej "layout.coherent-stale" [1] staleRequestMsg "new" "new" saved (lay ++ "/Main.idr") ["-p", "family", "-p", "consumer"]
    -- Option controls.
    c3 <- rej "layout.missing-pkg" [3] "" "old" "old" saved (lay ++ "/Main.idr") ["-p", "family"]
    c4 <- rej "layout.extra-rewrite" [1, 3] "" "old" "old" saved (lay ++ "/Main.idr") ["-p", "family", "-p", "consumer", "--rewrite-rule", "Observe.first"]
    -- Change the equation while keeping its origin and module identical.
    writeMain False
    c5 <- rej "layout.other-src" [1] staleRequestMsg "old" "old" saved (lay ++ "/Main.idr") ["-p", "family", "-p", "consumer"]
    writeMain True
    muts <- for ["trunc", "suffix", "flip"] $ \bad =>
      rej ("layout.mut." ++ bad) [1] staleRequestMsg "old" "old" (lay ++ "/saved." ++ bad ++ ".uir") (lay ++ "/Main.idr") ["-p", "family", "-p", "consumer"]
    -- Stream-boundary >64 KiB positive replay (fresh destination in cold) + mutations.
    seedOut mode bigOut bigTgt
    when (mode == "cold") $ do
      False <- exists bigTgt | True => die "layout cold big destination unexpectedly existed"
      pure ()
    True <- mustLayout ("layout.big.replay." ++ mode)
      (["--prefix", packages] ++ tcFlags ++ modeFlags ++ ["--tool-processes=1", "--replay-request=" ++ bigUir, "-o", bigTgt, bigSrc])
      | False => pure False
    when (mode == "cold") (ignore (removeFile bigTgt))
    bigMuts <- for ["flip", "trunc", "suffix"] $ \bad =>
      refuseUnchanged budget mode ("layout.big." ++ bad ++ "." ++ mode) lay lay bigOut bigTgt [1] staleRequestMsg
        ([compiler, "--prefix", packages] ++ tcFlags ++ modeFlags
         ++ ["--tool-processes=1", "--replay-request=" ++ lay ++ "/big." ++ bad ++ ".uir", "-o", bigTgt, bigSrc])
    -- Save-request on mixed A2/B1 must fail without writing .new.uir or modifying tgt.
    layBad <- refuseReplay budget ("layout.save.mixed." ++ mode) lay lay [3] "stale interface Observe" (compiler :: layoutArgs "new" "old" tgt)
    noNewUir <- not <$> exists (tgt ++ ".new.uir")
    layUnch <- assertSame mode before tgt
    True <- mustLayout ("layout.save.new." ++ mode) (layoutArgs "new" "new" tgt) | False => pure False
    r2 <- runTrue ("layout.new.run." ++ mode) tgt
    pure (all id (r1 :: c1 :: c2 :: c3 :: c4 :: c5 :: layBad :: noNewUir :: layUnch :: r2 :: (muts ++ bigMuts)))
  pure (standaloneOk && noStandalone && all id modeOks)

-- Absorbed from 0d951885 CheckerTest.testErasedIndexAndNullHandle WITHOUT --no-opt.
checkErasedIndexAndNullHandle : Budget -> String -> String -> List String -> Bool -> String -> String -> IO Bool
checkErasedIndexAndNullHandle budget compiler packages tcFlags isChecked tmp dir = do
  let modeFlags = if isChecked then ["--checked"] else []
      erasedDir = tmp ++ "/erased"
  mkDirs erasedDir
  seqTxt <- text (dir ++ "/A/src/Sequence.idr")
  let Just s1 = replaceOnce "module Sequence" "module Main" seqTxt | Nothing => failMsg "erased: missing module Sequence"
      Just s2 = replaceOnce "{0 k : Nat} -> a -> Packet a k" "a -> {0 k : Nat} -> Packet a k" s1
        | Nothing => failMsg "erased: missing Packet field order"
  writeStr (erasedDir ++ "/Main.idr") (s2 ++ "\nmain : IO ()\nmain = putStrLn (pack (forget (remember (unpack !getLine))))\n")
  Right r <- runStep budget "erased.index" erasedDir erasedDir
    ([compiler, "--prefix", packages] ++ tcFlags ++ modeFlags
     ++ ["--dump-uir", "--emit=request", "-o", erasedDir ++ "/index.uir", erasedDir ++ "/Main.idr"])
    | Left e => failMsg ("erased.index: " ++ e)
  True <- pure (r.status == 0) | False => failMsg ("erased.index exit " ++ show r.status ++ "\n" ++ !(diagnostic r))
  graph <- text r.output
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
    | False => failMsg ("erased: expected sum=1 con=1, got " ++ show sumCount ++ "/" ++ show conCount)
  writeStr (erasedDir ++ "/NullHandle.idr") "module NullHandle\nimport System.File\nmain : IO ()\nmain = ignore (readFile \"none\")\n"
  Right rn <- runStep budget "erased.null-handle" erasedDir erasedDir
    ([compiler, "--prefix", packages] ++ tcFlags ++ modeFlags
     ++ ["--emit=request", "-o", erasedDir ++ "/null.uir", erasedDir ++ "/NullHandle.idr"])
    | Left e => failMsg ("erased.null-handle: " ++ e)
  True <- pure (rn.status == 0) | False => failMsg ("erased.null-handle exit " ++ show rn.status ++ "\n" ++ !(diagnostic rn))
  pure True

-- ---------------------------------------------------------------------------
-- 4. Main driver: runs all 10 semantic checks against one compiler binary
-- ---------------------------------------------------------------------------

findSingleDirName : String -> (String -> Bool) -> IO (Maybe String)
findSingleDirName dir pred = do
  Right entries <- listDir dir | Left _ => pure Nothing
  pure $ case filter pred entries of
    [x] => Just x
    _   => Nothing

runWitness : (compiler, packages, runtimeDir, dir : String) -> (isChecked : Bool) -> (printExact : Bool) -> IO Bool
runWitness compiler packages runtimeDir dir isChecked printExact = do
  timer <- fromMaybe "timeout" <$> getEnv "IDRIS_LLVM_TIMEOUT"
  tcFlags <- toolchainFlags runtimeDir
  let budget = Limit timer 90
  Just version <- findSingleDirName packages (isPrefixOf "idris2-")
    | Nothing => failMsg ("expected one idris2-* dir in " ++ packages)
  let stdlib = packages ++ "/" ++ version
  let failStep : String -> IO Int
      failStep msg = failMsg msg $> 1
  rc <- scratch $ \tmp => do
    ignore (System.run (escapeCmd ["cp", "-R", dir ++ "/A", dir ++ "/B", dir ++ "/C", dir ++ "/invalid", tmp]))
    let modeFlags = if isChecked then ["--checked"] else []
        common = ["-p", "packet-family", "-p", "packet-consumer"] ++ modeFlags
        link = common ++ ["--tool-processes=1", "-o"]
        compile : List String -> IO (Either String Step)
        compile args = runStep budget "idris-llvm" tmp tmp
          ([compiler, "--prefix", tmp ++ "/pre", "--package-path", stdlib] ++ tcFlags ++ args)
        mustCompile : String -> List String -> IO Bool
        mustCompile lbl args = mustOk budget lbl tmp tmp
          ([compiler, "--prefix", tmp ++ "/pre", "--package-path", stdlib] ++ tcFlags ++ args)
    True <- mustCompile "A/packet-family" ["--install-pkg", tmp ++ "/A/packet-family.ipkg"] | False => pure 1
    True <- mustCompile "B/packet-consumer" ["--install-pkg", tmp ++ "/B/packet-consumer.ipkg"] | False => pure 1
    let result = "[True, False, True]\n"
        projWant = unlines (map show [the Int 0, 1, 2, 42, -9])
        controls = [ ("Restore", "[True, False]\n")
                   , ("ListBaseline", result), ("PacketRoundTrip", result), ("RealCopy", "[False, False, True]\n")
                   , ("SameShapeWrongBody", "[]\n[False, True]\n"), ("ErasedFalsePremise", "42\n")
                   , ("LinearDrop", "linear-use:1\n"), ("UnicodeDistinct", "11\n21\n")
                   , ("Projection", projWant), ("DelayedErased", "42\n")
                   , ("SharedOperandTwoUses", unlines (replicate 4 "[True, False]")) ]
        mains = ["Main", "Mutations"] ++ map fst controls
    oks <- for mains $ \m => do
      let bin = tmp ++ "/" ++ m
      True <- mustCompile m (link ++ [bin, tmp ++ "/C/src/" ++ m ++ ".idr"]) | False => pure False
      Right got <- runExpect budget m tmp bin [bin] | Left e => failMsg e
      case lookup m controls of
        Nothing => pure True
        Just want =>
          if got == want then pure True else failMsg (m ++ ": unexpected output " ++ show got)
    True <- pure (all id oks) | False => pure 1
    -- UnicodeWorkers executables at both --cgu=1 and --cgu=8; single-CGU --emit=llvm once.
    uwOks <- for [1, 8] $ \cgu => do
      let bin = tmp ++ "/UnicodeWorkers.cgu" ++ show cgu
      True <- mustCompile ("UnicodeWorkers.cgu" ++ show cgu) (common ++ ["--cgu=" ++ show cgu, "--tool-processes=1", "-o", bin, tmp ++ "/C/src/UnicodeWorkers.idr"]) | False => pure False
      Right got <- runExpect budget "UnicodeWorkers.run" tmp bin [bin] | Left e => failMsg e
      if got == "left:λ:11\nright:π:21\n" then pure True else failMsg ("UnicodeWorkers output: " ++ show got)
    True <- pure (all id uwOks) | False => pure 1
    let uwLl = tmp ++ "/UnicodeWorkers.ll"
    True <- mustCompile "UnicodeWorkers.ll" (common ++ ["--emit=llvm", "-o", uwLl, tmp ++ "/C/src/UnicodeWorkers.idr"]) | False => pure 1
    uwLlTxt <- text uwLl
    True <- either failMsg (\() => pure True) (checkDistinctSymbols uwLlTxt "xceb1" "xceb2") | False => pure 1
    -- Strict discard crash (prints "before-crash\n" before division by zero)
    let crashBin = tmp ++ "/prog"
    True <- mustCompile "CrashingDiscardedArg" (link ++ [crashBin, tmp ++ "/C/src/CrashingDiscardedArg.idr"]) | False => pure 1
    Right crash <- runStep budget "CrashingDiscardedArg" tmp tmp [crashBin] | Left e => failStep e
    Nothing <- checkCase (tmp ++ "/C/crash") crash | Just msg => failStep ("CrashingDiscardedArg: " ++ msg)
    -- Strict discard exit (prints "first-exit\n" before exit 9)
    let exitBin = tmp ++ "/StrictDiscardExit"
    True <- mustCompile "StrictDiscardExit" (link ++ [exitBin, tmp ++ "/C/src/StrictDiscardExit.idr"]) | False => pure 1
    Right exr <- runStep budget "StrictDiscardExit" tmp tmp [exitBin] | Left e => failStep e
    exOut <- text exr.output
    True <- pure (exr.status == 9 && exOut == "first-exit\n")
      | False => failStep ("StrictDiscardExit: status=" ++ show exr.status ++ " out=" ++ show exOut)
    -- Spec validation (replaces spec.py)
    Right specLines <- pure (checkSpec !(text (tmp ++ "/Main.out")) !(text (tmp ++ "/Mutations.out")))
      | Left err => failStep err
    -- Pre-opt --dump-uir + post-opt --emit=uir / --emit=llvm (no --no-opt!)
    let emits = ("UnicodeDistinct", "llvm", "UnicodeDistinct.ll") ::
                concatMap (\m => [(m, "uir", m ++ ".uir"), (m, "llvm", m ++ ".ll")])
                  ["ListBaseline", "PacketRoundTrip", "Main", "RealCopy"]
    emitOks <- for emits $ \(src, kind, out) =>
      mustCompile out (common ++ ["--emit=" ++ kind, "-o", tmp ++ "/" ++ out, tmp ++ "/C/src/" ++ src ++ ".idr"])
    True <- pure (all id emitOks) | False => pure 1
    Right preDump <- compile (common ++ ["--dump-uir", "--emit=request", "-o", tmp ++ "/pre.uirm", tmp ++ "/C/src/PacketRoundTrip.idr"])
      | Left e => failStep e
    True <- pure (preDump.status == 0) | False => failStep ("pre-opt dump-uir failed: " ++ !(diagnostic preDump))
    Right _ <- pure (parseUirFunctions !(text preDump.output))
      | Left err => failStep ("pre-opt dump-uir invalid UIR: " ++ err)
    bUir <- text (tmp ++ "/ListBaseline.uir")
    bLl  <- text (tmp ++ "/ListBaseline.ll")
    pUir <- text (tmp ++ "/PacketRoundTrip.uir")
    pLl  <- text (tmp ++ "/PacketRoundTrip.ll")
    mUir <- text (tmp ++ "/Main.uir")
    mLl  <- text (tmp ++ "/Main.ll")
    rUir <- text (tmp ++ "/RealCopy.uir")
    rLl  <- text (tmp ++ "/RealCopy.ll")
    uLl  <- text (tmp ++ "/UnicodeDistinct.ll")
    let checks =
          [ checkCostRelation bUir bLl pUir pLl rUir rLl
          , requireCall Kept "RealCopy" rUir rLl "realCopy"
          , requireCall Elided "Main" mUir mLl "forget"
          , requireCall Elided "PacketRoundTrip" pUir pLl "forget"
          , checkDistinctSymbols uLl "xceb1" "xceb2" ]
    for_ (lefts checks) (ignore . failMsg)
    True <- pure (null (lefts checks)) | False => pure 1
    -- Private equation cold/warm/rollback/repaired + .uirm replay
    True <- checkPrivateEquationReplay budget compiler tcFlags stdlib isChecked tmp dir | False => pure 1
    -- Indexed layout replay (mixed A2/B1, coherent A2/B2, options, changed source, >64 KiB stream boundary)
    True <- checkLayoutReplay budget compiler packages tcFlags stdlib version isChecked tmp | False => pure 1
    -- Erased middle index field order (no --no-opt) & null handle wire spelling
    True <- checkErasedIndexAndNullHandle budget compiler packages tcFlags isChecked tmp dir | False => pure 1
    -- Single-defect negative controls (every control requires an intended refusal)
    let constraint = "Can't solve constraint between"
        negatives = [ ("BadSnapshot", RefElaboration, constraint)
                    , ("AmbiguousPrivateElim", RefType, "ambiguous sequence realizations")
                    , ("WrongTarget", RefType, "has tag 1, required 0")
                    , ("LinearDoubleUse", RefElaboration, "There are 2 uses of linear name x")
                    , ("LinearDroppedUse", RefElaboration, "There are 0 uses of linear name x")
                    , ("ErasedRuntimeUse", RefElaboration, "x is not accessible in this context")
                    , ("DelayedLinearTwice", RefElaboration, "There are 2 uses of linear name x") ]
    badOks <- for negatives $ \(bad, kind, reason) => do
      let dst = tmp ++ "/" ++ bad
      Right br <- compile (link ++ [dst, tmp ++ "/invalid/" ++ bad ++ ".idr"]) | Left e => failMsg e
      False <- exists dst | True => failMsg (bad ++ " emitted an executable")
      case refusal kind reason br.status !(diagnostic br) of
        Passed _ => pure True
        other => failMsg (bad ++ ": " ++ snd (report other))
    True <- pure (all id badOks) | False => pure 1
    when printExact $ do
      traverse_ putStrLn specLines
      putStr !(text (tmp ++ "/Restore.out"))
      putStrLn constraint
    pure 0
  pure (rc == 0)

verifyStages : (stage2, s2Prefix, stage3, s3Prefix, runtimeDir, dir : String) -> IO Bool
verifyStages s2 p2 s3 p3 rt dir = do
  ok2c <- runWitness s2 p2 rt dir True False
  ok2r <- runWitness s2 p2 rt dir False False
  ok3c <- runWitness s3 p3 rt dir True False
  ok3r <- runWitness s3 p3 rt dir False False
  let ok = ok2c && ok2r && ok3c && ok3r
  when ok (putStrLn "semantic-witness: stage2 & stage3 passed (checked + release)")
  pure ok

export
run : List String -> IO Bool
run ("--checked" :: compiler :: packages :: runtimeDir :: dir :: []) =
  runWitness compiler packages runtimeDir dir True True
run (compiler :: packages :: runtimeDir :: dir :: []) =
  runWitness compiler packages runtimeDir dir False True
run ["--stages", s2, p2, s3, p3, rt, dir] =
  verifyStages s2 p2 s3 p3 rt dir
run _ = failMsg "usage: semantic-witness [--checked] COMPILER PREFIX RUNTIME DIR | --stages S2 P2 S3 P3 RUNTIME DIR"

main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  True <- run args | False => exitFailure
  pure ()
