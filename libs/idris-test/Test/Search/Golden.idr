-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Upstream `Test.Golden` integration for `Test.Search` property suites.
module Test.Search.Golden

import Control.ANSI
import Data.Bits
import Data.Either
import Data.List
import Data.Maybe
import Data.String
import Data.String.Extra
import System
import System.Clock
import System.File
import public Test.Golden
import Test.Search

public export
record SearchOptions where
  constructor MkSearchOptions
  goldenExe, codegen : Maybe String
  onlyNames, exceptNames : List String
  onlyFile, failureFile : Maybe String
  interactive, color, timing : Bool
  threads : Nat
  seed : Bits64
  replay : Maybe ReplayToken
  fuzzCases : Maybe Nat
  checkKills : Bool

public export defaultSearchOptions : Bool -> Bits64 -> SearchOptions
defaultSearchOptions col sd = MkSearchOptions Nothing Nothing [] [] Nothing Nothing False col False 1 sd Nothing Nothing False

public export searchUsage : String
searchUsage = unwords
  [ "Usage: runtests [golden-exe]", "[--timing]", "[--interactive]", "[--[no-]color, --[no-]colour]"
  , "[--cg CODEGEN]", "[--threads N]", "[--failure-file PATH]", "[--only-file PATH]"
  , "[--seed N]", "[--replay TOKEN]", "[--fuzz CASES]", "[--check-kills]", "[[--only|--except] [NAMES]]" ]

parseBits64 : String -> Maybe Bits64
parseBits64 s = map cast (parsePositive {a = Integer} s) <|> (if s == "0" then Just 0 else Nothing)

isFlag : String -> Bool; isFlag = isPrefixOf "--"

parseFlags : List String -> SearchOptions -> Maybe SearchOptions
parseFlags [] opts = Just opts
parseFlags ("--timing" :: xs) opts      = parseFlags xs ({ timing := True } opts)
parseFlags ("--interactive" :: xs) opts = parseFlags xs ({ interactive := True } opts)
parseFlags ("--color" :: xs) opts       = parseFlags xs ({ color := True } opts)
parseFlags ("--colour" :: xs) opts      = parseFlags xs ({ color := True } opts)
parseFlags ("--no-color" :: xs) opts    = parseFlags xs ({ color := False } opts)
parseFlags ("--no-colour" :: xs) opts   = parseFlags xs ({ color := False } opts)
parseFlags ("--check-kills" :: xs) opts = parseFlags xs ({ checkKills := True } opts)
parseFlags ("--cg" :: cg :: xs) opts    = parseFlags xs ({ codegen := Just cg } opts)
parseFlags ("--threads" :: n :: xs) opts = parsePositive {a = Nat} n >>= \pos => parseFlags xs ({ threads := pos } opts)
parseFlags ("--failure-file" :: p :: xs) opts = parseFlags xs ({ failureFile := Just p } opts)
parseFlags ("--only-file" :: p :: xs) opts    = parseFlags xs ({ onlyFile := Just p } opts)
parseFlags ("--seed" :: s :: xs) opts   = parseBits64 s >>= \sd => parseFlags xs ({ seed := sd } opts)
parseFlags ("--replay" :: tok :: xs) opts = parseFlags xs ({ replay := Just (MkReplayToken tok) } opts)
parseFlags ("--fuzz" :: n :: xs) opts   = parsePositive {a = Nat} n >>= \k => parseFlags xs ({ fuzzCases := Just k } opts)
parseFlags ("--only" :: p :: xs) opts   = if isFlag p then parseFlags (p :: xs) opts else parseFlags xs ({ onlyNames $= (words p ++) } opts)
parseFlags ("--except" :: p :: xs) opts = if isFlag p then parseFlags (p :: xs) opts else parseFlags xs ({ exceptNames $= (words p ++) } opts)
parseFlags [p] opts = if p == "--only" || p == "--except" then Just opts else Nothing
parseFlags (arg :: xs) opts = if isNothing opts.goldenExe && not (isFlag arg) then parseFlags xs ({ goldenExe := Just arg } opts) else Nothing

export
parseSearchOptions : List String -> IO (Maybe SearchOptions)
parseSearchOptions args = do
  noc <- getEnv "NO_COLOR"
  tty <- isTTY stdout
  envSeed <- getEnv "TEST_SEED"
  let col0 = isNothing noc && tty
      sd0  = fromMaybe 1 (envSeed >>= parseBits64)
  case parseFlags (drop 1 args) (defaultSearchOptions col0 sd0) of
    Nothing => pure Nothing
    Just opts => case opts.onlyFile of
      Nothing => pure (Just opts)
      Just fp => readFile fp >>= either (die . show) (\c => pure (Just ({ onlyNames $= (lines c ++) } opts)))

nameMatches : SearchOptions -> String -> Bool
nameMatches opts nm =
  (null opts.onlyNames || any (`isInfixOf` nm) opts.onlyNames) && all (not . (`isInfixOf` nm)) opts.exceptNames

maybeColor : Bool -> Color -> String -> String
maybeColor True c s = show (colored c s)
maybeColor False _ s = s

runOneProperty : SearchOptions -> NamedProperty -> IO (Either String String)
runOneProperty opts (MkNamedProperty nm p) = do
  start <- clockTime UTC
  let verdict = maybe (maybe (p.run nm opts.seed) (p.fuzz nm opts.seed) opts.fuzzCases) (p.replay nm) opts.replay
      killRes = if opts.checkKills then p.verifyKills nm else []
      survived = filter (not . isKilled) killRes
  end <- clockTime UTC
  let printLine : String -> String -> IO ()
      printLine status detail =
        let suf = (if null detail then "" else " (" ++ detail ++ ")")
               ++ (if opts.timing then "  [" ++ showTime 2 3 (timeDifference end start) ++ "]" else "")
        in putStrLn (nm ++ ": " ++ status ++ suf)
  case (verdict, survived) of
    (PropPassed info, []) => do
      let kn = if opts.checkKills then ", kills=" ++ show (length killRes) ++ "/" ++ show (length killRes) else ""
          dt = show p.kind ++ ": witness=" ++ show info.witnessCases ++ ", indep=" ++ show info.independentCases
               ++ (if null info.detail then "" else ", " ++ info.detail) ++ kn
      printLine (maybeColor opts.color BrightGreen "success") dt
      pure (Right nm)
    (PropFailed err, _) => printLine (maybeColor opts.color BrightRed "FAILURE") (show p.kind) >> putStrLn ("  " ++ show err) $> Left nm
    (PropPassed _, surv) => printLine (maybeColor opts.color BrightRed "FAILURE") "kill check failed" >> traverse_ (putStrLn . ("  " ++) . show) surv $> Left nm

export
runPropertiesWith : SearchOptions -> List NamedProperty -> IO Summary
runPropertiesWith opts props = do
  (fails, oks) <- partitionEithers <$> traverse (runOneProperty opts) (filter (\np => nameMatches opts np.name) props)
  pure (MkSummary oks fails)

export
runPropertiesArgs : List String -> List NamedProperty -> IO (Either String Summary)
runPropertiesArgs args props =
  parseSearchOptions args >>= maybe (pure (Left searchUsage)) (\opts => Right <$> runPropertiesWith opts props)

export
finishSummary : SearchOptions -> Summary -> IO ExitCode
finishSummary opts res = do
  let nsucc = length res.success; nfail = length res.failure; ntotal = nsucc + nfail
      failText = fastUnlines res.failure
  putStrLn (if ntotal == 0 then "No test was selected" else show nsucc ++ "/" ++ show ntotal ++ " tests successful")
  when (nfail > 0) (putStrLn "Failing tests:" >> putStr failText)
  whenJust opts.failureFile (\path => writeFile path failText >>= either (die . show) pure)
  pure (if nsucc > 0 && nfail == 0 then ExitSuccess else ExitFailure 1)

export
runProperties : List NamedProperty -> IO ()
runProperties props = do
  Just opts <- parseSearchOptions !getArgs | Nothing => putStrLn searchUsage >> exitFailure
  runPropertiesWith opts props >>= finishSummary opts >>= exitWith

export
runMixed : List TestPool -> List NamedProperty -> IO ()
runMixed pools props = do
  Just opts <- parseSearchOptions !getArgs | Nothing => putStrLn searchUsage >> exitFailure
  let gOptsMaybe = map (\exe =>
        let filt = if null opts.onlyNames && null opts.exceptNames then Nothing else Just (nameMatches opts)
        in MkOptions exe opts.codegen filt opts.interactive opts.color opts.timing opts.threads opts.failureFile) opts.goldenExe
  goldenSummary <- case (pools, gOptsMaybe) of
    ([], _)        => pure initSummary
    (_, Nothing)   => putStrLn "Golden test pools configured but no executable path given." >> putStrLn searchUsage >> exitFailure
    (ps, Just g0)  => do
      gOpts <- maybe ((\cg => { codegen := cg } g0) <$> findCG) (const (pure g0)) g0.codegen
      concat <$> traverse (poolRunner gOpts) ps
  propSummary <- runPropertiesWith opts props
  finishSummary opts (goldenSummary <+> propSummary) >>= exitWith
