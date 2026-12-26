-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Upstream `Test.Golden` integration for `Test.Search` property suites.
|||
||| Extends `Test.Golden`'s standard CLI conventions (`--only`, `--except`,
||| `--timing`, `--threads`, `--failure-file`, `--only-file`, `--[no-]color`)
||| with `--seed N`, `--replay TOKEN`, `--fuzz CASES`, and `--check-kills`,
||| allowing a project's `tests/Main.idr` to run standalone property suites
||| (`runProperties`) or unified golden + property suites (`runMixed`) under one
||| CLI, merged `Test.Golden.Summary`, and exit code.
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

------------------------------------------------------------------------------
-- Extended CLI Options (Preserving Every Test.Golden Convention)
------------------------------------------------------------------------------

public export
record SearchOptions where
  constructor MkSearchOptions
  goldenExe   : Maybe String
  codegen     : Maybe String
  onlyNames   : List String
  exceptNames : List String
  onlyFile    : Maybe String
  failureFile : Maybe String
  interactive : Bool
  color       : Bool
  timing      : Bool
  threads     : Nat
  seed        : Bits64
  replay      : Maybe ReplayToken
  fuzzCases   : Maybe Nat
  checkKills  : Bool

public export
defaultSearchOptions : Bool -> Bits64 -> SearchOptions
defaultSearchOptions col sd =
  MkSearchOptions Nothing Nothing [] [] Nothing Nothing False col False 1 sd Nothing Nothing False

public export
searchUsage : String
searchUsage = unwords
  [ "Usage: runtests [golden-exe]"
  , "[--timing]"
  , "[--interactive]"
  , "[--[no-]color, --[no-]colour]"
  , "[--cg CODEGEN]"
  , "[--threads N]"
  , "[--failure-file PATH]"
  , "[--only-file PATH]"
  , "[--seed N]"
  , "[--replay TOKEN]"
  , "[--fuzz CASES]"
  , "[--check-kills]"
  , "[[--only|--except] [NAMES]]"
  ]

parseBits64 : String -> Maybe Bits64
parseBits64 s = map cast (parsePositive {a = Integer} s) <|> (if s == "0" then Just 0 else Nothing)

isFlag : String -> Bool
isFlag str = "--" `isPrefixOf` str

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
parseFlags ("--threads" :: n :: xs) opts = do
  pos <- parsePositive {a = Nat} n
  parseFlags xs ({ threads := pos } opts)
parseFlags ("--failure-file" :: p :: xs) opts = parseFlags xs ({ failureFile := Just p } opts)
parseFlags ("--only-file" :: p :: xs) opts    = parseFlags xs ({ onlyFile := Just p } opts)
parseFlags ("--seed" :: s :: xs) opts = do
  sd <- parseBits64 s
  parseFlags xs ({ seed := sd } opts)
parseFlags ("--replay" :: tok :: xs) opts =
  parseFlags xs ({ replay := Just (MkReplayToken tok) } opts)
parseFlags ("--fuzz" :: n :: xs) opts = do
  k <- parsePositive {a = Nat} n
  parseFlags xs ({ fuzzCases := Just k } opts)
parseFlags ("--only" :: p :: xs) opts =
  if isFlag p
    then parseFlags (p :: xs) opts
    else parseFlags xs ({ onlyNames $= (words p ++) } opts)
parseFlags ("--except" :: p :: xs) opts =
  if isFlag p
    then parseFlags (p :: xs) opts
    else parseFlags xs ({ exceptNames $= (words p ++) } opts)
parseFlags [p] opts = if p == "--only" || p == "--except" then Just opts else Nothing
parseFlags (arg :: xs) opts =
  if isNothing opts.goldenExe && not (isFlag arg)
    then parseFlags xs ({ goldenExe := Just arg } opts)
    else Nothing

||| Parse CLI arguments (typically `getArgs` including argv[0]), consulting
||| `NO_COLOR` and `TEST_SEED` environment variables for defaults.
export
parseSearchOptions : List String -> IO (Maybe SearchOptions)
parseSearchOptions args = do
  noc <- getEnv "NO_COLOR"
  tty <- isTTY stdout
  envSeed <- getEnv "TEST_SEED"
  let col0 = isNothing noc && tty
      sd0  = fromMaybe 1 (envSeed >>= parseBits64)
      rest = case args of
               []       => []
               (_ :: r) => r
  case parseFlags rest (defaultSearchOptions col0 sd0) of
    Nothing => pure Nothing
    Just opts => case opts.onlyFile of
      Nothing => pure (Just opts)
      Just fp => do
        Right content <- readFile fp
          | Left err => die (show err)
        pure (Just ({ onlyNames $= (lines content ++) } opts))

nameMatches : SearchOptions -> String -> Bool
nameMatches opts nm =
  let onlyOk   = null opts.onlyNames || any (`isInfixOf` nm) opts.onlyNames
      exceptOk = all (not . (`isInfixOf` nm)) opts.exceptNames
  in onlyOk && exceptOk

toGoldenOptions : SearchOptions -> Maybe Test.Golden.Options
toGoldenOptions opts = case opts.goldenExe of
  Nothing => Nothing
  Just exe =>
    let filt = if null opts.onlyNames && null opts.exceptNames
                 then Nothing
                 else Just (nameMatches opts)
    in Just (MkOptions exe opts.codegen filt opts.interactive opts.color opts.timing opts.threads opts.failureFile)

------------------------------------------------------------------------------
-- Running Property Suites and Mixed Golden + Property Suites
------------------------------------------------------------------------------

maybeColor : Bool -> Color -> String -> String
maybeColor True  c s = show (colored c s)
maybeColor False _ s = s

printStatusLine : SearchOptions -> Clock Duration -> String -> String -> String -> IO ()
printStatusLine opts dur name status detail =
  let suffix = if null detail then "" else " (" ++ detail ++ ")"
  in if opts.timing
       then putStrLn (name ++ ": " ++ status ++ suffix ++ "  [" ++ showTime 2 3 dur ++ "]")
       else putStrLn (name ++ ": " ++ status ++ suffix)

runOneProperty : SearchOptions -> NamedProperty -> IO (Either String String)
runOneProperty opts (MkNamedProperty nm p) = do
  start <- clockTime UTC
  let verdict = case opts.replay of
        Just tok => p.replay nm tok
        Nothing  => case opts.fuzzCases of
          Just k  => p.fuzz nm opts.seed k
          Nothing => p.run nm opts.seed
  let killRes = if opts.checkKills then p.verifyKills nm else []
      survived = filter (not . isKilled) killRes
  end <- clockTime UTC
  let dur = timeDifference end start
  case (verdict, survived) of
    (PropPassed info, []) => do
      let killNote = if opts.checkKills then ", kills=" ++ show (length killRes) ++ "/" ++ show (length killRes) else ""
          detail = show p.kind ++ ": witness=" ++ show info.witnessCases
                   ++ ", indep=" ++ show info.independentCases
                   ++ (if null info.detail then "" else ", " ++ info.detail) ++ killNote
      printStatusLine opts dur nm (maybeColor opts.color BrightGreen "success") detail
      pure (Right nm)
    (PropFailed err, _) => do
      printStatusLine opts dur nm (maybeColor opts.color BrightRed "FAILURE") (show p.kind)
      putStrLn ("  " ++ show err)
      pure (Left nm)
    (PropPassed _, surv) => do
      printStatusLine opts dur nm (maybeColor opts.color BrightRed "FAILURE") "kill check failed"
      traverse_ (\k => putStrLn ("  " ++ show k)) surv
      pure (Left nm)

||| Run a list of `NamedProperty` suites under parsed `SearchOptions`, returning
||| an upstream `Test.Golden.Summary` for seamless composition.
export
runPropertiesWith : SearchOptions -> List NamedProperty -> IO Summary
runPropertiesWith opts props = do
  let selected = filter (\np => nameMatches opts np.name) props
  results <- traverse (runOneProperty opts) selected
  let (fails, oks) = partitionEithers results
  pure (MkSummary oks fails)

||| Run a list of `NamedProperty` suites from an explicit argument list (without
||| calling `exitSuccess`/`exitFailure`), ideal for programmatic harness tests.
export
runPropertiesArgs : List String -> List NamedProperty -> IO (Either String Summary)
runPropertiesArgs args props = do
  Just opts <- parseSearchOptions args
    | Nothing => pure (Left searchUsage)
  summary <- runPropertiesWith opts props
  pure (Right summary)

||| Print the totals. A run that checked nothing has shown nothing, so a
||| misspelled name fails like a broken property does.
export
finishSummary : SearchOptions -> Summary -> IO ExitCode
finishSummary opts res = do
  let nsucc  = length res.success
      nfail  = length res.failure
      ntotal = nsucc + nfail
  putStrLn (if ntotal == 0 then "No test was selected" else show nsucc ++ "/" ++ show ntotal ++ " tests successful")
  let failText = fastUnlines res.failure
  when (nfail > 0) $ do
    putStrLn "Failing tests:"
    putStr failText
  whenJust opts.failureFile $ \path => do
    Right _ <- writeFile path failText
      | Left err => die (show err)
    pure ()
  pure (if nsucc > 0 && nfail == 0 then ExitSuccess else ExitFailure 1)

||| Standalone CLI entrypoint for property suites (`Test.Search` + Golden flags).
export
runProperties : List NamedProperty -> IO ()
runProperties props = do
  args <- getArgs
  Just opts <- parseSearchOptions args
    | Nothing => do putStrLn searchUsage; exitFailure
  runPropertiesWith opts props >>= finishSummary opts >>= exitWith

||| Unified CLI entrypoint running BOTH upstream `Test.Golden.TestPool` suites
||| AND `Test.Search` property suites under one CLI, summary, and exit code.
export
runMixed : List TestPool -> List NamedProperty -> IO ()
runMixed pools props = do
  args <- getArgs
  Just opts <- parseSearchOptions args
    | Nothing => do putStrLn searchUsage; exitFailure
  goldenSummary <- case (pools, toGoldenOptions opts) of
    ([], _) => pure initSummary
    (_, Nothing) => do
      putStrLn "Golden test pools configured but no executable path given."
      putStrLn searchUsage
      exitFailure
    (ps, Just gOpts0) => do
      gOpts <- case gOpts0.codegen of
        Nothing => pure ({ codegen := !findCG } gOpts0)
        Just _  => pure gOpts0
      concat <$> traverse (poolRunner gOpts) ps
  propSummary <- runPropertiesWith opts props
  finishSummary opts (goldenSummary <+> propSummary) >>= exitWith
