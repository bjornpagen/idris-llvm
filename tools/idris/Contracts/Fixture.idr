-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contracts.Fixture

import Contracts.Check
import Contracts.Process
import Data.Buffer
import Data.List1
import Data.Maybe
import Data.String
import Language.JSON
import Manifest
import System
import System.Directory
import System.File.Buffer

%default covering

public export
record Tools where
  constructor Programs
  compiler : String
  packageRoot : String
  flags : List String
  timer : String
  timeout : Maybe Nat

-- A fixture's package build runs in its own copy so TTCs never enter the
-- source tree and two invocations cannot overwrite the other's library.
libraries : Budget -> Tools -> String -> String -> IO (Either Outcome (List String))
libraries budget tools dir tmp = do
  let src = if isSuffixOf "/exclusive" dir then dir ++ "/../library" else dir ++ "/library"
  True <- directory src | False => pure (Right [])
  let lib = tmp ++ "/library"
  Right copy <- command budget "library copy" tmp ["cp", "-R", src, lib]
    | Left err => pure (Left err)
  if copy.status /= 0 then pure (Left (Failed !(diagnostic copy))) else do
    Right names <- listDir lib | Left err => pure (Left (Failed (show err)))
    Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
    prelude <- packageInfo (root ++ "/.toolchain/idris2/src/libs/prelude/prelude.ipkg")
    let Just (JString version) = lookup "version" prelude | _ => die "missing prelude version"
    install lib ("/idris2-" ++ version) (filter (isSuffixOf ".ipkg") (sort names))
  where
    packageFlags : JSON -> Maybe (List String)
    packageFlags info = do
      JString name <- lookup "name" info | _ => Nothing
      JArray deps <- lookup "depends" info | _ => Nothing
      packages <- for deps $ \entry => case entry of
        JObject [(pkg, _)] => Just pkg
        _ => Nothing
      let extra = filter (\p => not (elem p ["base", "prelude", name])) packages
      pure (concatMap (\p => ["-p", p]) (name :: extra))

    install : String -> String -> List String -> IO (Either Outcome (List String))
    install lib version [] = pure (Right [])
    install lib version (file :: fs) = do
      let pfx = tmp ++ "/lib_pfx"
          label = "library install " ++ file
      Right res <- invoke budget label lib "/dev/null" (tmp ++ "/out") (tmp ++ "/err")
                     ([tools.compiler, "--install-pkg", file, "--prefix", pfx, "--package-path", tools.packageRoot ++ version])
        | Left e => pure (Left e)
      0 <- pure res.status
        | _ => pure (Left (Failed (label ++ " failed: " ++ substr 0 180 !(text res.errors))))
      Just flags <- packageFlags <$> packageInfo (lib ++ "/" ++ file)
        | Nothing => pure (Left (Failed ("invalid package metadata for " ++ file)))
      Right more <- install lib version fs | Left e => pure (Left e)
      pure (Right (["--package-path", pfx ++ version] ++ flags ++ more))

writeBytes : String -> List Bits8 -> IO (Either String ())
writeBytes path [] = do
  Right () <- writeFile path "" | Left err => pure (Left (path ++ ": " ++ show err))
  pure (Right ())
writeBytes path bs = do
  let n = cast (length bs)
  Just buf <- newBuffer n | Nothing => pure (Left ("cannot allocate stdin buffer for " ++ path))
  let fill : Int -> List Bits8 -> IO ()
      fill _ [] = pure ()
      fill i (b :: rest) = do setBits8 buf i b; fill (i + 1) rest
  fill 0 bs
  Right () <- writeBufferToFile path buf n
    | Left (err, _) => pure (Left (path ++ ": " ++ show err))
  pure (Right ())

runCases : Tools -> Budget -> String -> List CaseSpec -> IO Outcome
runCases tools budget tmp [] = pure (Passed "")
runCases tools budget tmp (spec :: cases) = do
  let label = "case " ++ spec.name
  Right input <- case spec.input of
    Just rawBytes => do
      let p = tmp ++ "/stdin"
      Right () <- writeBytes p rawBytes | Left err => pure (Left (Failed (label ++ ": " ++ err)))
      pure (Right p)
    Nothing => pure (Right (fromMaybe "/dev/null" spec.inputFile))
    | Left e => pure e
  -- A relational oracle gets the actual compiler, flags and private executable.
  -- Its exit, output and deadline obey exactly the ordinary case contract.
  let args = case spec.verify of
        Just oracle => ["sh", oracle, tools.compiler] ++ tools.flags
        Nothing => [tmp ++ "/prog"]
  Right res <- invoke budget label tmp input (tmp ++ "/out") (tmp ++ "/err") args
    | Left e => pure e
  Nothing <- checkSpec spec res | Just msg => pure (Failed (label ++ ": " ++ msg))
  runCases tools budget tmp cases

-- Exit 3 without a declared refusal stays visible in the summary.
complete : Tools -> Budget -> String -> Expectation -> Step -> IO Outcome
complete tools budget tmp (Refuse kind place msg) res = do
  False <- exists (tmp ++ "/prog") | True => pure (Failed "refusal emitted unexpected executable prog")
  said <- diagnostic res
  Passed _ <- pure (refusal kind msg res.status said) | wrong => pure wrong
  pure (maybe (Passed "") (`located` said) place)
complete tools budget tmp expected res = do
  0 <- pure res.status
    | 3 => pure (Unsupported (substr 0 600 !(diagnostic res)))
    | code => pure (Failed ("compiler exit " ++ show code ++ ": " ++ substr 0 600 !(diagnostic res)))
  case expected of
    Run cases => runCases tools budget tmp cases
    CompileOnly => pure (Compiled "not run, as its compile-only mark says")
    _ => pure (Unrun "compiled only, and no expected result says what a run must do")

execute : Tools -> Budget -> String -> String -> String -> IO Outcome
execute tools budget dir tmp main = do
  Right () <- createDir tmp | Left err => pure (Failed (show err))
  Right expected <- discover dir main | Left msg => pure (Failed msg)
  packages <- words <$> optional (dir ++ "/packages")
  Right libraries <- libraries budget tools dir tmp | Left e => pure e
  let args = [tools.compiler, "--tool-processes=1", main, "-o", tmp ++ "/prog"] ++ tools.flags ++
             concatMap (\p => ["-p", p]) packages ++ libraries
  Right compiled <- command budget "compiler" tmp args | Left e => pure e
  complete tools budget tmp expected compiled

-- A generated variant is required to compile. Track the variant by index
-- so manifest values remain arguments and never become paths.
variants : Tools -> Budget -> String -> String -> Nat -> List String -> IO Outcome
variants tools budget dir tmp i [] = pure (Passed "")
variants tools budget dir tmp i (value :: rest) = do
  let main = tmp ++ "/Main.idr"
      tag = value ++ ": "
  Right step <- invoke budget (tag ++ "preparation") dir "/dev/null" main (tmp ++ "/err")
                ["sh", "prepare", value]
    | Left err => pure err
  0 <- pure step.status
    | _ => pure (Failed (tag ++ "preparation failed: " ++ substr 0 200 !(text step.errors)))
  False <- null . trim <$> text main | True => pure (Failed (tag ++ "preparation failed: empty source"))
  result <- execute tools budget dir (tmp ++ "/" ++ show i) main
  case result of
    Passed _ => variants tools budget dir tmp (S i) rest
    TimedOut msg => pure (TimedOut (tag ++ msg))
    Unsupported msg => pure (Unsupported (tag ++ msg))
    Unrun msg => pure (Unrun (tag ++ msg))
    other => pure (Failed (tag ++ snd (report other)))

-- A script answers on standard output, which is held against its expected
-- file here and nowhere else. Status 77 says this machine cannot run it.
export
script : Tools -> String -> String -> IO Outcome
script tools dir tmp = do
  let budget = Limit tools.timer (fromMaybe 180 tools.timeout)
  Right res <- command budget "script" tmp ["sh", dir ++ "/run"] | Left e => pure e
  let answer = tmp ++ "/answer"
  Right () <- writeFile answer !(text res.output) | Left err => pure (Failed (show err))
  case res.status of
    0 => do Right same <- command budget "diff" tmp ["diff", dir ++ "/expected", answer] | Left e => pure e
            if same.status == 0 then pure (Passed "") else Failed <$> diagnostic same
    77 => pure (Unsupported !(text res.output))
    code => do
      said <- lines <$> diagnostic res
      pure (Failed ("exit " ++ show code ++ ": " ++ unwords (drop (length said `minus` 12) said)))

export
fixture : Tools -> String -> String -> IO Outcome
fixture runner dir tmp = do
  let tools = if !(exists (dir ++ "/no-prelude")) then { flags $= ("--no-prelude" ::) } runner else runner
  own <- optional (dir ++ "/limits")
  let Just (S n) = if null own then Just 30 else parsePositive {a=Nat} (trim own)
    | _ => pure (Failed "limits requires positive seconds")
  let budget = Limit tools.timer (fromMaybe (S n) tools.timeout)
  let manifest = dir ++ "/variants"
  True <- exists manifest
    | False => do True <- exists (dir ++ "/Main.idr.in")
                    | False => execute tools budget dir (tmp ++ "/case") (dir ++ "/Main.idr")
                  pure (Failed "missing variants manifest")
  values <- words <$> text manifest
  False <- pure (null values || nub values /= values)
    | True => pure (Failed "expected distinct variants")
  Passed _ <- variants tools budget dir tmp 0 values | other => pure other
  pure (Passed ("variants: " ++ joinBy ", " values))
