-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contracts.Check

import Contracts.Process
import Data.List1
import Data.Maybe
import Data.String
import System
import System.Directory
import System.File

%default total

public export
data RefusalKind
  = RefForeign | RefRawPointer | RefFinalizer | RefEscapeHatch | RefPolymorphism
  | RefPrimitive | RefElaboration | RefDependentField | RefLibrary | RefThreads
  | RefProcess | RefSignal | RefCycle | RefPragma | RefProgram | RefDeprecated
  | RefType | RefHook | RefUnsupported | RefUniqueness | RefWasm

public export
Show RefusalKind where
  show RefForeign        = "foreign"
  show RefRawPointer     = "raw pointer"
  show RefFinalizer      = "finalizer"
  show RefEscapeHatch    = "escape hatch"
  show RefPolymorphism   = "polymorphism"
  show RefPrimitive      = "primitive"
  show RefElaboration    = "elaboration"
  show RefDependentField = "dependent field"
  show RefLibrary        = "library"
  show RefThreads        = "threads"
  show RefProcess        = "process"
  show RefSignal         = "signal"
  show RefCycle          = "cycle"
  show RefPragma         = "pragma"
  show RefProgram        = "program"
  show RefDeprecated     = "deprecated"
  show RefType           = "type"
  show RefHook           = "hook"
  show RefUnsupported    = "unsupported"
  show RefUniqueness     = "uniqueness"
  show RefWasm           = "wasm"

parseRefusalKind : String -> Maybe RefusalKind
parseRefusalKind s = lookup (toLower (trim (fst (break (== ':') s))))
  [ ("foreign", RefForeign), ("raw pointer", RefRawPointer), ("finalizer", RefFinalizer)
  , ("escape hatch", RefEscapeHatch), ("polymorphism", RefPolymorphism)
  , ("primitive", RefPrimitive), ("elaboration", RefElaboration)
  , ("dependent field", RefDependentField), ("library", RefLibrary), ("threads", RefThreads)
  , ("process", RefProcess), ("signal", RefSignal), ("cycle", RefCycle), ("pragma", RefPragma)
  , ("program", RefProgram), ("deprecated", RefDeprecated), ("type", RefType)
  , ("hook", RefHook), ("unsupported", RefUnsupported), ("uniqueness", RefUniqueness)
  , ("wasm", RefWasm) ]

public export
data Expectation = Refuse RefusalKind String | Manual | CompileOnly | Run (List (String, String))

-- Only leading comments describe the contract. Reject unknown directive typos
-- (e.g. `-- mesage:`) and unknown refusal kinds instead of silently ignoring them.
expectation : List String -> Either String (Maybe (RefusalKind, String))
expectation comments = go comments Nothing ""
  where
    knownKeys : List String
    knownKeys = ["expect", "message"]

    looksLikeDirective : String -> Bool
    looksLikeDirective k =
      not (null k) && all (\c => isAlpha c || c == '-' || c == '_') (unpack k)
        && any (\m => isPrefixOf (pack (take 3 (unpack m))) k) knownKeys

    go : List String -> Maybe RefusalKind -> String -> Either String (Maybe (RefusalKind, String))
    go [] Nothing _ = Right Nothing
    go [] (Just k) msg = Right (Just (k, msg))
    go (line :: rest) mk msg =
      if not (isPrefixOf "--" line) then go rest mk msg
      else let body = trim (pack (drop 2 (unpack line)))
               (rawK, rawV) = break (== ':') body
               key = trim rawK
           in if null rawV then go rest mk msg
              else let val = trim (pack (drop 1 (unpack rawV)))
                   in case key of
                        "expect" =>
                          let kindStr = trim (fst (break (== ',') val))
                          in case parseRefusalKind kindStr of
                               Nothing => Left ("unknown refusal kind: " ++ show kindStr)
                               Just k  => go rest (Just k) msg
                        "message" => go rest mk val
                        other =>
                          if looksLikeDirective other
                            then Left ("unknown contract header key: " ++ show other)
                            else go rest mk msg

export
covering
discover : String -> String -> IO (Either String Expectation)
discover dir main = do
  Right full <- readFile main
    | Left err => pure (Left (main ++ ": " ++ show err))
  let comments = takeWhile (\s => null s || isPrefixOf "--" s) (map trim (lines full))
  Right parsed <- pure (expectation comments)
    | Left err => pure (Left (main ++ ": " ++ err))
  Nothing <- pure parsed
    | Just (kind, msg) => pure (Right (Refuse kind msg))
  let cases = dir ++ "/cases"
  if !(directory cases)
   then do
    Right names <- listDir cases | Left e => pure (Left (show e))
    problems <- for names $ \name => do
      Right files@(_ :: _) <- listDir (cases ++ "/" ++ name) | _ => pure [name]
      pure (map ((name ++ "/") ++) (filter (not . flip elem ("stdin" :: "libm-lines" :: stated)) files))
    [] <- pure (concat problems) | bad => pure (Left ("invalid case entries: " ++ show bad))
    False <- pure (null names) | True => pure (Left "empty cases directory")
    pure (Right (Run (map (\n => (n, cases ++ "/" ++ n)) (sort names))))
   else do
    hasRun <- exists (dir ++ "/run")
    when (not hasRun) $ pure ()
    if not hasRun
      then do
        Right entries <- listDir dir | Left e => pure (Left (show e))
        let allowed = ["Main.idr", "Main.idr.in", "variants", "limits", "packages", "no-prelude",
                       "compile-only", "expected", "library", "near", "exclusive",
                       "stdin", "libm-lines", "verify", "prepare", "about"] ++ stated
        stray <- concat <$> for entries (\f =>
          if elem f allowed || isSuffixOf ".idr" f
            then pure (the (List String) [])
            else map (\isDir => if isDir then [] else [f]) (directory (dir ++ "/" ++ f)))
        case stray of
          [] => pickFlat dir hasRun
          bad => pure (Left ("invalid fixture entries: " ++ show bad))
      else pickFlat dir hasRun
  where
    stated : List String
    stated = ["expected-stdout", "expected-stderr", "expected-ending"]

    pickFlat : String -> Bool -> IO (Either String Expectation)
    pickFlat d hasRun = do
      explicit <- firstExists (map ((d ++ "/") ++) stated)
      let run = Run [("default", d)]
      if isJust explicit then pure (Right run)
       else if hasRun then pure (Right Manual)
       else if !(exists (d ++ "/compile-only")) then pure (Right CompileOnly)
       else pure (Right run)

export
refusal : RefusalKind -> String -> Int -> String -> Outcome
refusal kind msg code diag =
  let bad = \s => Failed (s ++ ": " ++ substr 0 200 diag)
      firstLine = case dropWhile (null . trim) (lines diag) of
                    (l :: _) => toLower (trim l)
                    [] => ""
      wantPrefix = "unsupported (" ++ show kind ++ "):"
  in if code /= 3 then bad ("expected exit 3, got " ++ show code)
     else if not (isPrefixOf wantPrefix firstLine) then bad ("expected prefix " ++ show wantPrefix)
     else if not (null msg) && not (isInfixOf msg diag) then bad ("missing message " ++ show msg)
     else Passed ""

data Ending = Status Int | Crash String

ending : String -> Either String Ending
ending contents = case words contents of
  [] => Right (Status 0)
  ["returned"] => Right (Status 0)
  ["out_of_memory"] => Right (Status 111)
  ["exited", code] => maybe (Left "invalid exit code") (Right . Status) (parseInteger code)
  ["crashed", cause] => Right (Crash cause)
  _ => Left ("unrecognized expected-ending " ++ show contents)

raw : List Bits8 -> String
raw = pack . map (chr . cast)

-- Keep terminators on ordinary lines. Only libm lines have a tolerance.
splitBytes : List Bits8 -> List Bits8 -> List (List Bits8)
splitBytes [] [] = []
splitBytes acc [] = [reverse acc]
splitBytes acc (13 :: 10 :: rest) = reverse (10 :: 13 :: acc) :: splitBytes [] rest
splitBytes acc (ch :: rest) =
  if ch == 10 || ch == 13 then reverse (ch :: acc) :: splitBytes [] rest
  else splitBytes (ch :: acc) rest

covering
close : String -> String -> Bool
close x y =
  let special = [["nan", "+nan", "-nan"], ["inf", "+inf", "infinity", "+infinity"], ["-inf", "-infinity"]] in
  if x == y || any (\ns => elem (toLower x) ns && elem (toLower y) ns) special then True
  else case (parseDouble x, parseDouble y) of
    (Just a, Just b) => a == b || (a - a == 0 && b - b == 0 &&
                          abs (a - b) <= max 1.0e-300 (4.0e-15 * max (abs a) (abs b)))
    _ => False

covering
matches : List Nat -> List Bits8 -> List Bits8 -> Bool
matches indices got want =
  got == want || (not (null indices) && eq 1 (splitBytes [] got) (splitBytes [] want))
  where
    eq : Nat -> List (List Bits8) -> List (List Bits8) -> Bool
    eq _ [] [] = True
    eq n (x :: xs) (y :: ys) =
      (x == y || (elem n indices && close (trim (raw x)) (trim (raw y)))) && eq (S n) xs ys
    eq _ _ _ = False

-- A stream the case says nothing about has to be empty.
covering
compareFile : String -> String -> String -> List Nat -> IO (Maybe String)
compareFile label actual expected indices = do
  got <- bytes actual
  want <- if !(exists expected) then bytes expected else pure []
  pure $ if matches indices got want then Nothing
    else Just (label ++ " mismatch (got " ++ show (raw (take 120 got))
               ++ ", want " ++ show (raw (take 120 want)) ++ ")")

export
covering
checkCase : String -> Step -> IO (Maybe String)
checkCase dir result = do
  Right finish <- pure (ending !(optional (dir ++ "/expected-ending")))
    | Left err => pure (Just err)
  let code = case finish of Crash _ => 1; Status n => n
      err = dir ++ "/expected-stderr"
  True <- pure (result.status == code)
    | False => pure (Just ("expected exit " ++ show code ++ ", got " ++ show result.status
                           ++ " (stderr=" ++ show (raw (take 160 !(bytes result.errors))) ++ ")"))
  Just indices <- pure (traverse (parsePositive {a=Nat}) (words !(optional (dir ++ "/libm-lines"))))
    | Nothing => pure (Just "invalid libm-lines")
  Nothing <- compareFile "stdout" result.output (dir ++ "/expected-stdout") indices | wrong => pure wrong
  let stderr = compareFile "stderr" result.errors err []
  if !(exists err) then stderr else do
    let Crash cause = finish | _ => stderr
    let Just why = lookup cause [("division_by_zero", "division by zero"),
                                 ("head_of_empty_string", "head of an empty string")]
          | Nothing => pure (Just ("missing expected-stderr for " ++ cause))
    [msg] <- lines <$> text result.errors | _ => pure (Just ("expected crash " ++ cause))
    pure (if isPrefixOf "prog: fatal: " msg && isSuffixOf (": " ++ why) msg
             then Nothing else Just ("expected crash " ++ cause ++ ", got " ++ show msg))
