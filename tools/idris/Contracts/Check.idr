-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contracts.Check

import Contracts.Process
import Data.List1
import Data.Maybe
import Data.String
import System
import System.Directory

%default total

public export
data Expectation = Refuse String String | Manual | CompileOnly | Run (List (String, String))

-- Only leading comments describe the contract. A line annotation is
-- advisory. Kind and optional message are the observable refusal.
expectation : List String -> Maybe (String, String)
expectation comments =
  let specs = map (trim . pack . drop 2 . unpack) comments
      fields = map (break (== ':')) specs
      lastField = \key => foldl (\acc, (k, v) =>
                      if trim k == key && not (null v) then trim (pack (drop 1 (unpack v))) else acc) "" fields
      kind = trim (fst (break (== ',') (lastField "expect"))) in
  if null kind then Nothing else Just (kind, lastField "message")

export
covering
discover : String -> String -> IO (Either String Expectation)
discover dir main = do
  Right (_, header) <- readFilePage 0 (limit 16) main
    | Left err => pure (Left (main ++ ": " ++ show err))
  let comments = takeWhile (\s => null s || isPrefixOf "--" s) (map trim header)
  Nothing <- pure (expectation comments)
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
    explicit <- firstExists (map ((dir ++ "/") ++) stated)
    let run = Run [("default", dir)]
    if isJust explicit then pure (Right run)
     else if !(exists (dir ++ "/run")) then pure (Right Manual)
     else if !(exists (dir ++ "/compile-only")) then pure (Right CompileOnly)
     else pure (Right run)
  where
    stated : List String
    stated = ["expected-stdout", "expected-stderr", "expected-ending"]

export
refusal : String -> String -> Int -> String -> Outcome
refusal kind msg code diag =
  let bad = \s => Failed (s ++ ": " ++ substr 0 200 diag)
      low = toLower diag in
  if code /= 3 then bad ("expected exit 3, got " ++ show code)
  else if not (isInfixOf "unsupported" low) then bad "missing 'unsupported' in diagnostic"
  else if not (isInfixOf (toLower kind) low) then bad ("expected refusal kind " ++ show kind)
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
