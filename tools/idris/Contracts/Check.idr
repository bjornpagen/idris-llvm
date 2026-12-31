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

refusalKinds : List RefusalKind
refusalKinds =
  [ RefForeign, RefRawPointer, RefFinalizer, RefEscapeHatch, RefPolymorphism, RefPrimitive
  , RefElaboration, RefDependentField, RefLibrary, RefThreads, RefProcess, RefSignal, RefCycle
  , RefPragma, RefProgram, RefDeprecated, RefType, RefHook, RefUnsupported, RefUniqueness, RefWasm ]

-- A line of a source file, named as the compiler's `where:` names it.
public export
record Place where
  constructor At
  file : String
  line : Nat

-- `KIND`, `KIND, line N` of the program, or `KIND, line N of FILE`.
parseRefusal : String -> Either String (RefusalKind, Maybe Place)
parseRefusal val = do
  let (name, clause) = break (== ',') val
  kind <- maybe (Left ("unknown refusal kind: " ++ show name)) Right (find ((== name) . show) refusalKinds)
  let at = \file, digits => case parsePositive {a=Nat} digits of
             Just n@(S _) => Right (kind, Just (At file n))
             _ => Left ("invalid refusal line: " ++ show digits)
  case words clause of
    [] => Right (kind, Nothing)
    [",", "line", n] => at "Main.idr" n
    [",", "line", n, "of", file] => at file n
    _ => Left ("unreadable refusal place: " ++ show clause)

public export
data Ending = Status Int | Crash String

public export
record CaseSpec where
  constructor MkCase
  name : String
  input : Maybe (List Bits8)
  inputFile : Maybe String
  verify : Maybe String
  stdout : List Bits8
  stderr : Maybe (List Bits8)
  ending : Ending
  libmLines : List Nat

public export
data Expectation = Refuse RefusalKind (Maybe Place) String | Manual | CompileOnly | Run (List CaseSpec)

hexVal : Char -> Maybe Bits8
hexVal c =
  if c >= '0' && c <= '9' then Just (cast (ord c - ord '0'))
  else if c >= 'a' && c <= 'f' then Just (cast (10 + ord c - ord 'a'))
  else if c >= 'A' && c <= 'F' then Just (cast (10 + ord c - ord 'A'))
  else Nothing

unescapeCharsAcc : List Bits8 -> List Char -> Either String (List Bits8)
unescapeCharsAcc acc [] = Right (reverse acc)
unescapeCharsAcc acc ('\\' :: 'n' :: rest) = unescapeCharsAcc (10 :: acc) rest
unescapeCharsAcc acc ('\\' :: 'r' :: rest) = unescapeCharsAcc (13 :: acc) rest
unescapeCharsAcc acc ('\\' :: 't' :: rest) = unescapeCharsAcc (9 :: acc) rest
unescapeCharsAcc acc ('\\' :: '\\' :: rest) = unescapeCharsAcc (92 :: acc) rest
unescapeCharsAcc acc ('\\' :: '0' :: rest) = unescapeCharsAcc (0 :: acc) rest
unescapeCharsAcc acc ('\\' :: 'x' :: a :: b :: rest) =
  case (hexVal a, hexVal b) of
    (Just hi, Just lo) => unescapeCharsAcc ((hi * 16 + lo) :: acc) rest
    _ => Left ("invalid hex escape \\x" ++ pack [a, b])
unescapeCharsAcc _ ('\\' :: c :: _) = Left ("unknown escape \\" ++ singleton c)
unescapeCharsAcc _ ('\\' :: []) = Left "trailing backslash in escape string"
unescapeCharsAcc acc (c :: rest) = unescapeCharsAcc (cast (ord c) :: acc) rest

unescape : String -> Either String (List Bits8)
unescape = unescapeCharsAcc [] . unpack

stripOneSpace : String -> String
stripOneSpace s = case unpack s of
  (' ' :: cs) => pack cs
  _ => s

splitTab : String -> List String
splitTab = forget . split (== '\t')

ending : String -> Either String Ending
ending contents = case words contents of
  [] => Right (Status 0)
  ["returned"] => Right (Status 0)
  ["out_of_memory"] => Right (Status 111)
  ["exited", code] => maybe (Left "invalid exit code") (Right . Status) (parseInteger code)
  ["crashed", cause] => Right (Crash cause)
  _ => Left ("unrecognized expected-ending " ++ show contents)

parseLibm : String -> Either String (List Nat)
parseLibm s = maybe (Left "invalid libm-lines") Right (traverse (parsePositive {a=Nat}) (words s))

parseCaseCols : List String -> List String -> Either String CaseSpec
parseCaseCols cols vals = do
  let pairs = zip cols vals
      field = \k => lookup k pairs
      name = fromMaybe "" (field "name")
  when (null name) (Left "case row missing name")
  inp <- case field "stdin" of
    Nothing => Right Nothing
    Just s  => Just <$> unescape s
  out <- maybe (Right []) unescape (field "stdout")
  err <- case field "stderr" of
    Nothing => Right Nothing
    Just "" => Right Nothing
    Just s  => Just <$> unescape s
  end <- maybe (Right (Status 0)) ending (field "ending")
  libm <- maybe (Right []) parseLibm (field "libm-lines")
  let ver = case field "verify" of
              Just v => if null v then Nothing else Just v
              Nothing => Nothing
  Right (MkCase name inp Nothing ver out err end libm)

parseInlineCase : String -> Either String CaseSpec
parseInlineCase rawVal =
  let vals = splitTab rawVal
  in if elem (length vals) [3, 5, 6] then parseCaseCols ["name", "stdin", "stdout", "stderr", "ending", "libm-lines"] vals
       else Left ("invalid -- case: row (expected 3, 5, or 6 tab-separated fields): " ++ show rawVal)

parseCasesTsv : String -> Either String (List CaseSpec)
parseCasesTsv content =
  let rows = filter (\l => not (null (trim l)) && not (isPrefixOf "#" (trim l))) (lines content)
  in case rows of
       [] => Left "empty cases.tsv"
       (hdr :: body) => do
         let cols = splitTab hdr
             allowed = ["name", "stdin", "stdout", "stderr", "ending", "libm-lines", "verify"]
         traverse_ (\c => unless (elem c allowed) (Left ("unknown cases.tsv column: " ++ show c))) cols
         unless (elem "name" cols) (Left "cases.tsv missing required column 'name'")
         when (null body) (Left "cases.tsv has no data rows")
         parsed <- traverse (\line =>
           let vals = splitTab line
           in if length vals /= length cols
                then Left ("cases.tsv column count mismatch: " ++ show line)
                else parseCaseCols cols vals) body
         let names = map (.name) parsed
         when (nub names /= names) (Left "duplicate case names in cases.tsv")
         Right parsed

record HeaderState where
  constructor MkHdr
  refuse : Maybe (RefusalKind, Maybe Place)
  refuseMsg : String
  compileOnly : Bool
  hasFlat : Bool
  flatIn : Maybe (List Bits8)
  flatOut : List Bits8
  flatErr : Maybe (List Bits8)
  flatEnd : Ending
  flatLibm : List Nat
  inlineCases : List CaseSpec

emptyHdr : HeaderState
emptyHdr = MkHdr Nothing "" False False Nothing [] Nothing (Status 0) [] []

-- Only leading comments describe the contract. Reject unknown directive typos
-- (e.g. `-- mesage:`, `-- expect-stdot:`) and mixing incompatible contracts.
parseHeader : List String -> Either String HeaderState
parseHeader comments = go comments emptyHdr
  where
    looksLikeDirective : String -> Bool
    looksLikeDirective k =
      not (null k) && all (\c => isAlpha c || c == '-' || c == '_') (unpack k)
        && any (\p => isPrefixOf p k) ["exp", "mes", "stdi", "libm", "compile-"]

    go : List String -> HeaderState -> Either String HeaderState
    go [] st = do
      let hasCases = not (null st.inlineCases)
      when (isJust st.refuse && (st.compileOnly || st.hasFlat || hasCases))
        (Left "cannot mix -- expect: with run or compile-only directives")
      when (st.compileOnly && (st.hasFlat || hasCases))
        (Left "cannot mix -- compile-only: with run directives")
      when (st.hasFlat && hasCases)
        (Left "cannot mix -- case: with flat inline run directives")
      let names = map (.name) st.inlineCases
      when (nub names /= names) (Left "duplicate -- case: names")
      Right st
    go (line :: rest) st =
      if not (isPrefixOf "--" line) then go rest st
      else let body = pack (drop 2 (unpack line))
               (rawK, rawV) = break (== ':') body
               key = trim rawK
           in if null rawV then go rest st
              else let rawAfter = stripOneSpace (pack (drop 1 (unpack rawV)))
                       val = trim rawAfter
                   in case key of
                        "expect" => do
                          said <- parseRefusal val
                          go rest ({ refuse := Just said } st)
                        "message" => go rest ({ refuseMsg := val } st)
                        "compile-only" =>
                          if toLower val == "true"
                            then go rest ({ compileOnly := True } st)
                            else Left ("invalid -- compile-only: value: " ++ show val)
                        "expect-stdout" => do
                          bs <- unescape rawAfter
                          go rest ({ hasFlat := True, flatOut $= (++ bs) } st)
                        "expect-stderr" => do
                          bs <- unescape rawAfter
                          let prev = fromMaybe [] st.flatErr
                          go rest ({ hasFlat := True, flatErr := Just (prev ++ bs) } st)
                        "expect-ending" => do
                          e <- ending val
                          go rest ({ hasFlat := True, flatEnd := e } st)
                        "stdin" => do
                          bs <- unescape rawAfter
                          let prev = fromMaybe [] st.flatIn
                          go rest ({ hasFlat := True, flatIn := Just (prev ++ bs) } st)
                        "libm-lines" => do
                          ns <- parseLibm val
                          go rest ({ hasFlat := True, flatLibm $= (++ ns) } st)
                        "case" => do
                          cs <- parseInlineCase rawAfter
                          go rest ({ inlineCases $= (++ [cs]) } st)
                        other =>
                          if looksLikeDirective other
                            then Left ("unknown contract header key: " ++ show other)
                            else go rest st

covering
loadCaseDir : String -> String -> IO (Either String CaseSpec)
loadCaseDir name dir = do
  Right finish <- pure (ending !(optional (dir ++ "/expected-ending")))
    | Left err => pure (Left ("case " ++ name ++ ": " ++ err))
  Right indices <- pure (parseLibm !(optional (dir ++ "/libm-lines")))
    | Left err => pure (Left ("case " ++ name ++ ": " ++ err))
  inp <- firstExists [dir ++ "/stdin"]
  ver <- firstExists [dir ++ "/verify"]
  out <- if !(exists (dir ++ "/expected-stdout")) then bytes (dir ++ "/expected-stdout") else pure []
  err <- if !(exists (dir ++ "/expected-stderr")) then Just <$> bytes (dir ++ "/expected-stderr") else pure Nothing
  pure (Right (MkCase name Nothing inp ver out err finish indices))

export
covering
discover : String -> String -> IO (Either String Expectation)
discover dir main = do
  Right full <- readFile main
    | Left err => pure (Left (main ++ ": " ++ show err))
  let comments = takeWhile (\s => null s || isPrefixOf "--" s) (map ltrim (lines full))
  Right hdr <- pure (parseHeader comments)
    | Left err => pure (Left (main ++ ": " ++ err))
  let casesDir = dir ++ "/cases"
      casesTsv = dir ++ "/cases.tsv"
  hasCasesDir <- directory casesDir
  hasCasesTsv <- exists casesTsv
  hasFlatFiles <- isJust <$> firstExists (map ((dir ++ "/") ++) ("stdin" :: "libm-lines" :: stated))
  hasCompileFile <- exists (dir ++ "/compile-only")
  let hasInlineRun = hdr.hasFlat || not (null hdr.inlineCases)
  if isJust hdr.refuse && (hasCasesDir || hasCasesTsv || hasFlatFiles || hasCompileFile)
    then pure (Left "cannot mix -- expect: with external cases or stated files")
    else if hasCasesDir && hasCasesTsv
      then pure (Left "cannot have both cases/ and cases.tsv")
      else if hasInlineRun && (hasCasesDir || hasCasesTsv || hasFlatFiles || hasCompileFile)
        then pure (Left "cannot mix inline run directives with external cases or stated files")
        else if hdr.compileOnly && (hasCasesDir || hasCasesTsv || hasFlatFiles)
          then pure (Left "cannot mix -- compile-only: with external run files")
          else do
            hasRun <- exists (dir ++ "/run")
            strayErr <- if hasRun then pure Nothing else do
              Right entries <- listDir dir | Left e => pure (Just (show e))
              let allowed = ["Main.idr", "Main.idr.in", "variants", "limits", "packages", "no-prelude",
                             "compile-only", "expected", "library", "near", "exclusive",
                             "stdin", "libm-lines", "verify", "prepare", "about", "cases.tsv"] ++ stated
              stray <- concat <$> for entries (\f =>
                if elem f allowed || isSuffixOf ".idr" f
                  then pure (the (List String) [])
                  else map (\isDir => if isDir then [] else [f]) (directory (dir ++ "/" ++ f)))
              pure (case stray of [] => Nothing; bad => Just ("invalid fixture entries: " ++ show bad))
            case strayErr of
              Just err => pure (Left err)
              Nothing => case hdr.refuse of
                Just (kind, place) => pure (Right (Refuse kind place hdr.refuseMsg))
                Nothing =>
                  if hdr.compileOnly then pure (Right CompileOnly)
                  else if not (null hdr.inlineCases) then pure (Right (Run hdr.inlineCases))
                  else if hdr.hasFlat then pure (Right (Run [MkCase "default" hdr.flatIn Nothing Nothing hdr.flatOut hdr.flatErr hdr.flatEnd hdr.flatLibm]))
                  else if hasCasesTsv then do
                    tsv <- text casesTsv
                    pure (map Run (parseCasesTsv tsv))
                  else if hasCasesDir then do
                    Right names <- listDir casesDir | Left e => pure (Left (show e))
                    problems <- for names $ \name => do
                      Right files@(_ :: _) <- listDir (casesDir ++ "/" ++ name) | _ => pure [name]
                      pure (map ((name ++ "/") ++) (filter (not . flip elem ("stdin" :: "libm-lines" :: "verify" :: stated)) files))
                    [] <- pure (concat problems) | bad => pure (Left ("invalid case entries: " ++ show bad))
                    False <- pure (null names) | True => pure (Left "empty cases directory")
                    loaded <- for (sort names) (\n => loadCaseDir n (casesDir ++ "/" ++ n))
                    pure (map Run (sequence loaded))
                  else pickFlat dir hasRun
  where
    stated : List String
    stated = ["expected-stdout", "expected-stderr", "expected-ending"]

    pickFlat : String -> Bool -> IO (Either String Expectation)
    pickFlat d hasRun = do
      Nothing <- firstExists (map ((d ++ "/") ++) stated)
        | Just _ => map (map (\c => Run [c])) (loadCaseDir "default" d)
      if hasRun then pure (Right Manual)
       else if !(exists (d ++ "/compile-only")) then pure (Right CompileOnly)
       else map (map (\c => Run [c])) (loadCaseDir "default" d)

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

export
located : Place -> String -> Outcome
located (At file line) diag =
  let want = file ++ ":" ++ show line
  in case find (isPrefixOf "  where: ") (lines diag) of
       Nothing => Failed ("refused at no place, want " ++ want)
       Just field => if isPrefixOf ("  where: " ++ want ++ ":") field then Passed ""
                       else Failed ("refused at " ++ substr 9 (length field) field ++ ", want " ++ want)

-- A stream the case says nothing about has to be empty.
raw : List Bits8 -> String
raw = pack . map (chr . cast)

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
  x == y || any (\g => elem (toLower x) g && elem (toLower y) g) special
    || (let (a, b) = (cast {to = Double} x, cast {to = Double} y) in abs (a - b) <= 1.0e-6 * max 1.0 (max (abs a) (abs b)))

matches : List Nat -> List Bits8 -> List Bits8 -> Bool
matches indices got want =
  got == want || (not (null indices) && eq 1 (splitBytes [] got) (splitBytes [] want))
  where
    eq : Nat -> List (List Bits8) -> List (List Bits8) -> Bool
    eq _ [] [] = True
    eq n (x :: xs) (y :: ys) =
      (x == y || (elem n indices && close (trim (raw x)) (trim (raw y)))) && eq (S n) xs ys
    eq _ _ _ = False

covering
compareBytes : String -> String -> List Bits8 -> List Nat -> IO (Maybe String)
compareBytes label actual want indices = do
  got <- bytes actual
  pure $ if matches indices got want then Nothing
    else Just (label ++ " mismatch (got " ++ show (raw (take 120 got))
               ++ ", want " ++ show (raw (take 120 want)) ++ ")")

export
covering
checkSpec : CaseSpec -> Step -> IO (Maybe String)
checkSpec spec result = do
  let code = case spec.ending of Crash _ => 1; Status n => n
  True <- pure (result.status == code)
    | False => pure (Just ("expected exit " ++ show code ++ ", got " ++ show result.status
                           ++ " (stderr=" ++ show (raw (take 160 !(bytes result.errors))) ++ ")"))
  Nothing <- compareBytes "stdout" result.output spec.stdout spec.libmLines | wrong => pure wrong
  case spec.stderr of
    Just wantErr => compareBytes "stderr" result.errors wantErr []
    Nothing => case spec.ending of
      Crash cause => do
        let Just why = lookup cause [("division_by_zero", "division by zero"),
                                     ("head_of_empty_string", "head of an empty string")]
              | Nothing => pure (Just ("missing expected-stderr for " ++ cause))
        [msg] <- lines <$> text result.errors | _ => pure (Just ("expected crash " ++ cause))
        pure (if isPrefixOf "prog: fatal: " msg && isSuffixOf (": " ++ why) msg
                 then Nothing else Just ("expected crash " ++ cause ++ ", got " ++ show msg))
      Status _ => compareBytes "stderr" result.errors [] []

export
covering
checkCase : String -> Step -> IO (Maybe String)
checkCase dir result = do
  Right spec <- loadCaseDir "default" dir | Left err => pure (Just err)
  checkSpec spec result
