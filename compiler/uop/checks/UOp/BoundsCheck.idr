-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| What the compiler's sources may not say. The `String` and `Nat` tokens of
||| the core have ceilings that only move down. No source gives a failure, a key
||| or an id as bare text or a bare number: each has a type of its own.
module UOp.BoundsCheck

import Data.Buffer
import Data.List
import Data.String
import System.Directory
import System.File.Buffer
import System.File.Error

%default total

export
data Breach = Missing String | Unreadable String FileError | Above String String Nat Nat | Holds String Nat String

export
Show Breach where
  show (Missing name) = "missing core module " ++ name
  show (Unreadable path err) = "cannot read " ++ path ++ ": " ++ show err
  show (Above path word actual cap) = path ++ ": " ++ show actual ++ " " ++ word ++ " tokens, ceiling " ++ show cap
  show (Holds path line phrase) = path ++ ":" ++ show line ++ ": holds " ++ phrase

-- Track string literals, escaped char literals, line comments, and nested block comments.
stripCodeChars : Nat -> Bool -> Bool -> List Char -> List Char
stripCodeChars _ _ _ [] = []
stripCodeChars (S d) _ _ ('{' :: '-' :: cs) = stripCodeChars (S (S d)) False False cs
stripCodeChars (S d) _ _ ('-' :: '}' :: cs) = stripCodeChars d False False cs
stripCodeChars (S d) _ _ (_ :: cs) = stripCodeChars (S d) False False cs
stripCodeChars Z True True (_ :: cs) = stripCodeChars Z True False cs
stripCodeChars Z True False ('\\' :: cs) = stripCodeChars Z True True cs
stripCodeChars Z True False ('"' :: cs) = ' ' :: stripCodeChars Z False False cs
stripCodeChars Z True False (_ :: cs) = stripCodeChars Z True False cs
stripCodeChars Z False _ ('"' :: cs) = ' ' :: stripCodeChars Z True False cs
stripCodeChars Z False _ ('{' :: '-' :: cs) = stripCodeChars 1 False False cs
stripCodeChars Z False _ ('\'' :: '\\' :: _ :: '\'' :: cs) = ' ' :: stripCodeChars Z False False cs
stripCodeChars Z False _ ('\'' :: _ :: '\'' :: cs) = ' ' :: stripCodeChars Z False False cs
stripCodeChars Z False _ ('-' :: '-' :: _) = []
stripCodeChars Z False _ ('|' :: '|' :: '|' :: _) = []
stripCodeChars Z False _ (c :: cs) = c :: stripCodeChars Z False False cs

cleanLine : String -> String
cleanLine s = pack (stripCodeChars Z False False (unpack s))

-- Match A2's lexer word rule (Parser.Lex / Core.Name.Known): non-ASCII scalars
-- stay attached to their identifier so `fα`, `fβ`, `envΓ`, and `Stringα` are
-- single tokens rather than splitting on `α`/`β`/`Γ`.
isIdentChar : Char -> Bool
isIdentChar c = isAlphaNum c || c == '_' || c == '\'' || (ord c >= 0xA0 && not (isSpace c))

tokensOf : String -> List String
tokensOf = words . pack . map (\c => if isIdentChar c then c else ' ') . unpack

-- Each core module with its ceilings for `String` and `Nat`.
core : List (String, Nat, Nat)
core =
  [ ("Bits", 0, 7)
  , ("Effects", 2, 0)
  , ("Types", 3, 31)
  , ("ExtSym", 15, 2)
  , ("Module", 0, 0)
  , ("Op", 18, 13)
  , ("Typed", 3, 24)
  , ("Arena", 14, 101)
  , ("Wire", 2, 15)
  , ("Codec", 10, 2)
  , ("Value", 0, 3)
  , ("Eval", 3, 43)
  , ("Props", 0, 0)
  , ("Proofs", 1, 27)
  , ("LowerProofs", 0, 2)
  , ("WireProofs", 1, 3)
  , ("TargetProofs", 10, 48)
  ]

banned : List String
banned = ["Either String", "Maybe String", "SortedMap String", "UOpId = Nat", "RegionId = Nat", "Addr = Nat",
          "believe_me", "assert_total", "assert_smaller"]

source : String -> String -> String
source layer name = "compiler/uop/" ++ layer ++ "/UOp/" ++ name ++ ".idr"

-- Match the imported module itself, before any local alias.
entries : List String
entries = map ("UOp.Pass." ++) ["Pipeline", "Layout", "STTables", "Inline.Util", "Inline.Graph",
                               "Tail.Loop", "FrameCycles", "Rewrite.Pure"]

privatePass : String -> Bool
privatePass m = m == "UOp.Pass" || (isPrefixOf "UOp.Pass." m && not (elem m entries))

privateImport : List String -> Bool
privateImport ("import" :: "public" :: m :: _) = privatePass m
privateImport ("import" :: m :: _) = privatePass m
privateImport _ = False

-- How many exports of a pass hand out a graph or a module. Any other pass has
-- none: a new stage goes through the pipeline.
graphs : List (String, Nat)
graphs =
  [ ("ArraysFuse", 1), ("Borrow", 2), ("Counted", 1), ("Dce", 2), ("Defunc", 1), ("Defunc/Collect", 1)
  , ("Defunc/Graph", 2), ("Defunc/Lift", 4), ("ExpandReuse/Ledger", 1), ("Fold/Worker", 1)
  , ("FrameCycles", 1), ("Inline", 1), ("Inline/Joins", 1), ("Inline/Caf", 1), ("Inline/Clone", 1), ("Inline/Env", 2), ("Inline/Fold", 1)
  , ("Inline/Graph", 4), ("Inline/Memo", 1), ("Inline/Util", 1), ("Perceus", 2), ("Pipeline", 2), ("Rewrite", 1)
  , ("Rewrite/Pure", 2), ("StaticPromote", 1), ("StrWriter", 1), ("Sweep", 1)
  , ("Tail", 2), ("Tail/Loop", 2) ]

results : List String -> List (List String)
results [] = []
results (l :: ls) = if not (isPrefixOf "export" l || isPrefixOf "public export" l) then results ls else
  let (name, more) = if elem l ["export", "public export"] then splitAt 1 ls else ([l], ls)
      sig = words (unwords (name ++ takeWhile (isPrefixOf " ") more))
      result = tokensOf (unwords (takeWhile (/= "->") (reverse sig)))
  in if any (`elem` ["data", "record"]) (take 3 sig) then results ls else result :: results ls

-- These test-only clients probe internal stages or share evaluator fixtures.
clients : List String
clients = map (source "checks") ["Main", "Schedule/Test", "DecideTest", "Pass/Pipeline/Steps",
                      "Pass/Test/Rewrite", "Pass/Test/Inline", "Pass/Test/Pipeline"]

checkPass : String -> List (Nat, String) -> List Breach
checkPass path code =
  if elem path clients then []
  else if any (\layer => any (inPass layer) ["Pass", "Proofs/Pass"]) ["pipeline", "checks"] then
    let n = count (\r => elem "UIRModule" r || elem "FnGraph" r) (results (map snd code))
        cap = maybe 0 snd (find (\(m, _) => path == source "pipeline" ("Pass/" ++ m)) graphs)
    in if n > cap then [Above path "graph export" n cap] else []
  else [Holds path n l | (n, l) <- code, privateImport (words l)]
  where
    inPass : String -> String -> Bool
    inPass layer ns = path == source layer ns || isPrefixOf ("compiler/uop/" ++ layer ++ "/UOp/" ++ ns ++ "/") path

||| The lines of a source without their texts and comments.
readCode : String -> IO (Either Breach (List String))
readCode path = do
  Right buf <- createBufferFromFile path | Left err => pure (Left (Unreadable path err))
  Right . map cleanLine . lines <$> getString buf 0 !(rawSize buf)

-- Count a split module as one family. Moving a declaration between its
-- children must never reset the family's budget.
family : String -> String -> Bool
family name path =
  path == source layer name ||
  (name == "Typed" && path == source "kernel" "Literal") ||
  (elem name ["Arena", "Op"] && isPrefixOf ("compiler/uop/kernel/UOp/" ++ name ++ "/") path)
  where
    layer : String
    layer = if elem name ["Codec", "Eval", "Proofs", "WireProofs"] then "pipeline"
            else if name == "LowerProofs" then "checks" else "kernel"

record Census where
  constructor Counted
  path : String
  strings : Nat
  nats : Nat
  breaches : List Breach

checkCore : List Census -> (String, Nat, Nat) -> List Breach
checkCore files (name, strings, nats) =
  let members = filter (family name . (.path)) files
      amounts = [("String", sum (map (.strings) members), strings), ("Nat", sum (map (.nats) members), nats)]
  in if not (any (isSuffixOf ("/" ++ name ++ ".idr") . (.path)) members) then [Missing name]
     else [Above name word actual cap | (word, actual, cap) <- amounts, actual > cap]

covering
checkTree : String -> IO (List Census)
checkTree path =
  if isSuffixOf ".idr" path then do
    Right code <- readCode path | Left err => pure [Counted path 0 0 [err]]
    let rows = zip [1 .. length code] code
        toks = concatMap tokensOf code
        bad = [Holds path n phrase | (n, line) <- rows, phrase <- banned,
               if elem phrase ["believe_me", "assert_total", "assert_smaller"]
                  then elem phrase (tokensOf line) else isInfixOf phrase line]
    pure [Counted path (count (== "String") toks) (count (== "Nat") toks) (bad ++ checkPass path rows)]
  else do
    Right names <- listDir path | Left err => pure [Counted path 0 0 [Unreadable path err]]
    concat <$> traverse (\name => checkTree (path ++ "/" ++ name)) names

export covering
runBoundsCheck : IO (List Breach)
runBoundsCheck = do
  let roots = map ("compiler/uop/" ++) ["kernel", "pipeline", "emit", "device", "checks"]
  files <- concat <$> traverse checkTree ("compiler/front/src" :: roots)
  pure (concatMap (checkCore files) core ++ concatMap (.breaches) files)
