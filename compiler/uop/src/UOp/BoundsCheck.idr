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
data Breach = Unreadable String FileError | Above String String Nat Nat | Holds String Nat String

export
Show Breach where
  show (Unreadable path err) = "cannot read " ++ path ++ ": " ++ show err
  show (Above path word actual cap) = path ++ ": " ++ show actual ++ " " ++ word ++ " tokens, ceiling " ++ show cap
  show (Holds path line phrase) = path ++ ":" ++ show line ++ ": holds " ++ phrase

stripCodeChars : Bool -> Bool -> List Char -> List Char
stripCodeChars _ _ [] = []
stripCodeChars True True (_ :: cs) = stripCodeChars True False cs
stripCodeChars True False ('\\' :: cs) = stripCodeChars True True cs
stripCodeChars True False ('"' :: cs) = ' ' :: stripCodeChars False False cs
stripCodeChars True False (_ :: cs) = stripCodeChars True False cs
stripCodeChars False _ ('"' :: cs) = ' ' :: stripCodeChars True False cs
stripCodeChars False _ ('-' :: '-' :: _) = []
stripCodeChars False _ ('|' :: '|' :: '|' :: _) = []
stripCodeChars False _ (c :: cs) = c :: stripCodeChars False False cs

cleanLine : String -> String
cleanLine s = pack (stripCodeChars False False (unpack s))

tokensOf : String -> List String
tokensOf = words . pack . map (\c => if isAlphaNum c || c == '_' || c == '\'' then c else ' ') . unpack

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
          "believe_me", " assert_total", " assert_smaller"]

source : String -> String
source name = "compiler/uop/src/UOp/" ++ name ++ ".idr"

-- Match the imported module itself, before any local alias.
entries : List String
entries = map ("UOp.Pass." ++) ["Pipeline", "Layout", "STTables", "InlineUtil", "InlineGraph",
                               "TailLoop", "DropSpec", "FrameCycles", "RewritePure", "Rangeify"]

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
  [ ("ArraysFuse", 1), ("Borrow", 2), ("Counted", 1), ("Dce", 2), ("Defunc", 1), ("DefuncCollect", 1)
  , ("DefuncGraph", 2), ("DefuncLift", 4), ("Demand", 2), ("ExpandReuse/Ledger", 1), ("FoldPlan", 1), ("FoldWorker", 1)
  , ("FrameCycles", 1), ("Inline", 1), ("Inline/Joins", 1), ("InlineCaf", 1), ("InlineClone", 1), ("InlineEnv", 2), ("InlineFold", 2)
  , ("InlineGraph", 4), ("InlineMemo", 1), ("InlineUtil", 2), ("Perceus", 2), ("Pipeline", 2), ("Rewrite", 1)
  , ("RewritePure", 2), ("SoAUnbox", 1), ("StaticPromote", 1), ("StrWriter", 1), ("Suspension", 1), ("Sweep", 1)
  , ("Tail", 2), ("TailLoop", 2) ]

results : List String -> List (List String)
results [] = []
results (l :: ls) = if not (isPrefixOf "export" l || isPrefixOf "public export" l) then results ls else
  let (name, more) = if elem l ["export", "public export"] then splitAt 1 ls else ([l], ls)
      sig = words (unwords (name ++ takeWhile (isPrefixOf " ") more))
      result = tokensOf (unwords (takeWhile (/= "->") (reverse sig)))
  in if any (`elem` ["data", "record"]) (take 3 sig) then results ls else result :: results ls

-- These test-only clients probe internal stages or share evaluator fixtures.
clients : List String
clients = map source ["Main", "Schedule/Test", "DecideTest", "Pass/Pipeline/Steps",
                      "Pass/AegraphTest", "Pass/TestInline", "Pass/TestPipe"]

checkPass : String -> List (Nat, String) -> List Breach
checkPass path code =
  if elem path clients then []
  else if any (\ns => path == source ns || isPrefixOf ("compiler/uop/src/UOp/" ++ ns ++ "/") path) ["Pass", "Proofs/Pass"] then
    let n = count (\r => elem "UIRModule" r || elem "FnGraph" r) (results (map snd code))
        cap = maybe 0 snd (find (\(m, _) => path == source ("Pass/" ++ m)) graphs)
    in if n > cap then [Above path "graph export" n cap] else []
  else [Holds path n l | (n, l) <- code, privateImport (words l)]

||| The lines of a source without their texts and comments.
readCode : String -> IO (Either Breach (List String))
readCode path = do
  Right buf <- createBufferFromFile path | Left err => pure (Left (Unreadable path err))
  Right . map cleanLine . lines <$> getString buf 0 !(rawSize buf)

checkCore : (String, Nat, Nat) -> IO (List Breach)
checkCore (name, strings, nats) = do
  let path = source name
  Right code <- readCode path | Left err => pure [err]
  let toks = concatMap tokensOf code
  pure [Above path word n cap | (word, cap) <- [("String", strings), ("Nat", nats)], let n = count (== word) toks, n > cap]

covering
checkTree : String -> IO (List Breach)
checkTree path =
  if isSuffixOf ".idr" path then do
    Right code <- readCode path | Left err => pure [err]
    let rows = zip [1 .. length code] code
    pure ([Holds path n phrase | (n, line) <- rows, phrase <- banned, isInfixOf phrase line] ++ checkPass path rows)
  else do
    Right names <- listDir path | Left err => pure [Unreadable path err]
    concat <$> traverse (\name => checkTree (path ++ "/" ++ name)) names

export covering
runBoundsCheck : IO (List Breach)
runBoundsCheck = do
  counted <- traverse checkCore core
  searched <- traverse checkTree ["compiler/uop/src", "compiler/front/src"]
  pure (concat counted ++ concat searched)
