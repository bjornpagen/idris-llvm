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
data Breach = Unreadable String FileError | Above String String Nat Nat | Holds String Nat String | Settled String

export
Show Breach where
  show (Unreadable path err) = "cannot read " ++ path ++ ": " ++ show err
  show (Above path word actual cap) = path ++ ": " ++ show actual ++ " " ++ word ++ " tokens, ceiling " ++ show cap
  show (Holds path line phrase) = path ++ ":" ++ show line ++ ": holds " ++ phrase
  show (Settled path) = path ++ " holds none of the phrases: take it off the pending list"

stripCodeChars : Bool -> Bool -> List Char -> List Char
stripCodeChars _ _ [] = []
stripCodeChars True True (_ :: cs) = stripCodeChars True False cs
stripCodeChars True False ('\\' :: cs) = stripCodeChars True True cs
stripCodeChars True False ('"' :: cs) = ' ' :: stripCodeChars False False cs
stripCodeChars True False (_ :: cs) = stripCodeChars True False cs
stripCodeChars False _ ('"' :: cs) = ' ' :: stripCodeChars True False cs
stripCodeChars False _ ('-' :: '-' :: _) = []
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
  , ("Typed", 3, 25)
  , ("Arena", 14, 103)
  , ("Wire", 2, 15)
  , ("Codec", 10, 2)
  , ("Value", 0, 3)
  , ("Eval", 3, 43)
  , ("Props", 0, 0)
  , ("Proofs", 1, 27)
  , ("LowerProofs", 0, 2)
  , ("WireProofs", 1, 3)
  , ("TargetProofs", 10, 49)
  ]

banned : List String
banned = ["Either String", "Maybe String", "SortedMap String", "UOpId = Nat", "RegionId = Nat", "Addr = Nat"]

-- These still pass the errors of the device kernels on as text.
pending : List String
pending = map (\name => "compiler/uop/src/UOp/" ++ name ++ ".idr")
  [ "Emit/GpuCommon", "Emit/LLVM/Contraction", "Emit/LLVM/Module", "Emit/Metal/Expr",
    "Emit/Metal/Kernel", "Emit/Metal/Mma", "Emit/Metal/Reduce", "Emit/Metal/Types",
    "Emit/PTX/Alu", "Emit/PTX/BlackwellTest", "Emit/PTX/Kernel", "Emit/PTX/Mma",
    "Emit/PTX/Reduce", "Emit/PTX/Types", "Schedule/Apply", "Schedule/Contraction",
    "Schedule/Physical", "Schedule/Test" ]

||| The lines of a source without their texts and comments.
readCode : String -> IO (Either Breach (List String))
readCode path = do
  Right buf <- createBufferFromFile path | Left err => pure (Left (Unreadable path err))
  Right . map cleanLine . lines <$> getString buf 0 !(rawSize buf)

checkCore : (String, Nat, Nat) -> IO (List Breach)
checkCore (name, strings, nats) = do
  let path = "compiler/uop/src/UOp/" ++ name ++ ".idr"
  Right code <- readCode path | Left err => pure [err]
  let toks = concatMap tokensOf code
  pure [Above path word n cap | (word, cap) <- [("String", strings), ("Nat", nats)], let n = count (== word) toks, n > cap]

phrasesIn : String -> List String -> List Breach
phrasesIn path code = [Holds path n phrase | (n, line) <- zip [1 .. length code] code, phrase <- banned, isInfixOf phrase line]

covering
checkTree : String -> IO (List Breach)
checkTree path =
  if isSuffixOf ".idr" path then do
    Right code <- readCode path | Left err => pure [err]
    pure $ case (phrasesIn path code, elem path pending) of
      (found, False) => found
      ([], True)     => [Settled path]
      (_ :: _, True) => []
  else do
    Right names <- listDir path | Left err => pure [Unreadable path err]
    concat <$> traverse (\name => checkTree (path ++ "/" ++ name)) names

export covering
runBoundsCheck : IO (List Breach)
runBoundsCheck = do
  counted <- traverse checkCore core
  searched <- traverse checkTree ["compiler/uop/src", "compiler/front/src"]
  pure (concat counted ++ concat searched)
