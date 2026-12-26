-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Monotonic static ceilings on core UOp String positions, raw Nat tokens,
||| stringly error/map patterns, and transparent Nat ID aliases.
||| Ceilings may only move downward as refactors close representation gaps.
module UOp.BoundsCheck

import Data.Buffer
import Data.List
import Data.String
import System.File.Buffer
import System.File.Error

%default total

public export
record FileBudget where
  constructor MkFileBudget
  path          : String
  maxStringToks : Nat
  maxNatToks    : Nat
  maxStringly   : Nat
  maxNatAliases : Nat

public export
record FileCounts where
  constructor MkFileCounts
  stringToks : Nat
  natToks    : Nat
  stringly   : Nat
  natAliases : Nat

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

isIdentStart : Char -> Bool
isIdentStart c = isAlpha c || c == '_'

isIdentCont : Char -> Bool
isIdentCont c = isAlphaNum c || c == '_' || c == '\''

tokensOf : String -> List String
tokensOf s = go (unpack s) []
where
  goIdent : List Char -> List Char -> List String -> List String
  go : List Char -> List String -> List String
  go [] acc = reverse acc
  go (c :: cs) acc =
    if isIdentStart c then goIdent [c] cs acc
    else go cs acc
  goIdent tok [] acc = reverse (pack (reverse tok) :: acc)
  goIdent tok (c :: cs) acc =
    if isIdentCont c then goIdent (c :: tok) cs acc
    else go cs (pack (reverse tok) :: acc)

countSubstr : List Char -> List Char -> Nat
countSubstr [] _ = 0
countSubstr _ [] = 0
countSubstr needle hay@(_ :: rest) =
  if isPrefixOf needle hay then S (countSubstr needle rest)
  else countSubstr needle rest

countStringlyLine : String -> Nat
countStringlyLine line =
  let cs = unpack line in
  countSubstr (unpack "Either String") cs
    + countSubstr (unpack "Maybe String") cs
    + countSubstr (unpack "SortedMap String") cs

hasEqBetweenAliasAndNat : String -> Bool
hasEqBetweenAliasAndNat line =
  let cs = unpack line in
  (countSubstr (unpack "UOpId = Nat") cs
     + countSubstr (unpack "RegionId = Nat") cs
     + countSubstr (unpack "Addr = Nat") cs) > 0

countLine : String -> FileCounts -> FileCounts
countLine raw acc =
  let code = cleanLine raw
      toks = tokensOf code
      sCnt = length (filter (== "String") toks)
      nCnt = length (filter (== "Nat") toks)
      eCnt = countStringlyLine code
      aCnt = if hasEqBetweenAliasAndNat code then 1 else 0
  in MkFileCounts
       (acc.stringToks + sCnt)
       (acc.natToks + nCnt)
       (acc.stringly + eCnt)
       (acc.natAliases + aCnt)

countSource : String -> FileCounts
countSource src = foldl (flip countLine) (MkFileCounts 0 0 0 0) (lines src)

-- Monotonic upper bounds per UOp core file (ratchet down after every refactor wave).
public export
coreBudgets : List FileBudget
coreBudgets =
  [ MkFileBudget "compiler/uop/src/UOp/Bits.idr"          0   8  0 0
  , MkFileBudget "compiler/uop/src/UOp/Effects.idr"       2   0  0 0
  , MkFileBudget "compiler/uop/src/UOp/Types.idr"         3  31  0 0
  , MkFileBudget "compiler/uop/src/UOp/ExtSym.idr"       15   2  0 0
  , MkFileBudget "compiler/uop/src/UOp/Module.idr"        1   0  0 0
  , MkFileBudget "compiler/uop/src/UOp/Op.idr"           18  13  0 0
  , MkFileBudget "compiler/uop/src/UOp/Typed.idr"         3  25  0 0
  , MkFileBudget "compiler/uop/src/UOp/Arena.idr"        18 104  0 0
  , MkFileBudget "compiler/uop/src/UOp/Wire.idr"          2  15  0 0
  , MkFileBudget "compiler/uop/src/UOp/Codec.idr"        10   2  0 0
  , MkFileBudget "compiler/uop/src/UOp/Value.idr"         2   3  0 0
  , MkFileBudget "compiler/uop/src/UOp/Eval.idr"          3  43  0 0
  , MkFileBudget "compiler/uop/src/UOp/Props.idr"         0   0  0 0
  , MkFileBudget "compiler/uop/src/UOp/Proofs.idr"        1  27  0 0
  , MkFileBudget "compiler/uop/src/UOp/LowerProofs.idr"   0   2  0 0
  , MkFileBudget "compiler/uop/src/UOp/WireProofs.idr"    1   3  0 0
  , MkFileBudget "compiler/uop/src/UOp/TargetProofs.idr" 10  49  0 0
  ]

checkMetric : String -> String -> Nat -> Nat -> List String
checkMetric path label actual cap =
  if actual <= cap then []
  else [path ++ ": " ++ label ++ " regressed to " ++ show actual ++ " (ceiling " ++ show cap ++ ")"]

readFileTotal : String -> IO (Either FileError String)
readFileTotal path = do
  Right buf <- createBufferFromFile path | Left err => pure (Left err)
  sz <- rawSize buf
  str <- getString buf 0 sz
  pure (Right str)

checkOne : FileBudget -> IO (Either String (FileCounts, FileCounts))
checkOne b = do
  Right txt <- readFileTotal b.path
    | Left err => pure (Left ("cannot read " ++ b.path ++ ": " ++ show err))
  let actual = countSource txt
      caps   = MkFileCounts b.maxStringToks b.maxNatToks b.maxStringly b.maxNatAliases
      errs   = checkMetric b.path "String tokens" actual.stringToks b.maxStringToks
            ++ checkMetric b.path "Nat tokens" actual.natToks b.maxNatToks
            ++ checkMetric b.path "Stringly error/map" actual.stringly b.maxStringly
            ++ checkMetric b.path "Nat ID aliases" actual.natAliases b.maxNatAliases
  case errs of
    [] => pure (Right (actual, caps))
    _  => pure (Left (unlines errs))

addCounts : FileCounts -> FileCounts -> FileCounts
addCounts a b =
  MkFileCounts
    (a.stringToks + b.stringToks)
    (a.natToks + b.natToks)
    (a.stringly + b.stringly)
    (a.natAliases + b.natAliases)

checkAll : List FileBudget -> FileCounts -> FileCounts -> List String -> IO (Either String String)
checkAll [] totAct totCap [] =
  pure (Right ("PASS: UOp core String/Nat-ID bounds | String="
    ++ show totAct.stringToks ++ "/" ++ show totCap.stringToks
    ++ ", Nat=" ++ show totAct.natToks ++ "/" ++ show totCap.natToks
    ++ ", StringlyErrMap=" ++ show totAct.stringly ++ "/" ++ show totCap.stringly
    ++ ", NatAliases=" ++ show totAct.natAliases ++ "/" ++ show totCap.natAliases))
checkAll [] _ _ errs = pure (Left (unlines (reverse errs)))
checkAll (b :: bs) totAct totCap errs = do
  res <- checkOne b
  case res of
    Left err => checkAll bs totAct totCap (err :: errs)
    Right (a, c) => checkAll bs (addCounts totAct a) (addCounts totCap c) errs

export
runBoundsCheck : IO (Either String String)
runBoundsCheck = checkAll coreBudgets (MkFileCounts 0 0 0 0) (MkFileCounts 0 0 0 0) []
