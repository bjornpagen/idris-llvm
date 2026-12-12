-- SPDX-License-Identifier: BSD-3-Clause
-- Adapted from Idris 2 contrib, Language.JSON.Tokens.
-- Copyright (c) 2020 Edwin Brady, School of Computer Science, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen
module Language.JSON.Tokens

import Data.Maybe
import Language.JSON.String
import Text.Token
import Text.Lexer
import Text.Bounded

%default total

public export
strTrue : String
strTrue = "true"

public export
strFalse : String
strFalse = "false"

public export
data Bracket = Open | Close

public export
Eq Bracket where
  (==) Open Open = True
  (==) Close Close = True
  (==) _ _ = False

public export
data Punctuation
  = Comma
  | Colon
  | Square Bracket
  | Curly Bracket

public export
Eq Punctuation where
  (==) Comma Comma = True
  (==) Colon Colon = True
  (==) (Square b1) (Square b2) = b1 == b2
  (==) (Curly b1) (Curly b2) = b1 == b2
  (==) _ _ = False

public export
data JSONTokenKind
  = JTBoolean
  | JTNumber
  | JTString
  | JTNull
  | JTPunct Punctuation
  | JTIgnore

public export
JSONToken : Type
JSONToken = Token JSONTokenKind

public export
Eq JSONTokenKind where
  (==) JTBoolean JTBoolean = True
  (==) JTNumber JTNumber = True
  (==) JTString JTString = True
  (==) JTNull JTNull = True
  (==) JTIgnore JTIgnore = True
  (==) (JTPunct p1) (JTPunct p2) = p1 == p2
  (==) _ _ = False

export
jsonSpace : Char -> Bool
jsonSpace c = c == ' ' || c == '\t' || c == '\r' || c == '\n'

-- A caller can construct a Token directly. Use the same decimal grammar at
-- both boundaries before asking the host to convert any text to a Double.
export
numberLit : Lexer
numberLit =
  let decimal = range '0' '9'
      whole = is '0' <|> range '1' '9' <+> many decimal
      frac = is '.' <+> some decimal
      exponent = oneOf "eE" <+> opt (oneOf "+-") <+> some decimal
   in opt (is '-') <+> whole <+> opt frac <+> opt exponent <+> reject decimal

decimalValue : String -> Maybe Double
decimalValue raw = case scan numberLit [] (unpack raw) of
  -- JSON accepts either exponent marker. Idris numeric text uses a
  -- lowercase marker and treats integer -0 as zero without a sign.
  Just (rev, []) => Just $ case raw of
    "-0" => negate 0.0
    _ => cast (if elem 'E' rev then pack (foldl (\acc, c => toLower c :: acc) [] rev) else raw)
  _ => Nothing

-- Expose the conversion result through TokenKind, including overflow.
-- Only finite results can enter a parsed JSON document.
export
readNumber : String -> Maybe Double
readNumber raw = do
  n <- decimalValue raw
  guard (n - n == 0.0)
  pure n

public export
TokenKind JSONTokenKind where
  TokType JTBoolean = Bool
  TokType JTNumber = Double
  TokType JTString = Maybe String
  TokType JTNull = ()
  TokType (JTPunct _) = ()
  TokType JTIgnore = ()

  tokValue JTBoolean x = x == strTrue
  tokValue JTNumber x = fromMaybe 0.0 (decimalValue x)
  tokValue JTString x = stringValue x
  tokValue JTNull _ = ()
  tokValue (JTPunct _) _ = ()
  tokValue JTIgnore _ = ()

export
ignored : WithBounds JSONToken -> Bool
ignored (MkBounded (Tok JTIgnore _) _ _) = True
ignored _ = False
