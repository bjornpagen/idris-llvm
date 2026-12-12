-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen
module Language.JSON.String.Parser

import Language.JSON.String.Lexer
import Language.JSON.String.Tokens
import Text.Lexer

%default total

-- A caller can supply separate UTF-16 code unit tokens. Lexed pairs
-- already have a single token spanning both escapes.
splitPair : JSONStringToken -> JSONStringToken -> Maybe Char
splitPair (Tok JSTUnicodeEscape a) (Tok JSTUnicodeEscape b) = do
  guard (length a == 6 && length b == 6)
  character (Tok JSTUnicodeEscape (a ++ b))
splitPair _ _ = Nothing

data Piece = RawChars String | Single JSONStringToken
data State = Start | Body (List String) | Pending (List String) JSONStringToken | End String

step : State -> Piece -> Maybe State
step Start (Single (Tok JSTQuote "\"")) = Just (Body [])
step (Body acc) (Single (Tok JSTQuote "\"")) = Just (End (fastConcat (reverse acc)))
step (Body acc) (RawChars text) = Just (Body (text :: acc))
step (Body acc) (Single tok) = case character tok of
  Just c => Just (Body (pack [c] :: acc))
  Nothing => Just (Pending acc tok)
step (Pending acc hi) (Single lo) = do
  c <- splitPair hi lo
  pure (Body (pack [c] :: acc))
step _ _ = Nothing

finish : State -> Maybe String
finish (End s) = Just s
finish _ = Nothing

export
parseString : List (WithBounds JSONStringToken) -> Maybe String
parseString ts = foldlM (\s, t => step s (Single t.val)) Start ts >>= finish

pieces : TokenMap Piece
pieces = stringRules (some (pred literal), RawChars) Single

export
parseSource : String -> Maybe String
parseSource x = foldTokens pieces step Start x >>= finish
