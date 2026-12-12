-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen
module Language.JSON.String.Lexer

import Data.Nat
import Language.JSON.String.Tokens
import Text.Lexer

%default total

export
quo : Lexer
quo = is '"'

export
esc : Lexer -> Lexer
esc = escape (is '\\')

unicodeEscape : Lexer
unicodeEscape =
  let start = esc (is 'u')
      lead : Lexer = like 'd' <+> oneOf "89ABab"
      trail : Lexer = like 'd' <+> oneOf "CDEFcdef"
      pair : Lexer = lead <+> hexDigit <+> hexDigit <+> start <+> trail <+> hexDigit <+> hexDigit
      single : Lexer = reject (lead <|> trail) <+> count (exactly 4) hexDigit
   in start <+> (pair <|> single)

-- Bounded lexing needs a token per character. A string value can consume
-- a whole run of ordinary characters between the same escape boundaries.
export
stringRules : (Lexer, String -> a) -> (JSONStringToken -> a) -> TokenMap a
stringRules raw emit =
  [ raw
  , (quo, emit . Tok JSTQuote)
  , (unicodeEscape, emit . Tok JSTUnicodeEscape)
  , (esc (oneOf "\"\\/bfnrt"), emit . Tok JSTSimpleEscape)
  ]

export
lexString : String -> Maybe (List (WithBounds JSONStringToken))
lexString x = case lex (stringRules (pred literal, Tok JSTChar) id) x of
  (toks, _, _, "") => Just toks
  _ => Nothing
