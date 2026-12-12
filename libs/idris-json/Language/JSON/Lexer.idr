-- SPDX-License-Identifier: BSD-3-Clause
-- Adapted from Idris 2 contrib, Language.JSON.Lexer.
-- Copyright (c) 2020 Edwin Brady, School of Computer Science, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen
module Language.JSON.Lexer

import Language.JSON.String
import Text.Lexer

import public Language.JSON.Tokens

%default total

export
jsonTokenMap : TokenMap JSONToken
jsonTokenMap = toTokenMap $
  [ (some (pred jsonSpace), JTIgnore)
  , (is ',', JTPunct Comma)
  , (is ':', JTPunct Colon)
  , (is '[', JTPunct $ Square Open)
  , (is ']', JTPunct $ Square Close)
  , (is '{', JTPunct $ Curly Open)
  , (is '}', JTPunct $ Curly Close)
  , (exact "null", JTNull)
  , (exact strTrue <|> exact strFalse, JTBoolean)
  , (numberLit, JTNumber)
  , (permissiveStringLit, JTString)
  ]

export
lexJSON : String -> Maybe (List (WithBounds JSONToken))
lexJSON str
  = case lex jsonTokenMap str of
         (tokens, _, _, "") => Just tokens
         _ => Nothing
