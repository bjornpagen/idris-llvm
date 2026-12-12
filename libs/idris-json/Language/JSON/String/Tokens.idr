-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen
module Language.JSON.String.Tokens

import Data.Maybe
import Text.Token

%default total

public export
data JSONStringTokenKind
  = JSTQuote
  | JSTChar
  | JSTSimpleEscape
  | JSTUnicodeEscape

public export
JSONStringToken : Type
JSONStringToken = Token JSONStringTokenKind

public export
Eq JSONStringTokenKind where
  (==) JSTQuote JSTQuote = True
  (==) JSTChar JSTChar = True
  (==) JSTSimpleEscape JSTSimpleEscape = True
  (==) JSTUnicodeEscape JSTUnicodeEscape = True
  (==) _ _ = False

export
literal : Char -> Bool
literal c = c /= '"' && c /= '\\' && ord c >= 0x20 &&
            (ord c < 0xd800 || ord c > 0xdfff)

simple : Char -> Maybe Char
simple '"' = Just '"'
simple '\\' = Just '\\'
simple '/' = Just '/'
simple 'b' = Just '\b'
simple 'f' = Just '\f'
simple 'n' = Just '\n'
simple 'r' = Just '\r'
simple 't' = Just '\t'
simple _ = Nothing

nibble : Char -> Maybe Int
nibble c =
  if c >= '0' && c <= '9' then Just (ord c - ord '0')
  else if c >= 'a' && c <= 'f' then Just (ord c - ord 'a' + 10)
  else if c >= 'A' && c <= 'F' then Just (ord c - ord 'A' + 10)
  else Nothing

unit : Char -> Char -> Char -> Char -> Maybe Int
unit a b c d = do
  w <- nibble a
  x <- nibble b
  y <- nibble c
  z <- nibble d
  pure (4096 * w + 256 * x + 16 * y + z)

-- Decode one scalar. A pair of UTF-16 escapes has a single Char value
-- and retains both escapes in the token's text.
decode : JSONStringTokenKind -> List Char -> Maybe Char
decode JSTChar [c] = if literal c then Just c else Nothing
decode JSTSimpleEscape ['\\', c] = simple c
decode JSTUnicodeEscape ['\\', 'u', a, b, c, d] = do
  n <- unit a b c d
  if n < 0xd800 || n > 0xdfff then Just (chr n) else Nothing
decode JSTUnicodeEscape ['\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h] = do
  hi <- unit a b c d
  lo <- unit e f g h
  guard (hi >= 0xd800 && hi <= 0xdbff && lo >= 0xdc00 && lo <= 0xdfff)
  pure (chr (0x10000 + (hi - 0xd800) * 1024 + (lo - 0xdc00)))
decode _ _ = Nothing

export
character : JSONStringToken -> Maybe Char
character (Tok kind text) = decode kind (unpack text)

public export
TokenKind JSONStringTokenKind where
  TokType JSTQuote = ()
  TokType JSTChar = Char
  TokType JSTSimpleEscape = Char
  TokType JSTUnicodeEscape = Char

  tokValue JSTQuote = const ()
  tokValue JSTChar = fromMaybe '\NUL' . decode JSTChar . unpack
  tokValue JSTSimpleEscape = fromMaybe '\NUL' . decode JSTSimpleEscape . unpack
  tokValue JSTUnicodeEscape = fromMaybe '\NUL' . decode JSTUnicodeEscape . unpack
