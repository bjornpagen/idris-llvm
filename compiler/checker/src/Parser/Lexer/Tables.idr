-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Byte classification and UTF-8 byte helpers for the
||| flat DFA lexers (`Parser.Lexer.DFA`, `Parser.Lexer.Package`,
||| `Libraries.Text.Literate`, `Parser.Support.Escaping`).
module Parser.Lexer.Tables

import Array
import Core.Name.Known
import Data.Bits
import Data.Nat
import Data.So

%default total

------------------------------------------------------------------------------
-- Lead byte dispatch classes (closed 23-way minterm sum: unboxed tag 0..22)
------------------------------------------------------------------------------

public export
data LeadClass
  = ClOther
  | ClSpace
  | ClAlphaLo
  | ClAlphaHi
  | ClDigit
  | ClDash
  | ClLBrace
  | ClBar
  | ClHash
  | ClDQuote
  | ClSQuote
  | ClDot
  | ClPercent
  | ClQMark
  | ClAt
  | ClBacktick
  | ClLBrack
  | ClLParen
  | ClComma
  | ClSemi
  | ClUnder
  | ClOp
  | ClUtf8

public export %inline
leadClass : Bits8 -> LeadClass
leadClass b =
  if b >= 0x80 then ClUtf8
  else if b >= 97 && b <= 122 then ClAlphaLo
  else if b >= 65 && b <= 90  then ClAlphaHi
  else if b >= 48 && b <= 57  then ClDigit
  else case b of
    9   => ClSpace    -- '\t'
    10  => ClSpace    -- '\n'
    11  => ClSpace    -- '\v'
    12  => ClSpace    -- '\f'
    13  => ClSpace    -- '\r'
    32  => ClSpace    -- ' '
    45  => ClDash     -- '-'
    123 => ClLBrace   -- '{'
    124 => ClBar      -- '|'
    35  => ClHash     -- '#'
    34  => ClDQuote   -- '"'
    39  => ClSQuote   -- '\''
    46  => ClDot      -- '.'
    37  => ClPercent  -- '%'
    63  => ClQMark    -- '?'
    64  => ClAt       -- '@'
    96  => ClBacktick -- '`'
    91  => ClLBrack   -- '['
    40  => ClLParen   -- '('
    44  => ClComma    -- ','
    59  => ClSemi     -- ';'
    95  => ClUnder    -- '_'
    _   => if isOpChar (cast b) then ClOp else ClOther

public export %inline
hexVal : Bits8 -> Bits8
hexVal b =
  if b >= 48 && b <= 57 then b - 48
  else if b >= 97 && b <= 102 then b - 87
  else if b >= 65 && b <= 70  then b - 55
  else 0xFF

public export %inline
isAsciiSpace : Bits8 -> Bool
isAsciiSpace b = b == 32 || (b >= 9 && b <= 13)

public export %inline
isAsciiDigit : Bits8 -> Bool
isAsciiDigit b = b >= 48 && b <= 57

public export %inline
isAsciiHex : Bits8 -> Bool
isAsciiHex b = hexVal b < 16

public export %inline
isAsciiOct : Bits8 -> Bool
isAsciiOct b = b >= 48 && b <= 55

public export %inline
isAsciiOp : Bits8 -> Bool
isAsciiOp b = isOpChar (cast b)

public export %inline
isAsciiUpper : Bits8 -> Bool
isAsciiUpper b = b >= 65 && b <= 90

public export %inline
isAsciiAlpha : Bits8 -> Bool
isAsciiAlpha b = (b >= 97 && b <= 122) || isAsciiUpper b

public export %inline
isAsciiAlphaNum : Bits8 -> Bool
isAsciiAlphaNum b = isAsciiAlpha b || isAsciiDigit b

public export %inline
isAsciiIdentStart : Bits8 -> Bool
isAsciiIdentStart b = b == 95 || isAsciiAlpha b

public export %inline
isAsciiCapStart : Bits8 -> Bool
isAsciiCapStart b = b == 95 || isAsciiUpper b

------------------------------------------------------------------------------
-- Safe byte reads, zero-allocation prefix matchers, and control escapes
------------------------------------------------------------------------------

||| Safe byte read at offset `p` in `Vector n Bits8`, returning `0` at/past EOF.
public export %inline
peekByte : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8
peekByte {n} src p = case choose (p < n) of
  Left below => index1 src (natToFinLt p @{below})
  Right _    => 0

||| True iff bytes at `p` start with `k` copies of byte `ch`.
public export
matchRepeat : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> (k : Nat) -> Bool
matchRepeat _ _ _ Z = True
matchRepeat {n} src p ch (S k) =
  p < n && peekByte src p == ch && matchRepeat src (S p) ch k

||| The ASCII control character an escape names, by the first three bytes after
||| the backslash: the name's length and the character. 3-byte names come before
||| 2-byte ones, so `SOH` wins over `SO`. Past the end of its text a reader gives
||| 0, which is in no name.
public export
controlEscape : (b0, b1, b2 : Bits8) -> Maybe (Nat, Bits8)
controlEscape 78 85 76 = Just (3, 0)   -- NUL
controlEscape 83 79 72 = Just (3, 1)   -- SOH
controlEscape 83 84 88 = Just (3, 2)   -- STX
controlEscape 69 84 88 = Just (3, 3)   -- ETX
controlEscape 69 79 84 = Just (3, 4)   -- EOT
controlEscape 69 78 81 = Just (3, 5)   -- ENQ
controlEscape 65 67 75 = Just (3, 6)   -- ACK
controlEscape 66 69 76 = Just (3, 7)   -- BEL
controlEscape 68 76 69 = Just (3, 16)  -- DLE
controlEscape 68 67 49 = Just (3, 17)  -- DC1
controlEscape 68 67 50 = Just (3, 18)  -- DC2
controlEscape 68 67 51 = Just (3, 19)  -- DC3
controlEscape 68 67 52 = Just (3, 20)  -- DC4
controlEscape 78 65 75 = Just (3, 21)  -- NAK
controlEscape 83 89 78 = Just (3, 22)  -- SYN
controlEscape 69 84 66 = Just (3, 23)  -- ETB
controlEscape 67 65 78 = Just (3, 24)  -- CAN
controlEscape 83 85 66 = Just (3, 26)  -- SUB
controlEscape 69 83 67 = Just (3, 27)  -- ESC
controlEscape 68 69 76 = Just (3, 127) -- DEL
controlEscape 66 83 _  = Just (2, 8)   -- BS
controlEscape 72 84 _  = Just (2, 9)   -- HT
controlEscape 76 70 _  = Just (2, 10)  -- LF
controlEscape 86 84 _  = Just (2, 11)  -- VT
controlEscape 70 70 _  = Just (2, 12)  -- FF
controlEscape 67 82 _  = Just (2, 13)  -- CR
controlEscape 83 79 _  = Just (2, 14)  -- SO
controlEscape 83 73 _  = Just (2, 15)  -- SI
controlEscape 69 77 _  = Just (2, 25)  -- EM
controlEscape 70 83 _  = Just (2, 28)  -- FS
controlEscape 71 83 _  = Just (2, 29)  -- GS
controlEscape 82 83 _  = Just (2, 30)  -- RS
controlEscape 85 83 _  = Just (2, 31)  -- US
controlEscape 83 80 _  = Just (2, 32)  -- SP
controlEscape _ _ _ = Nothing

------------------------------------------------------------------------------
-- Non-ASCII classification helpers
------------------------------------------------------------------------------

||| True iff the UTF-8 scalar at `p` (with lead byte `b0 >= 0x80`) is `U+00A0` (NBSP).
public export %inline
isUtf8Nbsp : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> Bool
isUtf8Nbsp {n} src p b0 = b0 == 0xC2 && (S p < n) && peekByte src (S p) == 0xA0
