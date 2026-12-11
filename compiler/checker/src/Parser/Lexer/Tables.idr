-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Branchless 256-byte classification tables and UTF-8 byte helpers for the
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
-- Lead byte dispatch classes (0..22)
------------------------------------------------------------------------------

public export CL_OTHER    : Bits8; CL_OTHER    = 0
public export CL_SPACE    : Bits8; CL_SPACE    = 1
public export CL_ALPHA_LO : Bits8; CL_ALPHA_LO = 2
public export CL_ALPHA_HI : Bits8; CL_ALPHA_HI = 3
public export CL_DIGIT    : Bits8; CL_DIGIT    = 4
public export CL_DASH     : Bits8; CL_DASH     = 5
public export CL_LBRACE   : Bits8; CL_LBRACE   = 6
public export CL_BAR      : Bits8; CL_BAR      = 7
public export CL_HASH     : Bits8; CL_HASH     = 8
public export CL_DQUOTE   : Bits8; CL_DQUOTE   = 9
public export CL_SQUOTE   : Bits8; CL_SQUOTE   = 10
public export CL_DOT      : Bits8; CL_DOT      = 11
public export CL_PERCENT  : Bits8; CL_PERCENT  = 12
public export CL_QMARK    : Bits8; CL_QMARK    = 13
public export CL_AT       : Bits8; CL_AT       = 14
public export CL_BACKTICK : Bits8; CL_BACKTICK = 15
public export CL_LBRACK   : Bits8; CL_LBRACK   = 16
public export CL_LPAREN   : Bits8; CL_LPAREN   = 17
public export CL_COMMA    : Bits8; CL_COMMA    = 18
public export CL_SEMI     : Bits8; CL_SEMI     = 19
public export CL_UNDER    : Bits8; CL_UNDER    = 20
public export CL_OP       : Bits8; CL_OP       = 21
public export CL_UTF8     : Bits8; CL_UTF8     = 22

------------------------------------------------------------------------------
-- Per-byte bitmask flags (single 256-byte table answers 8 predicates)
------------------------------------------------------------------------------

public export FLAG_IDENT_TRAIL : Bits8; FLAG_IDENT_TRAIL = 0x01
public export FLAG_ALPHA       : Bits8; FLAG_ALPHA       = 0x02
public export FLAG_UPPER       : Bits8; FLAG_UPPER       = 0x04
public export FLAG_DIGIT       : Bits8; FLAG_DIGIT       = 0x08
public export FLAG_HEX         : Bits8; FLAG_HEX         = 0x10
public export FLAG_OCT         : Bits8; FLAG_OCT         = 0x20
public export FLAG_SPACE       : Bits8; FLAG_SPACE       = 0x40
public export FLAG_OP          : Bits8; FLAG_OP          = 0x80

classifyLead : Bits8 -> Bits8
classifyLead b =
  if b >= 0x80 then CL_UTF8
  else if b >= 97 && b <= 122 then CL_ALPHA_LO
  else if b >= 65 && b <= 90  then CL_ALPHA_HI
  else if b >= 48 && b <= 57  then CL_DIGIT
  else case b of
    9  => CL_SPACE    -- '\t'
    10 => CL_SPACE    -- '\n'
    11 => CL_SPACE    -- '\v'
    12 => CL_SPACE    -- '\f'
    13 => CL_SPACE    -- '\r'
    32 => CL_SPACE    -- ' '
    45 => CL_DASH     -- '-'
    123 => CL_LBRACE  -- '{'
    124 => CL_BAR     -- '|'
    35 => CL_HASH     -- '#'
    34 => CL_DQUOTE   -- '"'
    39 => CL_SQUOTE   -- '\''
    46 => CL_DOT      -- '.'
    37 => CL_PERCENT  -- '%'
    63 => CL_QMARK    -- '?'
    64 => CL_AT       -- '@'
    96 => CL_BACKTICK -- '`'
    91 => CL_LBRACK   -- '['
    40 => CL_LPAREN   -- '('
    44 => CL_COMMA    -- ','
    59 => CL_SEMI     -- ';'
    95 => CL_UNDER    -- '_'
    _  => if isOpByte b then CL_OP else CL_OTHER

classifyFlags : Bits8 -> Bits8
classifyFlags b =
  let isLo    = b >= 97 && b <= 122
      isUp    = b >= 65 && b <= 90
      isAlp   = isLo || isUp
      isDig   = b >= 48 && b <= 57
      isOct   = b >= 48 && b <= 55
      isHex   = isDig || (b >= 97 && b <= 102) || (b >= 65 && b <= 70)
      isSp    = b == 32 || (b >= 9 && b <= 13)
      isTrail = isAlp || isDig || b == 95 || b == 39
      isOp    = isOpByte b
      f0 : Bits8 = if isTrail then FLAG_IDENT_TRAIL else 0
      f1 : Bits8 = if isAlp   then f0 .|. FLAG_ALPHA else f0
      f2 : Bits8 = if isUp    then f1 .|. FLAG_UPPER else f1
      f3 : Bits8 = if isDig   then f2 .|. FLAG_DIGIT else f2
      f4 : Bits8 = if isHex   then f3 .|. FLAG_HEX   else f3
      f5 : Bits8 = if isOct   then f4 .|. FLAG_OCT   else f4
      f6 : Bits8 = if isSp    then f5 .|. FLAG_SPACE else f5
  in if isOp then f6 .|. FLAG_OP else f6

classifyHex : Bits8 -> Bits8
classifyHex b =
  if b >= 48 && b <= 57 then b - 48
  else if b >= 97 && b <= 102 then b - 87
  else if b >= 65 && b <= 70  then b - 55
  else 0xFF

public export
leadClassTable : Vector 256 Bits8
leadClassTable = tabulate [<256] (\[<i] => classifyLead (cast (finToNat i)))

public export
charFlagsTable : Vector 256 Bits8
charFlagsTable = tabulate [<256] (\[<i] => classifyFlags (cast (finToNat i)))

public export
hexValTable : Vector 256 Bits8
hexValTable = tabulate [<256] (\[<i] => classifyHex (cast (finToNat i)))

public export %inline
fin256 : Bits8 -> Fin 256
fin256 b =
  let k : Nat = cast b in
  case choose (k < 256) of
    Left below => natToFinLt k @{below}
    Right _    => FZ

public export %inline
leadClass : Bits8 -> Bits8
leadClass b = index1 leadClassTable (fin256 b)

public export %inline
charFlags : Bits8 -> Bits8
charFlags b = index1 charFlagsTable (fin256 b)

public export %inline
hexVal : Bits8 -> Bits8
hexVal b = index1 hexValTable (fin256 b)

public export %inline
hasFlag : Bits8 -> Bits8 -> Bool
hasFlag b mask = (charFlags b .&. mask) /= 0

public export %inline
isAsciiSpace : Bits8 -> Bool
isAsciiSpace b = hasFlag b FLAG_SPACE

public export %inline
isAsciiDigit : Bits8 -> Bool
isAsciiDigit b = hasFlag b FLAG_DIGIT

public export %inline
isAsciiHex : Bits8 -> Bool
isAsciiHex b = hasFlag b FLAG_HEX

public export %inline
isAsciiOct : Bits8 -> Bool
isAsciiOct b = hasFlag b FLAG_OCT

public export %inline
isAsciiAlpha : Bits8 -> Bool
isAsciiAlpha b = hasFlag b FLAG_ALPHA

public export %inline
isAsciiAlphaNum : Bits8 -> Bool
isAsciiAlphaNum b = hasFlag b (FLAG_ALPHA .|. FLAG_DIGIT)

public export %inline
isAsciiIdentStart : Bits8 -> Bool
isAsciiIdentStart b = b == 95 || hasFlag b FLAG_ALPHA

public export %inline
isAsciiCapStart : Bits8 -> Bool
isAsciiCapStart b = b == 95 || hasFlag b FLAG_UPPER

public export %inline
isAsciiIdentTrail : Bits8 -> Bool
isAsciiIdentTrail b = hasFlag b FLAG_IDENT_TRAIL

public export %inline
isAsciiIdentTrailDash : Bits8 -> Bool
isAsciiIdentTrailDash b = b == 45 || hasFlag b FLAG_IDENT_TRAIL

------------------------------------------------------------------------------
-- UTF-8 byte-width and non-ASCII classification helpers
------------------------------------------------------------------------------

||| Number of UTF-8 bytes in a scalar starting with lead byte `b0` (1..4).
public export %inline
utf8Width : Bits8 -> Nat
utf8Width b0 =
  if b0 < 0x80 then 1
  else if b0 < 0xE0 then 2
  else if b0 < 0xF0 then 3
  else 4

||| Safe byte read at offset `p` in `Vector n Bits8`, returning `0` at/past EOF.
public export %inline
peekByte : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8
peekByte {n} src p = case choose (p < n) of
  Left below => index1 src (natToFinLt p @{below})
  Right _    => 0

||| True iff the UTF-8 scalar at `p` (with lead byte `b0 >= 0x80`) is `U+00A0` (NBSP).
public export %inline
isUtf8Nbsp : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> Bool
isUtf8Nbsp {n} src p b0 = b0 == 0xC2 && (S p < n) && peekByte src (S p) == 0xA0

||| True iff the UTF-8 scalar at `p` (with lead byte `b0 >= 0x80`) has code point > 160.
||| In UTF-8: all lead bytes >= 0xC3 are >= U+00C0 > 160; for 0xC2, b1 > 0xA0 iff > 160.
public export %inline
isUtf8Above160 : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> Bool
isUtf8Above160 {n} src p b0 =
  b0 >= 0xC3 || (b0 == 0xC2 && (S p < n) && peekByte src (S p) > 0xA0)

||| Byte length of the scalar starting at `p`, clamped to `minus n p` (at least 1 when `p < n`).
public export %inline
scalarStep : (n, p : Nat) -> Bits8 -> Nat
scalarStep n p b0 =
  let w = utf8Width b0
      rem = minus n p
  in if w <= rem then w else rem
