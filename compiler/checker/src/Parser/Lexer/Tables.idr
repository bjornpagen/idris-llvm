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
import Data.Nat.Order.Properties
import Data.So

%default total

------------------------------------------------------------------------------
-- Erased slice/progress proofs (shared by all byte-level lexers & decoders)
------------------------------------------------------------------------------

public export
0 shrinkRemLT : (n, p, q : Nat) -> LT p q -> LTE q n -> LT (minus n q) (minus n p)
shrinkRemLT Z _ _ (LTESucc _) fits = absurd fits
shrinkRemLT (S k) Z (S q) (LTESucc _) (LTESucc _) = LTESucc (minusLTE q k)
shrinkRemLT (S k) (S p) (S q) (LTESucc lt) (LTESucc fits) = shrinkRemLT k p q lt fits

public export
0 addMinusEq : (p, q : Nat) -> LTE p q -> p + minus q p = q
addMinusEq p q le = trans (plusCommutative p (minus q p)) (plusMinusLte p q le)

public export
0 sliceFits : (p, q, n : Nat) -> LTE p q -> LTE q n -> LTE (p + minus q p) n
sliceFits p q n le qle = replace {p = \m => LTE m n} (sym (addMinusEq p q le)) qle

||| Apply a proved byte-slice matcher `f` to half-open range `[p, q)` inside `Vector n Bits8`.
public export %inline
matchSlice : {n : Nat} ->
             (Vector n Bits8 -> (off, len : Nat) -> (0 fits : LTE (off + len) n) -> Maybe a) ->
             Vector n Bits8 -> (p, q : Nat) -> Maybe a
matchSlice {n} f src p q =
  case choose (p < S q) of
    Left pq => case choose (q < S n) of
      Left qn => f src p (minus q p)
                   (sliceFits p q n (fromLteSucc (ltOpReflectsLT p (S q) pq))
                                    (fromLteSucc (ltOpReflectsLT q (S n) qn)))
      Right _ => Nothing
    Right _ => Nothing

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

||| True iff bytes `[p, p + 2)` equal `(b0, b1)` within `n` (zero allocation).
public export %inline
match2 : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> Bits8 -> Bool
match2 {n} src p b0 b1 =
  S p < n && peekByte src p == b0 && peekByte src (S p) == b1

||| True iff bytes `[p, p + 3)` equal `(b0, b1, b2)` within `n` (zero allocation).
public export %inline
match3 : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> Bits8 -> Bits8 -> Bool
match3 {n} src p b0 b1 b2 =
  p + 2 < n && peekByte src p == b0 && peekByte src (S p) == b1 && peekByte src (p + 2) == b2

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
-- Exact UTF-8 scalar validation and non-ASCII classification helpers
------------------------------------------------------------------------------

||| Validated UTF-8 byte width of a Unicode scalar (1..4).
||| Ill-formed bytes report `W1` so recovery steps by one byte without
||| swallowing a following ASCII delimiter or valid token.
public export
data ScalarWidth = W1 | W2 | W3 | W4

public export %inline
scalarWidthNat : ScalarWidth -> Nat
scalarWidthNat W1 = 1
scalarWidthNat W2 = 2
scalarWidthNat W3 = 3
scalarWidthNat W4 = 4

public export %inline
isUtf8Cont : Bits8 -> Bool
isUtf8Cont b = (b .&. 0xC0) == 0x80

||| Exact RFC 3629 UTF-8 scalar width at `p` with lead byte `b0` (rejects
||| overlong encodings, UTF-16 surrogates U+D800..U+DFFF, values > U+10FFFF,
||| truncated sequences, stray continuation bytes, and bytes 0xF5..0xFF).
public export
utf8ScalarWidth : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> ScalarWidth
utf8ScalarWidth {n} src p b0 =
  if b0 < 0x80 then W1
  else if b0 >= 0xC2 && b0 <= 0xDF then
    if S p < n && isUtf8Cont (peekByte src (S p)) then W2 else W1
  else if b0 == 0xE0 then
    if p + 2 < n && let b1 = peekByte src (S p) in b1 >= 0xA0 && b1 <= 0xBF && isUtf8Cont (peekByte src (p + 2))
      then W3 else W1
  else if (b0 >= 0xE1 && b0 <= 0xEC) || (b0 >= 0xEE && b0 <= 0xEF) then
    if p + 2 < n && isUtf8Cont (peekByte src (S p)) && isUtf8Cont (peekByte src (p + 2))
      then W3 else W1
  else if b0 == 0xED then
    if p + 2 < n && let b1 = peekByte src (S p) in b1 >= 0x80 && b1 <= 0x9F && isUtf8Cont (peekByte src (p + 2))
      then W3 else W1
  else if b0 == 0xF0 then
    if p + 3 < n && let b1 = peekByte src (S p) in b1 >= 0x90 && b1 <= 0xBF
                      && isUtf8Cont (peekByte src (p + 2)) && isUtf8Cont (peekByte src (p + 3))
      then W4 else W1
  else if b0 >= 0xF1 && b0 <= 0xF3 then
    if p + 3 < n && isUtf8Cont (peekByte src (S p)) && isUtf8Cont (peekByte src (p + 2))
                      && isUtf8Cont (peekByte src (p + 3))
      then W4 else W1
  else if b0 == 0xF4 then
    if p + 3 < n && let b1 = peekByte src (S p) in b1 >= 0x80 && b1 <= 0x8F
                      && isUtf8Cont (peekByte src (p + 2)) && isUtf8Cont (peekByte src (p + 3))
      then W4 else W1
  else W1

||| True iff the UTF-8 scalar at `p` (with lead byte `b0 >= 0x80`) is `U+00A0` (NBSP).
public export %inline
isUtf8Nbsp : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> Bool
isUtf8Nbsp {n} src p b0 = b0 == 0xC2 && (S p < n) && peekByte src (S p) == 0xA0

||| True iff the bytes at `p` (with lead byte `b0 >= 0x80`) form a well-formed
||| UTF-8 Unicode scalar with code point > 160 (U+00A1..U+10FFFF).
public export %inline
isUtf8Above160 : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> Bool
isUtf8Above160 src p b0 =
  case utf8ScalarWidth src p b0 of
    W1 => False
    W2 => b0 >= 0xC3 || peekByte src (S p) > 0xA0
    W3 => True
    W4 => True
