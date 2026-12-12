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

classifyLead : Bits8 -> LeadClass
classifyLead b =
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
    _   => if isOpByte b then ClOp else ClOther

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
leadClassTable : Vector 256 LeadClass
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
leadClass : Bits8 -> LeadClass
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
isAsciiOp : Bits8 -> Bool
isAsciiOp b = hasFlag b FLAG_OP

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

||| Single authoritative matcher for all 34 ASCII control-character escape names
||| (`NUL`..`DEL`), returning `(byteLen, asciiByte)`. Tries 3-byte names before
||| 2-byte names so `SOH` wins over `SO`. Shared by `Parser.Lexer.DFA` and
||| `Parser.Support.Escaping`.
public export
matchControlEscape : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Maybe (Nat, Bits8)
matchControlEscape {n} src p =
  if p + 2 > n then Nothing
  else let b0 = peekByte src p
           b1 = peekByte src (S p)
           m3 : Maybe Bits8 =
             if p + 3 <= n then
               case (b0, b1, peekByte src (p + 2)) of
                 (78, 85, 76) => Just 0   -- NUL
                 (83, 79, 72) => Just 1   -- SOH
                 (83, 84, 88) => Just 2   -- STX
                 (69, 84, 88) => Just 3   -- ETX
                 (69, 79, 84) => Just 4   -- EOT
                 (69, 78, 81) => Just 5   -- ENQ
                 (65, 67, 75) => Just 6   -- ACK
                 (66, 69, 76) => Just 7   -- BEL
                 (68, 76, 69) => Just 16  -- DLE
                 (68, 67, 49) => Just 17  -- DC1
                 (68, 67, 50) => Just 18  -- DC2
                 (68, 67, 51) => Just 19  -- DC3
                 (68, 67, 52) => Just 20  -- DC4
                 (78, 65, 75) => Just 21  -- NAK
                 (83, 89, 78) => Just 22  -- SYN
                 (69, 84, 66) => Just 23  -- ETB
                 (67, 65, 78) => Just 24  -- CAN
                 (83, 85, 66) => Just 26  -- SUB
                 (69, 83, 67) => Just 27  -- ESC
                 (68, 69, 76) => Just 127 -- DEL
                 _            => Nothing
             else Nothing
       in case m3 of
            Just c3 => Just (3, c3)
            Nothing =>
              case (b0, b1) of
                (66, 83) => Just (2, 8)  -- BS
                (72, 84) => Just (2, 9)  -- HT
                (76, 70) => Just (2, 10) -- LF
                (86, 84) => Just (2, 11) -- VT
                (70, 70) => Just (2, 12) -- FF
                (67, 82) => Just (2, 13) -- CR
                (83, 79) => Just (2, 14) -- SO
                (83, 73) => Just (2, 15) -- SI
                (69, 77) => Just (2, 25) -- EM
                (70, 83) => Just (2, 28) -- FS
                (71, 83) => Just (2, 29) -- GS
                (82, 83) => Just (2, 30) -- RS
                (85, 83) => Just (2, 31) -- US
                (83, 80) => Just (2, 32) -- SP
                _        => Nothing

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

||| Byte length of the scalar starting at `p`, clamped to `minus n p` (kept for
||| `Libraries.Text.Literate`; byte-level lexers use exact `utf8ScalarWidth`).
public export %inline
scalarStep : (n, p : Nat) -> Bits8 -> Nat
scalarStep n p b0 =
  let w : Nat = if b0 < 0x80 then 1
                else if b0 < 0xC2 then 1
                else if b0 < 0xE0 then 2
                else if b0 < 0xF0 then 3
                else if b0 <= 0xF4 then 4
                else 1
      rem = minus n p
  in if w <= rem then w else rem
