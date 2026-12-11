-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Zero-copy byte-table DFA lexer for Idris 2 source files.
|||
||| Scans immutable UTF-8 `SourceBytes` directly into a flat Structure-of-Arrays
||| `RawTokenTape` in one linear pass:
|||   - Zero `List Char` / `fastUnpack`
|||   - Zero `Recognise` regex interpreter or `MemoDelay` thunks
|||   - Zero `String` allocation for whitespace, comments, keywords, reserved
|||     symbols, pragmas, 32-bit integers, identifiers, or operators
|||   - O(1) 256-byte table dispatch on every lead byte
|||   - Explicit group stack for exact `ComposeNotClosing` diagnostics
module Parser.Lexer.DFA

import Array
import Control.WellFounded
import Data.Bits
import Data.Buffer
import Data.Nat
import Data.Nat.Order.Properties
import Data.Singleton
import Data.So
import Libraries.Text.Bounded
import Linear.Bytes
import Linear.Notation
import Linear.Vec
import Parser.Lexer.Pragma
import Parser.Lexer.Reserved
import Parser.Lexer.Tables
import Parser.Lexer.Tape

%default total

------------------------------------------------------------------------------
-- Proof helpers (all erased at quantity 0)
------------------------------------------------------------------------------

0 shrinkRem : (n, p, q : Nat) -> LT p q -> LTE q n -> LT (minus n q) (minus n p)
shrinkRem Z _ _ (LTESucc _) fits = absurd fits
shrinkRem (S k) Z (S q) (LTESucc _) (LTESucc _) = LTESucc (minusLTE q k)
shrinkRem (S k) (S p) (S q) (LTESucc lt) (LTESucc fits) = shrinkRem k p q lt fits

0 addMinusEq : (p, q : Nat) -> LTE p q -> p + minus q p = q
addMinusEq p q le = trans (plusCommutative p (minus q p)) (plusMinusLte p q le)

0 sliceFits : (p, q, n : Nat) -> LTE p q -> LTE q n -> LTE (p + minus q p) n
sliceFits p q n le qle = replace {p = \m => LTE m n} (sym (addMinusEq p q le)) qle

------------------------------------------------------------------------------
-- Explicit group stack (replaces `Compose` closures)
------------------------------------------------------------------------------

data CloseKind
  = CloseParen
  | CloseIdiom
  | CloseBrace
  | CloseBracket
  | CloseInterp
  | CloseSingleStr Nat
  | CloseMultiStr  Nat

record GroupFrame where
  constructor MkGroupFrame
  kind    : CloseKind
  openSLC : Bits64
  openELC : Bits64

outerOpenLC : GroupFrame -> List GroupFrame -> Bits64
outerOpenLC top [] = top.openSLC
outerOpenLC _ (f :: fs) = outerOpenLC f fs

------------------------------------------------------------------------------
-- Linear SoA TapeBuilder: all 5 token columns share ONE length `n` and ONE
-- capacity `cap` (1 capacity check + 1 `Fin` slot per token instead of 5).
------------------------------------------------------------------------------

0 lteGrow : (n, cap, add : Nat) -> LTE n cap -> LTE (S n) (cap + S add)
lteGrow n cap add fits =
  replace {p = \m => LTE (S n) m} (plusSuccRightSucc cap add)
          (LTESucc (transitive fits (lteAddRight cap {m = add})))

data TapeBuilder : Type where
  MkTB :
    {0 bi, db, cm : Nat}
    -> (n       : Nat)
    -> (cap     : Nat)
    -> (0 fits  : LTE n cap)
    -> (1 tags    : LArray [<cap] Bits8)
    -> (1 aux     : LArray [<cap] Bits32)
    -> (1 byteOff : LArray [<cap] Bits32)
    -> (1 startLC : LArray [<cap] Bits64)
    -> (1 endLC   : LArray [<cap] Bits64)
    -> (1 bigs    : Vec bi Integer)
    -> (1 dbls    : Vec db Double)
    -> (1 cmtS    : Vec cm Bits64)
    -> (1 cmtE    : Vec cm Bits64)
    -> TapeBuilder

pushTok : TokTag -> Bits32 -> Bits32 -> Bits64 -> Bits64 -> (1 _ : TapeBuilder) -> TapeBuilder
pushTok tag ax off sLC eLC (MkTB n cap fits ts as os ss es bis dbs cs ce) =
  case choose (n < cap) of
    Left lt =>
      let 0 fits' : LTE (S n) cap = ltOpReflectsLT n cap lt
          slot : Fin cap = natToFinLT n {prf = fits'}
      in MkTB (S n) cap fits'
           (LArray.write1 ts slot tag)
           (LArray.write1 as slot ax)
           (LArray.write1 os slot off)
           (LArray.write1 ss slot sLC)
           (LArray.write1 es slot eLC)
           bis dbs cs ce
    Right _ =>
      let add : Nat = max 16 cap
          0 fits' : LTE (S n) (cap + S add) = lteGrow n cap add fits
          slot : Fin (cap + S add) = natToFinLT n {prf = fits'}
          ts' = LArray.write1 (LArray.grow (S add) 0 ts) slot tag
          as' = LArray.write1 (LArray.grow (S add) 0 as) slot ax
          os' = LArray.write1 (LArray.grow (S add) 0 os) slot off
          ss' = LArray.write1 (LArray.grow (S add) 0 ss) slot sLC
          es' = LArray.write1 (LArray.grow (S add) 0 es) slot eLC
      in MkTB (S n) (cap + S add) fits' ts' as' os' ss' es' bis dbs cs ce

pushBigIntTok : Integer -> Bits32 -> Bits64 -> Bits64 -> (1 _ : TapeBuilder) -> TapeBuilder
pushBigIntTok val off sLC eLC (MkTB n cap fits ts as os ss es bis dbs cs ce) =
  case Linear.Vec.size bis of
    Val biIdx # bis' =>
      pushTok TOK_BIG_INT (cast biIdx) off sLC eLC
        (MkTB n cap fits ts as os ss es (push bis' val) dbs cs ce)

pushDoubleTok : Double -> Bits32 -> Bits64 -> Bits64 -> (1 _ : TapeBuilder) -> TapeBuilder
pushDoubleTok val off sLC eLC (MkTB n cap fits ts as os ss es bis dbs cs ce) =
  case Linear.Vec.size dbs of
    Val dbIdx # dbs' =>
      pushTok TOK_DOUBLE (cast dbIdx) off sLC eLC
        (MkTB n cap fits ts as os ss es bis (push dbs' val) cs ce)

pushComment : Bits64 -> Bits64 -> (1 _ : TapeBuilder) -> TapeBuilder
pushComment sLC eLC (MkTB n cap fits ts as os ss es bis dbs cs ce) =
  MkTB n cap fits ts as os ss es bis dbs (push cs sLC) (push ce eLC)

dropBuilder : (1 _ : TapeBuilder) -> !* ()
dropBuilder (MkTB _ _ _ ts as os ss es bis dbs cs ce) =
  case LArray.freeze ts of
    MkBang _ => case LArray.freeze as of
      MkBang _ => case LArray.freeze os of
        MkBang _ => case LArray.freeze ss of
          MkBang _ => case LArray.freeze es of
            MkBang _ => case Linear.Vec.freeze bis of
              MkBang _ => case Linear.Vec.freeze dbs of
                MkBang _ => case Linear.Vec.freeze cs of
                  MkBang _ => case Linear.Vec.freeze ce of
                    MkBang _ => MkBang ()

freezeBuilder : SourceBytes -> (1 _ : TapeBuilder) -> !* RawTokenTape
freezeBuilder src (MkTB n _ fits ts as os ss es bis dbs cs ce) =
  case Linear.Vec.size bis of
    Val bi # bis' => case Linear.Vec.size dbs of
      Val db # dbs' => case Linear.Vec.size cs of
        Val cm # cs' => case LArray.freeze ts of
          MkBang tagsA => case LArray.freeze as of
            MkBang auxA => case LArray.freeze os of
              MkBang offA => case LArray.freeze ss of
                MkBang sLCA => case LArray.freeze es of
                  MkBang eLCA => case Linear.Vec.freeze bis' of
                    MkBang bigsV => case Linear.Vec.freeze dbs' of
                      MkBang dblsV => case Linear.Vec.freeze cs' of
                        MkBang cmtSV => case Linear.Vec.freeze ce of
                          MkBang cmtEV =>
                            MkBang (MkRawTokenTape n
                              (take n @{fits} tagsA)
                              (take n @{fits} auxA)
                              (take n @{fits} offA)
                              (take n @{fits} sLCA)
                              (take n @{fits} eLCA)
                              src bi bigsV db dblsV cm cmtSV cmtEV)

------------------------------------------------------------------------------
-- Low-level byte scanning helpers (zero allocation, pure loops over `Vector n Bits8`)
------------------------------------------------------------------------------

public export
record ScanPos where
  constructor MkScanPos
  pos  : Nat
  line : Int
  col  : Int

||| Advance `p` by one UTF-8 scalar, updating `(line, col)` identically to
||| `Tokenizer.endOf` (`'\n'` increments `line` and resets `col` to 0; all other
||| Unicode scalars increment `col` by 1).
public export %inline
stepScalar : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (line, col : Int) -> ScanPos
stepScalar {n} src p line col =
  let b = peekByte src p in
  if b == 10
    then MkScanPos (S p) (line + 1) 0
    else MkScanPos (p + scalarStep n p b) line (col + 1)

||| True iff bytes at `p` start with exact ASCII prefix `bs` (within `n`).
export
matchBytes : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> List Bits8 -> Bool
matchBytes _ _ [] = True
matchBytes {n} src p (b :: bs) =
  p < n && peekByte src p == b && matchBytes src (S p) bs

||| True iff bytes at `p` start with `k` copies of byte `ch`.
export
matchRepeat : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> (k : Nat) -> Bool
matchRepeat _ _ _ Z = True
matchRepeat {n} src p ch (S k) =
  p < n && peekByte src p == ch && matchRepeat src (S p) ch k

||| Count consecutive occurrences of ASCII byte `ch` starting at `p`.
export
countByte : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> (rem : Nat) -> Nat
countByte _ _ _ Z = 0
countByte src p ch (S r) =
  if peekByte src p == ch then S (countByte src (S p) ch r) else 0

||| Scan consecutive whitespace (`isSpace`: ASCII `0x09..0x0D, 0x20` and UTF-8 NBSP `0xC2 0xA0`).
export
skipSpaces : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (line, col : Int) -> (rem : Nat) -> ScanPos
skipSpaces _ p line col Z = MkScanPos p line col
skipSpaces src p line col (S r) =
  let b = peekByte src p in
  if b == 10 then skipSpaces src (S p) (line + 1) 0 r
  else if isAsciiSpace b then skipSpaces src (S p) line (col + 1) r
  else if b == 0xC2 && isUtf8Nbsp src p b then
    case r of
      Z    => MkScanPos p line col
      S r' => skipSpaces src (S (S p)) line (col + 1) r'
  else MkScanPos p line col

||| Scan until `'\n'` or EOF (not consuming `'\n'`), counting Unicode scalars into `col`.
export
scanToEOL : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (col : Int) -> (rem : Nat) -> (Nat, Int)
scanToEOL _ p col Z = (p, col)
scanToEOL {n} src p col (S r) =
  let b = peekByte src p in
  if b == 10 then (p, col)
  else if b < 0x80 then scanToEOL src (S p) (col + 1) r
  else if b < 0xE0 then
    case r of
      S r1 => scanToEOL src (p + 2) (col + 1) r1
      _    => (n, col + 1)
  else if b < 0xF0 then
    case r of
      S (S r2) => scanToEOL src (p + 3) (col + 1) r2
      _        => (n, col + 1)
  else
    case r of
      S (S (S r3)) => scanToEOL src (p + 4) (col + 1) r3
      _            => (n, col + 1)

||| Scan non-newline spaces (`manyUntil newline space`: `' '`, `'\t'`, `'\v'`, `'\f'`, NBSP;
||| stops before `'\r'` and `'\n'`).
skipInlineSpaces : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (col : Int) -> (rem : Nat) -> (Nat, Int)
skipInlineSpaces _ p col Z = (p, col)
skipInlineSpaces src p col (S r) =
  let b = peekByte src p in
  if b == 32 || b == 9 || b == 11 || b == 12
    then skipInlineSpaces src (S p) (col + 1) r
  else if b == 0xC2 && isUtf8Nbsp src p b then
    case r of
      Z    => (p, col)
      S r' => skipInlineSpaces src (S (S p)) (col + 1) r'
  else (p, col)

||| Match one newline (`\r\n`, `\r`, or `\n`) starting at `p`.
matchNewline : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (line, col : Int) -> Maybe ScanPos
matchNewline {n} src p line col =
  if p >= n then Nothing
  else let b = peekByte src p in
       if b == 10 then Just (MkScanPos (S p) (line + 1) 0)
       else if b == 13 then
         if S p < n && peekByte src (S p) == 10
           then Just (MkScanPos (S (S p)) (line + 1) 0)
           else Just (MkScanPos (S p) line (col + 1))
       else Nothing

||| Scan consecutive operator characters (`isOpByte`).
scanOpChars : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (rem : Nat) -> Nat
scanOpChars _ p Z = p
scanOpChars src p (S r) =
  if hasFlag (peekByte src p) FLAG_OP
    then scanOpChars src (S p) r
    else p

||| Scan consecutive decimal digits (`0-9`).
export
scanDigits : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (rem : Nat) -> Nat
scanDigits _ p Z = p
scanDigits src p (S r) =
  if isAsciiDigit (peekByte src p) then scanDigits src (S p) r else p

||| Scan identifier trailing characters (`isIdentTrailing Normal`), tracking UTF-8 scalar count.
export
scanIdentTail : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (col : Int) -> (rem : Nat) -> (Nat, Int)
scanIdentTail _ p col Z = (p, col)
scanIdentTail {n} src p col (S r) =
  let b = peekByte src p in
  if b < 0x80 then
    if isAsciiIdentTrail b
      then scanIdentTail src (S p) (col + 1) r
      else (p, col)
  else if isUtf8Above160 src p b then
    if b < 0xE0 then
      case r of
        S r1 => scanIdentTail src (p + 2) (col + 1) r1
        _    => (n, col + 1)
    else if b < 0xF0 then
      case r of
        S (S r2) => scanIdentTail src (p + 3) (col + 1) r2
        _        => (n, col + 1)
    else
      case r of
        S (S (S r3)) => scanIdentTail src (p + 4) (col + 1) r3
        _            => (n, col + 1)
  else (p, col)

||| True iff byte(s) at `p` satisfy `isIdentStart Normal` (`_`, ASCII letter, or scalar > 160).
export
isIdentStartAt : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bool
isIdentStartAt {n} src p =
  if p >= n then False
  else let b = peekByte src p in
       if b < 0x80 then isAsciiIdentStart b else isUtf8Above160 src p b

||| True iff byte(s) at `p` satisfy `isIdentStart Capitalised` (`_`, `A-Z`, or scalar > 160).
export
isCapStartAt : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bool
isCapStartAt {n} src p =
  if p >= n then False
  else let b = peekByte src p in
       if b < 0x80 then isAsciiCapStart b else isUtf8Above160 src p b

||| Scan `identNormal` starting at `p` (precondition: `isIdentStartAt src p == True`).
export
scanIdentFrom : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (col : Int) -> (Nat, Int)
scanIdentFrom {n} src p col =
  let b = peekByte src p
      w = scalarStep n p b
      p1 = p + w
  in scanIdentTail src p1 (col + 1) (minus n p1)

------------------------------------------------------------------------------
-- Namespaced identifiers (`Common.namespacedIdent`)
--   namespaceIdent  = ident Cap <+> many ('.' <+> ident Cap <+> expect '.')
--   namespacedIdent = namespaceIdent <+> opt ('.' <+> ident Normal)
------------------------------------------------------------------------------

||| Scan a namespaced identifier starting at `p` (precondition: `isCapStartAt src p`).
||| Returns `(endPos, endCol, hasDot)`.
export
scanNamespacedIdent : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (col : Int) -> (Nat, Int, Bool)
scanNamespacedIdent {n} src p col =
  let (p1, c1) = scanIdentFrom src p col in
  loop p1 c1 False (wellFounded (minus n p1))
  where
    loop : (cur : Nat) -> (curCol : Int) -> (hasDot : Bool) ->
           (0 _ : Accessible LT (minus n cur)) -> (Nat, Int, Bool)
    loop cur curCol hasDot (Access rec) =
      if cur >= n || peekByte src cur /= 46 -- '.'
        then (cur, curCol, hasDot)
        else let afterDot = S cur in
             if isCapStartAt src afterDot then
               let (segEnd, segCol) = scanIdentFrom src afterDot (curCol + 1) in
               if segEnd < n && peekByte src segEnd == 46
                 then case choose (cur < segEnd) of
                        Left moved => case choose (segEnd < S n) of
                          Left segLe =>
                            loop segEnd segCol True
                              (rec (minus n segEnd)
                                   (shrinkRem n cur segEnd (ltOpReflectsLT cur segEnd moved)
                                              (fromLteSucc (ltOpReflectsLT segEnd (S n) segLe))))
                          Right _ => (segEnd, segCol, True)
                        Right _ => (segEnd, segCol, True)
                 else (segEnd, segCol, True)
             else if isIdentStartAt src afterDot then
               let (segEnd, segCol) = scanIdentFrom src afterDot (curCol + 1) in
               (segEnd, segCol, True)
             else (cur, curCol, hasDot)

------------------------------------------------------------------------------
-- Character literals & plain string literals
-- (used for both standalone `CharLit` and inside nested `blockComment`s)
------------------------------------------------------------------------------

||| Match one of the 34 ASCII control-character escape names (`NUL`..`DEL`)
||| followed IMMEDIATELY by `'\''`. Returns position of the closing `'\''`.
matchControlEsc : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Maybe Nat
matchControlEsc {n} src p =
  if p + 2 >= n then Nothing
  else let b0 = peekByte src p
           b1 = peekByte src (S p)
           b2 = peekByte src (S (S p))
           is2 = b2 == 39 -- '\''
           is3 = (p + 3 < n) && peekByte src (S (S (S p))) == 39
       in if is2 then
            case (b0, b1) of
              (66, 83) => Just (p + 2) -- BS
              (72, 84) => Just (p + 2) -- HT
              (76, 70) => Just (p + 2) -- LF
              (86, 84) => Just (p + 2) -- VT
              (70, 70) => Just (p + 2) -- FF
              (67, 82) => Just (p + 2) -- CR
              (83, 79) => Just (p + 2) -- SO
              (83, 73) => Just (p + 2) -- SI
              (69, 77) => Just (p + 2) -- EM
              (70, 83) => Just (p + 2) -- FS
              (71, 83) => Just (p + 2) -- GS
              (82, 83) => Just (p + 2) -- RS
              (85, 83) => Just (p + 2) -- US
              (83, 80) => Just (p + 2) -- SP
              _        => Nothing
          else if is3 then
            case (b0, b1, b2) of
              (78, 85, 76) => Just (p + 3) -- NUL
              (83, 79, 72) => Just (p + 3) -- SOH
              (83, 84, 88) => Just (p + 3) -- STX
              (69, 84, 88) => Just (p + 3) -- ETX
              (69, 79, 84) => Just (p + 3) -- EOT
              (69, 78, 81) => Just (p + 3) -- ENQ
              (65, 67, 75) => Just (p + 3) -- ACK
              (66, 69, 76) => Just (p + 3) -- BEL
              (68, 76, 69) => Just (p + 3) -- DLE
              (68, 67, 49) => Just (p + 3) -- DC1
              (68, 67, 50) => Just (p + 3) -- DC2
              (68, 67, 51) => Just (p + 3) -- DC3
              (68, 67, 52) => Just (p + 3) -- DC4
              (78, 65, 75) => Just (p + 3) -- NAK
              (83, 89, 78) => Just (p + 3) -- SYN
              (69, 84, 66) => Just (p + 3) -- ETB
              (67, 65, 78) => Just (p + 3) -- CAN
              (83, 85, 66) => Just (p + 3) -- SUB
              (69, 83, 67) => Just (p + 3) -- ESC
              (68, 69, 76) => Just (p + 3) -- DEL
              _            => Nothing
          else Nothing

scanHexRun : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (rem : Nat) -> Nat
scanHexRun _ p Z = p
scanHexRun src p (S r) =
  if isAsciiHex (peekByte src p) then scanHexRun src (S p) r else p

scanOctRun : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (rem : Nat) -> Nat
scanOctRun _ p Z = p
scanOctRun src p (S r) =
  if isAsciiOct (peekByte src p) then scanOctRun src (S p) r else p

||| Scan a character literal starting at `'\''` (`p`). Returns end position (after
||| closing `'\''`) and updated `(line, col)`, or `Nothing` if invalid.
scanCharLit : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (line, col : Int) -> Maybe ScanPos
scanCharLit {n} src p line col =
  let p1 = S p in
  if p1 >= n then Nothing
  else let b1 = peekByte src p1 in
       if b1 == 39 then Nothing -- empty ''
       else if b1 == 92 then -- '\\'
         let p2 = S p1 in
         if p2 >= n then Nothing
         else case matchControlEsc src p2 of
                Just qPos =>
                  Just (MkScanPos (S qPos) line (col + 2 + cast (minus qPos p2) + 1))
                Nothing =>
                  let b2 = peekByte src p2 in
                  if b2 == 120 && S p2 < n && isAsciiHex (peekByte src (S p2)) then -- \xHEX+
                    let endD = scanHexRun src (S p2) (minus n (S p2)) in
                    if endD < n && peekByte src endD == 39
                      then Just (MkScanPos (S endD) line (col + cast (minus (S endD) p)))
                      else Nothing
                  else if b2 == 111 && S p2 < n && isAsciiOct (peekByte src (S p2)) then -- \oOCT+
                    let endD = scanOctRun src (S p2) (minus n (S p2)) in
                    if endD < n && peekByte src endD == 39
                      then Just (MkScanPos (S endD) line (col + cast (minus (S endD) p)))
                      else Nothing
                  else if isAsciiDigit b2 then -- \DEC+
                    let endD = scanDigits src p2 (minus n p2) in
                    if endD < n && peekByte src endD == 39
                      then Just (MkScanPos (S endD) line (col + cast (minus (S endD) p)))
                      else Nothing
                  else -- \any
                    let MkScanPos p3 l3 c3 = stepScalar src p2 line (col + 2) in
                    if p3 < n && peekByte src p3 == 39
                      then Just (MkScanPos (S p3) l3 (c3 + 1))
                      else Nothing
       else
         let MkScanPos p2 l2 c2 = stepScalar src p1 line (col + 1) in
         if p2 < n && peekByte src p2 == 39
           then Just (MkScanPos (S p2) l2 (c2 + 1))
           else Nothing

||| Scan plain string literal (`"(\\.|.)*?"`) starting at `'"'` (`p`).
||| Used inside `blockComment` and `Parser.Lexer.Package`.
export
scanPlainStringLit : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (line, col : Int) -> Maybe ScanPos
scanPlainStringLit {n} src p line col = go (S p) line (col + 1) (wellFounded (minus n (S p)))
  where
    go : (cur : Nat) -> (l, c : Int) -> (0 _ : Accessible LT (minus n cur)) -> Maybe ScanPos
    go cur l c (Access rec) =
      if cur >= n then Nothing
      else let b = peekByte src cur in
           if b == 34 then Just (MkScanPos (S cur) l (c + 1)) -- closing '"'
           else if b == 92 then -- '\\' + any scalar
             if S cur >= n then Nothing
             else let MkScanPos nxt l' c' = stepScalar src (S cur) l (c + 1) in
                  case choose (cur < nxt) of
                    Left moved => case choose (nxt < S n) of
                      Left nxtLe =>
                        go nxt l' c'
                          (rec (minus n nxt) (shrinkRem n cur nxt (ltOpReflectsLT cur nxt moved)
                                                (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                      Right _ => Nothing
                    Right _ => Nothing
           else
             let MkScanPos nxt l' c' = stepScalar src cur l c in
             case choose (cur < nxt) of
               Left moved => case choose (nxt < S n) of
                 Left nxtLe =>
                   go nxt l' c'
                     (rec (minus n nxt) (shrinkRem n cur nxt (ltOpReflectsLT cur nxt moved)
                                           (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                 Right _ => Nothing
               Right _ => Nothing

------------------------------------------------------------------------------
-- Nested block comments (`{- ... -}`)
--
-- Fast path: zero-allocation O(n) scan handling 100% of standard block comments.
-- Cold fallback (only when an ambiguous `{--` / `{-}` / `--` fails to close):
-- exact PEG search with monotonic `minFail` memoization (`LArray [<4*n] Int`)
-- guaranteeing polynomial time and zero exponential blowup on adversarial inputs.
------------------------------------------------------------------------------

data BCState = BCBody | BCBrace | BCDash | BCDoubleDash

bcStateIdx : BCState -> Nat
bcStateIdx BCBody       = 0
bcStateIdx BCBrace      = 1
bcStateIdx BCDash       = 2
bcStateIdx BCDoubleDash = 3

isBCPlain : Bits8 -> Bool
isBCPlain b = b /= 45 && b /= 123 && b /= 34 && b /= 39

||| Check if `[lo .. n)` (containing no `'\n'`) ends with `many (isNot '\n') <+> toEndComment`
||| accepting EOF: either the last byte is plain, or trailing `'-'+` is preceded by `'{'`.
eofLineAccepts : {n : Nat} -> Vector n Bits8 -> (lo : Nat) -> Bool
eofLineAccepts {n} src lo =
  if lo >= n then False
  else let lastPos = minus n 1
           bLast = peekByte src lastPos
       in if isBCPlain bLast then True
          else if bLast == 45 then hasBraceBeforeDashes lastPos (minus lastPos lo)
          else False
  where
    hasBraceBeforeDashes : (pos, rem : Nat) -> Bool
    hasBraceBeforeDashes _ Z = False
    hasBraceBeforeDashes pos (S r) =
      let prev = minus pos 1
          bp = peekByte src prev
      in if bp == 45 then hasBraceBeforeDashes prev r
         else bp == 123

||| Count UTF-8 scalars in `[lo .. hi)`.
countScalarsBetween : {n : Nat} -> Vector n Bits8 -> (lo, hi : Nat) -> Int
countScalarsBetween {n} src lo hi = go lo (minus hi lo) 0
  where
    go : (p, rem : Nat) -> Int -> Int
    go _ Z acc = acc
    go p (S r) acc =
      let b = peekByte src p in
      if b < 0x80 then go (S p) r (acc + 1)
      else if b < 0xE0 then
        case r of
          S r1 => go (p + 2) r1 (acc + 1)
          _    => acc + 1
      else if b < 0xF0 then
        case r of
          S (S r2) => go (p + 3) r2 (acc + 1)
          _        => acc + 1
      else
        case r of
          S (S (S r3)) => go (p + 4) r3 (acc + 1)
          _            => acc + 1

||| Find the rightmost `"-}"` inside `[lo .. hi)` (for greedy `many (isNot '\n')` closing depth 0).
findLastDashClose : {n : Nat} -> Vector n Bits8 -> (lo, hi : Nat) -> Maybe Nat
findLastDashClose src lo hi = go lo (minus hi lo) Nothing
  where
    go : (p, rem : Nat) -> Maybe Nat -> Maybe Nat
    go _ Z best = best
    go p (S r) best =
      let best' = if peekByte src p == 45 && S p < hi && peekByte src (S p) == 125
                    then Just (S (S p))
                    else best
      in go (S p) r best'

||| Scan maximal run of non-special bytes (`not in {'-', '{', '"', '\''}`).
scanBCPlain : {n : Nat} -> Vector n Bits8 -> (cur : Nat) -> (l, c : Int) -> (rem : Nat) -> ScanPos
scanBCPlain _ cur l c Z = MkScanPos cur l c
scanBCPlain {n} src cur l c (S r) =
  let b = peekByte src cur in
  if not (isBCPlain b)
    then MkScanPos cur l c
    else if b == 10
      then scanBCPlain src (S cur) (l + 1) 0 r
      else if b < 0x80
        then scanBCPlain src (S cur) l (c + 1) r
        else if b < 0xE0 then
          case r of
            S r1 => scanBCPlain src (cur + 2) l (c + 1) r1
            _    => MkScanPos n l (c + 1)
        else if b < 0xF0 then
          case r of
            S (S r2) => scanBCPlain src (cur + 3) l (c + 1) r2
            _        => MkScanPos n l (c + 1)
        else
          case r of
            S (S (S r3)) => scanBCPlain src (cur + 4) l (c + 1) r3
            _            => MkScanPos n l (c + 1)

data FastBCRes = FastHit ScanPos | FastFail | FastRetry

||| Exact PEG block-comment matcher with monotonic `minFail` memoization (`LArray [<4*n] Int`).
||| Only invoked on the cold path when the fast O(n) DFA hits a backtracking ambiguity.
scanBlockCommentMemo : {n : Nat} -> Vector n Bits8 -> (startBody : Nat) -> (line, startCol : Int) -> Maybe ScanPos
scanBlockCommentMemo {n} src startBody line startCol =
  let MkBang res = withArray [<max 1 (n * 4)] (the Int 2147483647) (\memo =>
                     case run BCBody 0 startBody line startCol (wellFounded (minus n startBody)) memo of
                       ans # memo' => case LArray.freeze memo' of
                         MkBang _ => MkBang ans)
  in res
  where
    memoSlot : BCState -> Nat -> Maybe (Fin (max 1 (n * 4)))
    memoSlot st cur = checkIndex (max 1 (n * 4)) (cur * 4 + bcStateIdx st)

    run : BCState -> (depth : Nat) -> (cur : Nat) -> (l, c : Int) ->
          (0 _ : Accessible LT (minus n cur)) ->
          (1 _ : LArray [<max 1 (n * 4)] Int) ->
          Res (Maybe ScanPos) (const (LArray [<max 1 (n * 4)] Int))
    run st depth cur l c (Access rec) memo =
      case choose (cur < n) of
        Right _ => Nothing # memo
        Left curLt =>
          let dInt : Int = cast depth in
          case memoSlot st cur of
            Nothing => Nothing # memo
            Just slot =>
              case LArray.read1 memo slot of
                prevFail # memo1 =>
                  if dInt >= prevFail then Nothing # memo1
                  else
                    let stepTo : BCState -> Nat -> (nxt : Nat) -> Int -> Int ->
                                 (1 _ : LArray [<max 1 (n * 4)] Int) ->
                                 Res (Maybe ScanPos) (const (LArray [<max 1 (n * 4)] Int))
                        stepTo st' d' nxt l' c' m =
                          case choose (cur < nxt) of
                            Left moved => case choose (nxt < S n) of
                              Left nxtLe =>
                                run st' d' nxt l' c'
                                  (rec (minus n nxt) (shrinkRem n cur nxt (ltOpReflectsLT cur nxt moved)
                                                        (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                                  m
                              Right _ => Nothing # m
                            Right _ => Nothing # m

                        runBodyByte : (b : Bits8) -> (1 _ : LArray [<max 1 (n * 4)] Int) ->
                                      Res (Maybe ScanPos) (const (LArray [<max 1 (n * 4)] Int))
                        runBodyByte b m =
                          if isBCPlain b then
                            let MkScanPos nxt l' c' = scanBCPlain src cur l c (minus n cur) in
                            if nxt >= n then Just (MkScanPos nxt l' c') # m
                            else stepTo BCBody depth nxt l' c' m
                          else if b == 123 then stepTo BCBrace depth (S cur) l (c + 1) m
                          else if b == 45  then stepTo BCDash  depth (S cur) l (c + 1) m
                          else if b == 39  then
                            case scanCharLit src cur l c of
                              Just (MkScanPos nxt l' c') => stepTo BCBody depth nxt l' c' m
                              Nothing => stepTo BCBody depth (S cur) l (c + 1) m
                          else
                            case scanPlainStringLit src cur l c of
                              Just (MkScanPos nxt l' c') => stepTo BCBody depth nxt l' c' m
                              Nothing => Nothing # m

                        finish : (1 _ : Res (Maybe ScanPos) (const (LArray [<max 1 (n * 4)] Int))) ->
                                 Res (Maybe ScanPos) (const (LArray [<max 1 (n * 4)] Int))
                        finish (Just sp # memo2) = Just sp # memo2
                        finish (Nothing # memo2) = Nothing # LArray.write1 memo2 slot dInt

                        b = peekByte src cur
                    in finish $ case st of
                         BCBody => runBodyByte b memo1
                         BCBrace =>
                           if b == 45 then
                             let dashes = S (countByte src (S cur) 45 (minus n (S cur)))
                                 nxt = cur + dashes
                                 c' = c + cast dashes
                             in if nxt >= n then Just (MkScanPos nxt l c') # memo1
                                else case stepTo BCDash (S depth) nxt l c' memo1 of
                                       Just sp # m1 => Just sp # m1
                                       Nothing # m1 => stepTo BCDash depth (S cur) l (c + 1) m1
                           else runBodyByte b memo1
                         BCDash =>
                           if b == 45 then
                             case stepTo BCDoubleDash depth (S cur) l (c + 1) memo1 of
                               Just sp # m1 => Just sp # m1
                               Nothing # m1 => stepTo BCDash depth (S cur) l (c + 1) m1
                           else if b == 125 then
                             case depth of
                               Z => Just (MkScanPos (S cur) l (c + 1)) # memo1
                               S d =>
                                 case stepTo BCBody d (S cur) l (c + 1) memo1 of
                                   Just sp # m1 => Just sp # m1
                                   Nothing # m1 => runBodyByte b m1
                           else runBodyByte b memo1
                         BCDoubleDash =>
                           let extra = countByte src cur 45 (minus n cur)
                               afterD = cur + extra
                               cD = c + cast extra
                               tryLine : (1 _ : LArray [<max 1 (n * 4)] Int) ->
                                         Res (Maybe ScanPos) (const (LArray [<max 1 (n * 4)] Int))
                               tryLine m =
                                 let (eolPos, eolCol) = scanToEOL src afterD cD (minus n afterD) in
                                 if eolPos >= n then
                                   if eofLineAccepts src afterD then Just (MkScanPos n l eolCol) # m
                                   else if depth == 0 then
                                     case findLastDashClose src afterD n of
                                       Just closeEnd =>
                                         let closeC = cD + countScalarsBetween src afterD closeEnd in
                                         Just (MkScanPos closeEnd l closeC) # m
                                       Nothing => Nothing # m
                                   else Nothing # m
                                 else
                                   let nxt = S eolPos in
                                   if nxt >= n then Just (MkScanPos nxt (l + 1) 0) # m
                                   else
                                     case stepTo BCBody depth nxt (l + 1) 0 m of
                                       Just sp # mL => Just sp # mL
                                       Nothing # mL =>
                                         if depth == 0 then
                                           case findLastDashClose src afterD eolPos of
                                             Just closeEnd =>
                                               let closeC = cD + countScalarsBetween src afterD closeEnd in
                                               Just (MkScanPos closeEnd l closeC) # mL
                                             Nothing => Nothing # mL
                                         else Nothing # mL
                           in if afterD < n && peekByte src afterD == 125 then
                                case depth of
                                  Z => Just (MkScanPos (S afterD) l (cD + 1)) # memo1
                                  S d =>
                                    case stepTo BCBody d (S afterD) l (cD + 1) memo1 of
                                      Just sp # mC => Just sp # mC
                                      Nothing # mC => tryLine mC
                              else tryLine memo1

||| Scan a nested block comment starting at `"{-"` (`p`), preserving exact
||| `Common.blockComment` semantics (including `{----}`, inner `--` comments,
||| `charLit`, `stringLit`, EOF, and nested-delimiter backtracking).
export
scanBlockComment : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (line, col : Int) -> Maybe ScanPos
scanBlockComment {n} src p line col =
  let afterOpen = p + 2
      extraDashes = countByte src afterOpen 45 (minus n afterOpen)
      startBody = afterOpen + extraDashes
      startCol = col + 2 + cast extraDashes
  in if startBody >= n
       then Just (MkScanPos startBody line startCol) -- `eof` after `{-+`
       else case runFast BCBody 0 False startBody line startCol (wellFounded (minus n startBody)) of
              FastHit sp => Just sp
              FastFail   => Nothing
              FastRetry  => scanBlockCommentMemo src startBody line startCol
  where
    runFast : BCState -> (depth : Nat) -> (ambig : Bool) -> (cur : Nat) -> (l, c : Int) ->
              (0 _ : Accessible LT (minus n cur)) -> FastBCRes
    runFast st depth ambig cur l c (Access rec) =
      let failRes = if ambig then FastRetry else FastFail in
      case choose (cur < n) of
        Right _ => failRes
        Left curLt =>
          let stepTo : BCState -> Nat -> Bool -> (nxt : Nat) -> Int -> Int -> FastBCRes
              stepTo st' d' am' nxt l' c' =
                case choose (cur < nxt) of
                  Left moved => case choose (nxt < S n) of
                    Left nxtLe =>
                      runFast st' d' am' nxt l' c'
                        (rec (minus n nxt) (shrinkRem n cur nxt (ltOpReflectsLT cur nxt moved)
                                              (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                    Right _ => if am' then FastRetry else FastFail
                  Right _ => if am' then FastRetry else FastFail

              runBodyByte : Bits8 -> Bool -> FastBCRes
              runBodyByte b am =
                if isBCPlain b then
                  let MkScanPos nxt l' c' = scanBCPlain src cur l c (minus n cur) in
                  if nxt >= n then FastHit (MkScanPos nxt l' c')
                  else stepTo BCBody depth am nxt l' c'
                else if b == 123 then stepTo BCBrace depth am (S cur) l (c + 1)
                else if b == 45  then stepTo BCDash  depth am (S cur) l (c + 1)
                else if b == 39  then
                  case scanCharLit src cur l c of
                    Just (MkScanPos nxt l' c') => stepTo BCBody depth am nxt l' c'
                    Nothing => stepTo BCBody depth am (S cur) l (c + 1)
                else
                  case scanPlainStringLit src cur l c of
                    Just (MkScanPos nxt l' c') => stepTo BCBody depth am nxt l' c'
                    Nothing => if am then FastRetry else FastFail

              b = peekByte src cur
          in case st of
               BCBody => runBodyByte b ambig
               BCBrace =>
                 if b == 45 then
                   let dashes = S (countByte src (S cur) 45 (minus n (S cur)))
                       nxt = cur + dashes
                       c' = c + cast dashes
                   in if nxt >= n then FastHit (MkScanPos nxt l c')
                      else stepTo BCDash (S depth) True nxt l c'
                 else runBodyByte b ambig
               BCDash =>
                 if b == 45 then stepTo BCDoubleDash depth True (S cur) l (c + 1)
                 else if b == 125 then
                   case depth of
                     Z   => FastHit (MkScanPos (S cur) l (c + 1))
                     S d => stepTo BCBody d True (S cur) l (c + 1)
                 else runBodyByte b ambig
               BCDoubleDash =>
                 let extra = countByte src cur 45 (minus n cur)
                     afterD = cur + extra
                     cD = c + cast extra
                 in if afterD < n && peekByte src afterD == 125 then
                      case depth of
                        Z   => FastHit (MkScanPos (S afterD) l (cD + 1))
                        S d => stepTo BCBody d True (S afterD) l (cD + 1)
                    else
                      let (eolPos, eolCol) = scanToEOL src afterD cD (minus n afterD) in
                      if eolPos >= n then
                        if eofLineAccepts src afterD then FastHit (MkScanPos n l eolCol)
                        else FastRetry
                      else
                        let nxt = S eolPos in
                        if nxt >= n then FastHit (MkScanPos nxt (l + 1) 0)
                        else stepTo BCBody depth True nxt (l + 1) 0

------------------------------------------------------------------------------
-- Numeric literal scanning & direct byte-to-integer parsing (zero String alloc!)
------------------------------------------------------------------------------

||| Parse unsigned base-`base` integer directly from bytes `[p .. end)`, skipping `'_'`.
export
parseRadixInt : {n : Nat} -> Vector n Bits8 -> (p, end : Nat) -> (base : Integer) -> Integer
parseRadixInt src p end base = goBig p (minus end p) 0
  where
    goBig : (cur, rem : Nat) -> Integer -> Integer
    goBig _ Z acc = acc
    goBig cur (S r) acc =
      let b = peekByte src cur in
      if b == 95 then goBig (S cur) r acc -- '_'
      else goBig (S cur) r (acc * base + cast (hexVal b))

||| Scan underscored digits of a predicate: `some pred <+> many ('_' <+> some pred)`.
||| Precondition: `p` starts at the first valid digit.
scanUnderscored : {n : Nat} -> (Bits8 -> Bool) -> Vector n Bits8 -> (p : Nat) -> Nat
scanUnderscored {n} ok src p = go (S p) (minus n (S p))
  where
    go : (cur, rem : Nat) -> Nat
    go cur Z = cur
    go cur (S r) =
      let b = peekByte src cur in
      if ok b then go (S cur) r
      else if b == 95 && S cur < n && ok (peekByte src (S cur)) then
        case r of
          Z => cur
          S r' => go (S (S cur)) r'
      else cur

||| Emit an integer token (`TOK_SMALL_INT` inline in `aux` if it fits signed 32-bit,
||| else `TOK_BIG_INT` in `bigIntPool`).
emitIntToken : Integer -> Bits32 -> Bits64 -> Bits64 -> (1 _ : TapeBuilder) -> TapeBuilder
emitIntToken val off sLC eLC tb =
  if val >= -2147483648 && val <= 2147483647
    then pushTok TOK_SMALL_INT (cast {to = Bits32} (the Int32 (cast val))) off sLC eLC tb
    else pushBigIntTok val off sLC eLC tb

||| Try matching `doubleLit = digits '.' digits ('e' ('-'|'+')? digits)?`.
scanDoubleLit : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Maybe Nat
scanDoubleLit {n} src p =
  let d1 = scanDigits src p (minus n p) in
  if d1 < n && peekByte src d1 == 46 && S d1 < n && isAsciiDigit (peekByte src (S d1)) then
    let d2 = scanDigits src (S d1) (minus n (S d1)) in
    if d2 < n && peekByte src d2 == 101 then -- 'e'
      let e1 = S d2
          e2 = if e1 < n && (peekByte src e1 == 45 || peekByte src e1 == 43) then S e1 else e1
      in if e2 < n && isAsciiDigit (peekByte src e2)
           then Just (scanDigits src e2 (minus n e2))
           else Just d2
    else Just d2
  else Nothing

------------------------------------------------------------------------------
-- `%cg` directive scanner
------------------------------------------------------------------------------

scanCgDirective : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (line, col : Int) -> ScanPos
scanCgDirective {n} src p line col =
  let p3 = p + 3
      c3 = col + 3
  in case tryBraced p3 line c3 of
       Just sp => sp
       Nothing =>
         let (eolP, eolC) = scanToEOL src p3 c3 (minus n p3) in
         MkScanPos eolP line eolC
  where
    scanAlphaNum : (cur : Nat) -> (c : Int) -> (rem : Nat) -> (Nat, Int)
    scanAlphaNum cur c Z = (cur, c)
    scanAlphaNum cur c (S r) =
      if isAsciiAlphaNum (peekByte src cur)
        then scanAlphaNum (S cur) (c + 1) r
        else (cur, c)

    scanToCloseBrace : (cur : Nat) -> (l, c : Int) -> (rem : Nat) -> Maybe ScanPos
    scanToCloseBrace _ _ _ Z = Nothing
    scanToCloseBrace cur l c (S r) =
      let b = peekByte src cur in
      if b == 125 then Just (MkScanPos (S cur) l (c + 1)) -- '}'
      else if b == 10 then scanToCloseBrace (S cur) (l + 1) 0 r
      else if b < 0x80 then scanToCloseBrace (S cur) l (c + 1) r
      else if b < 0xE0 then
        case r of
          S r1 => scanToCloseBrace (cur + 2) l (c + 1) r1
          _    => Nothing
      else if b < 0xF0 then
        case r of
          S (S r2) => scanToCloseBrace (cur + 3) l (c + 1) r2
          _        => Nothing
      else
        case r of
          S (S (S r3)) => scanToCloseBrace (cur + 4) l (c + 1) r3
          _            => Nothing

    tryBraced : (cur : Nat) -> (l, c : Int) -> Maybe ScanPos
    tryBraced cur l c =
      let MkScanPos sp1 l1 c1 = skipSpaces src cur l c (minus n cur) in
      if sp1 == cur then Nothing -- `some space` failed
      else
        let (anEnd, c2) = scanAlphaNum sp1 c1 (minus n sp1) in
        if anEnd == sp1 then Nothing -- `some alphaNum` failed
        else
          let MkScanPos sp2 l2 c3 = skipSpaces src anEnd l1 c2 (minus n anEnd) in
          if sp2 < n && peekByte src sp2 == 123 -- '{'
            then scanToCloseBrace (S sp2) l2 (c3 + 1) (minus n (S sp2))
            else Nothing

------------------------------------------------------------------------------
-- String-body scanner (`stringTokens` mode when top of group stack is a string)
------------------------------------------------------------------------------

record StrScanRes where
  constructor MkStrScanRes
  endPos  : Nat
  endLine : Int
  endCol  : Int
  hasEsc  : Bool

scanStringPiece : {n : Nat} -> Vector n Bits8 -> (isMulti : Bool) -> (k : Nat) ->
                  (p : Nat) -> (line, col : Int) -> StrScanRes
scanStringPiece {n} src isMulti k p line col =
  go p line col False (wellFounded (minus n p))
  where
    atCloser : (cur : Nat) -> Bool
    atCloser cur =
      if isMulti
        then matchBytes src cur [34, 34, 34] && matchRepeat src (cur + 3) 35 k
        else cur < n && peekByte src cur == 34 && matchRepeat src (S cur) 35 k

    atInterp : (cur : Nat) -> Bool
    atInterp cur =
      cur < n && peekByte src cur == 92 && matchRepeat src (S cur) 35 k
        && (cur + S k < n) && peekByte src (cur + S k) == 123 -- '{'

    atEscape : (cur : Nat) -> Bool
    atEscape cur =
      cur < n && peekByte src cur == 92 && matchRepeat src (S cur) 35 k
        && (cur + S k < n)

    go : (cur : Nat) -> (l, c : Int) -> (esc : Bool) -> (0 _ : Accessible LT (minus n cur)) -> StrScanRes
    go cur l c esc (Access rec) =
      case choose (cur < n) of
        Right _ => MkStrScanRes cur l c esc
        Left curLt =>
          if atInterp cur then MkStrScanRes cur l c esc
          else if atEscape cur then
            let escBody = cur + S k
                cAfterEsc = c + cast (S k)
                MkScanPos nxt l' c' = stepScalar src escBody l cAfterEsc
            in case choose (cur < nxt) of
                 Left moved => case choose (nxt < S n) of
                   Left nxtLe => go nxt l' c' True
                                   (rec (minus n nxt) (shrinkRem n cur nxt (ltOpReflectsLT cur nxt moved)
                                                         (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                   Right _ => MkStrScanRes nxt l' c' True
                 Right _ => MkStrScanRes cur l c esc
          else if atCloser cur then MkStrScanRes cur l c esc
          else let b = peekByte src cur in
               if not isMulti && (b == 10 || b == 13) then MkStrScanRes cur l c esc
               else
                 let MkScanPos nxt l' c' = stepScalar src cur l c in
                 case choose (cur < nxt) of
                   Left moved => case choose (nxt < S n) of
                     Left nxtLe => go nxt l' c' esc
                                     (rec (minus n nxt) (shrinkRem n cur nxt (ltOpReflectsLT cur nxt moved)
                                                           (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                     Right _ => MkStrScanRes nxt l' c' esc
                   Right _ => MkStrScanRes cur l c esc

------------------------------------------------------------------------------
-- Main flat DFA loop
------------------------------------------------------------------------------

||| Outcome of lexing a source file: either a frozen `RawTokenTape` or the exact
||| `StopReason` + `(line, col)` where lexing stopped.
public export
LexOutcome : Type
LexOutcome = Either (StopReason, Int, Int) RawTokenTape

lexErr : StopReason -> Int -> Int -> (1 _ : TapeBuilder) -> !* LexOutcome
lexErr r l c tb = let MkBang () = dropBuilder tb in MkBang (Left (r, l, c))

lexUnclosed : GroupFrame -> List GroupFrame -> (1 _ : TapeBuilder) -> !* LexOutcome
lexUnclosed top rest tb =
  let outLC = outerOpenLC top rest in
  lexErr (ComposeNotClosing (unpackLine top.openSLC, unpackCol top.openSLC)
                            (unpackLine top.openELC, unpackCol top.openELC))
         (unpackLine outLC) (unpackCol outLC) tb

lexFinish : SourceBytes -> Int -> Int -> (1 _ : TapeBuilder) -> !* LexOutcome
lexFinish sb l c tb =
  let lc = packLC l c
      tb' = pushTok TOK_END_INPUT 0 (cast sb.len) lc lc tb
      MkBang tape = freezeBuilder sb tb'
  in MkBang (Right tape)

||| Match `reservedOfBytes` safely for `[p, q)` inside `n`.
reservedSlice : {n : Nat} -> Vector n Bits8 -> (p, q : Nat) -> Maybe Reserved
reservedSlice {n} src p q =
  case choose (p < S q) of
    Left pq => case choose (q < S n) of
      Left qn => reservedOfBytes src p (minus q p)
                   (sliceFits p q n (fromLteSucc (ltOpReflectsLT p (S q) pq))
                                    (fromLteSucc (ltOpReflectsLT q (S n) qn)))
      Right _ => Nothing
    Right _ => Nothing

keywordSlice : {n : Nat} -> Vector n Bits8 -> (p, q : Nat) -> Maybe Keyword
keywordSlice {n} src p q =
  case choose (p < S q) of
    Left pq => case choose (q < S n) of
      Left qn => keywordOfBytes src p (minus q p)
                   (sliceFits p q n (fromLteSucc (ltOpReflectsLT p (S q) pq))
                                    (fromLteSucc (ltOpReflectsLT q (S n) qn)))
      Right _ => Nothing
    Right _ => Nothing

pragmaSlice : {n : Nat} -> Vector n Bits8 -> (p, q : Nat) -> Maybe KwPragma
pragmaSlice {n} src p q =
  case choose (p < S q) of
    Left pq => case choose (q < S n) of
      Left qn => pragmaOfBytes src p (minus q p)
                   (sliceFits p q n (fromLteSucc (ltOpReflectsLT p (S q) pq))
                                    (fromLteSucc (ltOpReflectsLT q (S n) qn)))
      Right _ => Nothing
    Right _ => Nothing

||| Emit a `validSymbol` (`Symbol` or `Reserved`) spanning `[p, endPos)`.
emitValidSymbol : {n : Nat} -> Vector n Bits8 -> (p, endPos : Nat) -> Bits64 -> Bits64 ->
                  (1 _ : TapeBuilder) -> TapeBuilder
emitValidSymbol src p endPos sLC eLC tb =
  case reservedSlice src p endPos of
    Just r  => pushTok (reservedTokTag r) 0 (cast p) sLC eLC tb
    Nothing => pushTok TOK_SYMBOL (cast (minus endPos p)) (cast p) sLC eLC tb

||| Emit an `identNormal` (`Keyword` or `Ident`) spanning `[p, endPos)`.
emitIdentOrKw : {n : Nat} -> Vector n Bits8 -> (p, endPos : Nat) -> Bits64 -> Bits64 ->
                (1 _ : TapeBuilder) -> TapeBuilder
emitIdentOrKw src p endPos sLC eLC tb =
  case keywordSlice src p endPos of
    Just k  => pushTok (keywordTokTag k) 0 (cast p) sLC eLC tb
    Nothing => pushTok TOK_IDENT (cast (minus endPos p)) (cast p) sLC eLC tb

||| Try matching a `multilineBegin` (`#* """ inlineSpace* newline`) after counting `k` `#`s.
tryMultilineBegin : {n : Nat} -> Vector n Bits8 -> (afterHash : Nat) -> (line, colAfterHash : Int) -> Maybe ScanPos
tryMultilineBegin {n} src afterHash line colAfterHash =
  if matchBytes src afterHash [34, 34, 34] then
    let afterQ = afterHash + 3
        (afterSp, colSp) = skipInlineSpaces src afterQ (colAfterHash + 3) (minus n afterQ)
    in matchNewline src afterSp line colSp
  else Nothing

||| Run the flat byte-table DFA over `SourceBytes`, returning a frozen `RawTokenTape`.
||| @ stopOnColon When `True`, stop cleanly at the first top-level `':'` (used by `readHeader`).
export
lexSourceBytes : (stopOnColon : Bool) -> (sb : SourceBytes) -> LexOutcome
lexSourceBytes stopOnColon sb@(MkSourceBytes n src _) =
  let initCap = max 16 (divNatNZ n 4 ItIsSucc)
      MkBang out =
        withArray [<initCap] (the Bits8 0) (\ts =>
        withArray [<initCap] (the Bits32 0) (\as =>
        withArray [<initCap] (the Bits32 0) (\os =>
        withArray [<initCap] (the Bits64 0) (\ss =>
        withArray [<initCap] (the Bits64 0) (\es =>
        withCapacity 8 (the Integer 0) (\bis =>
        withCapacity 4 (the Double 0.0) (\dbs =>
        withCapacity 16 (the Bits64 0) (\cs =>
        withCapacity 16 (the Bits64 0) (\ce =>
          loop src [] 0 0 0 (MkTB 0 initCap LTEZero ts as os ss es bis dbs cs ce) (wellFounded (minus n 0)))))))))))
  in out
  where
    advanceTo : {n : Nat} -> Vector n Bits8 -> List GroupFrame -> (p, nxt : Nat) -> (l, c : Int) ->
                (1 _ : TapeBuilder) ->
                (0 rec : (y : Nat) -> LT y (minus n p) -> Accessible LT y) -> !* LexOutcome

    loop : {n : Nat} -> Vector n Bits8 -> List GroupFrame -> (p : Nat) -> (line, col : Int) ->
           (1 _ : TapeBuilder) ->
           (0 _ : Accessible LT (minus n p)) -> !* LexOutcome

    advanceTo {n} src stk p nxt l c tb rec =
      case choose (p < nxt) of
        Left moved =>
          case choose (nxt < S n) of
            Left nxtLe =>
              loop src stk nxt l c tb
                (rec (minus n nxt) (shrinkRem n p nxt (ltOpReflectsLT p nxt moved)
                                              (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
            Right _ =>
              case stk of
                [] => lexFinish sb l c tb
                (top :: rest) => lexUnclosed top rest tb
        Right _ => lexErr NoRuleApply l c tb

    dispatchNormal : {n : Nat} -> Vector n Bits8 -> List GroupFrame -> (p : Nat) -> (line, col : Int) ->
                     (b : Bits8) -> (1 _ : TapeBuilder) ->
                     (0 rec : (y : Nat) -> LT y (minus n p) -> Accessible LT y) -> !* LexOutcome
    dispatchNormal {n} src stk p line col b tb rec =
      let sLC = packLC line col in
      case leadClass b of
        1 => -- CL_SPACE
          let MkScanPos nxt l' c' = skipSpaces src p line col (minus n p) in
          advanceTo src stk p nxt l' c' tb rec

        2 => -- CL_ALPHA_LO ('a'..'z')
          let (endP, endC) = scanIdentTail src (S p) (col + 1) (minus n (S p))
              eLC = packLC line endC
          in advanceTo src stk p endP line endC (emitIdentOrKw src p endP sLC eLC tb) rec

        3 => -- CL_ALPHA_HI ('A'..'Z')
          let (endP, endC, hasDot) = scanNamespacedIdent src p col
              eLC = packLC line endC
          in if hasDot
               then advanceTo src stk p endP line endC
                      (pushTok TOK_DOT_SEP (cast (minus endP p)) (cast p) sLC eLC tb) rec
               else advanceTo src stk p endP line endC (emitIdentOrKw src p endP sLC eLC tb) rec

        4 => -- CL_DIGIT ('0'..'9')
          case scanDoubleLit src p of
            Just endP =>
              let endC = col + cast (minus endP p)
                  eLC = packLC line endC
                  dVal : Double = cast (sliceUtf8 sb (cast p) (cast (minus endP p)))
              in advanceTo src stk p endP line endC (pushDoubleTok dVal (cast p) sLC eLC tb) rec
            Nothing =>
              if b == 48 && S p < n then -- leading '0': check 0b / 0x / 0X / 0o
                let b1 = peekByte src (S p)
                    p2 = S (S p)
                in if b1 == 98 && p2 < n && (peekByte src p2 == 48 || peekByte src p2 == 49) then -- 0b
                     let endP = scanUnderscored (\x => x == 48 || x == 49) src p2
                         endC = col + cast (minus endP p)
                         eLC = packLC line endC
                         val = parseRadixInt src p2 endP 2
                     in advanceTo src stk p endP line endC (emitIntToken val (cast p) sLC eLC tb) rec
                   else if (b1 == 120 || b1 == 88) && p2 < n && isAsciiHex (peekByte src p2) then -- 0x/0X
                     let endP = scanUnderscored isAsciiHex src p2
                         endC = col + cast (minus endP p)
                         eLC = packLC line endC
                         val = parseRadixInt src p2 endP 16
                     in advanceTo src stk p endP line endC (emitIntToken val (cast p) sLC eLC tb) rec
                   else if b1 == 111 && p2 < n && isAsciiOct (peekByte src p2) then -- 0o
                     let endP = scanUnderscored isAsciiOct src p2
                         endC = col + cast (minus endP p)
                         eLC = packLC line endC
                         val = parseRadixInt src p2 endP 8
                     in advanceTo src stk p endP line endC (emitIntToken val (cast p) sLC eLC tb) rec
                   else
                     let endP = scanUnderscored isAsciiDigit src p
                         endC = col + cast (minus endP p)
                         eLC = packLC line endC
                         val = parseRadixInt src p endP 10
                     in advanceTo src stk p endP line endC (emitIntToken val (cast p) sLC eLC tb) rec
              else
                let endP = scanUnderscored isAsciiDigit src p
                    endC = col + cast (minus endP p)
                    eLC = packLC line endC
                    val = parseRadixInt src p endP 10
                in advanceTo src stk p endP line endC (emitIntToken val (cast p) sLC eLC tb) rec

        5 => -- CL_DASH ('-')
          if S p < n && peekByte src (S p) == 45 then
            let dashEnd = p + 2 + countByte src (p + 2) 45 (minus n (p + 2)) in
            if dashEnd < n && peekByte src dashEnd == 125 then -- `--}` is NOT a comment
              let endP = scanOpChars src p (minus n p)
                  endC = col + cast (minus endP p)
                  eLC = packLC line endC
              in advanceTo src stk p endP line endC (emitValidSymbol src p endP sLC eLC tb) rec
            else
              let (eolP, eolC) = scanToEOL src dashEnd (col + cast (minus dashEnd p)) (minus n dashEnd)
                  eLC = packLC line eolC
              in advanceTo src stk p eolP line eolC (pushComment sLC eLC tb) rec
          else
            let endP = scanOpChars src p (minus n p)
                endC = col + cast (minus endP p)
                eLC = packLC line endC
            in advanceTo src stk p endP line endC (emitValidSymbol src p endP sLC eLC tb) rec

        6 => -- CL_LBRACE ('{')
          if S p < n && peekByte src (S p) == 45 then
            case scanBlockComment src p line col of
              Just (MkScanPos endP endL endC) =>
                advanceTo src stk p endP endL endC (pushComment sLC (packLC endL endC) tb) rec
              Nothing =>
                let eLC = packLC line (col + 1) in
                advanceTo src (MkGroupFrame CloseBrace sLC eLC :: stk) p (S p) line (col + 1)
                  (pushTok TOK_SYM_BRACE 0 (cast p) sLC eLC tb) rec
          else
            let eLC = packLC line (col + 1) in
            advanceTo src (MkGroupFrame CloseBrace sLC eLC :: stk) p (S p) line (col + 1)
              (pushTok TOK_SYM_BRACE 0 (cast p) sLC eLC tb) rec

        7 => -- CL_BAR ('|')
          if matchBytes src p [124, 124, 124] then
            let (eolP, eolC) = scanToEOL src (p + 3) (col + 3) (minus n (p + 3))
                eLC = packLC line eolC
                bodyStart = if p + 3 < eolP && peekByte src (p + 3) == 32 then p + 4 else p + 3
                bodyLen = minus eolP bodyStart
            in advanceTo src stk p eolP line eolC
                 (pushTok TOK_DOC_COMMENT (cast bodyLen) (cast bodyStart) sLC eLC tb) rec
          else
            let endP = scanOpChars src p (minus n p)
                endC = col + cast (minus endP p)
                eLC = packLC line endC
            in advanceTo src stk p endP line endC (emitValidSymbol src p endP sLC eLC tb) rec

        8 => -- CL_HASH ('#')
          let k = countByte src p 35 (minus n p)
              afterH = p + k
              colH = col + cast k
          in case tryMultilineBegin src afterH line colH of
               Just (MkScanPos endP endL endC) =>
                 let eLC = packLC endL endC in
                 advanceTo src (MkGroupFrame (CloseMultiStr k) sLC eLC :: stk) p endP endL endC
                   (pushTok TOK_STR_BEGIN_MULTI (cast k) (cast p) sLC eLC tb) rec
               Nothing =>
                 if afterH < n && peekByte src afterH == 34 then
                   let endP = S afterH
                       endC = colH + 1
                       eLC = packLC line endC
                   in advanceTo src (MkGroupFrame (CloseSingleStr k) sLC eLC :: stk) p endP line endC
                        (pushTok TOK_STR_BEGIN_SINGLE (cast k) (cast p) sLC eLC tb) rec
                 else
                   let endP = scanOpChars src p (minus n p)
                       endC = col + cast (minus endP p)
                       eLC = packLC line endC
                   in advanceTo src stk p endP line endC (emitValidSymbol src p endP sLC eLC tb) rec

        9 => -- CL_DQUOTE ('"')
          case tryMultilineBegin src p line col of
            Just (MkScanPos endP endL endC) =>
              let eLC = packLC endL endC in
              advanceTo src (MkGroupFrame (CloseMultiStr 0) sLC eLC :: stk) p endP endL endC
                (pushTok TOK_STR_BEGIN_MULTI 0 (cast p) sLC eLC tb) rec
            Nothing =>
              let eLC = packLC line (col + 1) in
              advanceTo src (MkGroupFrame (CloseSingleStr 0) sLC eLC :: stk) p (S p) line (col + 1)
                (pushTok TOK_STR_BEGIN_SINGLE 0 (cast p) sLC eLC tb) rec

        10 => -- CL_SQUOTE ('\'')
          case scanCharLit src p line col of
            Just (MkScanPos endP endL endC) =>
              let eLC = packLC endL endC
                  payOff = S p
                  payLen = minus endP (S (S p))
              in advanceTo src stk p endP endL endC
                   (pushTok TOK_CHAR (cast payLen) (cast payOff) sLC eLC tb) rec
            Nothing =>
              let eLC = packLC line (col + 1) in
              advanceTo src stk p (S p) line (col + 1)
                (pushTok TOK_UNRECOGNISED 1 (cast p) sLC eLC tb) rec

        11 => -- CL_DOT ('.')
          if S p < n && peekByte src (S p) == 40 then -- `.(`
            let eLC = packLC line (col + 2) in
            advanceTo src (MkGroupFrame CloseParen sLC eLC :: stk) p (p + 2) line (col + 2)
              (pushTok TOK_SYM_DOT_PAREN 0 (cast p) sLC eLC tb) rec
          else if matchBytes src p [46, 91, 124] then -- `.[|`
            let eLC = packLC line (col + 3) in
            advanceTo src (MkGroupFrame CloseIdiom sLC eLC :: stk) p (p + 3) line (col + 3)
              (pushTok TOK_SYM_DOT_IDIOM 0 (cast p) sLC eLC tb) rec
          else if isIdentStartAt src (S p) then -- `.ident`
            let (endP, endC) = scanIdentFrom src (S p) (col + 1)
                eLC = packLC line endC
            in advanceTo src stk p endP line endC
                 (pushTok TOK_DOT_IDENT (cast (minus endP (S p))) (cast (S p)) sLC eLC tb) rec
          else
            let endP = scanOpChars src p (minus n p)
                endC = col + cast (minus endP p)
                eLC = packLC line endC
            in advanceTo src stk p endP line endC (emitValidSymbol src p endP sLC eLC tb) rec

        12 => -- CL_PERCENT ('%')
          if matchBytes src p [37, 99, 103] then -- `%cg`
            let MkScanPos endP endL endC = scanCgDirective src p line col in
            advanceTo src stk p endP endL endC (pushTok TOK_CG_DIRECTIVE 0 (cast p) sLC (packLC endL endC) tb) rec
          else if isIdentStartAt src (S p) then -- `%ident`
            let (endP, endC) = scanIdentFrom src (S p) (col + 1)
                eLC = packLC line endC
            in case pragmaSlice src (S p) endP of
                 Just kw =>
                   advanceTo src stk p endP line endC
                     (pushTok TOK_PRAGMA (cast (pragmaTag kw)) (cast p) sLC eLC tb) rec
                 Nothing =>
                   advanceTo src stk p endP line endC
                     (pushTok TOK_UNRECOGNISED (cast (minus endP p)) (cast p) sLC eLC tb) rec
          else
            let endP = scanOpChars src p (minus n p)
                endC = col + cast (minus endP p)
                eLC = packLC line endC
            in advanceTo src stk p endP line endC (emitValidSymbol src p endP sLC eLC tb) rec

        13 => -- CL_QMARK ('?')
          if isIdentStartAt src (S p) then
            let (endP, endC) = scanIdentFrom src (S p) (col + 1)
                eLC = packLC line endC
            in advanceTo src stk p endP line endC
                 (pushTok TOK_HOLE (cast (minus endP (S p))) (cast (S p)) sLC eLC tb) rec
          else
            let endP = scanOpChars src p (minus n p)
                endC = col + cast (minus endP p)
                eLC = packLC line endC
            in advanceTo src stk p endP line endC (emitValidSymbol src p endP sLC eLC tb) rec

        14 => -- CL_AT ('@')
          if S p < n && peekByte src (S p) == 123 then
            let eLC = packLC line (col + 2) in
            advanceTo src (MkGroupFrame CloseBrace sLC eLC :: stk) p (p + 2) line (col + 2)
              (pushTok TOK_SYM_AT_BRACE 0 (cast p) sLC eLC tb) rec
          else
            let endP = scanOpChars src p (minus n p)
                endC = col + cast (minus endP p)
                eLC = packLC line endC
            in advanceTo src stk p endP line endC (emitValidSymbol src p endP sLC eLC tb) rec

        15 => -- CL_BACKTICK ('`')
          if S p < n then
            case peekByte src (S p) of
              40 => -- `(`
                let eLC = packLC line (col + 2) in
                advanceTo src (MkGroupFrame CloseParen sLC eLC :: stk) p (p + 2) line (col + 2)
                  (pushTok TOK_SYM_QUOTE_PAREN 0 (cast p) sLC eLC tb) rec
              123 => -- `{`
                let eLC = packLC line (col + 2) in
                advanceTo src (MkGroupFrame CloseBrace sLC eLC :: stk) p (p + 2) line (col + 2)
                  (pushTok TOK_SYM_QUOTE_BRACE 0 (cast p) sLC eLC tb) rec
              91 => -- `[`
                let eLC = packLC line (col + 2) in
                advanceTo src (MkGroupFrame CloseBracket sLC eLC :: stk) p (p + 2) line (col + 2)
                  (pushTok TOK_SYM_QUOTE_BRACKET 0 (cast p) sLC eLC tb) rec
              _ =>
                let eLC = packLC line (col + 1) in
                advanceTo src stk p (S p) line (col + 1)
                  (pushTok TOK_SYM_BACKQUOTE 0 (cast p) sLC eLC tb) rec
          else
            let eLC = packLC line (col + 1) in
            advanceTo src stk p (S p) line (col + 1)
              (pushTok TOK_SYM_BACKQUOTE 0 (cast p) sLC eLC tb) rec

        16 => -- CL_LBRACK ('[')
          if S p < n then
            case peekByte src (S p) of
              124 => -- `[|`
                let eLC = packLC line (col + 2) in
                advanceTo src (MkGroupFrame CloseIdiom sLC eLC :: stk) p (p + 2) line (col + 2)
                  (pushTok TOK_SYM_IDIOM 0 (cast p) sLC eLC tb) rec
              60 => -- `[<`
                let eLC = packLC line (col + 2) in
                advanceTo src (MkGroupFrame CloseBracket sLC eLC :: stk) p (p + 2) line (col + 2)
                  (pushTok TOK_SYM_SNOC_BRACKET 0 (cast p) sLC eLC tb) rec
              62 => -- `[>`
                let eLC = packLC line (col + 2) in
                advanceTo src (MkGroupFrame CloseBracket sLC eLC :: stk) p (p + 2) line (col + 2)
                  (pushTok TOK_SYM_LIST_BRACKET 0 (cast p) sLC eLC tb) rec
              _ =>
                let eLC = packLC line (col + 1) in
                advanceTo src (MkGroupFrame CloseBracket sLC eLC :: stk) p (S p) line (col + 1)
                  (pushTok TOK_SYM_BRACKET 0 (cast p) sLC eLC tb) rec
          else
            let eLC = packLC line (col + 1) in
            advanceTo src (MkGroupFrame CloseBracket sLC eLC :: stk) p (S p) line (col + 1)
              (pushTok TOK_SYM_BRACKET 0 (cast p) sLC eLC tb) rec

        17 => -- CL_LPAREN ('(')
          let eLC = packLC line (col + 1) in
          advanceTo src (MkGroupFrame CloseParen sLC eLC :: stk) p (S p) line (col + 1)
            (pushTok TOK_SYM_PAREN 0 (cast p) sLC eLC tb) rec

        18 => -- CL_COMMA (',')
          let eLC = packLC line (col + 1) in
          advanceTo src stk p (S p) line (col + 1) (pushTok TOK_SYM_COMMA 0 (cast p) sLC eLC tb) rec

        19 => -- CL_SEMI (';')
          let eLC = packLC line (col + 1) in
          advanceTo src stk p (S p) line (col + 1) (pushTok TOK_SYM_SEMICOLON 0 (cast p) sLC eLC tb) rec

        20 => -- CL_UNDER ('_')
          if S p < n && peekByte src (S p) == 95 then
            if matchBytes src (p + 2) [76, 79, 67, 95, 95] then -- __LOC__
              let eLC = packLC line (col + 7) in
              advanceTo src stk p (p + 7) line (col + 7) (pushTok TOK_DBG_LOC 0 (cast p) sLC eLC tb) rec
            else if matchBytes src (p + 2) [70, 73, 76, 69, 95, 95] then -- __FILE__
              let eLC = packLC line (col + 8) in
              advanceTo src stk p (p + 8) line (col + 8) (pushTok TOK_DBG_FILE 0 (cast p) sLC eLC tb) rec
            else if matchBytes src (p + 2) [76, 73, 78, 69, 95, 95] then -- __LINE__
              let eLC = packLC line (col + 8) in
              advanceTo src stk p (p + 8) line (col + 8) (pushTok TOK_DBG_LINE 0 (cast p) sLC eLC tb) rec
            else if matchBytes src (p + 2) [67, 79, 76, 95, 95] then -- __COL__
              let eLC = packLC line (col + 7) in
              advanceTo src stk p (p + 7) line (col + 7) (pushTok TOK_DBG_COL 0 (cast p) sLC eLC tb) rec
            else
              let eLC = packLC line (col + 1) in
              advanceTo src stk p (S p) line (col + 1) (pushTok TOK_SYM_UNDERSCORE 0 (cast p) sLC eLC tb) rec
          else
            let eLC = packLC line (col + 1) in
            advanceTo src stk p (S p) line (col + 1) (pushTok TOK_SYM_UNDERSCORE 0 (cast p) sLC eLC tb) rec

        21 => -- CL_OP
          let endP = scanOpChars src p (minus n p)
              endC = col + cast (minus endP p)
              eLC = packLC line endC
          in advanceTo src stk p endP line endC (emitValidSymbol src p endP sLC eLC tb) rec

        22 => -- CL_UTF8 (b >= 0x80)
          if isUtf8Nbsp src p b then
            let MkScanPos nxt l' c' = skipSpaces src p line col (minus n p) in
            advanceTo src stk p nxt l' c' tb rec
          else if isUtf8Above160 src p b then
            let (endP, endC, hasDot) = scanNamespacedIdent src p col
                eLC = packLC line endC
            in if hasDot
                 then advanceTo src stk p endP line endC
                        (pushTok TOK_DOT_SEP (cast (minus endP p)) (cast p) sLC eLC tb) rec
                 else advanceTo src stk p endP line endC
                        (pushTok TOK_IDENT (cast (minus endP p)) (cast p) sLC eLC tb) rec
          else
            let w = scalarStep n p b
                eLC = packLC line (col + 1)
            in advanceTo src stk p (p + w) line (col + 1)
                 (pushTok TOK_UNRECOGNISED (cast w) (cast p) sLC eLC tb) rec

        _ => -- CL_OTHER
          let eLC = packLC line (col + 1) in
          advanceTo src stk p (S p) line (col + 1)
            (pushTok TOK_UNRECOGNISED 1 (cast p) sLC eLC tb) rec

    dispatchString : {n : Nat} -> Vector n Bits8 -> Bool -> Nat -> GroupFrame -> List GroupFrame ->
                     (p : Nat) -> (line, col : Int) -> (1 _ : TapeBuilder) ->
                     (0 rec : (y : Nat) -> LT y (minus n p) -> Accessible LT y) -> !* LexOutcome
    dispatchString {n} src isMulti k top rest p line col tb rec =
      let sLC = packLC line col
          closerHit =
            if isMulti
              then matchBytes src p [34, 34, 34] && matchRepeat src (p + 3) 35 k
              else p < n && peekByte src p == 34 && matchRepeat src (S p) 35 k
                     && not (p + S k < n && peekByte src (p + S k) == 34)
          closerLen = if isMulti then 3 + k else 1 + k
      in if closerHit then
           let endC = col + cast closerLen
               eLC = packLC line endC
           in advanceTo src rest p (p + closerLen) line endC
                (pushTok TOK_STR_END 0 (cast p) sLC eLC tb) rec
         else if p < n && peekByte src p == 92 && matchRepeat src (S p) 35 k
                   && (p + S k < n) && peekByte src (p + S k) == 123 then -- interpStart
           let iLen = 2 + k
               endC = col + cast iLen
               eLC = packLC line endC
           in advanceTo src (MkGroupFrame CloseInterp sLC eLC :: top :: rest) p (p + iLen) line endC
                (pushTok TOK_INTERP_BEGIN 0 (cast p) sLC eLC tb) rec
         else
           let MkStrScanRes endP endL endC hasEsc = scanStringPiece src isMulti k p line col in
           if endP > p then
             let tag = if hasEsc then TOK_STR_ESC else TOK_STR_RAW
                 eLC = packLC endL endC
             in advanceTo src (top :: rest) p endP endL endC
                  (pushTok tag (cast (minus endP p)) (cast p) sLC eLC tb) rec
           else
             lexUnclosed top rest tb

    loop {n} src stk p line col tb (Access rec) =
      if p >= n then
        case stk of
          [] => lexFinish sb line col tb
          (top :: rest) => lexUnclosed top rest tb
      else
        let b = peekByte src p in
        case stk of
          [] =>
            if stopOnColon && b == 58 -- ':'
              then lexFinish sb line col tb
              else dispatchNormal src [] p line col b tb rec

          (top :: rest) =>
            case top.kind of
              CloseSingleStr k => dispatchString src False k top rest p line col tb rec
              CloseMultiStr  k => dispatchString src True  k top rest p line col tb rec
              CloseParen =>
                if b == 41 then -- ')'
                  let sLC = packLC line col; eLC = packLC line (col + 1) in
                  advanceTo src rest p (S p) line (col + 1)
                    (pushTok TOK_SYM_PAREN_CLOSE 0 (cast p) sLC eLC tb) rec
                else dispatchNormal src (top :: rest) p line col b tb rec
              CloseBrace =>
                if b == 125 then -- '}'
                  let sLC = packLC line col; eLC = packLC line (col + 1) in
                  advanceTo src rest p (S p) line (col + 1)
                    (pushTok TOK_SYM_BRACE_CLOSE 0 (cast p) sLC eLC tb) rec
                else dispatchNormal src (top :: rest) p line col b tb rec
              CloseBracket =>
                if b == 93 then -- ']'
                  let sLC = packLC line col; eLC = packLC line (col + 1) in
                  advanceTo src rest p (S p) line (col + 1)
                    (pushTok TOK_SYM_BRACKET_CLOSE 0 (cast p) sLC eLC tb) rec
                else dispatchNormal src (top :: rest) p line col b tb rec
              CloseIdiom =>
                if b == 124 && S p < n && peekByte src (S p) == 93 then -- '|]'
                  let sLC = packLC line col; eLC = packLC line (col + 2) in
                  advanceTo src rest p (p + 2) line (col + 2)
                    (pushTok TOK_SYM_IDIOM_CLOSE 0 (cast p) sLC eLC tb) rec
                else dispatchNormal src (top :: rest) p line col b tb rec
              CloseInterp =>
                if b == 125 then -- '}'
                  let sLC = packLC line col; eLC = packLC line (col + 1) in
                  advanceTo src rest p (S p) line (col + 1)
                    (pushTok TOK_INTERP_END 0 (cast p) sLC eLC tb) rec
                else dispatchNormal src (top :: rest) p line col b tb rec

||| Convenience wrapper lexing a `String` via `utf8Bytes`.
export
lexStringDFA : (stopOnColon : Bool) -> String -> LexOutcome
lexStringDFA stopOnColon str = lexSourceBytes stopOnColon (utf8Bytes str)
