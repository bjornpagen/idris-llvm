-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| SWAR Idris 2 source tokenizer built directly on `Typecomb.Core.Cursor`
||| (`SourceBuf` + `TapeWriter` + flat `TokenTape`) and `Typecomb.Lex.Swar`.
|||
||| Zero `Vector n Bits8` byte copies, zero `LArray` tape builders, machine `Int`
||| cursors in the scanning loops, 64-bit SWAR keyword/symbol/pragma
||| dispatch (`reservedOfBuf`/`pragmaOfBuf`), and explicit group
||| stack for exact `ComposeNotClosing` diagnostics.
module Parser.Lex

import Array
import Core.Name.Known
import Data.Bits
import Data.Buffer
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Parser.Lexer.Pragma
import public Parser.Lexer.Reserved
import public Typecomb.Core.Cursor
import public Typecomb.Lex.Swar

%default total

------------------------------------------------------------------------------
-- Lexer StopReason and Idris 2 TokTag Constants
------------------------------------------------------------------------------

||| Why lexing stopped before reaching the end of input.
public export
data StopReason
  = NoRuleApply Int Int
  | NotUtf8 Int Int
  | ComposeNotClosing (Int, Int) (Int, Int)

-- The tags of the tokens that are not reserved words or symbols: below
-- `firstReserved`, but for Typecomb's sentinel TOK_END_INPUT, 255.
public export TOK_IDENT            : TokTag; TOK_IDENT            = 1
public export TOK_DOT_SEP          : TokTag; TOK_DOT_SEP          = 2
public export TOK_HOLE             : TokTag; TOK_HOLE             = 3
public export TOK_DOT_IDENT        : TokTag; TOK_DOT_IDENT        = 4
public export TOK_SYMBOL           : TokTag; TOK_SYMBOL           = 5
-- An integer: its aux is the radix, its bytes the literal as written.
public export TOK_INT              : TokTag; TOK_INT              = 6
public export TOK_DOUBLE           : TokTag; TOK_DOUBLE           = 8
public export TOK_CHAR             : TokTag; TOK_CHAR             = 9
public export TOK_STR_BEGIN_SINGLE : TokTag; TOK_STR_BEGIN_SINGLE = 10
public export TOK_STR_BEGIN_MULTI  : TokTag; TOK_STR_BEGIN_MULTI  = 11
public export TOK_STR_END          : TokTag; TOK_STR_END          = 12
public export TOK_INTERP_BEGIN     : TokTag; TOK_INTERP_BEGIN     = 13
public export TOK_INTERP_END       : TokTag; TOK_INTERP_END       = 14
public export TOK_STR_RAW          : TokTag; TOK_STR_RAW          = 15
public export TOK_STR_ESC          : TokTag; TOK_STR_ESC          = 16
public export TOK_DOC_COMMENT      : TokTag; TOK_DOC_COMMENT      = 17
public export TOK_CG_DIRECTIVE     : TokTag; TOK_CG_DIRECTIVE     = 18
public export TOK_PRAGMA           : TokTag; TOK_PRAGMA           = 19
public export TOK_UNRECOGNISED     : TokTag; TOK_UNRECOGNISED     = 20
public export TOK_DBG_LOC          : TokTag; TOK_DBG_LOC          = 21
public export TOK_DBG_FILE         : TokTag; TOK_DBG_FILE         = 22
public export TOK_DBG_LINE         : TokTag; TOK_DBG_LINE         = 23
public export TOK_DBG_COL          : TokTag; TOK_DBG_COL          = 24

public export %inline
isWordTag : TokTag -> Bool
isWordTag t = t >= firstReserved && t < firstSymbol

public export %inline
isSymbolTag : TokTag -> Bool
isSymbolTag t = t >= firstSymbol && t < TOK_END_INPUT

------------------------------------------------------------------------------
-- Byte Classes
------------------------------------------------------------------------------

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

%inline
isAsciiUpper : Bits8 -> Bool
isAsciiUpper b = b >= 65 && b <= 90

%inline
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

-- What a token may be by its first byte.
data LeadClass
  = ClOther
  | ClSpace
  | ClLower
  | ClUpper
  | ClDigit
  | ClDash
  | ClBar
  | ClString
  | ClCharLit
  | ClBracket
  | ClPercent
  | ClHole
  | ClMark Reserved
  | ClUnderscore
  | ClOp
  | ClUtf8

leadClass : Bits8 -> LeadClass
leadClass b =
  if b >= 0x80 then ClUtf8
  else if b >= 97 && b <= 122 then ClLower
  else if isAsciiUpper b then ClUpper
  else if isAsciiDigit b then ClDigit
  else if isAsciiSpace b then ClSpace
  else case b of
    45  => ClDash              -- '-'
    124 => ClBar               -- '|'
    34  => ClString            -- '"'
    35  => ClString            -- '#'
    39  => ClCharLit           -- '\''
    40  => ClBracket           -- '('
    46  => ClBracket           -- '.'
    64  => ClBracket           -- '@'
    91  => ClBracket           -- '['
    96  => ClBracket           -- '`'
    123 => ClBracket           -- '{'
    37  => ClPercent           -- '%'
    63  => ClHole              -- '?'
    44  => ClMark SymComma     -- ','
    59  => ClMark SymSemicolon -- ';'
    95  => ClUnderscore        -- '_'
    _   => if isAsciiOp b then ClOp else ClOther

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
-- Low-Level Byte & Identifier Helpers over Sentinel-Padded SourceBuf
------------------------------------------------------------------------------

-- Every loop here reads a byte or more at each step, so the bytes it may read
-- bound its steps (its `left`). Past the end of the file a byte reads as 0.
%inline
bytesFrom : SourceBuf -> Int -> Nat
bytesFrom src p = cast (sourceLen src - p)

-- Whether these three bytes stand at `p`. No caller asks for a 0, so the ones
-- past the end match nothing.
%inline
match3Buf : SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> IO Bool
match3Buf src p b0 b1 b2 = do
  x0 <- byteAtIO src p
  if x0 /= b0 then pure False else do
    x1 <- byteAtIO src (p + 1)
    if x1 /= b1 then pure False else (== b2) <$> byteAtIO src (p + 2)

matchRepeatBuf : SourceBuf -> Int -> Bits8 -> Int -> IO Bool
matchRepeatBuf src p ch k =
  if k <= 0 then pure True
  else if p + k > sourceLen src then pure False
  else do
    run <- swarCountByteIO src p ch
    pure (run >= k)

export %inline
isIdentStartBufIO : SourceBuf -> Int -> IO Bool
isIdentStartBufIO src p =
  if p >= sourceLen src then pure False
  else do
    b <- byteAtIO src p
    if b < 0x80 then pure (isAsciiIdentStart b)
      else isUtf8Above160IO src p b

export %inline
isCapStartBufIO : SourceBuf -> Int -> IO Bool
isCapStartBufIO src p =
  if p >= sourceLen src then pure False
  else do
    b <- byteAtIO src p
    if b < 0x80 then pure (isAsciiCapStart b)
      else isUtf8Above160IO src p b

scanIdentWithDashIO : Bool -> SourceBuf -> Int -> Int -> IO (Int, Int)
scanIdentWithDashIO allowDash src p col = do
  b <- byteAtIO src p
  if b < 0x80
    then swarScanIdentTailIO src (p + 1) (col + 1) True allowDash True
    else do
      w <- utf8ScalarWidthIO src p b
      swarScanIdentTailIO src (p + w) (col + 1) True allowDash True

scanIdentFromIO : SourceBuf -> Int -> Int -> IO (Int, Int)
scanIdentFromIO = scanIdentWithDashIO False

export
scanIdentDashFromIO : SourceBuf -> Int -> Int -> IO (Int, Int)
scanIdentDashFromIO = scanIdentWithDashIO True

-- The end of the run of `ok` bytes that starts at `p`.
scanRunIO : (ok : Bits8 -> Bool) -> SourceBuf -> Int -> IO Int
scanRunIO ok src p = go (bytesFrom src p) p
  where
    go : (left : Nat) -> Int -> IO Int
    go Z cur = pure cur
    go (S k) cur = do
      b <- byteAtIO src cur
      if ok b then go k (cur + 1) else pure cur

-- The end of the digits from `p`, where one `_` may stand before a digit.
scanUnderscoredIO : (ok : Bits8 -> Bool) -> SourceBuf -> Int -> IO Int
scanUnderscoredIO ok src p = go (bytesFrom src (p + 1)) (p + 1)
  where
    go : (left : Nat) -> Int -> IO Int
    go Z cur = pure cur
    go (S k) cur = do
      b  <- byteAtIO src cur
      b1 <- byteAtIO src (cur + 1)
      if ok b || (b == 95 && ok b1) then go k (cur + 1) else pure cur

------------------------------------------------------------------------------
-- Namespaced Identifiers (`Cap (. Cap)* (. ident)?`)
------------------------------------------------------------------------------

scanNs : (left : Nat) -> SourceBuf -> Int -> Int -> Bool -> IO (Int, Int, Bool)
scanNs Z _ cur curCol hasDot = pure (cur, curCol, hasDot)
scanNs (S k) src cur curCol hasDot = do
  b <- byteAtIO src cur
  named <- if b == 46 then isIdentStartBufIO src (cur + 1) else pure False
  if not named then pure (cur, curCol, hasDot)
    else do
      cap <- isCapStartBufIO src (cur + 1)
      (segEnd, segCol) <- scanIdentFromIO src (cur + 1) (curCol + 1)
      if cap then scanNs k src segEnd segCol True else pure (segEnd, segCol, True)

||| Scan a namespaced identifier starting at `p` (precondition: `isCapStartBufIO src p`).
||| Returns `(endPos, endCol, hasDot)`.
export
scanNamespacedIdentIO : SourceBuf -> Int -> Int -> IO (Int, Int, Bool)
scanNamespacedIdentIO src p col = do
  (p1, c1) <- scanIdentFromIO src p col
  scanNs (bytesFrom src p1) src p1 c1 False

------------------------------------------------------------------------------
-- Character Literals (All 34 Control Names + \x / \o / \DEC + Escaped Scalars)
------------------------------------------------------------------------------

scanCharLitIO : SourceBuf -> Int -> Int -> Int -> IO (Maybe ScanPos)
scanCharLitIO src p line col = do
  -- Past the end of the file a byte reads as 0, which no rule here takes.
  b1 <- byteAtIO src (p + 1)
  if b1 == 39 then pure Nothing
    else if b1 /= 92 then stepScalarIO src (p + 1) line (col + 1) 0 >>= closing
    else do
      let body = p + 2
      b2 <- byteAtIO src body
      b3 <- byteAtIO src (body + 1)
      b4 <- byteAtIO src (body + 2)
      case controlEscape b2 b3 b4 of
        Just (n, _) => closingAscii (body + cast n)
        Nothing =>
          if b2 == 120 && isAsciiHex b3 then scanRunIO isAsciiHex src (body + 1) >>= closingAscii
            else if b2 == 111 && isAsciiOct b3 then scanRunIO isAsciiOct src (body + 1) >>= closingAscii
            else if isAsciiDigit b2 then swarScanDigitsIO src body >>= closingAscii
            else stepScalarIO src body line (col + 2) 0 >>= closing
  where
    -- The literal, if its closing quote stands where its body ends.
    closing : ScanPos -> IO (Maybe ScanPos)
    closing (MkScanPos q l c) = do
      bq <- byteAtIO src q
      pure (if bq == 39 then Just (MkScanPos (q + 1) l (c + 1)) else Nothing)

    -- `closing` for an escape of ASCII bytes, given its end.
    closingAscii : Int -> IO (Maybe ScanPos)
    closingAscii q = closing (MkScanPos q line (col + (q - p)))

------------------------------------------------------------------------------
-- Nested Block Comments (`{- ... -}`, SWAR Fast Path + Cold Buffer Memo)
------------------------------------------------------------------------------

data BCState = BCBody | BCBrace | BCDash | BCDoubleDash

bcStateIdx : BCState -> Int
bcStateIdx BCBody       = 0
bcStateIdx BCBrace      = 1
bcStateIdx BCDash       = 2
bcStateIdx BCDoubleDash = 3

%inline
isBCPlain : Bits8 -> Bool
isBCPlain b = b /= 45 && b /= 123 && b /= 34 && b /= 39

data FastBCRes = FastHit ScanPos | FastFail | FastRetry

initMemoInt32 : Buffer -> Int -> IO ()
initMemoInt32 buf nCells = go (cast nCells) 0
  where
    go : (left : Nat) -> Int -> IO ()
    go Z _ = pure ()
    go (S k) i = do
      setInt32 buf (prim__shl_Int i 2) 2147483647
      go k (i + 1)

data BCStep = BCGo BCState Int Int Int | BCOk ScanPos | BCFail

stepBCBodyIO : SourceBuf -> Int -> Int -> Int -> Int -> Bits8 -> IO BCStep
stepBCBodyIO src len cur l c b =
  if isBCPlain b then do
    MkScanPos nxt l' c' <- swarScanUntil4IO src cur l c 0 45 123 34 39
    pure (if nxt >= len then BCOk (MkScanPos nxt l' c') else BCGo BCBody nxt l' c')
  else if b == 123 then pure (BCGo BCBrace (cur + 1) l (c + 1))
  else if b == 45  then pure (BCGo BCDash  (cur + 1) l (c + 1))
  else if b == 39  then
    case !(scanCharLitIO src cur l c) of
      Just (MkScanPos nxt l' c') => pure (BCGo BCBody nxt l' c')
      Nothing => pure (BCGo BCBody (cur + 1) l (c + 1))
  else
    case !(swarScanPlainStringIO src cur l c 0) of
      Just (MkScanPos nxt l' c') => pure (BCGo BCBody nxt l' c')
      Nothing => pure BCFail

tryAlt : Maybe Buffer -> IO FastBCRes -> IO FastBCRes -> IO FastBCRes
tryAlt Nothing  first _      = first
tryAlt (Just _) first second = case !first of
  FastHit sp => pure (FastHit sp)
  _          => second

-- Unified 4-state nested block comment automaton. `memo = Nothing` runs the
-- zero-allocation SWAR fast path (returning `FastRetry` if ambiguous `{--`/`{-}`
-- fails to close); `memo = Just buf` runs the memoized backtracking path.
scanBC : (left : Nat) -> SourceBuf -> Int -> Maybe Buffer -> BCState ->
         (depth : Int) -> (ambig : Bool) -> (cur, l, c : Int) -> IO FastBCRes
scanBC Z _ _ memo _ _ ambig _ _ _ = pure (if isNothing memo && ambig then FastRetry else FastFail)
scanBC (S k) src len memo st depth ambig cur l c =
  if cur >= len then pure (if isNothing memo && ambig then FastRetry else FastFail)
  else do
    let failRes : FastBCRes
        failRes = if isNothing memo && ambig then FastRetry else FastFail
    let slotOff = prim__shl_Int (cur * 4 + bcStateIdx st) 2
    prevFail <- case memo of
      Nothing  => pure (the Int32 2147483647)
      Just buf => getInt32 buf slotOff
    if isJust memo && cast depth >= prevFail then pure FastFail
      else do
        let ambig' = ambig || isJust memo
        let stepTo : BCState -> Int -> Int -> Int -> Int -> IO FastBCRes
            stepTo st' d' nxt l' c' = scanBC k src len memo st' d' ambig' nxt l' c'
        let runBodyByte : Bits8 -> IO FastBCRes
            runBodyByte b = case !(stepBCBodyIO src len cur l c b) of
              BCOk sp => pure (FastHit sp)
              BCFail => pure failRes
              BCGo st' nxt l' c' => stepTo st' depth nxt l' c'
        b <- byteAtIO src cur
        ans <- case st of
          BCBody => runBodyByte b
          BCBrace =>
            if b == 45 then do
              extra <- swarCountByteIO src (cur + 1) 45
              let dashes = 1 + extra
                  nxt    = cur + dashes
                  c'     = c + dashes
              if nxt >= len then pure (FastHit (MkScanPos nxt l c'))
                else tryAlt memo (scanBC k src len memo BCDash (depth + 1) True nxt l c')
                                 (stepTo BCDash depth (cur + 1) l (c + 1))
            else runBodyByte b
          BCDash =>
            if b == 45 then
              tryAlt memo (scanBC k src len memo BCDoubleDash depth True (cur + 1) l (c + 1))
                          (stepTo BCDash depth (cur + 1) l (c + 1))
            else if b == 125 then
              if depth <= 0 then pure (FastHit (MkScanPos (cur + 1) l (c + 1)))
                else tryAlt memo (scanBC k src len memo BCBody (depth - 1) True (cur + 1) l (c + 1))
                                 (runBodyByte b)
            else runBodyByte b
          BCDoubleDash => do
            extra <- swarCountByteIO src cur 45
            let afterD = cur + extra
                cD     = c + extra
                tryLine : IO FastBCRes
                tryLine = do
                  (eolP, _) <- swarScanToEolIO src afterD cD
                  let nxt = eolP + 1
                  if eolP >= len then pure (if isNothing memo then FastRetry else FastFail)
                    else if nxt >= len then pure (FastHit (MkScanPos nxt (l + 1) 0))
                    else scanBC k src len memo BCBody depth True nxt (l + 1) 0
            closeHit <- if afterD < len then (== 125) <$> byteAtIO src afterD else pure False
            if not closeHit then tryLine
              else if depth <= 0 then pure (FastHit (MkScanPos (afterD + 1) l (cD + 1)))
              else tryAlt memo (scanBC k src len memo BCBody (depth - 1) True (afterD + 1) l (cD + 1)) tryLine
        case (memo, ans) of
          (Just buf, FastFail)  => setInt32 buf slotOff (cast depth) *> pure FastFail
          (Just buf, FastRetry) => setInt32 buf slotOff (cast depth) *> pure FastFail
          _                     => pure ans

runBlockCommentMemoIO : SourceBuf -> Int -> Int -> Int -> IO (Maybe ScanPos)
runBlockCommentMemoIO src startBody line startCol = do
  let len = sourceLen src
      nCells = len * 4 + 4
  Just memo <- newBuffer (prim__shl_Int nCells 2)
    | Nothing => pure Nothing
  initMemoInt32 memo nCells
  case !(scanBC (bytesFrom src startBody) src len (Just memo) BCBody 0 True startBody line startCol) of
    FastHit sp => pure (Just sp)
    _          => pure Nothing

||| Scan a nested Idris 2 block comment starting at `"{-"` (`pos`), using an
||| 8-byte SWAR fast path and a cold memoized PEG fallback.
export
scanBlockCommentIO : SourceBuf -> (pos, line, col : Int) -> IO (Maybe ScanPos)
scanBlockCommentIO src pos line col = do
  let len = sourceLen src
      afterOpen = pos + 2
  extraDashes <- swarCountByteIO src afterOpen 45
  let startBody = afterOpen + extraDashes
      startCol  = col + 2 + extraDashes
  if startBody >= len then pure (Just (MkScanPos startBody line startCol))
    else case !(scanBC (bytesFrom src startBody) src len Nothing BCBody 0 False startBody line startCol) of
      FastHit sp => pure (Just sp)
      FastFail   => pure Nothing
      FastRetry  => runBlockCommentMemoIO src startBody line startCol

------------------------------------------------------------------------------
-- Numeric, `%cg`, Multiline String, String Piece, and Magic Debug Scanners
------------------------------------------------------------------------------

-- The end of the floating-point literal at `p`, if one stands there: digits, a
-- point, digits, and an exponent where it has a digit.
scanDoubleLitIO : SourceBuf -> Int -> IO (Maybe Int)
scanDoubleLitIO src p = do
  point <- swarScanDigitsIO src p
  46 <- byteAtIO src point | _ => pure Nothing
  True <- isAsciiDigit <$> byteAtIO src (point + 1) | _ => pure Nothing
  end <- swarScanDigitsIO src (point + 1)
  101 <- byteAtIO src end | _ => pure (Just end)
  sign <- byteAtIO src (end + 1)
  let digits = if sign == 45 || sign == 43 then end + 2 else end + 1
  True <- isAsciiDigit <$> byteAtIO src digits | _ => pure (Just end)
  Just <$> swarScanDigitsIO src digits

skipInlineSpacesIO : SourceBuf -> Int -> Int -> IO (Int, Int)
skipInlineSpacesIO src p col = go (bytesFrom src p) p col
  where
    go : (left : Nat) -> Int -> Int -> IO (Int, Int)
    go Z cur c = pure (cur, c)
    go (S k) cur c = do
      b <- byteAtIO src cur
      nbsp <- isUtf8NbspIO src cur b
      if b == 32 || b == 9 || b == 11 || b == 12 then go k (cur + 1) (c + 1)
        else if nbsp then go k (cur + 2) (c + 1)
        else pure (cur, c)

-- The end of the line that ends at `p`, if one does. A carriage return alone
-- ends one here, and moves on by a column.
matchNewlineIO : SourceBuf -> Int -> Int -> Int -> IO (Maybe ScanPos)
matchNewlineIO src p line col = do
  b <- byteAtIO src p
  b1 <- byteAtIO src (p + 1)
  pure $ if b == 10 then Just (MkScanPos (p + 1) (line + 1) 0)
    else if b /= 13 then Nothing
    else if b1 == 10 then Just (MkScanPos (p + 2) (line + 1) 0)
    else Just (MkScanPos (p + 1) line (col + 1))

tryMultilineBeginIO : SourceBuf -> Int -> Int -> Int -> IO (Maybe ScanPos)
tryMultilineBeginIO src afterHash line colAfterHash = do
  okQ <- match3Buf src afterHash 34 34 34
  if not okQ then pure Nothing
    else do
      (afterSp, colSp) <- skipInlineSpacesIO src (afterHash + 3) (colAfterHash + 3)
      matchNewlineIO src afterSp line colSp

-- The end of the `%cg` directive at `p`: a word and a braced text, or else the
-- rest of the line.
scanCgDirectiveIO : SourceBuf -> Int -> Int -> Int -> IO ScanPos
scanCgDirectiveIO src p line col = do
  MkScanPos word l1 c1 <- swarSkipSpacesIO src (p + 3) line (col + 3) 0 True
  wordEnd <- scanRunIO isAsciiAlphaNum src word
  MkScanPos brace l2 c2 <- swarSkipSpacesIO src wordEnd l1 (c1 + (wordEnd - word)) 0 True
  b <- byteAtIO src brace
  if word == p + 3 || wordEnd == word || b /= 123 then restOfLine else do
    MkScanPos end l3 c3 <- swarScanUntil4IO src (brace + 1) l2 (c2 + 1) 0 125 125 125 125
    if end < sourceLen src then pure (MkScanPos (end + 1) l3 (c3 + 1)) else restOfLine
  where
    restOfLine : IO ScanPos
    restOfLine = do
      (end, c) <- swarScanToEolIO src (p + 3) (col + 3)
      pure (MkScanPos end line c)

record StrScanRes where
  constructor MkStrScanRes
  endPos  : Int
  endLine : Int
  endCol  : Int
  hasEsc  : Bool

-- Whether the quotes and the `k` hashes that close a string stand at `p`.
isStringCloserIO : SourceBuf -> Bool -> Int -> Int -> IO Bool
isStringCloserIO src isMulti k p = do
  let quotes : Int = if isMulti then 3 else 1
  quoted <- matchRepeatBuf src p 34 quotes
  if quoted then matchRepeatBuf src (p + quotes) 35 k else pure False

isStringInterpIO : SourceBuf -> Int -> Int -> IO Bool
isStringInterpIO src k p = do
  92 <- byteAtIO src p | _ => pure False
  True <- matchRepeatBuf src (p + 1) 35 k | _ => pure False
  (== 123) <$> byteAtIO src (p + 1 + k)

scanStringPieceIO : SourceBuf -> Bool -> Int -> Int -> Int -> Int -> IO StrScanRes
scanStringPieceIO src isMulti k p line col = go (bytesFrom src p) p line col False
  where
    len : Int
    len = sourceLen src

    go : (left : Nat) -> Int -> Int -> Int -> Bool -> IO StrScanRes
    go Z cur l c esc = pure (MkStrScanRes cur l c esc)
    go (S k') cur l c esc = do
      -- SWAR fast-skip over plain non-special bytes (`\`, `"`, `\n`, `\r`).
      MkScanPos p1 l1 c1 <- swarScanUntil4IO src cur l c 0 92 34 10 13
      if p1 >= len then pure (MkStrScanRes p1 l1 c1 esc)
        else do
          b <- byteAtIO src p1
          if b == 92
            then do
              let escBody = p1 + 1 + k
              okH <- if escBody < len then matchRepeatBuf src (p1 + 1) 35 k else pure False
              if okH
                then do
                  eb <- byteAtIO src escBody
                  if eb == 123
                    then pure (MkStrScanRes p1 l1 c1 esc)
                    else do
                      MkScanPos p2 l2 c2 <- stepScalarIO src escBody l1 (c1 + 1 + k) 0
                      go k' p2 l2 c2 True
                else go k' (p1 + 1) l1 (c1 + 1) esc
            else if b == 34
              then do
                cl <- isStringCloserIO src isMulti k p1
                if cl then pure (MkStrScanRes p1 l1 c1 esc)
                  else go k' (p1 + 1) l1 (c1 + 1) esc
            else if not isMulti && (b == 10 || b == 13)
              then pure (MkStrScanRes p1 l1 c1 esc)
            else if b == 10
              then go k' (p1 + 1) (l1 + 1) 0 esc
            else go k' (p1 + 1) l1 (c1 + 1) esc

-- Single 64-bit load matcher for `__LOC__`, `__FILE__`, `__LINE__`, `__COL__`.
matchDebugInfoIO : SourceBuf -> Int -> IO (Maybe (TokTag, Int))
matchDebugInfoIO src p = do
  let len = sourceLen src
  if p + 7 > len
    then pure Nothing
    else do
      w <- u64AtIO src p
      let w7 = prim__and_Bits64 w 0xffffffffffffff
      if w7 == 26844865485365087 then pure (Just (TOK_DBG_LOC, 7))      -- "__LOC__"
        else if w7 == 26844904139480927 then pure (Just (TOK_DBG_COL, 7)) -- "__COL__"
        else if p + 8 <= len then
          if w == 6872287750339845983 then pure (Just (TOK_DBG_FILE, 8))      -- "__FILE__"
          else if w == 6872287758930173791 then pure (Just (TOK_DBG_LINE, 8)) -- "__LINE__"
          else pure Nothing
        else pure Nothing

------------------------------------------------------------------------------
-- Explicit Group Stack & Main SWAR Lexer Loop
------------------------------------------------------------------------------

-- What ends a group: a token spelled by one byte, or by two (else the second is
-- 0); or a string's quotes, three or one, and its hashes.
data Closer
  = Closes TokTag Bits8 Bits8
  | ClosesString Bool Int

-- The bracket three bytes open: its token, its width and what closes it.
bracketOf : (b0, b1, b2 : Bits8) -> Maybe (Reserved, Int, Closer)
bracketOf = \b0, b1, b2 => case b0 of
    40  => Just (SymParen, 1, paren)
    46  => case b1 of
      40 => Just (SymDotParen, 2, paren)
      91 => if b2 == 124 then Just (SymDotIdiom, 3, idiom) else Nothing
      _  => Nothing
    64  => if b1 == 123 then Just (SymAtBrace, 2, brace) else Nothing
    91  => case b1 of
      124 => Just (SymIdiom, 2, idiom)
      60  => Just (SymSnocBracket, 2, bracket)
      62  => Just (SymListBracket, 2, bracket)
      _   => Just (SymBracket, 1, bracket)
    96  => case b1 of
      40  => Just (SymQuoteParen, 2, paren)
      123 => Just (SymQuoteBrace, 2, brace)
      91  => Just (SymQuoteBracket, 2, bracket)
      _   => Nothing
    123 => Just (SymBrace, 1, brace)
    _   => Nothing
  where
    paren, idiom, brace, bracket : Closer
    paren   = Closes (tagOf SymParenClose) 41 0
    idiom   = Closes (tagOf SymIdiomClose) 124 93
    brace   = Closes (tagOf SymBraceClose) 125 0
    bracket = Closes (tagOf SymBracketClose) 93 0

record GroupFrame where
  constructor MkGroupFrame
  closer  : Closer
  openSLC : Bits64
  openELC : Bits64

-- What a step at the cursor did: a token or a blank read and the state after it,
-- or nothing, since no rule applies there.
data LexStep
  = LexMore TapeWriter (List GroupFrame) Int Int Int
  | LexFail StopReason

unclosed : GroupFrame -> StopReason
unclosed top = ComposeNotClosing (unpackPos top.openSLC) (unpackPos top.openELC)

-- One step at `p`, with these groups open.
parameters (src : SourceBuf) (tw : TapeWriter) (stk : List GroupFrame) (p, line, col : Int)
  %inline
  blank : ScanPos -> IO LexStep
  blank (MkScanPos end l c) = pure (LexMore tw stk end l c)

  -- The token from `p` to this place, whose text is `len` bytes from `off`.
  %inline
  emitSlice : TokTag -> (aux : Bits32) -> (off, len : Int) -> List GroupFrame -> ScanPos -> IO LexStep
  emitSlice tag aux off len stk' (MkScanPos end l c) = do
    tw' <- pushTapeTokIO tw tag aux off len (packLC line col) (packLC l c)
    pure (LexMore tw' stk' end l c)

  %inline
  emitTo : TokTag -> (aux : Bits32) -> ScanPos -> IO LexStep
  emitTo tag aux end = emitSlice tag aux p (end.pos - p) stk end

  -- The same for a token of `w` ASCII bytes.
  %inline
  emit : TokTag -> (aux : Bits32) -> (w : Int) -> IO LexStep
  emit tag aux w = emitTo tag aux (MkScanPos (p + w) line (col + w))

  -- A token that opens a group.
  openGroup : TokTag -> (aux : Bits32) -> Closer -> ScanPos -> IO LexStep
  openGroup tag aux closer end = emitSlice tag aux p (end.pos - p)
    (MkGroupFrame closer (packLC line col) (packLC end.line end.col) :: stk) end

  emitOp : IO LexStep
  emitOp = do
    w <- (\end => end - p) <$> scanRunIO isAsciiOp src p
    emit (maybe TOK_SYMBOL tagOf !(reservedOfBuf src p w)) 0 w

  -- A name, or the word it spells where that is reserved.
  emitWord : (end, endCol : Int) -> IO LexStep
  emitWord end c =
    emitTo (maybe TOK_IDENT tagOf !(reservedOfBuf src p (end - p))) 0 (MkScanPos end line c)

  emitNamespaced : IO LexStep
  emitNamespaced = do
    (end, c, hasDot) <- scanNamespacedIdentIO src p col
    if hasDot then emitTo TOK_DOT_SEP 0 (MkScanPos end line c) else emitWord end c

  -- The name after the byte at `p`, or else an operator.
  emitPrefixed : TokTag -> IO LexStep
  emitPrefixed tag = do
    True <- isIdentStartBufIO src (p + 1) | False => emitOp
    (end, c) <- scanIdentFromIO src (p + 1) (col + 1)
    emitSlice tag 0 (p + 1) (end - (p + 1)) stk (MkScanPos end line c)

  -- A string that opens with `k` hashes, or else an operator.
  openString : Int -> IO LexStep
  openString k = do
    Nothing <- tryMultilineBeginIO src (p + k) line (col + k)
      | Just end => openGroup TOK_STR_BEGIN_MULTI (cast k) (ClosesString True k) end
    34 <- byteAtIO src (p + k) | _ => emitOp
    openGroup TOK_STR_BEGIN_SINGLE (cast k) (ClosesString False k) (MkScanPos (p + k + 1) line (col + k + 1))

  -- The digits (each `ok`) of an integer, from `start`.
  emitInt : (ok : Bits8 -> Bool) -> (start : Int) -> (radix : Bits32) -> IO LexStep
  emitInt ok start radix = emit TOK_INT radix (!(scanUnderscoredIO ok src start) - p)

  emitNumber : Bits8 -> IO LexStep
  emitNumber b = do
    Nothing <- scanDoubleLitIO src p | Just end => emit TOK_DOUBLE 0 (end - p)
    b1 <- byteAtIO src (p + 1)
    b2 <- byteAtIO src (p + 2)
    if b /= 48 then emitInt isAsciiDigit p 10
      else if b1 == 98 && isBinary b2 then emitInt isBinary (p + 2) 2
      else if (b1 == 120 || b1 == 88) && isAsciiHex b2 then emitInt isAsciiHex (p + 2) 16
      else if b1 == 111 && isAsciiOct b2 then emitInt isAsciiOct (p + 2) 8
      else emitInt isAsciiDigit p 10
    where
      isBinary : Bits8 -> Bool
      isBinary x = x == 48 || x == 49

  lexNormal : Bits8 -> IO LexStep
  lexNormal b = case leadClass b of
    ClSpace => swarSkipSpacesIO src p line col 0 True >>= blank
    ClLower => do
      (end, c) <- swarScanIdentTailIO src (p + 1) (col + 1) True False True
      emitWord end c
    ClUpper => emitNamespaced
    ClDigit => emitNumber b
    ClDash => do
      dashes <- swarCountByteIO src p 45
      after <- byteAtIO src (p + dashes)
      if dashes < 2 || after == 125 then emitOp else do
        (end, c) <- swarScanToEolIO src (p + dashes) (col + dashes)
        blank (MkScanPos end line c)
    ClBar => do
      True <- match3Buf src p 124 124 124 | False => emitOp
      (end, c) <- swarScanToEolIO src (p + 3) (col + 3)
      -- One space after the bars is none of the text.
      sp <- byteAtIO src (p + 3)
      let off = if sp == 32 then p + 4 else p + 3
      emitSlice TOK_DOC_COMMENT 0 off (end - off) stk (MkScanPos end line c)
    ClString => swarCountByteIO src p 35 >>= openString
    ClCharLit => do
      Just end <- scanCharLitIO src p line col | Nothing => emit TOK_UNRECOGNISED 0 1
      emitSlice TOK_CHAR 0 (p + 1) (end.pos - (p + 2)) stk end
    ClBracket => do
      b1 <- byteAtIO src (p + 1)
      b2 <- byteAtIO src (p + 2)
      let comment : IO (Maybe ScanPos)
          comment = if b == 123 && b1 == 45 then scanBlockCommentIO src p line col else pure Nothing
      Nothing <- comment | Just end => blank end
      case bracketOf b b1 b2 of
        Just (opening, w, closer) => openGroup (tagOf opening) 0 closer (MkScanPos (p + w) line (col + w))
        Nothing => case b of
          46 => emitPrefixed TOK_DOT_IDENT
          96 => emit (tagOf SymBackquote) 0 1
          _  => emitOp
    ClPercent => do
      False <- match3Buf src p 37 99 103
        | True => scanCgDirectiveIO src p line col >>= emitTo TOK_CG_DIRECTIVE 0
      True <- isIdentStartBufIO src (p + 1) | False => emitOp
      (end, c) <- scanIdentFromIO src (p + 1) (col + 1)
      let end' = MkScanPos end line c
      case !(pragmaOfBuf src (p + 1) (end - (p + 1))) of
        Just kw => emitTo TOK_PRAGMA (cast (pragmaTag kw)) end'
        Nothing => emitTo TOK_UNRECOGNISED 0 end'
    ClHole => emitPrefixed TOK_HOLE
    ClMark r => emit (tagOf r) 0 1
    ClUnderscore => do
      Just (tag, w) <- matchDebugInfoIO src p | Nothing => emit (tagOf SymUnderscore) 0 1
      emit tag 0 w
    ClOp => emitOp
    ClUtf8 => do
      False <- isUtf8NbspIO src p b | True => swarSkipSpacesIO src p line col 0 True >>= blank
      False <- isUtf8Above160IO src p b | True => emitNamespaced
      w <- utf8ScalarWidthIO src p b
      emitTo TOK_UNRECOGNISED 0 (MkScanPos (p + w) line (col + 1))
    ClOther => emit TOK_UNRECOGNISED 0 1

  -- One step in the string `top`: what closes it, an interpolation, or a piece.
  lexString : (isMulti : Bool) -> (k : Int) -> (top : GroupFrame) -> (rest : List GroupFrame) -> IO LexStep
  lexString isMulti k top rest = do
    let w : Int = (if isMulti then 3 else 1) + k
    quoted <- isStringCloserIO src isMulti k p
    after <- byteAtIO src (p + w)
    if quoted && (isMulti || after /= 34)
      then emitSlice TOK_STR_END 0 p w rest (MkScanPos (p + w) line (col + w))
      else if !(isStringInterpIO src k p)
        then openGroup TOK_INTERP_BEGIN 0 (Closes TOK_INTERP_END 125 0) (MkScanPos (p + 2 + k) line (col + 2 + k))
        else do
          MkStrScanRes end l c hasEsc <- scanStringPieceIO src isMulti k p line col
          if end > p then emitTo (if hasEsc then TOK_STR_ESC else TOK_STR_RAW) 0 (MkScanPos end l c)
            else pure (LexFail (unclosed top))

  lexStep : Bits8 -> IO LexStep
  lexStep b = case stk of
    [] => lexNormal b
    top :: rest => case top.closer of
      ClosesString isMulti k => lexString isMulti k top rest
      Closes tag b0 b1 => do
        let w : Int = if b1 == 0 then 1 else 2
        closing <- if b /= b0 then pure False
                     else if b1 == 0 then pure True
                     else (== b1) <$> byteAtIO src (p + 1)
        if closing then emitSlice tag 0 p w rest (MkScanPos (p + w) line (col + w)) else lexNormal b

-- Every step reads a byte or more, so the bytes left bound the steps.
lexFrom : (left : Nat) -> (stopOnColon : Bool) -> SourceBuf -> TapeWriter -> List GroupFrame ->
          (p, line, col : Int) -> IO (Either StopReason TokenTape)
lexFrom left stopOnColon src tw stk p line col = do
  b <- byteAtIO src p
  if p >= sourceLen src || (stopOnColon && b == 58 && isNil stk)
    then case stk of
      []         => Right <$> freezeTapeWriter tw src (packLC line col)
      (top :: _) => pure (Left (unclosed top))
    else case left of
      Z       => pure (Left (NoRuleApply line col))
      S left' =>
        case !(lexStep src tw stk p line col b) of
          LexFail r => pure (Left r)
          LexMore tw' stk' p' line' col' => lexFrom left' stopOnColon src tw' stk' p' line' col'

||| Lex a sentinel-padded `SourceBuf` directly into a flat `TokenTape`
||| using `Typecomb.Lex.Swar` and 64-bit SWAR vocabulary tables.
export
lexSourceBufIO : (stopOnColon : Bool) -> SourceBuf -> IO (Either StopReason TokenTape)
lexSourceBufIO stopOnColon src = do
  let len = sourceLen src
  Just tw0 <- newTapeWriter (if stopOnColon then 0 else prim__shr_Int len 2 + 4)
    | Nothing => pure (Left (NoRuleApply 0 0))
  lexFrom (cast len) stopOnColon src tw0 [] 0 0 0

||| The first byte of a file that starts no UTF-8 character. Every later reading
||| of the file as text would put U+FFFD in its place.
export
checkUtf8IO : SourceBuf -> IO (Either StopReason ())
checkUtf8IO src = go (bytesFrom src 0) (MkScanPos 0 0 0)
  where
    go : (left : Nat) -> ScanPos -> IO (Either StopReason ())
    go Z _ = pure (Right ())
    go (S left) (MkScanPos p l c) = do
      b <- byteAtIO src p
      next <- stepScalarIO src p l c 0
      if p >= sourceLen src then pure (Right ())
        else if b >= 0x80 && next.pos == p + 1 then pure (Left (NotUtf8 l c))
        else go left next
