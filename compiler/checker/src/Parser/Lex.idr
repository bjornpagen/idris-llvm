-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| SWAR Idris 2 source tokenizer built directly on `Typecomb.Core.Cursor`
||| (`SourceBuf` + `TapeWriter` + flat `TokenTape`) and `Typecomb.Lex.Swar`.
|||
||| Zero `Vector n Bits8` byte copies, zero `LArray` tape builders, machine `Int`
||| cursors in the scanning loops, 64-bit SWAR keyword/symbol/pragma
||| dispatch (`keywordOfBuf`/`reservedOfBuf`/`pragmaOfBuf`), and explicit group
||| stack for exact `ComposeNotClosing` diagnostics.
module Parser.Lex

import Array
import Data.Bits
import Data.Buffer
import Data.IORef
import Data.List
import Data.Nat
import Data.String
import Parser.Lexer.Pragma
import public Parser.Lexer.Reserved
import Parser.Lexer.Tables
import public Typecomb.Core.Cursor
import public Typecomb.Lex.Swar

%default total

------------------------------------------------------------------------------
-- Lexer StopReason, DebugInfo, and Idris 2 TokTag Constants
------------------------------------------------------------------------------

||| Why lexing stopped before reaching the end of input.
public export
data StopReason
  = NoRuleApply Int Int
  | ComposeNotClosing (Int, Int) (Int, Int)

public export
Eq StopReason where
  NoRuleApply l1 c1 == NoRuleApply l2 c2 = l1 == l2 && c1 == c2
  ComposeNotClosing a b == ComposeNotClosing c d = a == c && b == d
  _ == _ = False

public export
data DebugInfo
  = DebugLoc
  | DebugFile
  | DebugLine
  | DebugCol

export
Eq DebugInfo where
  DebugLoc  == DebugLoc  = True
  DebugFile == DebugFile = True
  DebugLine == DebugLine = True
  DebugCol  == DebugCol  = True
  _         == _         = False

export
Show DebugInfo where
  show DebugLoc  = "__LOC__"
  show DebugFile = "__FILE__"
  show DebugLine = "__LINE__"
  show DebugCol  = "__COL__"

-- Non-keyword, non-reserved 1-byte token tags (1..24; keywords 32..72,
-- symbols 73..110; Typecomb sentinel TOK_END_INPUT = 255).
public export TOK_IDENT            : TokTag; TOK_IDENT            = 1
public export TOK_DOT_SEP          : TokTag; TOK_DOT_SEP          = 2
public export TOK_HOLE             : TokTag; TOK_HOLE             = 3
public export TOK_DOT_IDENT        : TokTag; TOK_DOT_IDENT        = 4
public export TOK_SYMBOL           : TokTag; TOK_SYMBOL           = 5
public export TOK_SMALL_INT        : TokTag; TOK_SMALL_INT        = 6
public export TOK_BIG_INT          : TokTag; TOK_BIG_INT          = 7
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
vectorLen : {k : Nat} -> Vector k a -> Nat
vectorLen {k} _ = k

public export
tokSymEnd : TokTag
tokSymEnd = tokSymBase + cast (vectorLen reservedAtTable)

public export %inline
isKeywordTag : TokTag -> Bool
isKeywordTag t = t >= tokKwBase && t < tokSymBase

public export %inline
isReservedTag : TokTag -> Bool
isReservedTag t = t >= tokSymBase && t < tokSymEnd

public export %inline
debugInfoTokTag : DebugInfo -> TokTag
debugInfoTokTag DebugLoc  = TOK_DBG_LOC
debugInfoTokTag DebugFile = TOK_DBG_FILE
debugInfoTokTag DebugLine = TOK_DBG_LINE
debugInfoTokTag DebugCol  = TOK_DBG_COL

public export %inline
smallIntVal : Bits32 -> Integer
smallIntVal u =
  let i32 : Int32 = cast u in
  cast i32

||| Pre-interning lexer output pairing `Typecomb.Core.Cursor.TokenTape` with
||| cold overflow pools for arbitrary-precision integers and doubles.
public export
record RawIdrisTape where
  constructor MkRawIdrisTape
  tape       : TokenTape
  biCount    : Nat
  bigIntPool : Vector biCount Integer
  dbCount    : Nat
  doublePool : Vector dbCount Double

------------------------------------------------------------------------------
-- Low-Level Byte & Identifier Helpers over Sentinel-Padded SourceBuf
------------------------------------------------------------------------------

-- Every loop here reads a byte or more at each step, so the bytes it may read
-- bound its steps (its `left`). Past the end of the file a byte reads as 0.
%inline
bytesFrom : SourceBuf -> Int -> Nat
bytesFrom src p = cast (sourceLen src - p)

%inline
match2Buf : SourceBuf -> Int -> Bits8 -> Bits8 -> IO Bool
match2Buf src p b0 b1 =
  if p + 2 <= sourceLen src then do
    x0 <- byteAtIO src p
    if x0 /= b0 then pure False
      else do
        x1 <- byteAtIO src (p + 1)
        pure (x1 == b1)
  else pure False

%inline
match3Buf : SourceBuf -> Int -> Bits8 -> Bits8 -> Bits8 -> IO Bool
match3Buf src p b0 b1 b2 =
  if p + 3 <= sourceLen src then do
    x0 <- byteAtIO src p
    if x0 /= b0 then pure False
      else do
        x1 <- byteAtIO src (p + 1)
        if x1 /= b1 then pure False
          else do
            x2 <- byteAtIO src (p + 2)
            pure (x2 == b2)
  else pure False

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

export
scanIdentFromIO : SourceBuf -> Int -> Int -> IO (Int, Int)
scanIdentFromIO src p col = do
  b <- byteAtIO src p
  if b < 0x80
    then swarScanIdentTailIO src (p + 1) (col + 1) True False True
    else do
      w <- utf8ScalarWidthIO src p b
      swarScanIdentTailIO src (p + w) (col + 1) True False True

export
scanIdentDashFromIO : SourceBuf -> Int -> Int -> IO (Int, Int)
scanIdentDashFromIO src p col = do
  b <- byteAtIO src p
  if b < 0x80
    then swarScanIdentTailIO src (p + 1) (col + 1) True True True
    else do
      w <- utf8ScalarWidthIO src p b
      swarScanIdentTailIO src (p + w) (col + 1) True True True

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
  let len = sourceLen src
      p1  = p + 1
  if p1 >= len
    then pure Nothing
    else do
      b1 <- byteAtIO src p1
      if b1 == 39
        then pure Nothing
        else if b1 == 92
          then do
            let p2 = p1 + 1
            if p2 >= len
              then pure Nothing
              else case controlEscape !(byteAtIO src p2) !(byteAtIO src (p2 + 1)) !(byteAtIO src (p2 + 2)) of
                Just (n, _) => do
                  let w : Int = cast n
                      qPos = p2 + w
                  if qPos < len
                    then do
                      bq <- byteAtIO src qPos
                      pure (if bq == 39 then Just (MkScanPos (qPos + 1) line (col + 2 + w + 1)) else Nothing)
                    else pure Nothing
                Nothing => do
                  b2 <- byteAtIO src p2
                  if b2 == 120 && p2 + 1 < len
                    then do
                      b3 <- byteAtIO src (p2 + 1)
                      if isAsciiHex b3
                        then do
                          endD <- scanRunIO isAsciiHex src (p2 + 1)
                          if endD < len
                            then do
                              bq <- byteAtIO src endD
                              pure (if bq == 39 then Just (MkScanPos (endD + 1) line (col + (endD + 1 - p))) else Nothing)
                            else pure Nothing
                        else checkEscScalar p2
                    else if b2 == 111 && p2 + 1 < len
                      then do
                        b3 <- byteAtIO src (p2 + 1)
                        if isAsciiOct b3
                          then do
                            endD <- scanRunIO isAsciiOct src (p2 + 1)
                            if endD < len
                              then do
                                bq <- byteAtIO src endD
                                pure (if bq == 39 then Just (MkScanPos (endD + 1) line (col + (endD + 1 - p))) else Nothing)
                              else pure Nothing
                          else checkEscScalar p2
                    else if isAsciiDigit b2
                      then do
                        endD <- swarScanDigitsIO src p2
                        if endD < len
                          then do
                            bq <- byteAtIO src endD
                            pure (if bq == 39 then Just (MkScanPos (endD + 1) line (col + (endD + 1 - p))) else Nothing)
                          else pure Nothing
                    else checkEscScalar p2
        else do
          MkScanPos p2 l2 c2 <- stepScalarIO src p1 line (col + 1) 0
          if p2 < len
            then do
              bq <- byteAtIO src p2
              pure (if bq == 39 then Just (MkScanPos (p2 + 1) l2 (c2 + 1)) else Nothing)
            else pure Nothing
  where
    checkEscScalar : Int -> IO (Maybe ScanPos)
    checkEscScalar p2 = do
      MkScanPos p3 l3 c3 <- stepScalarIO src p2 line (col + 2) 0
      if p3 < sourceLen src
        then do
          bq <- byteAtIO src p3
          pure (if bq == 39 then Just (MkScanPos (p3 + 1) l3 (c3 + 1)) else Nothing)
        else pure Nothing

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

0 minusLteRight : (a, r : Nat) -> LTE (minus r a) r
minusLteRight _     Z     = LTEZero
minusLteRight Z     (S r) = reflexive
minusLteRight (S a) (S r) = lteSuccRight (minusLteRight a r)

-- Clean structurally total cold-path memoized block comment parser (only runs on
-- ambiguous `{--` / `{-}` comments that fail to close in the SWAR fast path).
scanBCMemoGo : SourceBuf -> Int -> Buffer -> BCState -> Int -> (cur : Int) -> (l, c : Int) ->
               (rem : Nat) -> (0 _ : Accessible LT rem) -> IO (Maybe ScanPos)
scanBCMemoGo _ _ _ _ _ _ _ _ Z _ = pure Nothing
scanBCMemoGo src len memo st depth cur l c (S r) (Access rec) =
  if cur >= len then pure Nothing
  else do
    let slotOff = prim__shl_Int (cur * 4 + bcStateIdx st) 2
    prevFail <- getInt32 memo slotOff
    if cast depth >= prevFail then pure Nothing
      else do
        let stepTo : BCState -> Int -> Int -> Int -> Int -> IO (Maybe ScanPos)
            stepTo st' d' nxt l' c' =
              let adv : Nat = if nxt > cur then cast (nxt - cur) else 1 in
              case adv of
                Z => pure Nothing
                S a1 =>
                  scanBCMemoGo src len memo st' d' nxt l' c' (minus r a1) (rec (minus r a1) (LTESucc (minusLteRight a1 r)))

            runBodyByte : Bits8 -> IO (Maybe ScanPos)
            runBodyByte b =
              if isBCPlain b then do
                MkScanPos nxt l' c' <- swarScanUntil4IO src cur l c 0 45 123 34 39
                if nxt >= len then pure (Just (MkScanPos nxt l' c'))
                  else stepTo BCBody depth nxt l' c'
              else if b == 123 then stepTo BCBrace depth (cur + 1) l (c + 1)
              else if b == 45  then stepTo BCDash  depth (cur + 1) l (c + 1)
              else if b == 39  then
                case !(scanCharLitIO src cur l c) of
                  Just (MkScanPos nxt l' c') => stepTo BCBody depth nxt l' c'
                  Nothing => stepTo BCBody depth (cur + 1) l (c + 1)
              else
                case !(swarScanPlainStringIO src cur l c 0) of
                  Just (MkScanPos nxt l' c') => stepTo BCBody depth nxt l' c'
                  Nothing => pure Nothing

        b <- byteAtIO src cur
        ans <- case st of
          BCBody => runBodyByte b
          BCBrace =>
            if b == 45
              then do
                extra <- swarCountByteIO src (cur + 1) 45
                let dashes = 1 + extra
                    nxt    = cur + dashes
                    c'     = c + dashes
                if nxt >= len
                  then pure (Just (MkScanPos nxt l c'))
                  else case !(stepTo BCDash (depth + 1) nxt l c') of
                    Just sp => pure (Just sp)
                    Nothing => stepTo BCDash depth (cur + 1) l (c + 1)
              else runBodyByte b
          BCDash =>
            if b == 45 then
              case !(stepTo BCDoubleDash depth (cur + 1) l (c + 1)) of
                Just sp => pure (Just sp)
                Nothing => stepTo BCDash depth (cur + 1) l (c + 1)
            else if b == 125 then
              if depth <= 0 then pure (Just (MkScanPos (cur + 1) l (c + 1)))
                else case !(stepTo BCBody (depth - 1) (cur + 1) l (c + 1)) of
                  Just sp => pure (Just sp)
                  Nothing => runBodyByte b
            else runBodyByte b
          BCDoubleDash => do
            extra <- swarCountByteIO src cur 45
            let afterD = cur + extra
                cD     = c + extra
                tryLine : IO (Maybe ScanPos)
                -- A line comment that runs to the end of the file closes nothing,
                -- so `BCDash` then reads its dashes one by one.
                tryLine = do
                  (eolPos, _) <- swarScanToEolIO src afterD cD
                  let nxt = eolPos + 1
                  if eolPos >= len then pure Nothing
                    else if nxt >= len then pure (Just (MkScanPos nxt (l + 1) 0))
                    else stepTo BCBody depth nxt (l + 1) 0
            if afterD < len
              then do
                bA <- byteAtIO src afterD
                if bA == 125
                  then if depth <= 0
                    then pure (Just (MkScanPos (afterD + 1) l (cD + 1)))
                    else case !(stepTo BCBody (depth - 1) (afterD + 1) l (cD + 1)) of
                      Just sp => pure (Just sp)
                      Nothing => tryLine
                  else tryLine
              else tryLine
        case ans of
          Just sp => pure (Just sp)
          Nothing => do
            setInt32 memo slotOff (cast depth)
            pure Nothing

runBlockCommentMemoIO : SourceBuf -> Int -> Int -> Int -> IO (Maybe ScanPos)
runBlockCommentMemoIO src startBody line startCol = do
  let len = sourceLen src
      nCells = len * 4 + 4
  Just memo <- newBuffer (prim__shl_Int nCells 2)
    | Nothing => pure Nothing
  initMemoInt32 memo nCells
  let rem0 : Nat = if startBody < len then cast (len - startBody) else Z
  scanBCMemoGo src len memo BCBody 0 startBody line startCol rem0 (wellFounded rem0)

scanBCFast : (left : Nat) -> SourceBuf -> Int -> BCState -> (depth : Int) -> (ambig : Bool) ->
             (cur, l, c : Int) -> IO FastBCRes
scanBCFast Z _ _ _ _ ambig _ _ _ = pure (if ambig then FastRetry else FastFail)
scanBCFast (S k) src len st depth ambig cur l c =
  if cur >= len then pure (if ambig then FastRetry else FastFail)
  else do
    b <- byteAtIO src cur
    let runBody : IO FastBCRes
        runBody =
          if isBCPlain b then do
            MkScanPos nxt l' c' <- swarScanUntil4IO src cur l c 0 45 123 34 39
            if nxt >= len then pure (FastHit (MkScanPos nxt l' c'))
              else scanBCFast k src len BCBody depth ambig nxt l' c'
          else if b == 123 then scanBCFast k src len BCBrace depth ambig (cur + 1) l (c + 1)
          else if b == 45  then scanBCFast k src len BCDash depth ambig (cur + 1) l (c + 1)
          else if b == 39  then
            case !(scanCharLitIO src cur l c) of
              Just (MkScanPos nxt l' c') => scanBCFast k src len BCBody depth ambig nxt l' c'
              Nothing => scanBCFast k src len BCBody depth ambig (cur + 1) l (c + 1)
          else
            case !(swarScanPlainStringIO src cur l c 0) of
              Just (MkScanPos nxt l' c') => scanBCFast k src len BCBody depth ambig nxt l' c'
              Nothing => pure (if ambig then FastRetry else FastFail)
    case st of
      BCBody => runBody
      BCBrace =>
        if b == 45
          then do
            extra <- swarCountByteIO src (cur + 1) 45
            let dashes = 1 + extra
                nxt    = cur + dashes
                c'     = c + dashes
            if nxt >= len then pure (FastHit (MkScanPos nxt l c'))
              else scanBCFast k src len BCDash (depth + 1) True nxt l c'
          else runBody
      BCDash =>
        if b == 45 then scanBCFast k src len BCDoubleDash depth True (cur + 1) l (c + 1)
        else if b == 125 then
          if depth <= 0 then pure (FastHit (MkScanPos (cur + 1) l (c + 1)))
            else scanBCFast k src len BCBody (depth - 1) True (cur + 1) l (c + 1)
        else runBody
      BCDoubleDash => do
        extra <- swarCountByteIO src cur 45
        let afterD = cur + extra
            cD     = c + extra
        closeHit <- if afterD < len then do bA <- byteAtIO src afterD; pure (bA == 125) else pure False
        if closeHit then
          if depth <= 0 then pure (FastHit (MkScanPos (afterD + 1) l (cD + 1)))
            else scanBCFast k src len BCBody (depth - 1) True (afterD + 1) l (cD + 1)
          else do
            (eolPos, _) <- swarScanToEolIO src afterD cD
            if eolPos >= len then pure FastRetry
              else do
                let nxt = eolPos + 1
                if nxt >= len then pure (FastHit (MkScanPos nxt (l + 1) 0))
                  else scanBCFast k src len BCBody depth True nxt (l + 1) 0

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
    else case !(scanBCFast (bytesFrom src startBody) src len BCBody 0 False startBody line startCol) of
      FastHit sp => pure (Just sp)
      FastFail   => pure Nothing
      FastRetry  => runBlockCommentMemoIO src startBody line startCol

------------------------------------------------------------------------------
-- Numeric, `%cg`, Multiline String, String Piece, and Magic Debug Scanners
------------------------------------------------------------------------------

scanDoubleLitIO : SourceBuf -> Int -> IO (Maybe Int)
scanDoubleLitIO src p = do
  let len = sourceLen src
  d1 <- swarScanDigitsIO src p
  if d1 + 1 < len
    then do
      bDot <- byteAtIO src d1
      bDig <- byteAtIO src (d1 + 1)
      if bDot == 46 && isAsciiDigit bDig
        then do
          d2 <- swarScanDigitsIO src (d1 + 1)
          if d2 < len
            then do
              bE <- byteAtIO src d2
              if bE == 101
                then do -- 'e'
                  let e1 = d2 + 1
                  e2 <- if e1 < len
                          then do
                            bS <- byteAtIO src e1
                            pure (if bS == 45 || bS == 43 then e1 + 1 else e1)
                          else pure e1
                  if e2 < len
                    then do
                      bEd <- byteAtIO src e2
                      if isAsciiDigit bEd
                        then do
                          endD <- swarScanDigitsIO src e2
                          pure (Just endD)
                        else pure (Just d2)
                    else pure (Just d2)
                else pure (Just d2)
            else pure (Just d2)
        else pure Nothing
    else pure Nothing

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

matchNewlineIO : SourceBuf -> Int -> Int -> Int -> IO (Maybe ScanPos)
matchNewlineIO src p line col =
  if p >= sourceLen src then pure Nothing
  else do
    b <- byteAtIO src p
    if b == 10 then pure (Just (MkScanPos (p + 1) (line + 1) 0))
      else if b == 13 then do
        isCrLf <- if p + 1 < sourceLen src
                    then do
                      b1 <- byteAtIO src (p + 1)
                      pure (b1 == 10)
                    else pure False
        if isCrLf
          then pure (Just (MkScanPos (p + 2) (line + 1) 0))
          else pure (Just (MkScanPos (p + 1) line (col + 1)))
      else pure Nothing

tryMultilineBeginIO : SourceBuf -> Int -> Int -> Int -> IO (Maybe ScanPos)
tryMultilineBeginIO src afterHash line colAfterHash = do
  okQ <- match3Buf src afterHash 34 34 34
  if not okQ then pure Nothing
    else do
      (afterSp, colSp) <- skipInlineSpacesIO src (afterHash + 3) (colAfterHash + 3)
      matchNewlineIO src afterSp line colSp

scanCgDirectiveIO : SourceBuf -> Int -> Int -> Int -> IO ScanPos
scanCgDirectiveIO src p line col = do
  let len = sourceLen src
      p3  = p + 3
      c3  = col + 3
  MkScanPos sp1 l1 c1 <- swarSkipSpacesIO src p3 line c3 0 True
  if sp1 == p3 then fallback p3 c3
    else do
      anEnd <- scanRunIO isAsciiAlphaNum src sp1
      if anEnd == sp1 then fallback p3 c3
        else do
          let c2 = c1 + (anEnd - sp1)
          MkScanPos sp2 l2 c4 <- swarSkipSpacesIO src anEnd l1 c2 0 True
          if sp2 < len
            then do
              b <- byteAtIO src sp2
              if b == 123
                then do
                  MkScanPos endB endL endC <- swarScanUntil4IO src (sp2 + 1) l2 (c4 + 1) 0 125 125 125 125
                  if endB < len
                    then pure (MkScanPos (endB + 1) endL (endC + 1))
                    else fallback p3 c3
                else fallback p3 c3
            else fallback p3 c3
  where
    fallback : Int -> Int -> IO ScanPos
    fallback p3 c3 = do
      (eolP, eolC) <- swarScanToEolIO src p3 c3
      pure (MkScanPos eolP line eolC)

record StrScanRes where
  constructor MkStrScanRes
  endPos  : Int
  endLine : Int
  endCol  : Int
  hasEsc  : Bool

isStringCloserIO : SourceBuf -> Bool -> Int -> Int -> IO Bool
isStringCloserIO src True k p = do
  ok3 <- match3Buf src p 34 34 34
  if ok3 then matchRepeatBuf src (p + 3) 35 k else pure False
isStringCloserIO src False k p =
  if p < sourceLen src then do
    b <- byteAtIO src p
    if b == 34 then matchRepeatBuf src (p + 1) 35 k else pure False
  else pure False

isStringInterpIO : SourceBuf -> Int -> Int -> IO Bool
isStringInterpIO src k p =
  if p + 1 + k < sourceLen src then do
    b0 <- byteAtIO src p
    if b0 /= 92 then pure False
      else do
        okH <- matchRepeatBuf src (p + 1) 35 k
        if not okH
          then pure False
          else do
            b1 <- byteAtIO src (p + 1 + k)
            pure (b1 == 123)
  else pure False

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
matchDebugInfoIO : SourceBuf -> Int -> IO (Maybe (DebugInfo, Int))
matchDebugInfoIO src p = do
  let len = sourceLen src
  if p + 7 > len
    then pure Nothing
    else do
      w <- u64AtIO src p
      let w7 = prim__and_Bits64 w 0xffffffffffffff
      if w7 == 26844865485365087 then pure (Just (DebugLoc, 7))      -- "__LOC__"
        else if w7 == 26844904139480927 then pure (Just (DebugCol, 7)) -- "__COL__"
        else if p + 8 <= len then
          if w == 6872287750339845983 then pure (Just (DebugFile, 8))      -- "__FILE__"
          else if w == 6872287758930173791 then pure (Just (DebugLine, 8)) -- "__LINE__"
          else pure Nothing
        else pure Nothing

------------------------------------------------------------------------------
-- Explicit Group Stack & Main SWAR Lexer Loop
------------------------------------------------------------------------------

data CloseKind
  = CloseParen
  | CloseIdiom
  | CloseBrace
  | CloseBracket
  | CloseInterp
  | CloseSingleStr Int
  | CloseMultiStr  Int

record GroupFrame where
  constructor MkGroupFrame
  kind    : CloseKind
  openSLC : Bits64
  openELC : Bits64

record LexCtx where
  constructor MkLexCtx
  lcSrc      : SourceBuf
  lcLen      : Int
  lcStopCol  : Bool
  lcBigCnt   : IORef Int
  lcBigs     : IORef (SnocList Integer)
  lcDblCnt   : IORef Int
  lcDbls     : IORef (SnocList Double)

-- What a step at the cursor did: a token or a blank read and the state after it,
-- or nothing, since no rule applies there.
data LexStep
  = LexMore TapeWriter (List GroupFrame) Int Int Int
  | LexFail StopReason

unclosed : GroupFrame -> StopReason
unclosed top = ComposeNotClosing (unpackPos top.openSLC) (unpackPos top.openELC)

%inline
advLex : TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Int -> IO LexStep
advLex tw stk' p nxt l' c' =
  if nxt <= p then pure (LexFail (NoRuleApply l' c'))
  else pure (LexMore tw stk' nxt l' c')

%inline
emitFixedLex : TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Bits64 -> TokTag -> Int ->
               IO LexStep
emitFixedLex tw stk p line col sLC tok w = do
  let endC = col + w
  tw' <- pushTapeTokIO tw tok 0 p w sLC (packLC line endC)
  pure (LexMore tw' stk (p + w) line endC)

%inline
openGroupLex : TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Bits64 -> CloseKind -> TokTag -> Int ->
               IO LexStep
openGroupLex tw stk p line col sLC ck tok w = do
  let endC = col + w
      eLC  = packLC line endC
  tw' <- pushTapeTokIO tw tok 0 p w sLC eLC
  pure (LexMore tw' (MkGroupFrame ck sLC eLC :: stk) (p + w) line endC)

%inline
emitIntLex : LexCtx -> TapeWriter -> Integer -> Int -> Int -> Bits64 -> Bits64 -> IO TapeWriter
emitIntLex ctx tw val off blen sLC eLC =
  if val >= -2147483648 && val <= 2147483647 then
    pushTapeTokIO tw TOK_SMALL_INT (cast {to = Bits32} (the Int32 (cast val))) off blen sLC eLC
  else do
    idx <- readIORef ctx.lcBigCnt
    modifyIORef ctx.lcBigs (:< val)
    writeIORef ctx.lcBigCnt (idx + 1)
    pushTapeTokIO tw TOK_BIG_INT (cast idx) off blen sLC eLC

%inline
emitDoubleLex : LexCtx -> TapeWriter -> Double -> Int -> Int -> Bits64 -> Bits64 -> IO TapeWriter
emitDoubleLex ctx tw val off blen sLC eLC = do
  idx <- readIORef ctx.lcDblCnt
  modifyIORef ctx.lcDbls (:< val)
  writeIORef ctx.lcDblCnt (idx + 1)
  pushTapeTokIO tw TOK_DOUBLE (cast idx) off blen sLC eLC

%inline
emitValidSymbolLex : LexCtx -> TapeWriter -> Int -> Int -> Bits64 -> Bits64 -> IO TapeWriter
emitValidSymbolLex ctx tw p endP sLC eLC = do
  let blen = endP - p
  case !(reservedOfBuf ctx.lcSrc p blen) of
    Just r  => pushTapeTokIO tw (reservedTokTag r) 0 p blen sLC eLC
    Nothing => pushTapeTokIO tw TOK_SYMBOL 0 p blen sLC eLC

%inline
emitIdentOrKwLex : LexCtx -> TapeWriter -> Int -> Int -> Bits64 -> Bits64 -> IO TapeWriter
emitIdentOrKwLex ctx tw p endP sLC eLC = do
  let blen = endP - p
  case !(keywordOfBuf ctx.lcSrc p blen) of
    Just kw => pushTapeTokIO tw (keywordTokTag kw) 0 p blen sLC eLC
    Nothing => pushTapeTokIO tw TOK_IDENT 0 p blen sLC eLC

emitOpLex : LexCtx -> TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Bits64 ->
            IO LexStep
emitOpLex ctx tw stk p line col sLC = do
  endP <- scanRunIO isAsciiOp ctx.lcSrc p
  let endC = col + (endP - p)
  tw' <- emitValidSymbolLex ctx tw p endP sLC (packLC line endC)
  advLex tw' stk p endP line endC

emitIntRangeLex : LexCtx -> TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Bits64 ->
                  Int -> Int -> Integer -> IO LexStep
emitIntRangeLex ctx tw stk p line col sLC digStart endP base = do
  let endC = col + (endP - p)
  val <- parseRadixIntIO ctx.lcSrc digStart endP base
  tw' <- emitIntLex ctx tw val p (endP - p) sLC (packLC line endC)
  advLex tw' stk p endP line endC

dispatchNormalIO : LexCtx -> TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Bits8 ->
                   IO LexStep
dispatchNormalIO ctx tw stk p line col b = do
  let src = ctx.lcSrc
      len = ctx.lcLen
      sLC = packLC line col
  case leadClass b of
    ClSpace => do
      MkScanPos nxt l' c' <- swarSkipSpacesIO src p line col 0 True
      advLex tw stk p nxt l' c'

    ClAlphaLo => do
      (endP, endC) <- swarScanIdentTailIO src (p + 1) (col + 1) True False True
      tw' <- emitIdentOrKwLex ctx tw p endP sLC (packLC line endC)
      advLex tw' stk p endP line endC

    ClAlphaHi => do
      (endP, endC, hasDot) <- scanNamespacedIdentIO src p col
      let eLC = packLC line endC
      if hasDot
        then do
          tw' <- pushTapeTokIO tw TOK_DOT_SEP 0 p (endP - p) sLC eLC
          advLex tw' stk p endP line endC
        else do
          tw' <- emitIdentOrKwLex ctx tw p endP sLC eLC
          advLex tw' stk p endP line endC

    ClDigit =>
      case !(scanDoubleLitIO src p) of
        Just endP => do
          let endC = col + (endP - p)
          txt <- sliceUtf8IO src p endP
          let dVal : Double = cast txt
          tw' <- emitDoubleLex ctx tw dVal p (endP - p) sLC (packLC line endC)
          advLex tw' stk p endP line endC
        Nothing =>
          if b == 48 && p + 1 < len
            then do
              b1 <- byteAtIO src (p + 1)
              let p2 = p + 2
              if p2 < len
                then do
                  b2 <- byteAtIO src p2
                  if b1 == 98 && (b2 == 48 || b2 == 49)
                    then do
                      endP <- scanUnderscoredIO (\x => x == 48 || x == 49) src p2
                      emitIntRangeLex ctx tw stk p line col sLC p2 endP 2
                    else if (b1 == 120 || b1 == 88) && isAsciiHex b2
                      then do
                        endP <- scanUnderscoredIO isAsciiHex src p2
                        emitIntRangeLex ctx tw stk p line col sLC p2 endP 16
                    else if b1 == 111 && isAsciiOct b2
                      then do
                        endP <- scanUnderscoredIO isAsciiOct src p2
                        emitIntRangeLex ctx tw stk p line col sLC p2 endP 8
                    else do
                      endP <- scanUnderscoredIO isAsciiDigit src p
                      emitIntRangeLex ctx tw stk p line col sLC p endP 10
                else do
                  endP <- scanUnderscoredIO isAsciiDigit src p
                  emitIntRangeLex ctx tw stk p line col sLC p endP 10
            else do
              endP <- scanUnderscoredIO isAsciiDigit src p
              emitIntRangeLex ctx tw stk p line col sLC p endP 10

    ClDash =>
      if p + 1 < len
        then do
          b1 <- byteAtIO src (p + 1)
          if b1 == 45
            then do
              extra <- swarCountByteIO src (p + 2) 45
              let dashEnd = p + 2 + extra
              isEndBrace <- if dashEnd < len
                              then do
                                bd <- byteAtIO src dashEnd
                                pure (bd == 125)
                              else pure False
              if isEndBrace
                then emitOpLex ctx tw stk p line col sLC
                else do
                  (eolP, eolC) <- swarScanToEolIO src dashEnd (col + (dashEnd - p))
                  advLex tw stk p eolP line eolC
            else emitOpLex ctx tw stk p line col sLC
        else emitOpLex ctx tw stk p line col sLC

    ClLBrace =>
      if p + 1 < len
        then do
          b1 <- byteAtIO src (p + 1)
          if b1 == 45
            then case !(scanBlockCommentIO src p line col) of
              Just (MkScanPos endP endL endC) => advLex tw stk p endP endL endC
              Nothing => openGroupLex tw stk p line col sLC CloseBrace TOK_SYM_BRACE 1
            else openGroupLex tw stk p line col sLC CloseBrace TOK_SYM_BRACE 1
        else openGroupLex tw stk p line col sLC CloseBrace TOK_SYM_BRACE 1

    ClBar => do
      isDoc <- match3Buf src p 124 124 124
      if isDoc
        then do
          (eolP, eolC) <- swarScanToEolIO src (p + 3) (col + 3)
          bodyStart <- if p + 3 < eolP
                         then do
                           bs <- byteAtIO src (p + 3)
                           pure (if bs == 32 then p + 4 else p + 3)
                         else pure (p + 3)
          tw' <- pushTapeTokIO tw TOK_DOC_COMMENT 0 bodyStart (eolP - bodyStart) sLC (packLC line eolC)
          advLex tw' stk p eolP line eolC
        else emitOpLex ctx tw stk p line col sLC

    ClHash => do
      k <- swarCountByteIO src p 35
      let afterH = p + k
          colH   = col + k
      case !(tryMultilineBeginIO src afterH line colH) of
        Just (MkScanPos endP endL endC) => do
          let eLC = packLC endL endC
          tw' <- pushTapeTokIO tw TOK_STR_BEGIN_MULTI (cast k) p (endP - p) sLC eLC
          advLex tw' (MkGroupFrame (CloseMultiStr k) sLC eLC :: stk) p endP endL endC
        Nothing =>
          if afterH < len
            then do
              bq <- byteAtIO src afterH
              if bq == 34
                then do
                  let endP = afterH + 1
                      endC = colH + 1
                      eLC  = packLC line endC
                  tw' <- pushTapeTokIO tw TOK_STR_BEGIN_SINGLE (cast k) p (endP - p) sLC eLC
                  advLex tw' (MkGroupFrame (CloseSingleStr k) sLC eLC :: stk) p endP line endC
                else emitOpLex ctx tw stk p line col sLC
            else emitOpLex ctx tw stk p line col sLC

    ClDQuote =>
      case !(tryMultilineBeginIO src p line col) of
        Just (MkScanPos endP endL endC) => do
          let eLC = packLC endL endC
          tw' <- pushTapeTokIO tw TOK_STR_BEGIN_MULTI 0 p (endP - p) sLC eLC
          advLex tw' (MkGroupFrame (CloseMultiStr 0) sLC eLC :: stk) p endP endL endC
        Nothing => openGroupLex tw stk p line col sLC (CloseSingleStr 0) TOK_STR_BEGIN_SINGLE 1

    ClSQuote =>
      case !(scanCharLitIO src p line col) of
        Just (MkScanPos endP endL endC) => do
          tw' <- pushTapeTokIO tw TOK_CHAR 0 (p + 1) (endP - (p + 2)) sLC (packLC endL endC)
          advLex tw' stk p endP endL endC
        Nothing => do
          tw' <- pushTapeTokIO tw TOK_UNRECOGNISED 0 p 1 sLC (packLC line (col + 1))
          advLex tw' stk p (p + 1) line (col + 1)

    ClDot => do
      isDP <- match2Buf src p 46 40
      if isDP then openGroupLex tw stk p line col sLC CloseParen TOK_SYM_DOT_PAREN 2
        else do
          isDI <- match3Buf src p 46 91 124
          if isDI then openGroupLex tw stk p line col sLC CloseIdiom TOK_SYM_DOT_IDIOM 3
            else do
              isId <- isIdentStartBufIO src (p + 1)
              if isId
                then do
                  (endP, endC) <- scanIdentFromIO src (p + 1) (col + 1)
                  tw' <- pushTapeTokIO tw TOK_DOT_IDENT 0 (p + 1) (endP - (p + 1)) sLC (packLC line endC)
                  advLex tw' stk p endP line endC
                else emitOpLex ctx tw stk p line col sLC

    ClPercent => do
      isCg <- match3Buf src p 37 99 103
      if isCg
        then do
          MkScanPos endP endL endC <- scanCgDirectiveIO src p line col
          tw' <- pushTapeTokIO tw TOK_CG_DIRECTIVE 0 p (endP - p) sLC (packLC endL endC)
          advLex tw' stk p endP endL endC
        else do
          isId <- isIdentStartBufIO src (p + 1)
          if isId
            then do
              (endP, endC) <- scanIdentFromIO src (p + 1) (col + 1)
              let eLC = packLC line endC
              tw' <- case !(pragmaOfBuf src (p + 1) (endP - (p + 1))) of
                Just kw => pushTapeTokIO tw TOK_PRAGMA (cast (pragmaTag kw)) p (endP - p) sLC eLC
                Nothing => pushTapeTokIO tw TOK_UNRECOGNISED 0 p (endP - p) sLC eLC
              advLex tw' stk p endP line endC
            else emitOpLex ctx tw stk p line col sLC

    ClQMark => do
      isId <- isIdentStartBufIO src (p + 1)
      if isId
        then do
          (endP, endC) <- scanIdentFromIO src (p + 1) (col + 1)
          tw' <- pushTapeTokIO tw TOK_HOLE 0 (p + 1) (endP - (p + 1)) sLC (packLC line endC)
          advLex tw' stk p endP line endC
        else emitOpLex ctx tw stk p line col sLC

    ClAt => do
      isAB <- match2Buf src p 64 123
      if isAB then openGroupLex tw stk p line col sLC CloseBrace TOK_SYM_AT_BRACE 2
        else emitOpLex ctx tw stk p line col sLC

    ClBacktick =>
      if p + 1 < len
        then do
          b1 <- byteAtIO src (p + 1)
          case b1 of
            40  => openGroupLex tw stk p line col sLC CloseParen   TOK_SYM_QUOTE_PAREN   2
            123 => openGroupLex tw stk p line col sLC CloseBrace   TOK_SYM_QUOTE_BRACE   2
            91  => openGroupLex tw stk p line col sLC CloseBracket TOK_SYM_QUOTE_BRACKET 2
            _   => emitFixedLex tw stk p line col sLC TOK_SYM_BACKQUOTE 1
        else emitFixedLex tw stk p line col sLC TOK_SYM_BACKQUOTE 1

    ClLBrack =>
      if p + 1 < len
        then do
          b1 <- byteAtIO src (p + 1)
          case b1 of
            124 => openGroupLex tw stk p line col sLC CloseIdiom   TOK_SYM_IDIOM        2
            60  => openGroupLex tw stk p line col sLC CloseBracket TOK_SYM_SNOC_BRACKET 2
            62  => openGroupLex tw stk p line col sLC CloseBracket TOK_SYM_LIST_BRACKET 2
            _   => openGroupLex tw stk p line col sLC CloseBracket TOK_SYM_BRACKET      1
        else openGroupLex tw stk p line col sLC CloseBracket TOK_SYM_BRACKET 1

    ClLParen => openGroupLex tw stk p line col sLC CloseParen TOK_SYM_PAREN 1
    ClComma  => emitFixedLex tw stk p line col sLC TOK_SYM_COMMA 1
    ClSemi   => emitFixedLex tw stk p line col sLC TOK_SYM_SEMICOLON 1

    ClUnder =>
      case !(matchDebugInfoIO src p) of
        Just (di, w) => emitFixedLex tw stk p line col sLC (debugInfoTokTag di) w
        Nothing      => emitFixedLex tw stk p line col sLC TOK_SYM_UNDERSCORE 1

    ClOp => emitOpLex ctx tw stk p line col sLC

    ClUtf8 => do
      nbsp <- isUtf8NbspIO src p b
      if nbsp
        then do
          MkScanPos nxt l' c' <- swarSkipSpacesIO src p line col 0 True
          advLex tw stk p nxt l' c'
        else do
          ab <- isUtf8Above160IO src p b
          if ab
            then do
              (endP, endC, hasDot) <- scanNamespacedIdentIO src p col
              let tag = if hasDot then TOK_DOT_SEP else TOK_IDENT
              tw' <- pushTapeTokIO tw tag 0 p (endP - p) sLC (packLC line endC)
              advLex tw' stk p endP line endC
            else do
              w <- utf8ScalarWidthIO src p b
              tw' <- pushTapeTokIO tw TOK_UNRECOGNISED 0 p w sLC (packLC line (col + 1))
              advLex tw' stk p (p + w) line (col + 1)

    ClOther => do
      tw' <- pushTapeTokIO tw TOK_UNRECOGNISED 0 p 1 sLC (packLC line (col + 1))
      advLex tw' stk p (p + 1) line (col + 1)

dispatchStringIO : LexCtx -> TapeWriter -> Bool -> Int -> GroupFrame -> List GroupFrame ->
                   Int -> Int -> Int -> IO LexStep
dispatchStringIO ctx tw isMulti k top rest p line col = do
  let src = ctx.lcSrc
      len = ctx.lcLen
      sLC = packLC line col
  cl0 <- isStringCloserIO src isMulti k p
  closerHit <- if not cl0 then pure False
               else if isMulti then pure True
               else if p + 1 + k < len
                 then do
                   bc <- byteAtIO src (p + 1 + k)
                   pure (bc /= 34)
                 else pure True
  if closerHit
    then do
      let closerLen = if isMulti then 3 + k else 1 + k
          endC = col + closerLen
      tw' <- pushTapeTokIO tw TOK_STR_END 0 p closerLen sLC (packLC line endC)
      pure (LexMore tw' rest (p + closerLen) line endC)
    else do
      isInt <- isStringInterpIO src k p
      if isInt
        then do
          let iLen = 2 + k
              endC = col + iLen
              eLC  = packLC line endC
          tw' <- pushTapeTokIO tw TOK_INTERP_BEGIN 0 p iLen sLC eLC
          pure (LexMore tw' (MkGroupFrame CloseInterp sLC eLC :: top :: rest) (p + iLen) line endC)
        else do
          MkStrScanRes endP endL endC hasEsc <- scanStringPieceIO src isMulti k p line col
          if endP > p
            then do
              let tag = if hasEsc then TOK_STR_ESC else TOK_STR_RAW
              tw' <- pushTapeTokIO tw tag 0 p (endP - p) sLC (packLC endL endC)
              pure (LexMore tw' (top :: rest) endP endL endC)
            else pure (LexFail (unclosed top))

%inline
closeGroupLex : TapeWriter -> List GroupFrame -> Int -> Int -> Int -> TokTag -> Int ->
                IO LexStep
closeGroupLex tw rest p line col tok w = do
  let sLC = packLC line col
      endC = col + w
  tw' <- pushTapeTokIO tw tok 0 p w sLC (packLC line endC)
  pure (LexMore tw' rest (p + w) line endC)

lexStep : LexCtx -> TapeWriter -> List GroupFrame -> (p, line, col : Int) -> Bits8 -> IO LexStep
lexStep ctx tw stk p line col b =
  case stk of
    [] => dispatchNormalIO ctx tw [] p line col b
    (top :: rest) =>
      case top.kind of
        CloseSingleStr k => dispatchStringIO ctx tw False k top rest p line col
        CloseMultiStr  k => dispatchStringIO ctx tw True  k top rest p line col
        CloseParen =>
          if b == 41 then closeGroupLex tw rest p line col TOK_SYM_PAREN_CLOSE 1
            else dispatchNormalIO ctx tw (top :: rest) p line col b
        CloseBrace =>
          if b == 125 then closeGroupLex tw rest p line col TOK_SYM_BRACE_CLOSE 1
            else dispatchNormalIO ctx tw (top :: rest) p line col b
        CloseBracket =>
          if b == 93 then closeGroupLex tw rest p line col TOK_SYM_BRACKET_CLOSE 1
            else dispatchNormalIO ctx tw (top :: rest) p line col b
        CloseIdiom => do
          isClose <- match2Buf ctx.lcSrc p 124 93
          if isClose then closeGroupLex tw rest p line col TOK_SYM_IDIOM_CLOSE 2
            else dispatchNormalIO ctx tw (top :: rest) p line col b
        CloseInterp =>
          if b == 125 then closeGroupLex tw rest p line col TOK_INTERP_END 1
            else dispatchNormalIO ctx tw (top :: rest) p line col b

-- Every step reads a byte or more, so the bytes left bound the steps.
lexFrom : (left : Nat) -> LexCtx -> TapeWriter -> List GroupFrame -> (p, line, col : Int) ->
          IO (Either StopReason TokenTape)
lexFrom left ctx tw stk p line col = do
  b <- byteAtIO ctx.lcSrc p
  if p >= ctx.lcLen || (ctx.lcStopCol && b == 58 && isNil stk)
    then case stk of
      []         => Right <$> freezeTapeWriter tw ctx.lcSrc (packLC line col)
      (top :: _) => pure (Left (unclosed top))
    else case left of
      Z       => pure (Left (NoRuleApply line col))
      S left' =>
        case !(lexStep ctx tw stk p line col b) of
          LexFail r => pure (Left r)
          LexMore tw' stk' p' line' col' => lexFrom left' ctx tw' stk' p' line' col'

||| Lex a sentinel-padded `SourceBuf` directly into a flat `TokenTape` (inside
||| `RawIdrisTape`) using `Typecomb.Lex.Swar` and 64-bit SWAR vocabulary tables.
export
lexSourceBufIO : (stopOnColon : Bool) -> SourceBuf -> IO (Either StopReason RawIdrisTape)
lexSourceBufIO stopOnColon src = do
  let len = sourceLen src
  Just tw0 <- newTapeWriter (if stopOnColon then 0 else prim__shr_Int len 2 + 4)
    | Nothing => pure (Left (NoRuleApply 0 0))
  biCnt  <- newIORef (the Int 0)
  biList <- newIORef (the (SnocList Integer) [<])
  dbCnt  <- newIORef (the Int 0)
  dbList <- newIORef (the (SnocList Double) [<])
  let ctx = MkLexCtx src len stopOnColon biCnt biList dbCnt dbList
  Right tape <- lexFrom (cast len) ctx tw0 [] 0 0 0
    | Left r => pure (Left r)
  biSnoc <- readIORef biList
  dbSnoc <- readIORef dbList
  let bis = biSnoc <>> []
      dbs = dbSnoc <>> []
  pure (Right (MkRawIdrisTape tape (length bis) (fromList bis) (length dbs) (fromList dbs)))

||| Lex a `String` into a `RawIdrisTape` via `sourceFromString`.
export
lexStringIO : (stopOnColon : Bool) -> String -> IO (Either StopReason RawIdrisTape)
lexStringIO stopOnColon str = do
  src <- sourceFromString str
  lexSourceBufIO stopOnColon src
