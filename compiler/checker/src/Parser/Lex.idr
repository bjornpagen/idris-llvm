-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| SWAR Idris 2 source tokenizer built directly on `Typecomb.Core.Cursor`
||| (`SourceBuf` + `TapeWriter` + flat `TokenTape`) and `Typecomb.Lex.Swar`.
|||
||| Zero `Vector n Bits8` byte copies, zero `LArray` tape builders, zero `Nat`
||| cursor arithmetic in the scanning loop, 64-bit SWAR keyword/symbol/pragma
||| dispatch (`keywordOfBuf`/`reservedOfBuf`/`pragmaOfBuf`), and explicit group
||| stack for exact `ComposeNotClosing` diagnostics.
module Parser.Lex

import Array
import Data.Bits
import Data.Buffer
import Data.IORef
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
tagAsKeyword : TokTag -> Maybe Keyword
tagAsKeyword t =
  if t >= tokKwBase && t < tokSymBase
    then keywordAt (t - tokKwBase)
    else Nothing

public export %inline
tagAsReserved : TokTag -> Maybe Reserved
tagAsReserved t =
  if t >= tokSymBase
    then reservedAt (t - tokSymBase)
    else Nothing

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
-- Zero-BigInt Structural Fuel for Lexer Loops
------------------------------------------------------------------------------

data LexFuel : Type where
  LFZ : LexFuel
  LFS : LexFuel -> LexFuel

mkLFuel : Nat -> LexFuel
mkLFuel Z = LFZ
mkLFuel (S k) = LFS (mkLFuel k)

lFuel256 : LexFuel
lFuel256 = mkLFuel 256

mkLRamp : Nat -> LexFuel -> List LexFuel
mkLRamp Z _ = []
mkLRamp (S k) f = f :: mkLRamp k (LFS f)

lRamp22 : List LexFuel
lRamp22 = mkLRamp 22 LFZ

------------------------------------------------------------------------------
-- Low-Level Byte & Identifier Helpers over Sentinel-Padded SourceBuf
------------------------------------------------------------------------------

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

scanOpLeaf : LexFuel -> SourceBuf -> Int -> Int -> IO (Int, Bool)
scanOpLeaf LFZ _ _ p = pure (p, True)
scanOpLeaf (LFS k) src len p =
  if p >= len then pure (p, False)
  else do
    b <- byteAtIO src p
    if isAsciiOp b then scanOpLeaf k src len (p + 1) else pure (p, False)

scanOpBin : LexFuel -> SourceBuf -> Int -> Int -> IO (Int, Bool)
scanOpBin LFZ src len p = scanOpLeaf lFuel256 src len p
scanOpBin (LFS k) src len p = do
  (p1, cont) <- scanOpBin k src len p
  if cont then scanOpBin k src len p1 else pure (p1, False)

scanOpExp : List LexFuel -> SourceBuf -> Int -> Int -> IO Int
scanOpExp [] _ _ p = pure p
scanOpExp (f :: fs) src len p = do
  (p1, cont) <- scanOpBin f src len p
  if cont then scanOpExp fs src len p1 else pure p1

scanOpCharsIO : SourceBuf -> Int -> IO Int
scanOpCharsIO src p = scanOpExp lRamp22 src (sourceLen src) p

scanPredRunLeaf : LexFuel -> (Bits8 -> Bool) -> SourceBuf -> Int -> Int -> IO (Int, Bool)
scanPredRunLeaf LFZ _ _ _ p = pure (p, True)
scanPredRunLeaf (LFS k) ok src len p =
  if p >= len then pure (p, False)
  else do
    b <- byteAtIO src p
    if ok b then scanPredRunLeaf k ok src len (p + 1) else pure (p, False)

scanPredRunBin : LexFuel -> (Bits8 -> Bool) -> SourceBuf -> Int -> Int -> IO (Int, Bool)
scanPredRunBin LFZ ok src len p = scanPredRunLeaf lFuel256 ok src len p
scanPredRunBin (LFS k) ok src len p = do
  (p1, cont) <- scanPredRunBin k ok src len p
  if cont then scanPredRunBin k ok src len p1 else pure (p1, False)

scanPredRunExp : List LexFuel -> (Bits8 -> Bool) -> SourceBuf -> Int -> Int -> IO Int
scanPredRunExp [] _ _ _ p = pure p
scanPredRunExp (f :: fs) ok src len p = do
  (p1, cont) <- scanPredRunBin f ok src len p
  if cont then scanPredRunExp fs ok src len p1 else pure p1

scanUnderscoredLeaf : LexFuel -> (Bits8 -> Bool) -> SourceBuf -> Int -> Int -> IO (Int, Bool)
scanUnderscoredLeaf LFZ _ _ _ p = pure (p, True)
scanUnderscoredLeaf (LFS k) ok src len p =
  if p >= len then pure (p, False)
  else do
    b <- byteAtIO src p
    if ok b then scanUnderscoredLeaf k ok src len (p + 1)
      else if b == 95 && p + 1 < len then do
        b1 <- byteAtIO src (p + 1)
        if ok b1 then scanUnderscoredLeaf k ok src len (p + 2) else pure (p, False)
      else pure (p, False)

scanUnderscoredBin : LexFuel -> (Bits8 -> Bool) -> SourceBuf -> Int -> Int -> IO (Int, Bool)
scanUnderscoredBin LFZ ok src len p = scanUnderscoredLeaf lFuel256 ok src len p
scanUnderscoredBin (LFS k) ok src len p = do
  (p1, cont) <- scanUnderscoredBin k ok src len p
  if cont then scanUnderscoredBin k ok src len p1 else pure (p1, False)

scanUnderscoredExp : List LexFuel -> (Bits8 -> Bool) -> SourceBuf -> Int -> Int -> IO Int
scanUnderscoredExp [] _ _ _ p = pure p
scanUnderscoredExp (f :: fs) ok src len p = do
  (p1, cont) <- scanUnderscoredBin f ok src len p
  if cont then scanUnderscoredExp fs ok src len p1 else pure p1

scanUnderscoredIO : (Bits8 -> Bool) -> SourceBuf -> Int -> IO Int
scanUnderscoredIO ok src p = scanUnderscoredExp lRamp22 ok src (sourceLen src) (p + 1)

------------------------------------------------------------------------------
-- Namespaced Identifiers (`Cap (. Cap)* (. ident)?`)
------------------------------------------------------------------------------

scanNsLeaf : LexFuel -> SourceBuf -> Int -> Int -> Int -> Bool -> IO (Int, Int, Bool, Bool)
scanNsLeaf LFZ _ _ cur curCol hasDot = pure (cur, curCol, hasDot, True)
scanNsLeaf (LFS k) src len cur curCol hasDot =
  if cur >= len then pure (cur, curCol, hasDot, False)
  else do
    b <- byteAtIO src cur
    if b /= 46 then pure (cur, curCol, hasDot, False)
      else do
        let afterDot = cur + 1
        cap <- isCapStartBufIO src afterDot
        if cap
          then do
            (segEnd, segCol) <- scanIdentFromIO src afterDot (curCol + 1)
            if segEnd < len
              then do
                bNext <- byteAtIO src segEnd
                if bNext == 46
                  then scanNsLeaf k src len segEnd segCol True
                  else pure (segEnd, segCol, True, False)
              else pure (segEnd, segCol, True, False)
          else do
            idOk <- isIdentStartBufIO src afterDot
            if idOk
              then do
                (segEnd, segCol) <- scanIdentFromIO src afterDot (curCol + 1)
                pure (segEnd, segCol, True, False)
              else pure (cur, curCol, hasDot, False)

scanNsBin : LexFuel -> SourceBuf -> Int -> Int -> Int -> Bool -> IO (Int, Int, Bool, Bool)
scanNsBin LFZ src len p c hd = scanNsLeaf lFuel256 src len p c hd
scanNsBin (LFS k) src len p c hd = do
  (p1, c1, hd1, cont) <- scanNsBin k src len p c hd
  if cont then scanNsBin k src len p1 c1 hd1 else pure (p1, c1, hd1, False)

scanNsExp : List LexFuel -> SourceBuf -> Int -> Int -> Int -> Bool -> IO (Int, Int, Bool)
scanNsExp [] _ _ p c hd = pure (p, c, hd)
scanNsExp (f :: fs) src len p c hd = do
  (p1, c1, hd1, cont) <- scanNsBin f src len p c hd
  if cont then scanNsExp fs src len p1 c1 hd1 else pure (p1, c1, hd1)

||| Scan a namespaced identifier starting at `p` (precondition: `isCapStartBufIO src p`).
||| Returns `(endPos, endCol, hasDot)`.
export
scanNamespacedIdentIO : SourceBuf -> Int -> Int -> IO (Int, Int, Bool)
scanNamespacedIdentIO src p col = do
  (p1, c1) <- scanIdentFromIO src p col
  scanNsExp lRamp22 src (sourceLen src) p1 c1 False

------------------------------------------------------------------------------
-- Character Literals (All 34 Control Names + \x / \o / \DEC + Escaped Scalars)
------------------------------------------------------------------------------

matchControlEscapeIO : SourceBuf -> Int -> IO (Maybe Int)
matchControlEscapeIO src p = do
  let len = sourceLen src
  if p + 2 > len
    then pure Nothing
    else do
      b0 <- byteAtIO src p
      b1 <- byteAtIO src (p + 1)
      let check2 : Maybe Int
          check2 = case (b0, b1) of
            (66, 83) => Just 2 -- BS
            (72, 84) => Just 2 -- HT
            (76, 70) => Just 2 -- LF
            (86, 84) => Just 2 -- VT
            (70, 70) => Just 2 -- FF
            (67, 82) => Just 2 -- CR
            (83, 79) => Just 2 -- SO
            (83, 73) => Just 2 -- SI
            (69, 77) => Just 2 -- EM
            (70, 83) => Just 2 -- FS
            (71, 83) => Just 2 -- GS
            (82, 83) => Just 2 -- RS
            (85, 83) => Just 2 -- US
            (83, 80) => Just 2 -- SP
            _        => Nothing
      if p + 3 <= len
        then do
          b2 <- byteAtIO src (p + 2)
          case (b0, b1, b2) of
            (78, 85, 76) => pure (Just 3) -- NUL
            (83, 79, 72) => pure (Just 3) -- SOH
            (83, 84, 88) => pure (Just 3) -- STX
            (69, 84, 88) => pure (Just 3) -- ETX
            (69, 79, 84) => pure (Just 3) -- EOT
            (69, 78, 81) => pure (Just 3) -- ENQ
            (65, 67, 75) => pure (Just 3) -- ACK
            (66, 69, 76) => pure (Just 3) -- BEL
            (68, 76, 69) => pure (Just 3) -- DLE
            (68, 67, 49) => pure (Just 3) -- DC1
            (68, 67, 50) => pure (Just 3) -- DC2
            (68, 67, 51) => pure (Just 3) -- DC3
            (68, 67, 52) => pure (Just 3) -- DC4
            (78, 65, 75) => pure (Just 3) -- NAK
            (83, 89, 78) => pure (Just 3) -- SYN
            (69, 84, 66) => pure (Just 3) -- ETB
            (67, 65, 78) => pure (Just 3) -- CAN
            (83, 85, 66) => pure (Just 3) -- SUB
            (69, 83, 67) => pure (Just 3) -- ESC
            (68, 69, 76) => pure (Just 3) -- DEL
            _            => pure check2
        else pure check2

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
              else case !(matchControlEscapeIO src p2) of
                Just w => do
                  let qPos = p2 + w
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
                          endD <- scanPredRunExp lRamp22 isAsciiHex src len (p2 + 1)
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
                            endD <- scanPredRunExp lRamp22 isAsciiOct src len (p2 + 1)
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

hasBraceBeforeDashesIO : LexFuel -> SourceBuf -> Int -> Int -> IO Bool
hasBraceBeforeDashesIO LFZ _ _ _ = pure False
hasBraceBeforeDashesIO (LFS k) src lo pos =
  if pos <= lo then pure False
  else do
    let prev = pos - 1
    bp <- byteAtIO src prev
    if bp == 45 then hasBraceBeforeDashesIO k src lo prev
      else pure (bp == 123)

eofLineAcceptsIO : SourceBuf -> Int -> IO Bool
eofLineAcceptsIO src lo = do
  let len = sourceLen src
  if lo >= len
    then pure False
    else do
      let lastPos = len - 1
      bLast <- byteAtIO src lastPos
      if isBCPlain bLast then pure True
        else if bLast == 45 then hasBraceBeforeDashesIO (mkLFuel (cast (lastPos - lo))) src lo lastPos
        else pure False

countScalarsBetweenIO : SourceBuf -> Int -> Int -> IO Int
countScalarsBetweenIO src lo hi = go lRamp22 lo 0
  where
    leaf : LexFuel -> Int -> Int -> IO (Int, Int, Bool)
    leaf LFZ p acc = pure (p, acc, True)
    leaf (LFS k) p acc =
      if p >= hi then pure (p, acc, False)
      else do
        b <- byteAtIO src p
        if b < 0x80 then leaf k (p + 1) (acc + 1)
          else do
            w <- utf8ScalarWidthIO src p b
            leaf k (p + w) (acc + 1)

    bin : LexFuel -> Int -> Int -> IO (Int, Int, Bool)
    bin LFZ p acc = leaf lFuel256 p acc
    bin (LFS k) p acc = do
      (p1, a1, cont) <- bin k p acc
      if cont then bin k p1 a1 else pure (p1, a1, False)

    go : List LexFuel -> Int -> Int -> IO Int
    go [] _ acc = pure acc
    go (f :: fs) p acc = do
      (p1, a1, cont) <- bin f p acc
      if cont then go fs p1 a1 else pure a1

findLastDashCloseIO : SourceBuf -> Int -> Int -> IO (Maybe Int)
findLastDashCloseIO src lo hi = go lRamp22 lo Nothing
  where
    leaf : LexFuel -> Int -> Maybe Int -> IO (Int, Maybe Int, Bool)
    leaf LFZ p best = pure (p, best, True)
    leaf (LFS k) p best =
      if p + 1 >= hi then pure (p, best, False)
      else do
        b0 <- byteAtIO src p
        if b0 == 45
          then do
            b1 <- byteAtIO src (p + 1)
            let best' = if b1 == 125 then Just (p + 2) else best
            leaf k (p + 1) best'
          else leaf k (p + 1) best

    bin : LexFuel -> Int -> Maybe Int -> IO (Int, Maybe Int, Bool)
    bin LFZ p best = leaf lFuel256 p best
    bin (LFS k) p best = do
      (p1, b1, cont) <- bin k p best
      if cont then bin k p1 b1 else pure (p1, b1, False)

    go : List LexFuel -> Int -> Maybe Int -> IO (Maybe Int)
    go [] _ best = pure best
    go (f :: fs) p best = do
      (p1, b1, cont) <- bin f p best
      if cont then go fs p1 b1 else pure b1

data FastBCRes = FastHit ScanPos | FastFail | FastRetry

initMemoInt32 : Buffer -> Int -> IO ()
initMemoInt32 buf nCells = go lRamp22 0
  where
    leaf : LexFuel -> Int -> IO (Int, Bool)
    leaf LFZ i = pure (i, True)
    leaf (LFS k) i =
      if i >= nCells then pure (i, False)
      else do
        setInt32 buf (prim__shl_Int i 2) 2147483647
        leaf k (i + 1)

    bin : LexFuel -> Int -> IO (Int, Bool)
    bin LFZ i = leaf lFuel256 i
    bin (LFS k) i = do
      (i1, cont) <- bin k i
      if cont then bin k i1 else pure (i1, False)

    go : List LexFuel -> Int -> IO ()
    go [] _ = pure ()
    go (f :: fs) i = do
      (i1, cont) <- bin f i
      if cont then go fs i1 else pure ()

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
                tryLine = do
                  (eolPos, eolCol) <- swarScanToEolIO src afterD cD
                  if eolPos >= len
                    then do
                      okEof <- eofLineAcceptsIO src afterD
                      if okEof
                        then pure (Just (MkScanPos len l eolCol))
                        else if depth <= 0
                          then case !(findLastDashCloseIO src afterD len) of
                            Just closeEnd => do
                              dc <- countScalarsBetweenIO src afterD closeEnd
                              pure (Just (MkScanPos closeEnd l (cD + dc)))
                            Nothing => pure Nothing
                          else pure Nothing
                    else do
                      let nxt = eolPos + 1
                      if nxt >= len
                        then pure (Just (MkScanPos nxt (l + 1) 0))
                        else case !(stepTo BCBody depth nxt (l + 1) 0) of
                          Just sp => pure (Just sp)
                          Nothing =>
                            if depth <= 0
                              then case !(findLastDashCloseIO src afterD eolPos) of
                                Just closeEnd => do
                                  dc <- countScalarsBetweenIO src afterD closeEnd
                                  pure (Just (MkScanPos closeEnd l (cD + dc)))
                                Nothing => pure Nothing
                              else pure Nothing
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

record FastBCState where
  constructor MkFastBCState
  fbcSt    : BCState
  fbcDepth : Int
  fbcAmbig : Bool
  fbcCur   : Int
  fbcLine  : Int
  fbcCol   : Int

scanBCFastLeaf : LexFuel -> SourceBuf -> Int -> FastBCState -> IO (Either FastBCRes FastBCState)
scanBCFastLeaf LFZ _ _ st = pure (Right st)
scanBCFastLeaf (LFS k) src len (MkFastBCState st depth ambig cur l c) =
  if cur >= len then pure (Left (if ambig then FastRetry else FastFail))
  else do
    b <- byteAtIO src cur
    let runBody : Bool -> IO (Either FastBCRes FastBCState)
        runBody am =
          if isBCPlain b then do
            MkScanPos nxt l' c' <- swarScanUntil4IO src cur l c 0 45 123 34 39
            if nxt >= len then pure (Left (FastHit (MkScanPos nxt l' c')))
              else scanBCFastLeaf k src len (MkFastBCState BCBody depth am nxt l' c')
          else if b == 123 then scanBCFastLeaf k src len (MkFastBCState BCBrace depth am (cur + 1) l (c + 1))
          else if b == 45  then scanBCFastLeaf k src len (MkFastBCState BCDash  depth am (cur + 1) l (c + 1))
          else if b == 39  then
            case !(scanCharLitIO src cur l c) of
              Just (MkScanPos nxt l' c') => scanBCFastLeaf k src len (MkFastBCState BCBody depth am nxt l' c')
              Nothing => scanBCFastLeaf k src len (MkFastBCState BCBody depth am (cur + 1) l (c + 1))
          else
            case !(swarScanPlainStringIO src cur l c 0) of
              Just (MkScanPos nxt l' c') => scanBCFastLeaf k src len (MkFastBCState BCBody depth am nxt l' c')
              Nothing => pure (Left (if am then FastRetry else FastFail))
    case st of
      BCBody => runBody ambig
      BCBrace =>
        if b == 45
          then do
            extra <- swarCountByteIO src (cur + 1) 45
            let dashes = 1 + extra
                nxt    = cur + dashes
                c'     = c + dashes
            if nxt >= len then pure (Left (FastHit (MkScanPos nxt l c')))
              else scanBCFastLeaf k src len (MkFastBCState BCDash (depth + 1) True nxt l c')
          else runBody ambig
      BCDash =>
        if b == 45 then scanBCFastLeaf k src len (MkFastBCState BCDoubleDash depth True (cur + 1) l (c + 1))
        else if b == 125 then
          if depth <= 0 then pure (Left (FastHit (MkScanPos (cur + 1) l (c + 1))))
            else scanBCFastLeaf k src len (MkFastBCState BCBody (depth - 1) True (cur + 1) l (c + 1))
        else runBody ambig
      BCDoubleDash => do
        extra <- swarCountByteIO src cur 45
        let afterD = cur + extra
            cD     = c + extra
        closeHit <- if afterD < len then do bA <- byteAtIO src afterD; pure (bA == 125) else pure False
        if closeHit then
          if depth <= 0 then pure (Left (FastHit (MkScanPos (afterD + 1) l (cD + 1))))
            else scanBCFastLeaf k src len (MkFastBCState BCBody (depth - 1) True (afterD + 1) l (cD + 1))
          else do
            (eolPos, eolCol) <- swarScanToEolIO src afterD cD
            if eolPos >= len
              then do
                okEof <- eofLineAcceptsIO src afterD
                pure (Left (if okEof then FastHit (MkScanPos len l eolCol) else FastRetry))
              else do
                let nxt = eolPos + 1
                if nxt >= len then pure (Left (FastHit (MkScanPos nxt (l + 1) 0)))
                  else scanBCFastLeaf k src len (MkFastBCState BCBody depth True nxt (l + 1) 0)

scanBCFastBin : LexFuel -> SourceBuf -> Int -> FastBCState -> IO (Either FastBCRes FastBCState)
scanBCFastBin LFZ src len st = scanBCFastLeaf lFuel256 src len st
scanBCFastBin (LFS k) src len st =
  case !(scanBCFastBin k src len st) of
    Left r    => pure (Left r)
    Right st1 => scanBCFastBin k src len st1

scanBCFastExp : List LexFuel -> SourceBuf -> Int -> FastBCState -> IO FastBCRes
scanBCFastExp [] _ _ _ = pure FastRetry
scanBCFastExp (f :: fs) src len st =
  case !(scanBCFastBin f src len st) of
    Left r    => pure r
    Right st1 => scanBCFastExp fs src len st1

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
    else case !(scanBCFastExp lRamp22 src len (MkFastBCState BCBody 0 False startBody line startCol)) of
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
skipInlineSpacesIO src p col = go lRamp22 p col
  where
    leaf : LexFuel -> Int -> Int -> IO (Int, Int, Bool)
    leaf LFZ cur c = pure (cur, c, True)
    leaf (LFS k) cur c =
      if cur >= sourceLen src then pure (cur, c, False)
      else do
        b <- byteAtIO src cur
        if b == 32 || b == 9 || b == 11 || b == 12
          then leaf k (cur + 1) (c + 1)
          else if b == 0xC2 then do
            nbsp <- isUtf8NbspIO src cur b
            if nbsp && cur + 2 <= sourceLen src
              then leaf k (cur + 2) (c + 1)
              else pure (cur, c, False)
          else pure (cur, c, False)

    bin : LexFuel -> Int -> Int -> IO (Int, Int, Bool)
    bin LFZ cur c = leaf lFuel256 cur c
    bin (LFS k) cur c = do
      (p1, c1, cont) <- bin k cur c
      if cont then bin k p1 c1 else pure (p1, c1, False)

    go : List LexFuel -> Int -> Int -> IO (Int, Int)
    go [] cur c = pure (cur, c)
    go (f :: fs) cur c = do
      (p1, c1, cont) <- bin f cur c
      if cont then go fs p1 c1 else pure (p1, c1)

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
      anEnd <- scanPredRunExp lRamp22 isAsciiAlphaNum src len sp1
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
scanStringPieceIO src isMulti k p line col = go lRamp22 p line col False
  where
    len : Int
    len = sourceLen src

    leaf : LexFuel -> Int -> Int -> Int -> Bool -> IO (StrScanRes, Bool)
    leaf LFZ cur l c esc = pure (MkStrScanRes cur l c esc, True)
    leaf (LFS f) cur l c esc =
      if cur >= len then pure (MkStrScanRes cur l c esc, False)
      else do
        -- SWAR fast-skip over plain non-special bytes (`\`, `"`, `\n`, `\r`).
        MkScanPos p1 l1 c1 <- swarScanUntil4IO src cur l c 0 92 34 10 13
        if p1 >= len then pure (MkStrScanRes p1 l1 c1 esc, False)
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
                      then pure (MkStrScanRes p1 l1 c1 esc, False)
                      else do
                        MkScanPos p2 l2 c2 <- stepScalarIO src escBody l1 (c1 + 1 + k) 0
                        leaf f p2 l2 c2 True
                  else leaf f (p1 + 1) l1 (c1 + 1) esc
              else if b == 34
                then do
                  cl <- isStringCloserIO src isMulti k p1
                  if cl then pure (MkStrScanRes p1 l1 c1 esc, False)
                    else leaf f (p1 + 1) l1 (c1 + 1) esc
              else if not isMulti && (b == 10 || b == 13)
                then pure (MkStrScanRes p1 l1 c1 esc, False)
              else if b == 10
                then leaf f (p1 + 1) (l1 + 1) 0 esc
              else leaf f (p1 + 1) l1 (c1 + 1) esc

    bin : LexFuel -> Int -> Int -> Int -> Bool -> IO (StrScanRes, Bool)
    bin LFZ cur l c esc = leaf lFuel256 cur l c esc
    bin (LFS f) cur l c esc = do
      (r1, cont) <- bin f cur l c esc
      if cont then bin f r1.endPos r1.endLine r1.endCol r1.hasEsc else pure (r1, False)

    go : List LexFuel -> Int -> Int -> Int -> Bool -> IO StrScanRes
    go [] cur l c esc = pure (MkStrScanRes cur l c esc)
    go (f :: fs) cur l c esc = do
      (r1, cont) <- bin f cur l c esc
      if cont then go fs r1.endPos r1.endLine r1.endCol r1.hasEsc else pure r1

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

record LexState where
  constructor MkLexState
  lsTw   : TapeWriter
  lsStk  : List GroupFrame
  lsPos  : Int
  lsLine : Int
  lsCol  : Int

data StepDone
  = LexDone TapeWriter Int Int
  | LexFail StopReason

%inline
lexUnclosed : GroupFrame -> StepDone
lexUnclosed top = LexFail (ComposeNotClosing (unpackPos top.openSLC) (unpackPos top.openELC))

%inline
advLex : TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Int -> IO (Either StepDone LexState)
advLex tw stk' p nxt l' c' =
  if nxt <= p then pure (Left (LexFail (NoRuleApply l' c')))
  else pure (Right (MkLexState tw stk' nxt l' c'))

%inline
emitFixedLex : TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Bits64 -> TokTag -> Int ->
               IO (Either StepDone LexState)
emitFixedLex tw stk p line col sLC tok w = do
  let endC = col + w
  tw' <- pushTapeTokIO tw tok 0 p w sLC (packLC line endC)
  pure (Right (MkLexState tw' stk (p + w) line endC))

%inline
openGroupLex : TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Bits64 -> CloseKind -> TokTag -> Int ->
               IO (Either StepDone LexState)
openGroupLex tw stk p line col sLC ck tok w = do
  let endC = col + w
      eLC  = packLC line endC
  tw' <- pushTapeTokIO tw tok 0 p w sLC eLC
  pure (Right (MkLexState tw' (MkGroupFrame ck sLC eLC :: stk) (p + w) line endC))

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
            IO (Either StepDone LexState)
emitOpLex ctx tw stk p line col sLC = do
  endP <- scanOpCharsIO ctx.lcSrc p
  let endC = col + (endP - p)
  tw' <- emitValidSymbolLex ctx tw p endP sLC (packLC line endC)
  advLex tw' stk p endP line endC

emitIntRangeLex : LexCtx -> TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Bits64 ->
                  Int -> Int -> Integer -> IO (Either StepDone LexState)
emitIntRangeLex ctx tw stk p line col sLC digStart endP base = do
  let endC = col + (endP - p)
  val <- parseRadixIntIO ctx.lcSrc digStart endP base
  tw' <- emitIntLex ctx tw val p (endP - p) sLC (packLC line endC)
  advLex tw' stk p endP line endC

dispatchNormalIO : LexCtx -> TapeWriter -> List GroupFrame -> Int -> Int -> Int -> Bits8 ->
                   IO (Either StepDone LexState)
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
                   Int -> Int -> Int -> IO (Either StepDone LexState)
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
      pure (Right (MkLexState tw' rest (p + closerLen) line endC))
    else do
      isInt <- isStringInterpIO src k p
      if isInt
        then do
          let iLen = 2 + k
              endC = col + iLen
              eLC  = packLC line endC
          tw' <- pushTapeTokIO tw TOK_INTERP_BEGIN 0 p iLen sLC eLC
          pure (Right (MkLexState tw' (MkGroupFrame CloseInterp sLC eLC :: top :: rest) (p + iLen) line endC))
        else do
          MkStrScanRes endP endL endC hasEsc <- scanStringPieceIO src isMulti k p line col
          if endP > p
            then do
              let tag = if hasEsc then TOK_STR_ESC else TOK_STR_RAW
              tw' <- pushTapeTokIO tw tag 0 p (endP - p) sLC (packLC endL endC)
              pure (Right (MkLexState tw' (top :: rest) endP endL endC))
            else pure (Left (lexUnclosed top))

%inline
closeGroupLex : TapeWriter -> List GroupFrame -> Int -> Int -> Int -> TokTag -> Int ->
                IO (Either StepDone LexState)
closeGroupLex tw rest p line col tok w = do
  let sLC = packLC line col
      endC = col + w
  tw' <- pushTapeTokIO tw tok 0 p w sLC (packLC line endC)
  pure (Right (MkLexState tw' rest (p + w) line endC))

lexStepLeaf : LexFuel -> LexCtx -> LexState -> IO (Either StepDone LexState)
lexStepLeaf LFZ _ st = pure (Right st)
lexStepLeaf (LFS fuel) ctx (MkLexState tw stk p line col) =
  if p >= ctx.lcLen then
    case stk of
      []         => pure (Left (LexDone tw line col))
      (top :: _) => pure (Left (lexUnclosed top))
  else do
    b <- byteAtIO ctx.lcSrc p
    res <- case stk of
      [] =>
        if ctx.lcStopCol && b == 58 then pure (Left (LexDone tw line col))
          else dispatchNormalIO ctx tw [] p line col b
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
    case res of
      Left done => pure (Left done)
      Right st1 => lexStepLeaf fuel ctx st1

lexStepBin : LexFuel -> LexCtx -> LexState -> IO (Either StepDone LexState)
lexStepBin LFZ ctx st = lexStepLeaf lFuel256 ctx st
lexStepBin (LFS k) ctx st =
  case !(lexStepBin k ctx st) of
    Left done => pure (Left done)
    Right st1 => lexStepBin k ctx st1

lexStepExp : List LexFuel -> LexCtx -> LexState -> IO StepDone
lexStepExp [] _ st = pure (LexDone st.lsTw st.lsLine st.lsCol)
lexStepExp (f :: fs) ctx st =
  case !(lexStepBin f ctx st) of
    Left done => pure done
    Right st1 => lexStepExp fs ctx st1

||| Lex a sentinel-padded `SourceBuf` directly into a flat `TokenTape` (inside
||| `RawIdrisTape`) using `Typecomb.Lex.Swar` and 64-bit SWAR vocabulary tables.
export
lexSourceBufIO : (stopOnColon : Bool) -> SourceBuf -> IO (Either StopReason RawIdrisTape)
lexSourceBufIO stopOnColon src = do
  let len = sourceLen src
      initCap = max 16 (prim__shr_Int len 2 + 4)
  Just tw0 <- newTapeWriter initCap
    | Nothing => pure (Left (NoRuleApply 0 0))
  biCnt  <- newIORef (the Int 0)
  biList <- newIORef (the (SnocList Integer) [<])
  dbCnt  <- newIORef (the Int 0)
  dbList <- newIORef (the (SnocList Double) [<])
  let ctx = MkLexCtx src len stopOnColon biCnt biList dbCnt dbList
  done <- lexStepExp lRamp22 ctx (MkLexState tw0 [] 0 0 0)
  case done of
    LexFail r => pure (Left r)
    LexDone twFinal endL endC => do
      tape <- freezeTapeWriter twFinal src (packLC endL endC)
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
