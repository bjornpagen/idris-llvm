-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Flat Structure-of-Arrays token tapes (`RawTokenTape` and interned
||| `TokenTape`), `StopReason`, and 1-byte `TokTag` constants shared by the
||| byte-table DFA lexer and the direct-style indexed-cursor parser.
|||
||| Every token occupies 25 unboxed bytes across 5 parallel contiguous arrays
||| (`tags`, `aux`, `byteOff`, `startLC`, `endLC`) with zero heap cells per
||| token. The final slot `n - 1` is always `TOK_END_INPUT`.
module Parser.Lexer.Tape

import Array
import Core.Name
import Data.Bits
import Data.Buffer
import Data.Nat
import Data.So
import Libraries.Text.Bounded
import Linear.Bytes
import Parser.Lexer.Pragma
import public Parser.Lexer.Reserved
import Parser.Lexer.Tables

%default total

------------------------------------------------------------------------------
-- Lexer stop reason & source token metadata
------------------------------------------------------------------------------

public export
data StopReason
  = EndInput
  | NoRuleApply
  | ComposeNotClosing (Int, Int) (Int, Int)

public export
Eq StopReason where
  EndInput == EndInput = True
  NoRuleApply == NoRuleApply = True
  ComposeNotClosing a b == ComposeNotClosing c d = a == c && b == d
  _ == _ = False

public export
data IsMultiline = Multi | Single

public export
data DebugInfo
  = DebugLoc
  | DebugFile
  | DebugLine
  | DebugCol

export
Eq DebugInfo where
  DebugLoc == DebugLoc = True
  DebugFile == DebugFile = True
  DebugLine == DebugLine = True
  DebugCol == DebugCol = True
  _ == _ = False

export
Show DebugInfo where
  show DebugLoc = "__LOC__"
  show DebugFile = "__FILE__"
  show DebugLine = "__LINE__"
  show DebugCol = "__COL__"

------------------------------------------------------------------------------
-- Non-keyword, non-reserved 1-byte token tags (0..24; keywords 32..72, symbols 73..110)
------------------------------------------------------------------------------

public export TOK_END_INPUT        : TokTag; TOK_END_INPUT        = 0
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
isKeywordTag : TokTag -> Bool
isKeywordTag t = t >= tokKwBase && t < tokSymBase

public export %inline
isReservedTag : TokTag -> Bool
isReservedTag t = t >= tokSymBase && t < (tokSymBase + 38)

------------------------------------------------------------------------------
-- Packed line/column coordinates: (line : Bits32) << 32 | (col : Bits32)
------------------------------------------------------------------------------

public export %inline
packLC : (line, col : Int) -> Bits64
packLC line col =
  let hi : Bits64 = shiftL (cast {to = Bits64} (the Bits32 (cast line))) 32
      lo : Bits64 = cast {to = Bits64} (the Bits32 (cast col))
  in hi .|. lo

public export %inline
unpackLine : Bits64 -> Int
unpackLine lc =
  let i32 : Int32 = cast (the Bits32 (cast (shiftR lc 32))) in
  cast i32

public export %inline
unpackCol : Bits64 -> Int
unpackCol lc =
  let i32 : Int32 = cast (the Bits32 (cast (lc .&. 0xFFFFFFFF))) in
  cast i32

public export %inline
unpackPos : Bits64 -> (Int, Int)
unpackPos lc = (unpackLine lc, unpackCol lc)

public export %inline
lcBounds : Bits64 -> Bits64 -> Bounds
lcBounds s e = MkBounds (unpackLine s) (unpackCol s) (unpackLine e) (unpackCol e)

------------------------------------------------------------------------------
-- Flat SoA RawTokenTape (produced directly by Parser.Lexer.DFA)
------------------------------------------------------------------------------

public export
record ByteSpan where
  constructor MkByteSpan
  spanOff : Bits32
  spanLen : Bits32

||| Flat Structure-of-Arrays token tape for an Idris 2 source file (pre-interning).
|||
||| `aux` encoding by `TokTag`:
||| - `TOK_IDENT`, `TOK_HOLE`, `TOK_DOT_IDENT`, `TOK_SYMBOL`, `TOK_DOT_SEP`,
|||   `TOK_CHAR`, `TOK_STR_RAW`, `TOK_STR_ESC`, `TOK_DOC_COMMENT`,
|||   `TOK_UNRECOGNISED`: **byte length** of the payload slice starting at `byteOff`.
||| - `TOK_SMALL_INT`: signed 32-bit integer value (`cast {to = Int32} aux`), inline.
||| - `TOK_BIG_INT`: index into `bigIntPool`
||| - `TOK_DOUBLE`: index into `doublePool`
||| - `TOK_STR_BEGIN_SINGLE`, `TOK_STR_BEGIN_MULTI`: `#` escape depth (`hashtag`)
||| - `TOK_PRAGMA`: `pragmaTag` (`0..41`)
||| - keywords, reserved symbols, `TOK_END_INPUT`, `TOK_CG_DIRECTIVE`,
|||   `TOK_STR_END`, `TOK_INTERP_*`, `TOK_DBG_*`: unused (`0`).
public export
record RawTokenTape where
  constructor MkRawTokenTape
  count      : Nat
  tags       : Vector count Bits8
  aux        : Vector count Bits32
  byteOff    : Vector count Bits32
  startLC    : Vector count Bits64
  endLC      : Vector count Bits64
  src        : SourceBytes
  biCount    : Nat
  bigIntPool : Vector biCount Integer
  dbCount    : Nat
  doublePool : Vector dbCount Double
  cmtCount   : Nat
  cmtStartLC : Vector cmtCount Bits64
  cmtEndLC   : Vector cmtCount Bits64

public export %inline
tagAt : (t : RawTokenTape) -> Fin t.count -> TokTag
tagAt t i = index1 t.tags i

public export %inline
auxAt : (t : RawTokenTape) -> Fin t.count -> Bits32
auxAt t i = index1 t.aux i

public export %inline
byteOffAt : (t : RawTokenTape) -> Fin t.count -> Int
byteOffAt t i = cast (index1 t.byteOff i)

public export %inline
startLCAt : (t : RawTokenTape) -> Fin t.count -> Bits64
startLCAt t i = index1 t.startLC i

public export %inline
endLCAt : (t : RawTokenTape) -> Fin t.count -> Bits64
endLCAt t i = index1 t.endLC i

public export %inline
startColAt : (t : RawTokenTape) -> Fin t.count -> Int
startColAt t i = unpackCol (index1 t.startLC i)

public export %inline
boundsAt : (t : RawTokenTape) -> Fin t.count -> Bounds
boundsAt t i = lcBounds (index1 t.startLC i) (index1 t.endLC i)

public export %inline
payloadTextAt : (t : RawTokenTape) -> Fin t.count -> String
payloadTextAt t i = sliceUtf8 t.src (cast (index1 t.byteOff i)) (cast (index1 t.aux i))

public export %inline
smallIntVal : Bits32 -> Integer
smallIntVal u =
  let i32 : Int32 = cast u in
  cast i32

public export %inline
bigIntAt : (t : RawTokenTape) -> Bits32 -> Integer
bigIntAt t idx = case checkIndex t.biCount (cast idx) of
  Just f  => index1 t.bigIntPool f
  Nothing => 0

public export %inline
doubleAt : (t : RawTokenTape) -> Bits32 -> Double
doubleAt t idx = case checkIndex t.dbCount (cast idx) of
  Just f  => index1 t.doublePool f
  Nothing => 0.0

||| Split a `TOK_DOT_SEP` slice (`"A.B.c"`) directly on raw bytes without `List Char`.
export
splitDotBytes : SourceBytes -> (off, len : Nat) -> (List String, String)
splitDotBytes sb off len = go [<] off off len
  where
    go : SnocList String -> (segStart, cur, rem : Nat) -> (List String, String)
    go acc segStart cur Z =
      (acc <>> [], sliceUtf8 sb (cast segStart) (cast (minus cur segStart)))
    go acc segStart cur (S r) =
      if peekByte sb.bytes cur == 46 -- '.'
        then let seg = sliceUtf8 sb (cast segStart) (cast (minus cur segStart)) in
             go (acc :< seg) (S cur) (S cur) r
        else go acc segStart (S cur) r

------------------------------------------------------------------------------
-- Interned SoA TokenTape (shared arrays from RawTokenTape + interned Ident pools)
------------------------------------------------------------------------------

||| Interned flat Structure-of-Arrays token tape of exact length `n`, read
||| directly by `Parser.Cursor` with zero `List (Located Token)` allocation.
|||
||| Shares `tags`, `byteOff`, `startLC`, `endLC`, `src`, `bigIntPool`, and
||| `doublePool` by reference with `RawTokenTape`. `aux` maps:
||| - `TOK_IDENT`, `TOK_HOLE`, `TOK_DOT_IDENT`, `TOK_SYMBOL`: index into `identPool`
||| - `TOK_DOT_SEP`: index into `dotSepPool` (`(Namespace, Ident)`)
||| - all other tags: identical to `RawTokenTape.aux`.
public export
record TokenTape (n : Nat) where
  constructor MkTokenTape
  tags        : Vector n Bits8
  aux         : Vector n Bits32
  byteOff     : Vector n Bits32
  startLC     : Vector n Bits64
  endLC       : Vector n Bits64
  src         : SourceBytes
  identCount  : Nat
  identPool   : Vector identCount Ident
  dotSepCount : Nat
  dotSepPool  : Vector dotSepCount (Namespace, Ident)
  biCount     : Nat
  bigIntPool  : Vector biCount Integer
  dbCount     : Nat
  doublePool  : Vector dbCount Double

public export %inline
tapeTag : {n : Nat} -> TokenTape n -> (pos : Nat) -> TokTag
tapeTag {n} t pos = case choose (pos < n) of
  Left lt => index1 t.tags (natToFinLt pos @{lt})
  Right _ => TOK_END_INPUT

public export %inline
tapeAux : {n : Nat} -> TokenTape n -> (pos : Nat) -> Bits32
tapeAux {n} t pos = case choose (pos < n) of
  Left lt => index1 t.aux (natToFinLt pos @{lt})
  Right _ => 0

public export %inline
tapeByteOff : {n : Nat} -> TokenTape n -> (pos : Nat) -> Int
tapeByteOff {n} t pos = case choose (pos < n) of
  Left lt => cast (index1 t.byteOff (natToFinLt pos @{lt}))
  Right _ => 0

public export %inline
tapeStartLC : {n : Nat} -> TokenTape n -> (pos : Nat) -> Bits64
tapeStartLC {n} t pos = case choose (pos < n) of
  Left lt => index1 t.startLC (natToFinLt pos @{lt})
  Right _ => 0

public export %inline
tapeEndLC : {n : Nat} -> TokenTape n -> (pos : Nat) -> Bits64
tapeEndLC {n} t pos = case choose (pos < n) of
  Left lt => index1 t.endLC (natToFinLt pos @{lt})
  Right _ => 0

public export %inline
tapeStartCol : {n : Nat} -> TokenTape n -> (pos : Nat) -> Int
tapeStartCol t pos = unpackCol (tapeStartLC t pos)

public export %inline
tapeBounds : {n : Nat} -> TokenTape n -> (pos : Nat) -> Maybe Bounds
tapeBounds {n} t pos = case choose (pos < n) of
  Left lt =>
    let f = natToFinLt pos @{lt} in
    Just (lcBounds (index1 t.startLC f) (index1 t.endLC f))
  Right _ => Nothing

public export %inline
tapeBoundsAt : {n : Nat} -> TokenTape n -> (pos : Nat) -> Bounds
tapeBoundsAt {n} t pos = case choose (pos < n) of
  Left lt =>
    let f = natToFinLt pos @{lt} in
    lcBounds (index1 t.startLC f) (index1 t.endLC f)
  Right _ => MkBounds 0 0 0 0

public export %inline
tapeIdent : TokenTape n -> Bits32 -> Ident
tapeIdent t idx = case choose (cast idx < t.identCount) of
  Left lt => index1 t.identPool (natToFinLt (cast idx) @{lt})
  Right _ => known KType

public export %inline
tapeDotSep : TokenTape n -> Bits32 -> (Namespace, Ident)
tapeDotSep t idx = case choose (cast idx < t.dotSepCount) of
  Left lt => index1 t.dotSepPool (natToFinLt (cast idx) @{lt})
  Right _ => (emptyNS, known KType)

public export %inline
tapeBigInt : TokenTape n -> Bits32 -> Integer
tapeBigInt t idx = case choose (cast idx < t.biCount) of
  Left lt => index1 t.bigIntPool (natToFinLt (cast idx) @{lt})
  Right _ => 0

public export %inline
tapeDouble : TokenTape n -> Bits32 -> Double
tapeDouble t idx = case choose (cast idx < t.dbCount) of
  Left lt => index1 t.doublePool (natToFinLt (cast idx) @{lt})
  Right _ => 0.0

public export %inline
tapePayloadText : {n : Nat} -> TokenTape n -> (pos : Nat) -> String
tapePayloadText t pos = sliceUtf8 t.src (tapeByteOff t pos) (cast (tapeAux t pos))
