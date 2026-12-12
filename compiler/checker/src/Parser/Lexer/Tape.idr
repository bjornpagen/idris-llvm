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
import Data.Nat
import Data.So
import Libraries.Text.Bounded
import Linear.Bytes
import public Parser.Lexer.Reserved

%default total

------------------------------------------------------------------------------
-- Lexer stop reason & source token metadata
------------------------------------------------------------------------------

||| Why lexing stopped before reaching the end of input.
||| `EndInput` is not a failure case and is unrepresentable here.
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
vectorLen : {k : Nat} -> Vector k a -> Nat
vectorLen {k} _ = k

||| Exclusive upper bound of reserved-symbol `TokTag`s, derived directly from
||| `reservedAtTable`'s type-level length so the vocabulary size lives in one place.
public export
tokSymEnd : TokTag
tokSymEnd = tokSymBase + cast (vectorLen reservedAtTable)

public export %inline
isKeywordTag : TokTag -> Bool
isKeywordTag t = t >= tokKwBase && t < tokSymBase

public export %inline
isReservedTag : TokTag -> Bool
isReservedTag t = t >= tokSymBase && t < tokSymEnd

||| Parse a `TokTag` into its `Keyword` in one step (eliminates validate-then-decode).
public export %inline
tagAsKeyword : TokTag -> Maybe Keyword
tagAsKeyword t =
  if t >= tokKwBase && t < tokSymBase
    then keywordAt (t - tokKwBase)
    else Nothing

||| Parse a `TokTag` into its `Reserved` symbol in one step.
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
tagAsDebugInfo : TokTag -> Maybe DebugInfo
tagAsDebugInfo t =
  if t == TOK_DBG_LOC then Just DebugLoc
  else if t == TOK_DBG_FILE then Just DebugFile
  else if t == TOK_DBG_LINE then Just DebugLine
  else if t == TOK_DBG_COL then Just DebugCol
  else Nothing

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

||| Flat Structure-of-Arrays token tape for an Idris 2 source file (pre-interning).
||| All 5 columns share one exact length `count`; slot `count - 1` is `TOK_END_INPUT`.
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

public export %inline
boundsAt : (t : RawTokenTape) -> Fin t.count -> Bounds
boundsAt t i = lcBounds (index1 t.startLC i) (index1 t.endLC i)

public export %inline
smallIntVal : Bits32 -> Integer
smallIntVal u =
  let i32 : Int32 = cast u in
  cast i32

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

-- Direct `Fin`-indexed column and pool readers (zero bounds check).

public export %inline
tapeTagAt : TokenTape n -> Fin n -> TokTag
tapeTagAt t i = index1 t.tags i

public export %inline
tapeAuxAt : TokenTape n -> Fin n -> Bits32
tapeAuxAt t i = index1 t.aux i

public export %inline
tapeBoundsFin : TokenTape n -> Fin n -> Bounds
tapeBoundsFin t i = lcBounds (index1 t.startLC i) (index1 t.endLC i)

public export %inline
tapePayloadTextFin : TokenTape n -> Fin n -> String
tapePayloadTextFin t i = sliceUtf8 t.src (cast (index1 t.byteOff i)) (cast (index1 t.aux i))

public export %inline
tapeIdentAt : (t : TokenTape n) -> Fin t.identCount -> Ident
tapeIdentAt t i = index1 t.identPool i

public export %inline
tapeDotSepAt : (t : TokenTape n) -> Fin t.dotSepCount -> (Namespace, Ident)
tapeDotSepAt t i = index1 t.dotSepPool i

public export %inline
tapeBigIntAt : (t : TokenTape n) -> Fin t.biCount -> Integer
tapeBigIntAt t i = index1 t.bigIntPool i

public export %inline
tapeDoubleAt : (t : TokenTape n) -> Fin t.dbCount -> Double
tapeDoubleAt t i = index1 t.doublePool i

-- Boundary-checked `Nat` / `Bits32` readers used by `Parser.Cursor` and `Parser.Rule.Source`.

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
  Left lt => Just (tapeBoundsFin t (natToFinLt pos @{lt}))
  Right _ => Nothing

public export %inline
tapeBoundsAt : {n : Nat} -> TokenTape n -> (pos : Nat) -> Bounds
tapeBoundsAt {n} t pos = case choose (pos < n) of
  Left lt => tapeBoundsFin t (natToFinLt pos @{lt})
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
tapePayloadText {n} t pos = case choose (pos < n) of
  Left lt => tapePayloadTextFin t (natToFinLt pos @{lt})
  Right _ => ""
