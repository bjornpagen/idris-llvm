-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure Idris 2 safetensors binary header and shard-index parser with
||| boundary-verified tensor metadata and explicit tied-storage views.
|||
||| Reads only `model.safetensors.index.json` and the tiny per-shard JSON
||| headers (8-byte little-endian uint64 length prefix + UTF-8 JSON), never
||| touching the multi-gigabyte tensor payloads and avoiding 32-bit `fileSize`
||| truncation on >2 GiB shards.
module Weights.Safetensors

import Data.Bits
import Data.Buffer
import Data.List
import Data.Maybe
import Data.Nat
import Data.So
import Data.SortedMap
import Data.String
import System.File.Buffer
import System.File.Error
import System.File.Handle
import System.File.Mode

%default total

--------------------------------------------------------------------------------
-- 1. O(1) Total Arithmetic Helpers (avoiding unary Nat div/mod on GiB offsets)
--------------------------------------------------------------------------------

-- Exact bit-serial unsigned restoring division over 128 bit positions (covers
-- up to 2^128 - 1, far beyond any 64-bit file offset or FLOP count) using total
-- `Bits Integer` operations so `--total` holds without unary Nat recursion or
-- compile-time `NonZero` proof expansion on large divisors (e.g. 2^30).
divMod128 : Integer -> Integer -> (Nat, Nat)
divMod128 ni di =
  if di <= 0
    then (0, cast (max 0 ni))
    else let (q, r) = go 128 0 0 (max 0 ni) di
         in (cast q, cast r)
  where
    go : Nat -> Integer -> Integer -> Integer -> Integer -> (Integer, Integer)
    go Z q r _ _ = (q, r)
    go (S bit) q r n d =
      let b  : Integer = if testBit n bit then 1 else 0
          r1 : Integer = shiftL r 1 .|. b
      in if r1 >= d
           then go bit (shiftL q 1 .|. 1) (r1 - d) n d
           else go bit (shiftL q 1) r1 n d

public export
natDiv : Nat -> Nat -> Nat
natDiv _ Z   = 0
natDiv n den = fst (divMod128 (cast n) (cast den))

public export
natMod : Nat -> Nat -> Nat
natMod n Z   = n
natMod n den = snd (divMod128 (cast n) (cast den))

public export
natCeilDiv : Nat -> Nat -> Nat
natCeilDiv _ Z     = 0
natCeilDiv n (S k) = natDiv (n + k) (S k)

||| O(1) total remainder modulo 8 using bitwise mask on arbitrary-precision Integer.
public export
natMod8 : Nat -> Nat
natMod8 n = cast (cast {to = Integer} n .&. 7)

||| Little-endian uint64 decoder over 8 raw header-length bytes.
public export
decodeU64LE : (b0, b1, b2, b3, b4, b5, b6, b7 : Bits8) -> Nat
decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7 =
  let u : Bits8 -> Integer
      u x = cast x
      v : Integer
      v = u b0
        + u b1 * 256
        + u b2 * 65536
        + u b3 * 16777216
        + u b4 * 4294967296
        + u b5 * 1099511627776
        + u b6 * 281474976710656
        + u b7 * 72057594037927936
  in cast v

--------------------------------------------------------------------------------
-- 2. Total Single-Pass JSON Lexer & Explicit-Stack Parser
--------------------------------------------------------------------------------

public export
data JsonVal
  = JNull
  | JBool Bool
  | JInt Integer
  | JFloat String
  | JStr String
  | JArr (List JsonVal)
  | JObj (List (String, JsonVal))

public export
data JsonError
  = JsonUnexpectedChar Char
  | JsonUnterminatedString
  | JsonBadEscape Char
  | JsonBadLiteral String
  | JsonBadNumber String
  | JsonUnexpectedToken String
  | JsonUnexpectedEof
  | JsonTrailingTokens

public export
Show JsonError where
  show (JsonUnexpectedChar c)  = "JSON unexpected character: " ++ show c
  show JsonUnterminatedString  = "JSON unterminated string literal"
  show (JsonBadEscape c)       = "JSON invalid escape: \\" ++ singleton c
  show (JsonBadLiteral s)      = "JSON invalid literal: " ++ s
  show (JsonBadNumber s)       = "JSON invalid number: " ++ s
  show (JsonUnexpectedToken s) = "JSON unexpected token: " ++ s
  show JsonUnexpectedEof       = "JSON unexpected end of input"
  show JsonTrailingTokens      = "JSON trailing tokens after root value"

data JsonTok
  = TokLBrace
  | TokRBrace
  | TokLBracket
  | TokRBracket
  | TokColon
  | TokComma
  | TokStr String
  | TokInt Integer
  | TokFloat String
  | TokBool Bool
  | TokNull

showTok : JsonTok -> String
showTok TokLBrace    = "{"
showTok TokRBrace    = "}"
showTok TokLBracket  = "["
showTok TokRBracket  = "]"
showTok TokColon     = ":"
showTok TokComma     = ","
showTok (TokStr s)   = show s
showTok (TokInt i)   = show i
showTok (TokFloat s) = s
showTok (TokBool b)  = if b then "true" else "false"
showTok TokNull      = "null"

isJsonSpace : Char -> Bool
isJsonSpace ' '  = True
isJsonSpace '\n' = True
isJsonSpace '\r' = True
isJsonSpace '\t' = True
isJsonSpace _    = False

isAsciiDigit : Char -> Bool
isAsciiDigit c = c >= '0' && c <= '9'

digitVal : Char -> Integer
digitVal c = cast (ord c - ord '0')

hexVal : Char -> Int
hexVal c =
  if c >= '0' && c <= '9' then ord c - ord '0'
  else if c >= 'a' && c <= 'f' then 10 + (ord c - ord 'a')
  else 10 + (ord c - ord 'A')

data UnicodeRem = U4 | U3 | U2 | U1

-- Single-pass lexer state machine: every transition consumes one character
-- from `List Char` (or finishes a delimiter-terminated number without
-- duplicating characters by dispatching the current character immediately).
data LexMode
  = ModeTop
  | ModeStr (SnocList Char)
  | ModeStrEsc (SnocList Char)
  | ModeStrUnicode (SnocList Char) UnicodeRem Int
  | ModeNum (SnocList Char) Bool       -- chars so far, hasDotOrExp
  | ModeIdent (SnocList Char)

parseNumChars : List Char -> Bool -> Either JsonError JsonTok
parseNumChars cs True = Right (TokFloat (pack cs))
parseNumChars cs False =
  case cs of
    []            => Left (JsonBadNumber "")
    ['-']         => Left (JsonBadNumber "-")
    ('-' :: rest) => map (TokInt . negate) (parseDigits 0 rest)
    digits        => map TokInt (parseDigits 0 digits)
  where
    parseDigits : Integer -> List Char -> Either JsonError Integer
    parseDigits acc [] = Right acc
    parseDigits acc (d :: ds) =
      if isAsciiDigit d
        then parseDigits (acc * 10 + digitVal d) ds
        else Left (JsonBadNumber (pack cs))

parseIdentChars : List Char -> Either JsonError JsonTok
parseIdentChars cs =
  case pack cs of
    "true"  => Right (TokBool True)
    "false" => Right (TokBool False)
    "null"  => Right TokNull
    other   => Left (JsonBadLiteral other)

stepTopChar : Char -> SnocList JsonTok -> (LexMode, SnocList JsonTok, Maybe JsonError)
stepTopChar c acc =
  if isJsonSpace c then (ModeTop, acc, Nothing)
  else case c of
    '{' => (ModeTop, acc :< TokLBrace, Nothing)
    '}' => (ModeTop, acc :< TokRBrace, Nothing)
    '[' => (ModeTop, acc :< TokLBracket, Nothing)
    ']' => (ModeTop, acc :< TokRBracket, Nothing)
    ':' => (ModeTop, acc :< TokColon, Nothing)
    ',' => (ModeTop, acc :< TokComma, Nothing)
    '"' => (ModeStr [<], acc, Nothing)
    '-' => (ModeNum ([<] :< '-') False, acc, Nothing)
    _   =>
      if isAsciiDigit c then (ModeNum ([<] :< c) False, acc, Nothing)
      else if isAlpha c then (ModeIdent ([<] :< c), acc, Nothing)
      else (ModeTop, acc, Just (JsonUnexpectedChar c))

lexGo : LexMode -> SnocList JsonTok -> List Char -> Either JsonError (List JsonTok)
lexGo ModeTop acc [] = Right (acc <>> [])
lexGo (ModeStr _) _ [] = Left JsonUnterminatedString
lexGo (ModeStrEsc _) _ [] = Left JsonUnterminatedString
lexGo (ModeStrUnicode _ _ _) _ [] = Left JsonUnterminatedString
lexGo (ModeNum buf isF) acc [] =
  do tok <- parseNumChars (buf <>> []) isF
     Right ((acc :< tok) <>> [])
lexGo (ModeIdent buf) acc [] =
  do tok <- parseIdentChars (buf <>> [])
     Right ((acc :< tok) <>> [])
lexGo ModeTop acc (c :: cs) =
  let (nextMode, nextAcc, mErr) = stepTopChar c acc
  in case mErr of
       Just err => Left err
       Nothing  => lexGo nextMode nextAcc cs
lexGo (ModeStr buf) acc (c :: cs) =
  case c of
    '"'  => lexGo ModeTop (acc :< TokStr (pack (buf <>> []))) cs
    '\\' => lexGo (ModeStrEsc buf) acc cs
    _    => lexGo (ModeStr (buf :< c)) acc cs
lexGo (ModeStrEsc buf) acc (c :: cs) =
  case c of
    '"'  => lexGo (ModeStr (buf :< '"')) acc cs
    '\\' => lexGo (ModeStr (buf :< '\\')) acc cs
    '/'  => lexGo (ModeStr (buf :< '/')) acc cs
    'b'  => lexGo (ModeStr (buf :< '\b')) acc cs
    'f'  => lexGo (ModeStr (buf :< '\f')) acc cs
    'n'  => lexGo (ModeStr (buf :< '\n')) acc cs
    'r'  => lexGo (ModeStr (buf :< '\r')) acc cs
    't'  => lexGo (ModeStr (buf :< '\t')) acc cs
    'u'  => lexGo (ModeStrUnicode buf U4 0) acc cs
    _    => Left (JsonBadEscape c)
lexGo (ModeStrUnicode buf rem code) acc (c :: cs) =
  if not (isHexDigit c)
    then Left (JsonBadEscape c)
    else let nextCode = code * 16 + hexVal c
         in case rem of
              U4 => lexGo (ModeStrUnicode buf U3 nextCode) acc cs
              U3 => lexGo (ModeStrUnicode buf U2 nextCode) acc cs
              U2 => lexGo (ModeStrUnicode buf U1 nextCode) acc cs
              U1 => lexGo (ModeStr (buf :< chr nextCode)) acc cs
lexGo (ModeNum buf isF) acc (c :: cs) =
  if isAsciiDigit c
    then lexGo (ModeNum (buf :< c) isF) acc cs
  else if c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-'
    then lexGo (ModeNum (buf :< c) True) acc cs
  else case parseNumChars (buf <>> []) isF of
         Left err  => Left err
         Right tok =>
           let (nextMode, nextAcc, mErr) = stepTopChar c (acc :< tok)
           in case mErr of
                Just err => Left err
                Nothing  => lexGo nextMode nextAcc cs
lexGo (ModeIdent buf) acc (c :: cs) =
  if isAlpha c
    then lexGo (ModeIdent (buf :< c)) acc cs
    else case parseIdentChars (buf <>> []) of
           Left err  => Left err
           Right tok =>
             let (nextMode, nextAcc, mErr) = stepTopChar c (acc :< tok)
             in case mErr of
                  Just err => Left err
                  Nothing  => lexGo nextMode nextAcc cs

-- Explicit stack frames allow arbitrary nesting depth with strict structural
-- consumption of `List JsonTok` on every recursive transition.
data ParseFrame
  = InArr (SnocList JsonVal)
  | InObjVal (SnocList (String, JsonVal)) String

mutual
  expectVal : List ParseFrame -> List JsonTok -> Either JsonError JsonVal
  expectVal _ [] = Left JsonUnexpectedEof
  expectVal stk (TokNull :: ts) = afterVal stk JNull ts
  expectVal stk (TokBool b :: ts) = afterVal stk (JBool b) ts
  expectVal stk (TokInt i :: ts) = afterVal stk (JInt i) ts
  expectVal stk (TokFloat s :: ts) = afterVal stk (JFloat s) ts
  expectVal stk (TokStr s :: ts) = afterVal stk (JStr s) ts
  expectVal stk (TokLBracket :: TokRBracket :: ts) = afterVal stk (JArr []) ts
  expectVal stk (TokLBracket :: ts) = expectVal (InArr [<] :: stk) ts
  expectVal stk (TokLBrace :: TokRBrace :: ts) = afterVal stk (JObj []) ts
  expectVal stk (TokLBrace :: TokStr k :: TokColon :: ts) =
    expectVal (InObjVal [<] k :: stk) ts
  expectVal _ (tok :: _) = Left (JsonUnexpectedToken (showTok tok))

  afterVal : List ParseFrame -> JsonVal -> List JsonTok -> Either JsonError JsonVal
  afterVal [] val [] = Right val
  afterVal [] _ (_ :: _) = Left JsonTrailingTokens
  afterVal (InArr acc :: stk) val (TokComma :: ts) =
    expectVal (InArr (acc :< val) :: stk) ts
  afterVal (InArr acc :: stk) val (TokRBracket :: ts) =
    afterVal stk (JArr ((acc :< val) <>> [])) ts
  afterVal (InObjVal acc k :: stk) val (TokComma :: TokStr nextK :: TokColon :: ts) =
    expectVal (InObjVal (acc :< (k, val)) nextK :: stk) ts
  afterVal (InObjVal acc k :: stk) val (TokRBrace :: ts) =
    afterVal stk (JObj ((acc :< (k, val)) <>> [])) ts
  afterVal (_ :: _) _ [] = Left JsonUnexpectedEof
  afterVal (_ :: _) _ (tok :: _) = Left (JsonUnexpectedToken (showTok tok))

public export
parseJson : String -> Either JsonError JsonVal
parseJson src =
  do toks <- lexGo ModeTop [<] (unpack src)
     expectVal [] toks

--------------------------------------------------------------------------------
-- 3. Safetensors DType, Alignment, Boundary-Validated TensorMeta & TiedBinding
--------------------------------------------------------------------------------

public export
data StDType
  = BF16
  | F16
  | F32
  | F64
  | I64
  | I32
  | U8
  | UnknownDType String

public export
Eq StDType where
  BF16             == BF16             = True
  F16              == F16              = True
  F32              == F32              = True
  F64              == F64              = True
  I64              == I64              = True
  I32              == I32              = True
  U8               == U8               = True
  (UnknownDType a) == (UnknownDType b) = a == b
  _                == _                = False

public export
Show StDType where
  show BF16             = "BF16"
  show F16              = "F16"
  show F32              = "F32"
  show F64              = "F64"
  show I64              = "I64"
  show I32              = "I32"
  show U8               = "U8"
  show (UnknownDType s) = "UnknownDType(" ++ s ++ ")"

public export
dtypeBytes : StDType -> Nat
dtypeBytes BF16             = 2
dtypeBytes F16              = 2
dtypeBytes F32              = 4
dtypeBytes F64              = 8
dtypeBytes I64              = 8
dtypeBytes I32              = 4
dtypeBytes U8               = 1
dtypeBytes (UnknownDType _) = 0

public export
parseDType : String -> StDType
parseDType "BF16" = BF16
parseDType "F16"  = F16
parseDType "F32"  = F32
parseDType "F64"  = F64
parseDType "I64"  = I64
parseDType "I32"  = I32
parseDType "U8"   = U8
parseDType other  = UnknownDType other

||| Validated byte alignment of a tensor's start offset inside its shard.
|||
||| HuggingFace safetensors packs tensors back-to-back without inter-tensor
||| padding, so a 2-byte `BF16 [1]` buffer (`layer_scalar`) shifts subsequent
||| tensors to offsets `mod 8 in {2, 4, 6}`. Distinguishing `ValidAligned8`
||| from `ValidAlignedDType rem8` at parse time prevents silent UB when binding
||| 8/16-byte GPU buffers while accepting genuine BF16 checkpoints.
public export
data ValidAlignment
  = ValidAligned8
  | ValidAlignedDType Nat

public export
Eq ValidAlignment where
  ValidAligned8         == ValidAligned8         = True
  (ValidAlignedDType a) == (ValidAlignedDType b) = a == b
  _                     == _                     = False

public export
Show ValidAlignment where
  show ValidAligned8         = "aligned-8B"
  show (ValidAlignedDType r) = "aligned-dtype-only(mod8=" ++ show r ++ ")"

public export
data SafetensorsError
  = StFileError String FileError
  | StShortRead String Nat Nat
  | StHeaderTooLarge String Nat
  | StJsonError String JsonError
  | StSchemaError String String
  | StUnknownDType String String
  | StInvertedOffsets String Nat Nat
  | StByteSizeMismatch String Nat Nat
  | StSubElementUnaligned String Nat Nat
  | StMissingTensorKey String String
  | StInvalidTiedShape String (List Nat)

public export
Show SafetensorsError where
  show (StFileError path err) =
    "Safetensors I/O error (" ++ path ++ "): " ++ show err
  show (StShortRead path got want) =
    "Safetensors short read (" ++ path ++ "): got " ++ show got ++ " bytes, expected " ++ show want
  show (StHeaderTooLarge path n) =
    "Safetensors header too large (" ++ path ++ "): " ++ show n ++ " bytes"
  show (StJsonError ctx err) =
    "Safetensors JSON error (" ++ ctx ++ "): " ++ show err
  show (StSchemaError ctx msg) =
    "Safetensors schema error (" ++ ctx ++ "): " ++ msg
  show (StUnknownDType k dt) =
    "Safetensors unsupported dtype for " ++ k ++ ": " ++ dt
  show (StInvertedOffsets k b e) =
    "Safetensors inverted data_offsets for " ++ k ++ ": [" ++ show b ++ ", " ++ show e ++ "]"
  show (StByteSizeMismatch k actual expected) =
    "Safetensors byte size mismatch for " ++ k ++ ": span=" ++ show actual ++ " vs shape*dtype=" ++ show expected
  show (StSubElementUnaligned k off align) =
    "Safetensors sub-element unaligned offset for " ++ k ++ ": offset=" ++ show off ++ " not divisible by " ++ show align
  show (StMissingTensorKey k shard) =
    "Safetensors key missing from mapped shard " ++ shard ++ ": " ++ k
  show (StInvalidTiedShape k sh) =
    "Safetensors tied embedding expects 2D [vocab, hidden] shape for " ++ k ++ ", got " ++ show sh

||| Boundary-validated metadata for one tensor inside a safetensors shard.
||| Erased `0` witnesses record the invariants proven once during parsing.
public export
record TensorMeta where
  constructor MkTensorMeta
  key             : String
  shardFile       : String
  dtype           : StDType
  shape           : List Nat
  headerBytes     : Nat
  beginOffset     : Nat
  endOffset       : Nat
  byteSize        : Nat
  elemCount       : Nat
  alignment       : ValidAlignment
  0 validDType    : So (dtypeBytes dtype > 0)
  0 validRange    : So (beginOffset <= endOffset)
  0 validSpan     : So (endOffset == beginOffset + byteSize)
  0 validByteSize : So (byteSize == elemCount * dtypeBytes dtype)

public export
absoluteFileOffset : TensorMeta -> Nat
absoluteFileOffset tm = 8 + tm.headerBytes + tm.beginOffset

public export
is8ByteAligned : TensorMeta -> Bool
is8ByteAligned tm =
  case tm.alignment of
    ValidAligned8       => True
    ValidAlignedDType _ => False

public export
shapeProduct : List Nat -> Nat
shapeProduct = foldl (*) 1

||| Parse and validate a single tensor's bounds, dtype width, byte size, and
||| alignment once at the checkpoint boundary.
public export
mkTensorMeta :
  (key : String) ->
  (shardFile : String) ->
  (headerBytes : Nat) ->
  (dtype : StDType) ->
  (shape : List Nat) ->
  (beginOffset : Nat) ->
  (endOffset : Nat) ->
  Either SafetensorsError TensorMeta
mkTensorMeta key shardFile headerBytes dtype shape beginOffset endOffset =
  case dtypeBytes dtype of
    Z => Left (StUnknownDType key (show dtype))
    S dPred =>
      case choose (dtypeBytes dtype > 0) of
        Right _ => Left (StUnknownDType key (show dtype))
        Left prfDType =>
          case choose (beginOffset <= endOffset) of
            Right _ => Left (StInvertedOffsets key beginOffset endOffset)
            Left prfRange =>
              let byteSize  : Nat = minus endOffset beginOffset
                  elemCount : Nat = shapeProduct shape
              in case choose (endOffset == beginOffset + byteSize) of
                   Right _ => Left (StInvertedOffsets key beginOffset endOffset)
                   Left prfSpan =>
                     case choose (byteSize == elemCount * dtypeBytes dtype) of
                       Right _ => Left (StByteSizeMismatch key byteSize (elemCount * dtypeBytes dtype))
                       Left prfSize =>
                         let absOff   : Nat = 8 + headerBytes + beginOffset
                             elemRem  : Nat = natMod beginOffset (S dPred)
                             absRem8  : Nat = natMod8 absOff
                             relRem8  : Nat = natMod8 beginOffset
                         in if elemRem /= 0
                              then Left (StSubElementUnaligned key beginOffset (S dPred))
                              else let align : ValidAlignment =
                                         if relRem8 == 0 && absRem8 == 0
                                           then ValidAligned8
                                           else ValidAlignedDType relRem8
                                   in Right (MkTensorMeta
                                               key shardFile dtype shape headerBytes
                                               beginOffset endOffset byteSize elemCount
                                               align prfDType prfRange prfSpan prfSize)

--------------------------------------------------------------------------------
-- 4. Explicit Tied-Storage Binding (HeadView + FeedbackView -> 1 Physical Slice)
--------------------------------------------------------------------------------

public export
data TiedViewRole
  = HeadView
  | FeedbackView
  | TokenLookupView

public export
Show TiedViewRole where
  show HeadView        = "HeadView (transposed [H, V] for H x E^T)"
  show FeedbackView    = "FeedbackView (untransposed [V, H] for P_bf16 x E)"
  show TokenLookupView = "TokenLookupView (row gather [V, H] for embed_tokens)"

public export
record TiedLogicalView where
  constructor MkTiedLogicalView
  role        : TiedViewRole
  logicalRows : Nat
  logicalCols : Nat
  transposed  : Bool

||| Explicitly binds ONE physical shard slice (e.g. `model.decoder.embed_tokens.weight`,
||| `BF16 [262144, 2816]`, `1,476,395,008` bytes = `1.375 GiB`) to both logical
||| contraction views (`HeadView [2816, 262144]` transposed and
||| `FeedbackView [262144, 2816]` untransposed) plus token lookup, so resident
||| byte accounting never double-counts tied storage.
public export
record TiedBinding where
  constructor MkTiedBinding
  physicalTensor        : TensorMeta
  headView              : TiedLogicalView
  feedbackView          : TiedLogicalView
  lookupView            : TiedLogicalView
  0 sameStorageHead     : So (headView.logicalRows * headView.logicalCols == physicalTensor.elemCount)
  0 sameStorageFeedback : So (feedbackView.logicalRows * feedbackView.logicalCols == physicalTensor.elemCount)

public export
mkTiedEmbeddingBinding : TensorMeta -> Either SafetensorsError TiedBinding
mkTiedEmbeddingBinding tm =
  case tm.shape of
    [vocabSize, hiddenSize] =>
      let hv = MkTiedLogicalView HeadView hiddenSize vocabSize True
          fv = MkTiedLogicalView FeedbackView vocabSize hiddenSize False
          lv = MkTiedLogicalView TokenLookupView vocabSize hiddenSize False
      in case ( choose (hv.logicalRows * hv.logicalCols == tm.elemCount)
              , choose (fv.logicalRows * fv.logicalCols == tm.elemCount) ) of
           (Left prfH, Left prfF) =>
             Right (MkTiedBinding tm hv fv lv prfH prfF)
           _ => Left (StInvalidTiedShape tm.key tm.shape)
    other => Left (StInvalidTiedShape tm.key other)

--------------------------------------------------------------------------------
-- 5. Index, Shard Header & CheckpointManifest Representation
--------------------------------------------------------------------------------

public export
record IndexMetadata where
  constructor MkIndexMetadata
  reportedParameters : Maybe Nat
  reportedTotalSize  : Maybe Nat

public export
record SafetensorsIndex where
  constructor MkSafetensorsIndex
  metadata     : IndexMetadata
  weightMap    : List (String, String)
  uniqueShards : List String

public export
record ShardHeader where
  constructor MkShardHeader
  shardFile      : String
  headerByteLen  : Nat
  dataStart      : Nat
  headerMetadata : List (String, String)
  tensors        : List TensorMeta

public export
data TensorResidency
  = ResidentWeight
  | StreamedExpertWeight
  | EncoderOnlyWeight

public export
Eq TensorResidency where
  ResidentWeight       == ResidentWeight       = True
  StreamedExpertWeight == StreamedExpertWeight = True
  EncoderOnlyWeight    == EncoderOnlyWeight    = True
  _                    == _                    = False

public export
Show TensorResidency where
  show ResidentWeight       = "resident"
  show StreamedExpertWeight = "streamed-expert"
  show EncoderOnlyWeight    = "encoder-only"

||| Classifies checkpoint keys into resident decoder weights, per-step streamed
||| routed expert weights, or encoder-only (vision + encoder scalar) tensors.
public export
classifyResidency : String -> TensorResidency
classifyResidency key =
  if isPrefixOf "model.decoder." key then
    if isInfixOf ".experts." key
      then StreamedExpertWeight
      else ResidentWeight
  else EncoderOnlyWeight

public export
data KeySelection
  = SelectAll
  | SelectDecoderOnly
  | SelectKeys (List String)

public export
record CheckpointManifest where
  constructor MkCheckpointManifest
  indexMeta              : IndexMetadata
  totalIndexKeys         : Nat
  selectedTensors        : List TensorMeta
  totalElemCount         : Nat
  totalWeightBytes       : Nat
  residentBytes          : Nat
  allExpertBytes         : Nat
  encoderOnlyBytes       : Nat
  activeExpertsPerLayer  : Nat
  totalExpertsPerLayer   : Nat
  perStepStreamedBytes   : Nat
  aligned8Count          : Nat
  alignedDTypeOnlyCount  : Nat
  tiedBindings           : List TiedBinding

public export
lookupTensor : String -> CheckpointManifest -> Maybe TensorMeta
lookupTensor target m = find (\tm => tm.key == target) m.selectedTensors

--------------------------------------------------------------------------------
-- 6. Pure Parsers for `model.safetensors.index.json` & Binary Shard Headers
--------------------------------------------------------------------------------

lookupField : String -> List (String, JsonVal) -> Maybe JsonVal
lookupField k [] = Nothing
lookupField k ((x, v) :: xs) = if k == x then Just v else lookupField k xs

expectObj : String -> JsonVal -> Either SafetensorsError (List (String, JsonVal))
expectObj _   (JObj fs) = Right fs
expectObj ctx _         = Left (StSchemaError ctx "expected JSON object")

expectStr : String -> JsonVal -> Either SafetensorsError String
expectStr _   (JStr s) = Right s
expectStr ctx _        = Left (StSchemaError ctx "expected JSON string")

expectNat : String -> JsonVal -> Either SafetensorsError Nat
expectNat ctx (JInt i) =
  if i >= 0 then Right (cast i)
            else Left (StSchemaError ctx ("expected non-negative integer, got " ++ show i))
expectNat ctx _ = Left (StSchemaError ctx "expected JSON integer")

expectNatList : String -> JsonVal -> Either SafetensorsError (List Nat)
expectNatList ctx (JArr xs) = traverse (expectNat ctx) xs
expectNatList ctx _         = Left (StSchemaError ctx "expected JSON array of integers")

parseOptionalNat : String -> String -> List (String, JsonVal) -> Either SafetensorsError (Maybe Nat)
parseOptionalNat ctx field fs =
  case lookupField field fs of
    Nothing => Right Nothing
    Just v  => map Just (expectNat (ctx ++ "." ++ field) v)

parseStringPairs : String -> List (String, JsonVal) -> Either SafetensorsError (List (String, String))
parseStringPairs ctx pairs =
  traverse (\(k, v) => map (k,) (expectStr (ctx ++ "." ++ k) v)) pairs

dedupSorted : Ord a => List a -> List a
dedupSorted xs = SortedMap.keys (SortedMap.fromList (map (\x => (x, ())) xs))

public export
parseSafetensorsIndex : String -> Either SafetensorsError SafetensorsIndex
parseSafetensorsIndex raw =
  do root <- either (Left . StJsonError "model.safetensors.index.json") Right (parseJson raw)
     fs   <- expectObj "index" root
     meta <- case lookupField "metadata" fs of
               Nothing => Right (MkIndexMetadata Nothing Nothing)
               Just mv =>
                 do mfs <- expectObj "index.metadata" mv
                    p   <- parseOptionalNat "index.metadata" "total_parameters" mfs
                    sz  <- parseOptionalNat "index.metadata" "total_size" mfs
                    Right (MkIndexMetadata p sz)
     wmV  <- maybe (Left (StSchemaError "index" "missing weight_map")) Right (lookupField "weight_map" fs)
     wmFs <- expectObj "index.weight_map" wmV
     wm   <- parseStringPairs "index.weight_map" wmFs
     let shards = dedupSorted (map snd wm)
     Right (MkSafetensorsIndex meta wm shards)

parseShardTensorEntry :
  (shardFile : String) ->
  (headerLen : Nat) ->
  (key : String) ->
  JsonVal ->
  Either SafetensorsError TensorMeta
parseShardTensorEntry shardFile headerLen key val =
  do fs     <- expectObj (shardFile ++ ":" ++ key) val
     dtVal  <- maybe (Left (StSchemaError key "missing dtype")) Right (lookupField "dtype" fs)
     dtStr  <- expectStr (key ++ ".dtype") dtVal
     shVal  <- maybe (Left (StSchemaError key "missing shape")) Right (lookupField "shape" fs)
     shape  <- expectNatList (key ++ ".shape") shVal
     offVal <- maybe (Left (StSchemaError key "missing data_offsets")) Right (lookupField "data_offsets" fs)
     offs   <- expectNatList (key ++ ".data_offsets") offVal
     case offs of
       [b, e] => mkTensorMeta key shardFile headerLen (parseDType dtStr) shape b e
       _      => Left (StSchemaError (key ++ ".data_offsets") "expected 2-element [begin, end] array")

||| Parse the UTF-8 JSON header string extracted from a safetensors shard.
public export
parseShardHeaderJson :
  (shardFile : String) ->
  (headerLen : Nat) ->
  String ->
  Either SafetensorsError ShardHeader
parseShardHeaderJson shardFile headerLen raw =
  do root <- either (Left . StJsonError shardFile) Right (parseJson raw)
     fs   <- expectObj shardFile root
     go fs [<] [<]
  where
    go :
      List (String, JsonVal) ->
      SnocList (String, String) ->
      SnocList TensorMeta ->
      Either SafetensorsError ShardHeader
    go [] metaAcc tensAcc =
      Right (MkShardHeader shardFile headerLen (8 + headerLen) (metaAcc <>> []) (tensAcc <>> []))
    go (("__metadata__", mv) :: rest) metaAcc tensAcc =
      do mfs <- expectObj (shardFile ++ ":__metadata__") mv
         ps  <- parseStringPairs (shardFile ++ ":__metadata__") mfs
         go rest (metaAcc <>< ps) tensAcc
    go ((k, v) :: rest) metaAcc tensAcc =
      do tm <- parseShardTensorEntry shardFile headerLen k v
         go rest metaAcc (tensAcc :< tm)

--------------------------------------------------------------------------------
-- 7. Pure Idris 2 IO Header Reader & Selected Manifest Loader
--------------------------------------------------------------------------------

maxHeaderBytes : Nat
maxHeaderBytes = 67108864 -- 64 MiB guard against corrupt length prefix

joinPath : String -> String -> String
joinPath dir name =
  if isSuffixOf "/" dir then dir ++ name else dir ++ "/" ++ name

||| Reads ONLY the 8-byte little-endian header length prefix and the JSON header
||| from `<modelDir>/<shardFile>`. Never reads tensor payload bytes and never
||| calls 32-bit `fileSize` on multi-gigabyte shards.
public export
readShardHeader : HasIO io => (modelDir : String) -> (shardFile : String) -> io (Either SafetensorsError ShardHeader)
readShardHeader modelDir shardFile =
  let fullPath = joinPath modelDir shardFile
  in do Right fh <- openFile fullPath Read
          | Left err => pure (Left (StFileError fullPath err))
        Just lenBuf <- newBuffer 8
          | Nothing => do closeFile fh
                          pure (Left (StFileError fullPath FileReadError))
        Right nLen <- readBufferData fh lenBuf 0 8
          | Left err => do closeFile fh
                           pure (Left (StFileError fullPath err))
        if nLen /= 8
          then do closeFile fh
                  pure (Left (StShortRead fullPath (cast (max 0 nLen)) 8))
          else do b0 <- getBits8 lenBuf 0
                  b1 <- getBits8 lenBuf 1
                  b2 <- getBits8 lenBuf 2
                  b3 <- getBits8 lenBuf 3
                  b4 <- getBits8 lenBuf 4
                  b5 <- getBits8 lenBuf 5
                  b6 <- getBits8 lenBuf 6
                  b7 <- getBits8 lenBuf 7
                  let hdrLen = decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7
                  if hdrLen == 0 || hdrLen > maxHeaderBytes
                    then do closeFile fh
                            pure (Left (StHeaderTooLarge fullPath hdrLen))
                    else do let hdrInt : Int = cast hdrLen
                            Just hdrBuf <- newBuffer hdrInt
                              | Nothing => do closeFile fh
                                              pure (Left (StFileError fullPath FileReadError))
                            Right nHdr <- readBufferData fh hdrBuf 0 hdrInt
                              | Left err => do closeFile fh
                                               pure (Left (StFileError fullPath err))
                            closeFile fh
                            if nHdr /= hdrInt
                              then pure (Left (StShortRead fullPath (cast (max 0 nHdr)) hdrLen))
                              else do hdrStr <- getString hdrBuf 0 hdrInt
                                      pure (parseShardHeaderJson shardFile hdrLen hdrStr)

filterSelectedMap : KeySelection -> List (String, String) -> List (String, String)
filterSelectedMap SelectAll wm = wm
filterSelectedMap SelectDecoderOnly wm =
  filter (\(k, _) => isPrefixOf "model.decoder." k) wm
filterSelectedMap (SelectKeys wanted) wm =
  let wantSet : SortedMap String () = SortedMap.fromList (map (\k => (k, ())) wanted)
  in filter (\(k, _) => isJust (SortedMap.lookup k wantSet)) wm

groupByShard : List (String, String) -> List (String, List String)
groupByShard pairs =
  let m : SortedMap String (List String) =
        foldl (\acc, (k, sh) => SortedMap.insertWith (++) sh [k] acc) SortedMap.empty pairs
  in SortedMap.toList m

readGroupedShards :
  HasIO io =>
  (modelDir : String) ->
  List (String, List String) ->
  SnocList TensorMeta ->
  io (Either SafetensorsError (List TensorMeta))
readGroupedShards _ [] acc = pure (Right (acc <>> []))
readGroupedShards modelDir ((shardFile, keys) :: rest) acc =
  do Right hdr <- readShardHeader modelDir shardFile
       | Left err => pure (Left err)
     let byKey : SortedMap String TensorMeta =
           SortedMap.fromList (map (\tm => (tm.key, tm)) hdr.tensors)
     case collectKeys shardFile byKey keys [<] of
       Left err  => pure (Left err)
       Right tms => readGroupedShards modelDir rest (acc <>< tms)
  where
    collectKeys :
      String ->
      SortedMap String TensorMeta ->
      List String ->
      SnocList TensorMeta ->
      Either SafetensorsError (List TensorMeta)
    collectKeys _ _ [] out = Right (out <>> [])
    collectKeys sh m (k :: ks) out =
      case SortedMap.lookup k m of
        Nothing => Left (StMissingTensorKey k sh)
        Just tm => collectKeys sh m ks (out :< tm)

buildManifest :
  SafetensorsIndex ->
  (totalExpertsPerLayer : Nat) ->
  (activeExpertsPerLayer : Nat) ->
  List TensorMeta ->
  Either SafetensorsError CheckpointManifest
buildManifest idx totalExperts activeExperts tensors =
  let totElems  = foldl (\s, tm => s + tm.elemCount) 0 tensors
      totBytes  = foldl (\s, tm => s + tm.byteSize) 0 tensors
      resBytes  = foldl (\s, tm => if classifyResidency tm.key == ResidentWeight then s + tm.byteSize else s) 0 tensors
      expBytes  = foldl (\s, tm => if classifyResidency tm.key == StreamedExpertWeight then s + tm.byteSize else s) 0 tensors
      encBytes  = foldl (\s, tm => if classifyResidency tm.key == EncoderOnlyWeight then s + tm.byteSize else s) 0 tensors
      al8Count  = foldl (\s, tm => if is8ByteAligned tm then S s else s) 0 tensors
      alDtCount = minus (length tensors) al8Count
      clampedAct = min activeExperts totalExperts
      streamed  = natDiv (expBytes * clampedAct) totalExperts
      mEmbed    = find (\tm => tm.key == "model.decoder.embed_tokens.weight") tensors
  in do bindings <- case mEmbed of
                      Nothing => Right []
                      Just em => map (\b => [b]) (mkTiedEmbeddingBinding em)
        Right (MkCheckpointManifest
                 idx.metadata
                 (length idx.weightMap)
                 tensors
                 totElems
                 totBytes
                 resBytes
                 expBytes
                 encBytes
                 clampedAct
                 totalExperts
                 streamed
                 al8Count
                 alDtCount
                 bindings)

-- Reads small metadata JSON files (such as `model.safetensors.index.json`,
-- ~100 KiB) in a single total `Buffer` read, avoiding `readFile`'s `forever`
-- loop. Never used for multi-gigabyte `.safetensors` shards.
readSmallTextFile : HasIO io => (path : String) -> io (Either SafetensorsError String)
readSmallTextFile path =
  do Right buf <- createBufferFromFile path
       | Left err => pure (Left (StFileError path err))
     sz <- rawSize buf
     if sz < 0
       then pure (Left (StFileError path FileReadError))
       else do txt <- getString buf 0 sz
               pure (Right txt)

||| Loads `model.safetensors.index.json` and only the tiny safetensors headers
||| of shards needed for `selection`, returning a boundary-verified
||| `CheckpointManifest` without ever reading checkpoint tensor payloads.
public export
loadSelectedManifest :
  HasIO io =>
  (modelDir : String) ->
  KeySelection ->
  (totalExpertsPerLayer : Nat) ->
  (activeExpertsPerLayer : Nat) ->
  io (Either SafetensorsError CheckpointManifest)
loadSelectedManifest modelDir selection totalExperts activeExperts =
  let indexPath = joinPath modelDir "model.safetensors.index.json"
  in do Right rawIdx <- readSmallTextFile indexPath
          | Left err => pure (Left err)
        case parseSafetensorsIndex rawIdx of
          Left err  => pure (Left err)
          Right idx =>
            let wantedPairs = filterSelectedMap selection idx.weightMap
                grouped     = groupByShard wantedPairs
            in do Right tensors <- readGroupedShards modelDir grouped [<]
                    | Left err => pure (Left err)
                  pure (buildManifest idx totalExperts activeExperts tensors)
