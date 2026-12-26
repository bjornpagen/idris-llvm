-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Metadata for sharded checkpoints. Offsets are relative to the data region.
||| The reader requests the length prefix and JSON header from each shard.
module Weights.Safetensors

import Data.Buffer
import Data.List
import Data.Nat
import Data.So
import Data.SortedMap
import Data.String
import System.File.Buffer
import System.File.Handle

%default total

||| Little-endian uint64 decoder over 8 raw header-length bytes.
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
  | ModeNum (SnocList Char)
  | ModeIdent (SnocList Char)

-- Only exact integer tokens can become dimensions and offsets. Configuration
-- also contains decimal values which are consumed without rounding to Double.
parseNumChars : List Char -> Either JsonError JsonTok
parseNumChars cs =
  let (sign, xs) = case cs of
        '-' :: ds => (the Integer (-1), ds)
        _ => (1, cs)
      (whole, rest) = span isAsciiDigit xs
      invalid = Left (JsonBadNumber (pack cs))
      decimal = Right (TokFloat (pack cs))
  in case whole of
       [] => invalid
       '0' :: _ :: _ => invalid
       _ => case rest of
              [] => Right (TokInt (sign * foldl (\n, d => n * 10 + digitVal d) 0 whole))
              '.' :: ds => let (frac, exp) = span isAsciiDigit ds
                           in if not (null frac) && (null exp || exponent exp)
                                then decimal else invalid
              _ => if exponent rest then decimal else invalid
  where
    exponent : List Char -> Bool
    exponent (e :: ds) =
      let digits = case ds of
            '+' :: xs => xs
            '-' :: xs => xs
            _ => ds
      in (e == 'e' || e == 'E') && not (null digits) && all isAsciiDigit digits
    exponent [] = False

parseIdentChars : List Char -> Either JsonError JsonTok
parseIdentChars cs =
  case pack cs of
    "true"  => Right (TokBool True)
    "false" => Right (TokBool False)
    "null"  => Right TokNull
    other   => Left (JsonBadLiteral other)

stepTopChar : Char -> SnocList JsonTok -> Either JsonError (LexMode, SnocList JsonTok)
stepTopChar c acc =
  if isJsonSpace c then Right (ModeTop, acc)
  else case c of
    '{' => Right (ModeTop, acc :< TokLBrace)
    '}' => Right (ModeTop, acc :< TokRBrace)
    '[' => Right (ModeTop, acc :< TokLBracket)
    ']' => Right (ModeTop, acc :< TokRBracket)
    ':' => Right (ModeTop, acc :< TokColon)
    ',' => Right (ModeTop, acc :< TokComma)
    '"' => Right (ModeStr [<], acc)
    '-' => Right (ModeNum ([<] :< '-'), acc)
    _   =>
      if isAsciiDigit c then Right (ModeNum ([<] :< c), acc)
      else if isAlpha c then Right (ModeIdent ([<] :< c), acc)
      else Left (JsonUnexpectedChar c)

lexGo : LexMode -> SnocList JsonTok -> List Char -> Either JsonError (List JsonTok)
lexGo ModeTop acc [] = Right (acc <>> [])
lexGo (ModeStr _) _ [] = Left JsonUnterminatedString
lexGo (ModeStrEsc _) _ [] = Left JsonUnterminatedString
lexGo (ModeStrUnicode _ _ _) _ [] = Left JsonUnterminatedString
lexGo (ModeNum buf) acc [] =
  do tok <- parseNumChars (buf <>> [])
     Right ((acc :< tok) <>> [])
lexGo (ModeIdent buf) acc [] =
  do tok <- parseIdentChars (buf <>> [])
     Right ((acc :< tok) <>> [])
lexGo ModeTop acc (c :: cs) =
  do (next, out) <- stepTopChar c acc
     lexGo next out cs
lexGo (ModeStr buf) acc (c :: cs) =
  case c of
    '"'  => lexGo ModeTop (acc :< TokStr (pack (buf <>> []))) cs
    '\\' => lexGo (ModeStrEsc buf) acc cs
    _    => if ord c < 32 then Left (JsonUnexpectedChar c)
                           else lexGo (ModeStr (buf :< c)) acc cs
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
              U1 => if nextCode >= 55296 && nextCode <= 57343
                      then Left (JsonBadEscape c)
                      else lexGo (ModeStr (buf :< chr nextCode)) acc cs
lexGo (ModeNum buf) acc (c :: cs) =
  if isAsciiDigit c || c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-'
    then lexGo (ModeNum (buf :< c)) acc cs
    else do tok <- parseNumChars (buf <>> [])
            (next, out) <- stepTopChar c (acc :< tok)
            lexGo next out cs
lexGo (ModeIdent buf) acc (c :: cs) =
  if isAlpha c
    then lexGo (ModeIdent (buf :< c)) acc cs
    else do tok <- parseIdentChars (buf <>> [])
            (next, out) <- stepTopChar c (acc :< tok)
            lexGo next out cs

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
data SafetensorsError
  = StFileError String FileError
  | StShortRead String Nat Nat
  | StInvalidHeaderSize String Nat
  | StJsonError String JsonError
  | StSchemaError String String
  | StUnknownDType String String
  | StByteSizeMismatch String Nat Nat

public export
Show SafetensorsError where
  show (StFileError path err) =
    "Safetensors I/O error (" ++ path ++ "): " ++ show err
  show (StShortRead path got want) =
    "Safetensors short read (" ++ path ++ "): got " ++ show got ++ " bytes, expected " ++ show want
  show (StInvalidHeaderSize path n) =
    "Safetensors invalid header size (" ++ path ++ "): " ++ show n ++ " bytes"
  show (StJsonError ctx err) =
    "Safetensors JSON error (" ++ ctx ++ "): " ++ show err
  show (StSchemaError ctx msg) =
    "Safetensors schema error (" ++ ctx ++ "): " ++ msg
  show (StUnknownDType k dt) =
    "Safetensors unsupported dtype for " ++ k ++ ": " ++ dt
  show (StByteSizeMismatch k actual expected) =
    "Tensor " ++ k ++ " ends at " ++ show actual ++ ", expected " ++ show expected

public export
data StDType = BF16 | F16 | F32 | F64 | I64 | I32 | U8

public export
Eq StDType where
  BF16             == BF16             = True
  F16              == F16              = True
  F32              == F32              = True
  F64              == F64              = True
  I64              == I64              = True
  I32              == I32              = True
  U8               == U8               = True
  _                == _                = False

public export
dtypeBytes : StDType -> Nat
dtypeBytes BF16             = 2
dtypeBytes F16              = 2
dtypeBytes F32              = 4
dtypeBytes F64              = 8
dtypeBytes I64              = 8
dtypeBytes I32              = 4
dtypeBytes U8               = 1

parseDType : String -> String -> Either SafetensorsError StDType
parseDType _ "BF16" = Right BF16
parseDType _ "F16"  = Right F16
parseDType _ "F32"  = Right F32
parseDType _ "F64"  = Right F64
parseDType _ "I64"  = Right I64
parseDType _ "I32"  = Right I32
parseDType _ "U8"   = Right U8
parseDType k other  = Left (StUnknownDType k other)

public export
record TensorMeta where
  constructor MkTensorMeta
  key         : String
  shardFile   : String
  dtype       : StDType
  shape       : List Nat
  beginOffset : Nat
  endOffset   : Nat
  0 validSpan : So (endOffset == beginOffset + product shape * dtypeBytes dtype)

export
byteSize : TensorMeta -> Nat
byteSize tm = minus tm.endOffset tm.beginOffset

indexedObject : String -> JsonVal ->
                Either SafetensorsError (List (String, JsonVal), Nat, SortedMap String JsonVal)
indexedObject ctx (JObj fs) =
  let entries = SortedMap.fromList fs
      n = length fs
  in if length (SortedMap.keys entries) == n then Right (fs, n, entries)
       else Left (StSchemaError ctx "duplicate key")
indexedObject ctx _ = Left (StSchemaError ctx "expected JSON object")

export
expectObj : String -> JsonVal -> Either SafetensorsError (List (String, JsonVal))
expectObj ctx = map fst . indexedObject ctx

expectStr : String -> JsonVal -> Either SafetensorsError String
expectStr _   (JStr s) = Right s
expectStr ctx _        = Left (StSchemaError ctx "expected JSON string")

export
expectNat : String -> JsonVal -> Either SafetensorsError Nat
expectNat ctx (JInt i) =
  if i >= 0 then Right (cast i)
            else Left (StSchemaError ctx ("expected non-negative integer, got " ++ show i))
expectNat ctx _ = Left (StSchemaError ctx "expected JSON integer")

expectNatList : String -> JsonVal -> Either SafetensorsError (List Nat)
expectNatList ctx (JArr xs) = traverse (expectNat ctx) xs
expectNatList ctx _         = Left (StSchemaError ctx "expected JSON array of integers")

export
field : String -> List (String, JsonVal) -> Either SafetensorsError JsonVal
field k fs = maybe (Left (StSchemaError k "missing field")) Right (List.lookup k fs)

tensor : String -> (String, JsonVal) -> Either SafetensorsError TensorMeta
tensor shard (k, v) = do
  fs <- expectObj k v
  dt <- field "dtype" fs >>= expectStr k >>= parseDType k
  shape <- field "shape" fs >>= expectNatList k
  [b, e] <- field "data_offsets" fs >>= expectNatList k
    | _ => Left (StSchemaError k "expected a pair of offsets")
  case choose (e == b + product shape * dtypeBytes dt) of
    Left ok => Right (MkTensorMeta k shard dt shape b e ok)
    Right _ => Left (StByteSizeMismatch k e (b + product shape * dtypeBytes dt))

-- Contiguous half-open ranges, including tensors with zero elements.
checkRanges : Nat -> List TensorMeta -> Either SafetensorsError ()
checkRanges _ [] = Right ()
checkRanges off (tm :: rest) =
  if off == tm.beginOffset then checkRanges tm.endOffset rest
    else Left (StSchemaError tm.key ("expected start offset " ++ show off))

parseObject : String -> String -> Either SafetensorsError (List (String, JsonVal))
parseObject name raw =
  let json = lexGo ModeTop [<] (unpack raw) >>= expectVal []
  in either (Left . StJsonError name) (expectObj name) json

header : String -> String -> Either SafetensorsError (List TensorMeta)
header shard raw = do
  fs <- parseObject shard raw
  ts <- traverse (tensor shard) (filter ((/= "__metadata__") . fst) fs)
  checkRanges 0 (sortBy (\a, b => compare (a.beginOffset, a.endOffset) (b.beginOffset, b.endOffset)) ts)
  Right ts

maxHeaderBytes : Nat
maxHeaderBytes = 67108864 -- 64 MiB guard against corrupt length prefix

joinPath : String -> String -> String
joinPath dir name =
  if isSuffixOf "/" dir then dir ++ name else dir ++ "/" ++ name

readExact : String -> File -> Int -> IO (Either SafetensorsError Buffer)
readExact path fh count = do
  Just buf <- newBuffer count
    | Nothing => pure (Left (StFileError path FileReadError))
  Right got <- readBufferData fh buf 0 count
    | Left err => pure (Left (StFileError path err))
  if got == count then pure (Right buf)
    else pure (Left (StShortRead path (cast (max 0 got)) (cast count)))

-- The size prefix is little-endian regardless of the host's byte order.
readShardHeader : String -> String -> IO (Either SafetensorsError (List TensorMeta))
readShardHeader dir shard =
  let path = joinPath dir shard
  in withFile path Read (pure . StFileError path) $ \fh => do
       Right buf <- readExact path fh 8
         | Left err => pure (Left err)
       len <- decodeU64LE <$> getBits8 buf 0 <*> getBits8 buf 1
                          <*> getBits8 buf 2 <*> getBits8 buf 3
                          <*> getBits8 buf 4 <*> getBits8 buf 5
                          <*> getBits8 buf 6 <*> getBits8 buf 7
       if len == 0 || len > maxHeaderBytes
         then pure (Left (StInvalidHeaderSize path len))
         else do
           Right hdr <- readExact path fh (cast len)
             | Left err => pure (Left err)
           header shard <$> getString hdr 0 (cast len)

export
readObject : String -> String -> IO (Either SafetensorsError (List (String, JsonVal)))
readObject dir name = do
  let path = joinPath dir name
  Right buf <- createBufferFromFile path
    | Left err => pure (Left (StFileError path err))
  sz <- rawSize buf
  if sz < 0 then pure (Left (StFileError path FileReadError))
            else parseObject name <$> getString buf 0 sz

public export
record Manifest where
  constructor MkManifest
  shardCount : Nat
  tensors : List TensorMeta
  totalBytes : Nat

loadShards : String -> List String -> SnocList TensorMeta -> IO (Either SafetensorsError (List TensorMeta))
loadShards _ [] acc = pure (Right (acc <>> []))
loadShards dir (shard :: rest) acc = do
  Right ts <- readShardHeader dir shard
    | Left err => pure (Left err)
  loadShards dir rest (acc <>< ts)

export
loadManifest : String -> IO (Either SafetensorsError Manifest)
loadManifest dir = do
  Right idx <- readObject dir "model.safetensors.index.json"
    | Left err => pure (Left err)
  Right (n, weights, shards) <- pure $ do
    (fields, count, weights) <- field "weight_map" idx >>= indexedObject "weight_map"
    files <- foldlM (\m, (k, v) => (\sh => SortedMap.insert sh () m) <$> expectStr k v)
                    SortedMap.empty fields
    Right (count, weights, SortedMap.keys files)
    | Left err => pure (Left err)
  Right ts <- loadShards dir shards [<]
    | Left err => pure (Left err)
  pure $ do
    Just bytes <- pure (account weights n ts 0)
      | Nothing => Left (StSchemaError "weight_map" "tensor keys or shards disagree with headers")
    for_ (List.lookup "metadata" idx) $ \meta => do
      fs <- expectObj "metadata" meta
      for_ (List.lookup "total_size" fs) $ \size => do
        reported <- expectNat "total_size" size
        unless (bytes == reported) $
          Left (StSchemaError "total_size" ("headers account for " ++ show bytes ++ " bytes"))
    Right (MkManifest (length shards) ts bytes)
  where
    -- Each shard is read once and has unique keys. Matching every pair and
    -- exhausting the declared count therefore covers the entire weight map.
    account : SortedMap String JsonVal -> Nat -> List TensorMeta -> Nat -> Maybe Nat
    account _ Z [] bytes = Just bytes
    account entries (S n) (tm :: rest) bytes = do
      JStr shard <- SortedMap.lookup tm.key entries
        | _ => Nothing
      guard (shard == tm.shardFile)
      account entries n rest (bytes + byteSize tm)
    account _ _ _ _ = Nothing
