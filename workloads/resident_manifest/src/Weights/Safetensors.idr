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

readU64LE : Buffer -> IO Nat
readU64LE buf =
  cast <$> foldlM (\acc, i => (\x => acc * 256 + cast x) <$> getBits8 buf i) (the Integer 0) [7, 6, 5, 4, 3, 2, 1, 0]

public export
data JsonVal
  = JNull | JBool Bool | JInt Integer | JFloat String | JStr String
  | JArr (List JsonVal) | JObj (List (String, JsonVal))

data Tok = TLBrace | TRBrace | TLBrack | TRBrack | TColon | TComma | TStr String | TVal JsonVal

data Lex = Top | Str (SnocList Char) | Esc (SnocList Char)
         | Uni (SnocList Char) Nat Int | Num (SnocList Char) | Id (SnocList Char)

parseNum : List Char -> Either String JsonVal
parseNum cs =
  let (neg, ds0) = case cs of ('-' :: r) => (True, r); r => (False, r)
      (whole, rest) = span isDigit ds0
      bad = Left ("JSON invalid number: " ++ pack cs)
      expOk : List Char -> Bool
      expOk (e :: ds) = let ds' = case ds of ('+' :: r) => r; ('-' :: r) => r; r => ds
                        in (e == 'e' || e == 'E') && not (null ds') && all isDigit ds'
      expOk [] = False
  in case whole of
       [] => bad
       '0' :: _ :: _ => bad
       _ => case rest of
              [] => let n = foldl (\a, c => a * 10 + cast (ord c - 48)) (the Integer 0) whole
                    in Right (JInt (if neg then negate n else n))
              '.' :: ds => let (f, ex) = span isDigit ds
                           in if not (null f) && (null ex || expOk ex)
                                then Right (JFloat (pack cs)) else bad
              _ => if expOk rest then Right (JFloat (pack cs)) else bad

finishBuf : Lex -> Either String Tok
finishBuf (Num b) = TVal <$> parseNum (b <>> [])
finishBuf (Id b) = case pack (b <>> []) of
  "true"  => Right (TVal (JBool True))
  "false" => Right (TVal (JBool False))
  "null"  => Right (TVal JNull)
  s       => Left ("JSON invalid literal: " ++ s)
finishBuf _ = Left "JSON unterminated token"

topChar : Char -> SnocList Tok -> Either String (Lex, SnocList Tok)
topChar c acc =
  if c == ' ' || c == '\n' || c == '\r' || c == '\t' then Right (Top, acc)
  else case c of
    '{' => Right (Top, acc :< TLBrace)
    '}' => Right (Top, acc :< TRBrace)
    '[' => Right (Top, acc :< TLBrack)
    ']' => Right (Top, acc :< TRBrack)
    ':' => Right (Top, acc :< TColon)
    ',' => Right (Top, acc :< TComma)
    '"' => Right (Str [<], acc)
    '-' => Right (Num ([<] :< '-'), acc)
    _   => if isDigit c then Right (Num ([<] :< c), acc)
           else if isAlpha c then Right (Id ([<] :< c), acc)
           else Left ("JSON unexpected character: " ++ show c)

lexGo : Lex -> SnocList Tok -> List Char -> Either String (List Tok)
lexGo Top acc [] = Right (acc <>> [])
lexGo (Num b) acc [] = (\t => (acc :< t) <>> []) <$> finishBuf (Num b)
lexGo (Id b) acc [] = (\t => (acc :< t) <>> []) <$> finishBuf (Id b)
lexGo _ _ [] = Left "JSON unterminated string literal"
lexGo Top acc (c :: cs) = topChar c acc >>= \(m, out) => lexGo m out cs
lexGo (Str b) acc ('"' :: cs) = lexGo Top (acc :< TStr (pack (b <>> []))) cs
lexGo (Str b) acc ('\\' :: cs) = lexGo (Esc b) acc cs
lexGo (Str b) acc (c :: cs) =
  if ord c < 32 then Left ("JSON unexpected character: " ++ show c) else lexGo (Str (b :< c)) acc cs
lexGo (Esc b) acc (c :: cs) = case c of
  '"'  => lexGo (Str (b :< '"')) acc cs
  '\\' => lexGo (Str (b :< '\\')) acc cs
  '/'  => lexGo (Str (b :< '/')) acc cs
  'b'  => lexGo (Str (b :< '\b')) acc cs
  'f'  => lexGo (Str (b :< '\f')) acc cs
  'n'  => lexGo (Str (b :< '\n')) acc cs
  'r'  => lexGo (Str (b :< '\r')) acc cs
  't'  => lexGo (Str (b :< '\t')) acc cs
  'u'  => lexGo (Uni b 3 0) acc cs
  _    => Left ("JSON invalid escape: \\" ++ singleton c)
lexGo (Uni b k code) acc (c :: cs) =
  if not (isHexDigit c) then Left ("JSON invalid escape: " ++ singleton c)
  else let h = if c <= '9' then ord c - 48 else if c <= 'F' then ord c - 55 else ord c - 87
           n = code * 16 + h
       in case k of
            S j => lexGo (Uni b j n) acc cs
            Z   => if n >= 55296 && n <= 57343 then Left ("JSON lone surrogate: " ++ singleton c)
                   else lexGo (Str (b :< chr n)) acc cs
lexGo (Num b) acc (c :: cs) =
  if isDigit c || elem c ['.', 'e', 'E', '+', '-'] then lexGo (Num (b :< c)) acc cs
  else do t <- finishBuf (Num b); (m, out) <- topChar c (acc :< t); lexGo m out cs
lexGo (Id b) acc (c :: cs) =
  if isAlpha c then lexGo (Id (b :< c)) acc cs
  else do t <- finishBuf (Id b); (m, out) <- topChar c (acc :< t); lexGo m out cs

data Frame = InArr (SnocList JsonVal) | InObj (SnocList (String, JsonVal)) String

mutual
  expectVal : List Frame -> List Tok -> Either String JsonVal
  expectVal stk (TVal v :: ts) = afterVal stk v ts
  expectVal stk (TStr s :: ts) = afterVal stk (JStr s) ts
  expectVal stk (TLBrack :: TRBrack :: ts) = afterVal stk (JArr []) ts
  expectVal stk (TLBrack :: ts) = expectVal (InArr [<] :: stk) ts
  expectVal stk (TLBrace :: TRBrace :: ts) = afterVal stk (JObj []) ts
  expectVal stk (TLBrace :: TStr k :: TColon :: ts) = expectVal (InObj [<] k :: stk) ts
  expectVal _ [] = Left "JSON unexpected end of input"
  expectVal _ (_ :: _) = Left "JSON unexpected token"

  afterVal : List Frame -> JsonVal -> List Tok -> Either String JsonVal
  afterVal [] v [] = Right v
  afterVal [] _ (_ :: _) = Left "JSON trailing tokens after root value"
  afterVal (InArr a :: stk) v (TComma :: ts) = expectVal (InArr (a :< v) :: stk) ts
  afterVal (InArr a :: stk) v (TRBrack :: ts) = afterVal stk (JArr ((a :< v) <>> [])) ts
  afterVal (InObj a k :: stk) v (TComma :: TStr nk :: TColon :: ts) = expectVal (InObj (a :< (k, v)) nk :: stk) ts
  afterVal (InObj a k :: stk) v (TRBrace :: ts) = afterVal stk (JObj ((a :< (k, v)) <>> [])) ts
  afterVal (_ :: _) _ [] = Left "JSON unexpected end of input"
  afterVal (_ :: _) _ (_ :: _) = Left "JSON unexpected token"

public export
data SafetensorsError
  = StFileError String FileError
  | StShortRead String Nat Nat
  | StInvalidHeaderSize String Nat
  | StJsonError String String
  | StSchemaError String String
  | StUnknownDType String String
  | StByteSizeMismatch String Nat Nat

public export
Show SafetensorsError where
  show (StFileError path err) = "Safetensors I/O error (" ++ path ++ "): " ++ show err
  show (StShortRead path got want) = "Safetensors short read (" ++ path ++ "): got " ++ show got ++ " bytes, expected " ++ show want
  show (StInvalidHeaderSize path n) = "Safetensors invalid header size (" ++ path ++ "): " ++ show n ++ " bytes"
  show (StJsonError ctx err) = "Safetensors JSON error (" ++ ctx ++ "): " ++ err
  show (StSchemaError ctx msg) = "Safetensors schema error (" ++ ctx ++ "): " ++ msg
  show (StUnknownDType k dt) = "Safetensors unsupported dtype for " ++ k ++ ": " ++ dt
  show (StByteSizeMismatch k actual expected) = "Tensor " ++ k ++ " ends at " ++ show actual ++ ", expected " ++ show expected

public export
data StDType = BF16 | F16 | F32 | F64 | I64 | I32 | U8

public export
dtypeInfo : StDType -> (String, Nat)
dtypeInfo BF16 = ("BF16", 2)
dtypeInfo F16  = ("F16",  2)
dtypeInfo F32  = ("F32",  4)
dtypeInfo F64  = ("F64",  8)
dtypeInfo I64  = ("I64",  8)
dtypeInfo I32  = ("I32",  4)
dtypeInfo U8   = ("U8",   1)

public export
Eq StDType where
  a == b = fst (dtypeInfo a) == fst (dtypeInfo b)

public export
dtypeBytes : StDType -> Nat
dtypeBytes = snd . dtypeInfo

parseDType : String -> String -> Either SafetensorsError StDType
parseDType k s =
  maybe (Left (StUnknownDType k s)) Right $
    find ((== s) . fst . dtypeInfo) [BF16, F16, F32, F64, I64, I32, U8]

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
  either (Left . StJsonError name) (expectObj name) (lexGo Top [<] (unpack raw) >>= expectVal [])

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
       len <- readU64LE buf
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
