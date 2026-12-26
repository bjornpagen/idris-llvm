-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris `.safetensors` reader with bit-exact IEEE-754 binary32 decoding.
|||
||| Format:
||| - Bytes `[0, 8)`: little-endian `u64` JSON header byte length `hdrLen`.
||| - Bytes `[8, 8 + hdrLen)`: UTF-8 JSON object mapping tensor names to
|||   `{"dtype": "...", "shape": [...], "data_offsets": [start, end]}` (with
|||   optional `"__metadata__"` object skipped from the tensor directory).
||| - Bytes `[8 + hdrLen, len)`: tightly packed little-endian tensor payloads.
module ML.Safetensors

import Array
import Data.Bits
import Data.Fin.Properties
import Data.List
import Data.Nat
import Data.Nat.Order.Properties
import Data.SortedMap as SM
import Data.String
import Language.JSON
import Linear.Bytes
import Linear.Notation
import System.File

%default total

------------------------------------------------------------------------------
-- Metadata and file handles
------------------------------------------------------------------------------

||| Directory entry for a single tensor inside a `.safetensors` archive.
public export
record TensorMeta where
  constructor MkTensorMeta
  name      : String
  dtype     : String
  shape     : List Nat
  byteStart : Nat
  byteEnd   : Nat

public export
Show TensorMeta where
  show m = m.name ++ " : " ++ m.dtype ++ " " ++ show m.shape ++
           " [" ++ show m.byteStart ++ ", " ++ show m.byteEnd ++ ")"

||| Only the parser pairs the directory in header order with its name index.
||| Both refer to the same entries and the same immutable payload.
export
data SafetensorsFile = MkSafetensorsFile SourceBytes Nat (List TensorMeta) (SM.SortedMap String TensorMeta)

namespace SafetensorsFile
  export source : SafetensorsFile -> SourceBytes
  source (MkSafetensorsFile sb _ _ _) = sb
  export (.source) : SafetensorsFile -> SourceBytes
  (.source) = source

  export dataBase : SafetensorsFile -> Nat
  dataBase (MkSafetensorsFile _ base _ _) = base
  export (.dataBase) : SafetensorsFile -> Nat
  (.dataBase) = dataBase

  export tensors : SafetensorsFile -> List TensorMeta
  tensors (MkSafetensorsFile _ _ entries _) = entries
  export (.tensors) : SafetensorsFile -> List TensorMeta
  (.tensors) = tensors

||| Decoded FP32 tensor widened losslessly to IEEE-754 `Double`s.
public export
record F32Tensor where
  constructor MkF32Tensor
  shape  : List Nat
  len    : Nat
  values : Vector len Double

||| Total element count of a shape (`1` for scalar `[]`).
public export
shapeElements : List Nat -> Nat
shapeElements = foldl (*) 1

||| Look up a tensor directory entry by exact name.
export
findTensor : SafetensorsFile -> String -> Maybe TensorMeta
findTensor (MkSafetensorsFile _ _ _ byName) target = SM.lookup target byName

||| Number of tensors recorded in the header (excluding `__metadata__`).
export
tensorCount : SafetensorsFile -> Nat
tensorCount st = length st.tensors

||| All tensor names in header order.
export
tensorNames : SafetensorsFile -> List String
tensorNames st = map (.name) st.tensors

||| Total FP32 parameter count across all `"F32"` tensors in the file.
export
totalF32Params : SafetensorsFile -> Nat
totalF32Params st = foldl step 0 st.tensors
  where
    step : Nat -> TensorMeta -> Nat
    step acc m = if m.dtype == "F32" then acc + shapeElements m.shape else acc

------------------------------------------------------------------------------
-- Bit-exact IEEE-754 binary32 -> Double decoding
------------------------------------------------------------------------------

-- Precomputed table of exact powers of two for binary32 exponent decoding:
--   slot 0          = 2^(-149)  (subnormal scale)
--   slot e (1..254) = 2^(e - 150)
-- Every entry is generated from 1.0 by exact multiplication by 2.0 or 0.5,
-- so only the IEEE-754 binary64 exponent changes (0 ULP error everywhere).
pow2ScaleTable : Vector 255 Double
pow2ScaleTable = unrestricted $ withArray [<255] 1.0 $ \arr =>
  let arr1 = fillUp arr 151 104 Refl 2.0
      arr2 = fillDown arr1 149 (lteAddRight {m = 105} 150) 0.5
      sub # arr3 = LArray.read1 arr2 (natToFinLT 1 {prf = LTESucc (LTESucc LTEZero)})
      arr4 = LArray.write1 arr3 (natToFinLT 0 {prf = LTESucc LTEZero}) sub
  in freeze arr4
  where
    fillUp : (1 _ : LArray [<255] Double) -> (idx, left : Nat) ->
             (0 _ : idx + left = 255) -> Double -> LArray [<255] Double
    fillUp arr _ Z _ _ = arr
    fillUp arr idx (S left) fits val =
      let 0 next = trans (plusSuccRightSucc idx left) fits
          0 lt255 : LT idx 255 = replace {p = LTE (S idx)} next (lteAddRight (S idx))
          arr' = LArray.write1 arr (natToFinLT idx {prf = lt255}) val
      in fillUp arr' (S idx) left next (val * 2.0)

    fillDown : (1 _ : LArray [<255] Double) -> (idx : Nat) ->
               (0 _ : LT idx 255) -> Double -> LArray [<255] Double
    fillDown arr Z _ _ = arr
    fillDown arr (S k) ok val =
      let arr' = LArray.write1 arr (natToFinLT (S k) {prf = ok}) val
      in fillDown arr' k (lteSuccLeft ok) (val * 0.5)

pow2Scale : Bits32 -> Double
pow2Scale e = case checkIndex 255 (cast e) of
  Just fi => index1 pow2ScaleTable fi
  Nothing => 1.0

||| Decode a 32-bit IEEE-754 binary32 bit pattern into an exact `Double`.
||| Handles `+0.0`, `-0.0`, all subnormals (`2^-149 .. (2^23-1)*2^-149`),
||| all normal numbers, `+Inf`, `-Inf`, and `NaN` with zero ULP error.
export
decodeF32Bits : Bits32 -> Double
decodeF32Bits bits =
  let neg  = prim__shr_Bits32 bits 31 /= 0
      expB = prim__and_Bits32 (prim__shr_Bits32 bits 23) 0xFF
      frac = prim__and_Bits32 bits 0x7FFFFF
  in if expB == 0xFF
       then if frac == 0
              then if neg then -1.0 / 0.0 else 1.0 / 0.0
              else 0.0 / 0.0
       else if expB == 0
              then if frac == 0
                     then if neg then negate 0.0 else 0.0
                     else let mag = cast {to = Double} (the Int (cast frac)) * pow2Scale 0
                          in if neg then negate mag else mag
              else let sig = prim__or_Bits32 0x800000 frac
                       mag = cast {to = Double} (the Int (cast sig)) * pow2Scale expB
                   in if neg then negate mag else mag

||| Decode four little-endian bytes as an IEEE-754 `f32` widened to `Double`.
export
decodeF32Bytes : Bits8 -> Bits8 -> Bits8 -> Bits8 -> Double
decodeF32Bytes b0 b1 b2 b3 =
  let w0 : Bits32 = cast b0
      w1 : Bits32 = prim__shl_Bits32 (cast b1) 8
      w2 : Bits32 = prim__shl_Bits32 (cast b2) 16
      w3 : Bits32 = prim__shl_Bits32 (cast b3) 24
  in decodeF32Bits (prim__or_Bits32 (prim__or_Bits32 w0 w1) (prim__or_Bits32 w2 w3))

------------------------------------------------------------------------------
-- Header parsing
------------------------------------------------------------------------------

-- The little-endian length occupies the first eight bytes. Establish the
-- bound once, then accumulate from the most significant byte down.
headerLength : (sb : SourceBytes) -> (0 fits : LTE 8 sb.len) -> Bits64
headerLength sb fits = go 8 fits 0
  where
    go : (n : Nat) -> (0 _ : LTE n sb.len) -> Bits64 -> Bits64
    go Z _ acc = acc
    go (S i) ok acc =
      let b = index1 sb.bytes (natToFinLT i {prf = ok})
      in go i (lteSuccLeft ok) (prim__or_Bits64 (prim__shl_Bits64 acc 8) (cast b))

parseJsonNat : String -> JSON -> Either String Nat
parseJsonNat ctx (JNumber x) =
  if x >= 0.0 && floor x == x && x <= 4503599627370495.0
    then Right (cast {to = Nat} (the Int (cast x)))
    else Left (ctx ++ ": expected non-negative integer, got " ++ show x)
parseJsonNat ctx other =
  Left (ctx ++ ": expected JSON number, got " ++ show other)

parseShape : String -> JSON -> Either String (List Nat)
parseShape name (JArray xs) = go xs []
  where
    go : List JSON -> List Nat -> Either String (List Nat)
    go [] acc = Right (reverse acc)
    go (j :: js) acc = do
      d <- parseJsonNat (name ++ ".shape") j
      go js (d :: acc)
parseShape name _ = Left (name ++ ": shape must be a JSON array")

parseOffsets : String -> JSON -> Either String (Nat, Nat)
parseOffsets name (JArray [sJson, eJson]) = do
  s <- parseJsonNat (name ++ ".data_offsets[0]") sJson
  e <- parseJsonNat (name ++ ".data_offsets[1]") eJson
  if s <= e
    then Right (s, e)
    else Left (name ++ ": data_offsets start (" ++ show s ++ ") > end (" ++ show e ++ ")")
parseOffsets name _ = Left (name ++ ": data_offsets must be a 2-element JSON array")

parseTensorEntry : Nat -> Nat -> (String, JSON) -> Either String TensorMeta
parseTensorEntry dataBase fileLen (name, obj) = do
  Just (JString dtype) <- pure (lookup "dtype" obj)
    | _ => Left (name ++ ": missing or non-string dtype")
  Just shapeJson <- pure (lookup "shape" obj)
    | Nothing => Left (name ++ ": missing shape")
  Just offsJson <- pure (lookup "data_offsets" obj)
    | Nothing => Left (name ++ ": missing data_offsets")
  dims <- parseShape name shapeJson
  (bStart, bEnd) <- parseOffsets name offsJson
  if dataBase + bEnd <= fileLen
    then Right (MkTensorMeta name dtype dims bStart bEnd)
    else Left (name ++ ": data_offsets [" ++ show bStart ++ ", " ++ show bEnd ++
               "] exceed file length " ++ show fileLen ++ " (dataBase=" ++ show dataBase ++ ")")

||| Parse a `.safetensors` archive already loaded into immutable `SourceBytes`.
export
parseSafetensors : SourceBytes -> Either String SafetensorsFile
parseSafetensors sb = do
  Yes fits <- pure (isLTE 8 sb.len)
    | No _ => Left ("safetensors file too short (" ++ show sb.len ++ " bytes; need >= 8)")
  let hdrLen64 = headerLength sb fits
  when (hdrLen64 > 0x7FFFFFFF) (Left ("safetensors JSON header too large: " ++ show hdrLen64 ++ " bytes"))
  let hdrLen : Nat = cast hdrLen64
      base = 8 + hdrLen
  when (base > sb.len) (Left ("safetensors header length " ++ show hdrLen ++ " exceeds file length " ++ show sb.len))
  Just root <- pure (Language.JSON.parse (sliceUtf8 sb 8 (cast hdrLen)))
    | Nothing => Left "safetensors header is not valid JSON"
  JObject fields <- pure root | _ => Left "safetensors JSON header root must be an object"
  directory base fields [] SM.empty
  where
    directory : Nat -> List (String, JSON) -> List TensorMeta -> SM.SortedMap String TensorMeta ->
                Either String SafetensorsFile
    directory base [] rev byName = Right (MkSafetensorsFile sb base (reverse rev) byName)
    directory base (("__metadata__", _) :: rest) rev byName = directory base rest rev byName
    directory base (field@(key, _) :: rest) rev byName = do
      Nothing <- pure (SM.lookup key byName) | Just _ => Left ("duplicate tensor " ++ key)
      meta <- parseTensorEntry base sb.len field
      directory base rest (meta :: rev) (SM.insert key meta byName)

||| Read and parse a `.safetensors` file from disk via `Linear.Bytes.fileBytes`.
export
openSafetensors : HasIO io => String -> io (Either String SafetensorsFile)
openSafetensors path = do
  Right sb <- fileBytes path
    | Left err => pure (Left ("failed to read safetensors file '" ++ path ++ "': " ++ show err))
  pure (parseSafetensors sb)

------------------------------------------------------------------------------
-- F32 tensor decoding
------------------------------------------------------------------------------

0 shiftedNat : (from : Nat) -> LTE (from + n) m -> LT i n -> LT (from + i) m
shiftedNat {i} {n} from fits inside =
  transitive (rewrite plusSuccRightSucc from i in plusLteMonotoneLeft from (S i) n inside) fits

0 inByteOff : {m, off, left : Nat} -> LTE (off + 4 * S left) m -> (k : Nat) -> LT k 4 -> LT (off + k) m
inByteOff {m} {off} {left} fits k ltK =
  let 0 lt4 : LT k (4 + 4 * left) = transitive ltK (lteAddRight 4)
      0 fits' : LTE (off + (4 + 4 * left)) m
      fits' = replace {p = \t => LTE (off + t) m} (multRightSuccPlus (the Nat 4) left) fits
  in shiftedNat off fits' lt4

0 stepOff4 : {m, off, left : Nat} -> LTE (off + 4 * S left) m -> LTE ((off + 4) + 4 * left) m
stepOff4 {m} {off} {left} fits =
  let 0 fits' : LTE (off + (4 + 4 * left)) m
      fits' = replace {p = \t => LTE (off + t) m} (multRightSuccPlus (the Nat 4) left) fits
  in replace {p = \t => LTE t m} (plusAssociative off (the Nat 4) (the Nat 4 * left)) fits'

decodeF32Loop :
  (sb : SourceBytes) ->
  (off, idx, left : Nat) ->
  (0 _ : idx + left = n) ->
  (0 _ : LTE (off + 4 * left) sb.len) ->
  (1 _ : LArray [<n] Double) -> LArray [<n] Double
decodeF32Loop _ _ _ Z _ _ out = out
decodeF32Loop sb off idx (S left) idxFits byteFits out =
  let 0 nextIdx = trans (plusSuccRightSucc idx left) idxFits
      0 ltIdx : LT idx n = replace {p = LTE (S idx)} nextIdx (lteAddRight (S idx))
      b0 = index1 sb.bytes (natToFinLT (off + 0) {prf = inByteOff byteFits 0 (LTESucc LTEZero)})
      b1 = index1 sb.bytes (natToFinLT (off + 1) {prf = inByteOff byteFits 1 (LTESucc (LTESucc LTEZero))})
      b2 = index1 sb.bytes (natToFinLT (off + 2) {prf = inByteOff byteFits 2 (LTESucc (LTESucc (LTESucc LTEZero)))})
      b3 = index1 sb.bytes (natToFinLT (off + 3) {prf = inByteOff byteFits 3 (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))})
      out' = LArray.write1 out (natToFinLT idx {prf = ltIdx}) (decodeF32Bytes b0 b1 b2 b3)
  in decodeF32Loop sb (off + 4) (S idx) left nextIdx (stepOff4 byteFits) out'

decodeF32Vector : (sb : SourceBytes) -> (absStart, n : Nat) ->
                  (0 fits : LTE (absStart + 4 * n) sb.len) -> Vector n Double
decodeF32Vector sb absStart n fits =
  unrestricted $ withArray [<n] 0.0 $ \out =>
    freeze (decodeF32Loop sb absStart 0 n Refl fits out)

decodeF32Checked : SafetensorsFile -> TensorMeta -> (n : Nat) -> Either String (Vector n Double)
decodeF32Checked st meta n = do
  if meta.dtype /= "F32"
    then Left (meta.name ++ ": expected dtype F32, got " ++ meta.dtype)
    else do
      let spanBytes = minus meta.byteEnd meta.byteStart
      if spanBytes /= 4 * n
        then Left (meta.name ++ ": byte length " ++ show spanBytes ++
                   " does not match F32 count " ++ show n ++ " (need " ++ show (4 * n) ++ ")")
        else do
          let absStart = st.dataBase + meta.byteStart
          case isLTE (absStart + 4 * n) st.source.len of
            No _ => Left (meta.name ++ ": tensor byte span [" ++ show absStart ++ ", " ++
                          show (absStart + 4 * n) ++ ") exceeds file size " ++ show st.source.len)
            Yes fits => Right (decodeF32Vector st.source absStart n fits)

requireTensor : SafetensorsFile -> String -> Either String TensorMeta
requireTensor st name = case findTensor st name of
  Nothing => Left ("safetensors: missing tensor '" ++ name ++ "'")
  Just meta => Right meta

||| Load an `"F32"` tensor by name, returning `(shape, (n ** Vector n Double))`.
export
loadF32Tensor : SafetensorsFile -> (name : String) -> Either String (List Nat, DPair Nat (\n => Vector n Double))
loadF32Tensor st name = do
  meta <- requireTensor st name
  let n = shapeElements meta.shape
  vec <- decodeF32Checked st meta n
  Right (meta.shape, (n ** vec))

||| Load an `"F32"` tensor by name as an `F32Tensor` record.
export
loadF32TensorRec : SafetensorsFile -> (name : String) -> Either String F32Tensor
loadF32TensorRec st name = do
  (dims, (n ** vec)) <- loadF32Tensor st name
  Right (MkF32Tensor dims n vec)

||| Load an `"F32"` tensor and verify that its shape matches `expectedShape`
||| exactly, returning a `Vector` statically sized to `shapeElements expectedShape`.
export
loadF32TensorExact : SafetensorsFile -> (name : String) -> (expectedShape : List Nat) ->
                     Either String (Vector (shapeElements expectedShape) Double)
loadF32TensorExact st name expectedShape = do
  meta <- requireTensor st name
  if meta.shape /= expectedShape
    then Left (name ++ ": expected shape " ++ show expectedShape ++ ", got " ++ show meta.shape)
    else decodeF32Checked st meta (shapeElements expectedShape)

||| Load an `"F32"` tensor and verify its exact element count `expectedLen`
||| (while returning its shape metadata).
export
loadF32TensorSized : SafetensorsFile -> (name : String) -> (expectedLen : Nat) ->
                     Either String (List Nat, Vector expectedLen Double)
loadF32TensorSized st name expectedLen = do
  meta <- requireTensor st name
  if shapeElements meta.shape /= expectedLen
    then Left (name ++ ": expected " ++ show expectedLen ++ " elements, got shape " ++ show meta.shape)
    else do
      vec <- decodeF32Checked st meta expectedLen
      Right (meta.shape, vec)
