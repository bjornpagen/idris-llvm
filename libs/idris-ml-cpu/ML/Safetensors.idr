-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris `.safetensors` reader with bit-exact IEEE-754 binary32 decoding.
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

public export
record TensorMeta where
  constructor MkTensorMeta
  name, dtype : String
  shape : List Nat
  byteStart, byteEnd : Nat

public export
Show TensorMeta where
  show m = m.name ++ " : " ++ m.dtype ++ " " ++ show m.shape ++ " [" ++ show m.byteStart ++ ", " ++ show m.byteEnd ++ ")"

export
record SafetensorsFile where
  constructor MkSafetensorsFile
  source   : SourceBytes
  dataBase : Nat
  tensors  : List TensorMeta
  byName   : SM.SortedMap String TensorMeta

public export
record F32Tensor where
  constructor MkF32Tensor
  shape : List Nat
  len : Nat
  values : Vector len Double

public export shapeElements : List Nat -> Nat; shapeElements = foldl (*) 1
export findTensor : SafetensorsFile -> String -> Maybe TensorMeta; findTensor st target = SM.lookup target st.byName
export tensorCount : SafetensorsFile -> Nat; tensorCount st = length st.tensors
export tensorNames : SafetensorsFile -> List String; tensorNames st = map (.name) st.tensors
export totalF32Params : SafetensorsFile -> Nat
totalF32Params st = foldl (\acc, m => if m.dtype == "F32" then acc + shapeElements m.shape else acc) 0 st.tensors

pow2ScaleTable : Vector 255 Double
pow2ScaleTable = unrestricted $ withArray [<255] 1.0 $ \arr =>
  let arr1 = fillUp arr 151 104 Refl 2.0
      arr2 = fillDown arr1 149 (lteAddRight {m = 105} 150) 0.5
      sub # arr3 = LArray.read1 arr2 (natToFinLT 1 {prf = LTESucc (LTESucc LTEZero)})
  in freeze (LArray.write1 arr3 (natToFinLT 0 {prf = LTESucc LTEZero}) sub)
  where
    fillUp : (1 _ : LArray [<255] Double) -> (idx, left : Nat) -> (0 _ : idx + left = 255) -> Double -> LArray [<255] Double
    fillUp arr _ Z _ _ = arr
    fillUp arr idx (S left) fits val =
      let 0 next = trans (plusSuccRightSucc idx left) fits
          0 lt255 : LT idx 255 = replace {p = LTE (S idx)} next (lteAddRight (S idx))
      in fillUp (LArray.write1 arr (natToFinLT idx {prf = lt255}) val) (S idx) left next (val * 2.0)
    fillDown : (1 _ : LArray [<255] Double) -> (idx : Nat) -> (0 _ : LT idx 255) -> Double -> LArray [<255] Double
    fillDown arr Z _ _ = arr
    fillDown arr (S k) ok val = fillDown (LArray.write1 arr (natToFinLT (S k) {prf = ok}) val) k (lteSuccLeft ok) (val * 0.5)

pow2Scale : Bits32 -> Double
pow2Scale e = maybe 1.0 (index1 pow2ScaleTable) (checkIndex 255 (cast e))

export
decodeF32Bits : Bits32 -> Double
decodeF32Bits bits =
  let neg = prim__shr_Bits32 bits 31 /= 0
      expB = prim__and_Bits32 (prim__shr_Bits32 bits 23) 0xFF
      frac = prim__and_Bits32 bits 0x7FFFFF
      signed = \mag => if neg then negate mag else mag
  in if expB == 0xFF then if frac == 0 then if neg then -1.0 / 0.0 else 1.0 / 0.0 else 0.0 / 0.0
     else if expB == 0 then if frac == 0 then signed 0.0 else signed (cast {to = Double} (the Int (cast frac)) * pow2Scale 0)
     else signed (cast {to = Double} (the Int (cast (prim__or_Bits32 0x800000 frac))) * pow2Scale expB)

export
decodeF32Bytes : Bits8 -> Bits8 -> Bits8 -> Bits8 -> Double
decodeF32Bytes b0 b1 b2 b3 = decodeF32Bits $
  prim__or_Bits32 (prim__or_Bits32 (cast b0) (prim__shl_Bits32 (cast b1) 8))
                  (prim__or_Bits32 (prim__shl_Bits32 (cast b2) 16) (prim__shl_Bits32 (cast b3) 24))

headerLength : (sb : SourceBytes) -> (0 fits : LTE 8 sb.len) -> Bits64
headerLength sb fits = go 8 fits 0
  where go : (n : Nat) -> (0 _ : LTE n sb.len) -> Bits64 -> Bits64
        go Z _ acc = acc
        go (S i) ok acc = go i (lteSuccLeft ok) (prim__or_Bits64 (prim__shl_Bits64 acc 8) (cast (index1 sb.bytes (natToFinLT i {prf = ok}))))

parseJsonNat : String -> JSON -> Either String Nat
parseJsonNat ctx (JNumber x) =
  if x >= 0.0 && floor x == x && x <= 4503599627370495.0 then Right (cast {to = Nat} (the Int (cast x)))
  else Left (ctx ++ ": expected non-negative integer, got " ++ show x)
parseJsonNat ctx other = Left (ctx ++ ": expected JSON number, got " ++ show other)

parseTensorEntry : Nat -> Nat -> (String, JSON) -> Either String TensorMeta
parseTensorEntry dataBase fileLen (name, obj) = do
  Just (JString dtype) <- pure (lookup "dtype" obj) | _ => Left (name ++ ": missing or non-string dtype")
  Just (JArray shapeJs) <- pure (lookup "shape" obj) | _ => Left (name ++ ": shape must be a JSON array")
  Just (JArray [sJs, eJs]) <- pure (lookup "data_offsets" obj) | _ => Left (name ++ ": data_offsets must be a 2-element JSON array")
  dims <- traverse (parseJsonNat (name ++ ".shape")) shapeJs
  bStart <- parseJsonNat (name ++ ".data_offsets[0]") sJs
  bEnd <- parseJsonNat (name ++ ".data_offsets[1]") eJs
  when (bStart > bEnd) (Left (name ++ ": data_offsets start (" ++ show bStart ++ ") > end (" ++ show bEnd ++ ")"))
  if dataBase + bEnd <= fileLen
    then Right (MkTensorMeta name dtype dims bStart bEnd)
    else Left (name ++ ": data_offsets [" ++ show bStart ++ ", " ++ show bEnd ++ "] exceed file length " ++ show fileLen ++ " (dataBase=" ++ show dataBase ++ ")")

export
parseSafetensors : SourceBytes -> Either String SafetensorsFile
parseSafetensors sb = do
  Yes fits <- pure (isLTE 8 sb.len) | No _ => Left ("safetensors file too short (" ++ show sb.len ++ " bytes; need >= 8)")
  let hdrLen64 = headerLength sb fits
  when (hdrLen64 > 0x7FFFFFFF) (Left ("safetensors JSON header too large: " ++ show hdrLen64 ++ " bytes"))
  let hdrLen : Nat = cast hdrLen64; base = 8 + hdrLen
  when (base > sb.len) (Left ("safetensors header length " ++ show hdrLen ++ " exceeds file length " ++ show sb.len))
  Just (JObject fields) <- pure (Language.JSON.parse (sliceUtf8 sb 8 (cast hdrLen)))
    | Nothing => Left "safetensors header is not valid JSON"
    | Just _  => Left "safetensors JSON header root must be an object"
  directory base fields [] SM.empty
  where
    directory : Nat -> List (String, JSON) -> List TensorMeta -> SM.SortedMap String TensorMeta -> Either String SafetensorsFile
    directory base [] rev byName = Right (MkSafetensorsFile sb base (reverse rev) byName)
    directory base (("__metadata__", _) :: rest) rev byName = directory base rest rev byName
    directory base (field@(key, _) :: rest) rev byName = do
      Nothing <- pure (SM.lookup key byName) | Just _ => Left ("duplicate tensor " ++ key)
      meta <- parseTensorEntry base sb.len field
      directory base rest (meta :: rev) (SM.insert key meta byName)

export
openSafetensors : HasIO io => String -> io (Either String SafetensorsFile)
openSafetensors path = fileBytes path >>= either (pure . Left . (("failed to read safetensors file '" ++ path ++ "': ") ++) . show) (pure . parseSafetensors)

0 shiftedNat : (from : Nat) -> LTE (from + n) m -> LT i n -> LT (from + i) m
shiftedNat {i} {n} from fits inside = transitive (rewrite plusSuccRightSucc from i in plusLteMonotoneLeft from (S i) n inside) fits

0 inByteOff : {m, off, left : Nat} -> LTE (off + 4 * S left) m -> (k : Nat) -> LT k 4 -> LT (off + k) m
inByteOff {m} {off} {left} fits k ltK =
  shiftedNat off (replace {p = \t => LTE (off + t) m} (multRightSuccPlus (the Nat 4) left) fits) (transitive ltK (lteAddRight 4))

0 stepOff4 : {m, off, left : Nat} -> LTE (off + 4 * S left) m -> LTE ((off + 4) + 4 * left) m
stepOff4 {m} {off} {left} fits =
  replace {p = \t => LTE t m} (plusAssociative off (the Nat 4) (the Nat 4 * left))
    (replace {p = \t => LTE (off + t) m} (multRightSuccPlus (the Nat 4) left) fits)

decodeF32Loop : (sb : SourceBytes) -> (off, idx, left : Nat) -> (0 _ : idx + left = n)
             -> (0 _ : LTE (off + 4 * left) sb.len) -> (1 _ : LArray [<n] Double) -> LArray [<n] Double
decodeF32Loop _ _ _ Z _ _ out = out
decodeF32Loop sb off idx (S left) idxFits byteFits out =
  let 0 nextIdx = trans (plusSuccRightSucc idx left) idxFits
      0 ltIdx : LT idx n = replace {p = LTE (S idx)} nextIdx (lteAddRight (S idx))
      b : (k : Nat) -> (0 _ : LT k 4) -> Bits8
      b k ok = index1 sb.bytes (natToFinLT (off + k) {prf = inByteOff byteFits k ok})
      v = decodeF32Bytes (b 0 (LTESucc LTEZero)) (b 1 (LTESucc (LTESucc LTEZero)))
                         (b 2 (LTESucc (LTESucc (LTESucc LTEZero)))) (b 3 (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))
  in decodeF32Loop sb (off + 4) (S idx) left nextIdx (stepOff4 byteFits) (LArray.write1 out (natToFinLT idx {prf = ltIdx}) v)

decodeF32Checked : SafetensorsFile -> TensorMeta -> (n : Nat) -> Either String (Vector n Double)
decodeF32Checked st meta n = do
  when (meta.dtype /= "F32") (Left (meta.name ++ ": expected dtype F32, got " ++ meta.dtype))
  let spanBytes = minus meta.byteEnd meta.byteStart
  when (spanBytes /= 4 * n) (Left (meta.name ++ ": byte length " ++ show spanBytes ++ " does not match F32 count " ++ show n ++ " (need " ++ show (4 * n) ++ ")"))
  let absStart = st.dataBase + meta.byteStart
  Yes fits <- pure (isLTE (absStart + 4 * n) st.source.len)
    | No _ => Left (meta.name ++ ": tensor byte span [" ++ show absStart ++ ", " ++ show (absStart + 4 * n) ++ ") exceeds file size " ++ show st.source.len)
  Right (unrestricted $ withArray [<n] 0.0 $ \out => freeze (decodeF32Loop st.source absStart 0 n Refl fits out))

requireTensor : SafetensorsFile -> String -> Either String TensorMeta
requireTensor st name = maybe (Left ("safetensors: missing tensor '" ++ name ++ "'")) Right (findTensor st name)

export
loadF32Tensor : SafetensorsFile -> String -> Either String (List Nat, DPair Nat (\n => Vector n Double))
loadF32Tensor st name = requireTensor st name >>= \meta => let n = shapeElements meta.shape in decodeF32Checked st meta n >>= \v => Right (meta.shape, (n ** v))

export
loadF32TensorRec : SafetensorsFile -> String -> Either String F32Tensor
loadF32TensorRec st name = loadF32Tensor st name >>= \(dims, (n ** vec)) => Right (MkF32Tensor dims n vec)

export
loadF32TensorExact : SafetensorsFile -> String -> (expectedShape : List Nat) -> Either String (Vector (shapeElements expectedShape) Double)
loadF32TensorExact st name expectedShape = requireTensor st name >>= \meta =>
  if meta.shape /= expectedShape then Left (name ++ ": expected shape " ++ show expectedShape ++ ", got " ++ show meta.shape)
  else decodeF32Checked st meta (shapeElements expectedShape)

export
loadF32TensorSized : SafetensorsFile -> String -> (expectedLen : Nat) -> Either String (List Nat, Vector expectedLen Double)
loadF32TensorSized st name expectedLen = requireTensor st name >>= \meta =>
  if shapeElements meta.shape /= expectedLen then Left (name ++ ": expected " ++ show expectedLen ++ " elements, got shape " ++ show meta.shape)
  else decodeF32Checked st meta expectedLen >>= \v => Right (meta.shape, v)
