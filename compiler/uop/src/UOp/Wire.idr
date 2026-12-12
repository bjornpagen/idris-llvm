-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact canonical binary `.uir` wire codec (magic `UIR\x01`).
|||
||| Defines the byte-level interchange contract between `compiler/front/` and
||| `compiler/uop/`, with total encoder/decoder pairs for every IR entity.
module UOp.Wire

import Control.WellFounded
import Data.Bits
import Data.DPair
import Data.List
import Data.Nat
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

public export
uirMagic : List Bits8
uirMagic = [0x55, 0x49, 0x52, 0x01] -- "UIR\x01"

||| Definitional `Either` bind so structural codec round-trip proofs reduce
||| directly without dictionary-passing overhead.
public export
bindE : Either String a -> (a -> Either String b) -> Either String b
bindE (Left e)  _ = Left e
bindE (Right x) f = f x

-- Primitive byte-stream codecs (abstract `export` for numeric primitives)

public export
encodeByte : Bits8 -> List Bits8
encodeByte b = [b]

public export
decodeByte : List Bits8 -> Either String (Bits8, List Bits8)
decodeByte []        = Left "unexpected EOF reading byte"
decodeByte (b :: bs) = Right (b, bs)

public export
encodeBool : Bool -> List Bits8
encodeBool False = [0]
encodeBool True  = [1]

public export
decodeBool : List Bits8 -> Either String (Bool, List Bits8)
decodeBool (0 :: bs) = Right (False, bs)
decodeBool (1 :: bs) = Right (True, bs)
decodeBool _         = Left "invalid bool byte"

export
encodeBits16LE : Bits16 -> List Bits8
encodeBits16LE v =
  let b0 : Bits8 = cast (v .&. 0xFF)
      b1 : Bits8 = cast ((v `div` 256) .&. 0xFF)
  in [b0, b1]

export
decodeBits16LE : List Bits8 -> Either String (Bits16, List Bits8)
decodeBits16LE (b0 :: b1 :: bs) =
  let v : Bits16 = cast b0 + cast b1 * 256
  in Right (v, bs)
decodeBits16LE _ = Left "unexpected EOF reading u16"

export
encodeBits64LE : Bits64 -> List Bits8
encodeBits64LE v = go 8 (cast {to = Integer} v)
  where
    go : Nat -> Integer -> List Bits8
    go Z _ = []
    go (S k) n = cast (n `mod` 256) :: go k (n `div` 256)

export
decodeBits64LE : List Bits8 -> Either String (Bits64, List Bits8)
decodeBits64LE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs) =
  let n : Integer =
          cast b0
        + cast b1 * 256
        + cast b2 * 65536
        + cast b3 * 16777216
        + cast b4 * 4294967296
        + cast b5 * 1099511627776
        + cast b6 * 281474976710656
        + cast b7 * 72057594037927936
  in Right (cast n, bs)
decodeBits64LE _ = Left "unexpected EOF reading u64"

encodeIntegerMag : Nat -> Integer -> List Bits8
encodeIntegerMag Z _ = []
encodeIntegerMag (S k) n =
  if n == 0 then []
  else cast (n `mod` 256) :: encodeIntegerMag k (n `div` 256)

magBytesCount : Integer -> Nat
magBytesCount n = if n <= 0 then 0 else go 1024 n
  where
    go : Nat -> Integer -> Nat
    go Z _ = 0
    go (S k) x = if x == 0 then 0 else S (go k (x `div` 256))

||| Canonical unsigned LEB128 encoding for `Nat` (1 byte for 0..127, arbitrary precision).
export
encodeNat : Nat -> List Bits8
encodeNat n = go 1024 (cast {to = Integer} n)
  where
    go : Nat -> Integer -> List Bits8
    go Z x = [cast (x `mod` 128)]
    go (S k) x =
      let lo : Bits8 = cast (x `mod` 128)
          hi = x `div` 128
      in if hi == 0 then [lo] else (lo .|. 0x80) :: go k hi

decodeNatGo : Integer -> Integer -> List Bits8 -> Either String (Nat, List Bits8)
decodeNatGo _ _ [] = Left "unexpected EOF reading uleb128"
decodeNatGo mul acc (b :: bs) =
  let lo : Integer = cast (b .&. 0x7F)
      acc' = acc + lo * mul
  in if (b .&. 0x80) == 0
       then Right (cast acc', bs)
       else decodeNatGo (mul * 128) acc' bs

decodeNatGoLe : (mul, acc : Integer) -> (bs : List Bits8) -> (n : Nat) -> (r : List Bits8) ->
                decodeNatGo mul acc bs = Right (n, r) -> LTE (length r) (length bs)
decodeNatGoLe _ _ [] _ _ prf = absurd prf
decodeNatGoLe mul acc (b :: bs) n r prf with ((b .&. 0x80) == 0)
  _ | True  = case prf of Refl => lteSuccRight reflexive
  _ | False = lteSuccRight (decodeNatGoLe (mul * 128) (acc + cast (b .&. 0x7F) * mul) bs n r prf)

||| Fuel-free structurally recursive unsigned LEB128 decoder over `List Bits8`.
export
decodeNat : List Bits8 -> Either String (Nat, List Bits8)
decodeNat = decodeNatGo 1 0

||| Soundness witness: `decodeNat` never lengthens the remaining byte stream.
export
decodeNatLe : (bs : List Bits8) -> (n : Nat) -> (r : List Bits8) ->
              decodeNat bs = Right (n, r) -> LTE (length r) (length bs)
decodeNatLe = decodeNatGoLe 1 0

public export
decodeNatBoundAux : (bs : List Bits8) -> (res : Either String (Nat, List Bits8)) ->
                    (0 eq : decodeNat bs = res) ->
                    Either String (Nat, Subset (List Bits8) (\r => LTE (length r) (length bs)))
decodeNatBoundAux _  (Left err)     _  = Left err
decodeNatBoundAux bs (Right (n, r)) eq = Right (n, Element r (decodeNatLe bs n r eq))

||| `decodeNat` paired with its erased non-increasing length witness so nested
||| decoders recurse by well-founded induction on `SizeAccessible` with zero fuel.
public export
decodeNatBound : (bs : List Bits8) ->
                 Either String (Nat, Subset (List Bits8) (\r => LTE (length r) (length bs)))
decodeNatBound bs = decodeNatBoundAux bs (decodeNat bs) Refl

export
encodeInteger : Integer -> List Bits8
encodeInteger x =
  let neg = x < 0
      mag = abs x
      cnt = magBytesCount mag
      bs  = encodeIntegerMag cnt mag
  in encodeBool neg ++ encodeNat cnt ++ bs

export
decodeInteger : List Bits8 -> Either String (Integer, List Bits8)
decodeInteger bs =
  bindE (decodeBool bs) $ \(neg, bs1) =>
  bindE (decodeNat bs1) $ \(cnt, bs2) =>
  bindE (readMag cnt 1 0 bs2) $ \(mag, bs3) =>
  Right (if neg then negate mag else mag, bs3)
  where
    readMag : Nat -> Integer -> Integer -> List Bits8 -> Either String (Integer, List Bits8)
    readMag Z _ acc rest = Right (acc, rest)
    readMag (S k) mul acc [] = Left "unexpected EOF reading integer magnitude"
    readMag (S k) mul acc (b :: rest) =
      readMag k (mul * 256) (acc + cast b * mul) rest

export
encodeChar : Char -> List Bits8
encodeChar c = encodeNat (cast (ord c))

export
decodeChar : List Bits8 -> Either String (Char, List Bits8)
decodeChar bs =
  bindE (decodeNat bs) $ \(cp, rest) =>
  if cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)
    then Left ("invalid Unicode scalar value: " ++ show cp)
    else Right (chr (cast cp), rest)

public export
encodeListElems : (a -> List Bits8) -> List a -> List Bits8
encodeListElems _ []        = []
encodeListElems f (x :: xs) = f x ++ encodeListElems f xs

public export
encodeList : (a -> List Bits8) -> List a -> List Bits8
encodeList f xs = encodeNat (length xs) ++ encodeListElems f xs

public export
decodeListElems : (List Bits8 -> Either String (a, List Bits8)) ->
                  Nat -> List Bits8 -> Either String (List a, List Bits8)
decodeListElems _ Z     r = Right ([], r)
decodeListElems f (S k) r =
  bindE (f r) $ \(x, r1) =>
  bindE (decodeListElems f k r1) $ \(xs, r2) =>
  Right (x :: xs, r2)

public export
decodeList : (List Bits8 -> Either String (a, List Bits8)) -> List Bits8 -> Either String (List a, List Bits8)
decodeList f bs =
  bindE (decodeNat bs) $ \(n, rest) =>
  decodeListElems f n rest

export
encodeString : String -> List Bits8
encodeString s = encodeList encodeChar (unpack s)

export
decodeString : List Bits8 -> Either String (String, List Bits8)
decodeString bs =
  bindE (decodeList decodeChar bs) $ \(cs, rest) =>
  Right (pack cs, rest)

public export
encodePair : (a -> List Bits8) -> (b -> List Bits8) -> (a, b) -> List Bits8
encodePair fa fb (x, y) = fa x ++ fb y

public export
decodePair : (List Bits8 -> Either String (a, List Bits8)) ->
             (List Bits8 -> Either String (b, List Bits8)) ->
             List Bits8 -> Either String ((a, b), List Bits8)
decodePair fa fb bs =
  bindE (fa bs) $ \(x, bs1) =>
  bindE (fb bs1) $ \(y, bs2) =>
  Right ((x, y), bs2)

public export
encodeMaybe : (a -> List Bits8) -> Maybe a -> List Bits8
encodeMaybe _ Nothing  = [0]
encodeMaybe f (Just x) = 1 :: f x

public export
decodeMaybe : (List Bits8 -> Either String (a, List Bits8)) -> List Bits8 -> Either String (Maybe a, List Bits8)
decodeMaybe _ (0 :: bs) = Right (Nothing, bs)
decodeMaybe f (1 :: bs) =
  bindE (f bs) $ \(x, rest) =>
  Right (Just x, rest)
decodeMaybe _ _ = Left "invalid maybe tag"

-- Enum wire codecs (single-source via `UOp.Bits`, `UOp.ExtSym`, `UOp.Op`)

public export
decodeTag : String -> (Bits8 -> Maybe a) -> List Bits8 -> Either String (a, List Bits8)
decodeTag nm f bs =
  bindE (decodeByte bs) $ \(b, rest) =>
  case f b of
    Nothing => Left ("invalid " ++ nm ++ " code " ++ show b)
    Just x  => Right (x, rest)

public export
encodeTy : Ty -> List Bits8
public export
encodeTyElems : List Ty -> List Bits8

encodeTy TUnit         = [0]
encodeTy TBool         = [1]
encodeTy (TInt w s)    = [2, widthCode w, signedCode s]
encodeTy TF64          = [3]
encodeTy TChar         = [4]
encodeTy TBig          = [5]
encodeTy TStr          = [6]
encodeTy TBuilder      = [7]
encodeTy THandle       = [8]
encodeTy (TSum k)      = 9 :: encodeNat k
encodeTy (TProd xs)    = 10 :: encodeNat (length xs) ++ encodeTyElems xs
encodeTy (TArray r a)  = 11 :: encodeNat r ++ encodeTy a
encodeTy (TLArray r a) = 12 :: encodeNat r ++ encodeTy a
encodeTy TBuffer       = [13]
encodeTy (TIORef a)    = 14 :: encodeTy a
encodeTy (TIOArray a)  = 15 :: encodeTy a
encodeTy (TClosure k)  = 16 :: encodeNat k
encodeTy (TMemo a)     = 17 :: encodeTy a
encodeTy (THolePtr a)  = 18 :: encodeTy a
encodeTy TReuseTok     = [19]
encodeTy (TForeign k)  = 20 :: encodeNat k
encodeTy TF32          = [21]
encodeTy TF16          = [22]
encodeTy TBF16         = [23]
encodeTy TF8E4M3       = [24]
encodeTy TF8E5M2       = [25]
encodeTy (TPacked4 k)  = [26, packed4Code k]
encodeTy (TVec n a)    = 27 :: encodeNat n ++ encodeTy a

encodeTyElems []        = []
encodeTyElems (t :: ts) = encodeTy t ++ encodeTyElems ts

||| Fuel-free well-founded `Ty` decoder consuming strictly >= 1 byte per `Ty`.
||| Both `SizeAccessible` and `Subset`'s proof are quantity-0 (erased at runtime),
||| so decoding a `Ty` is O(|encoded Ty|) without ever scanning the remaining stream.
public export
decodeTyAcc : (bs : List Bits8) -> (0 _ : SizeAccessible bs) ->
              Either String (Ty, Subset (List Bits8) (\r => LT (length r) (length bs)))
public export
decodeTyListAcc : (n : Nat) -> (bs : List Bits8) -> (0 _ : SizeAccessible bs) ->
                  Either String (List Ty, Subset (List Bits8) (\r => LTE (length r) (length bs)))

decodeTyAcc [] _ = Left "unexpected EOF reading byte"
decodeTyAcc (tag :: rest) (Access rec) =
  case tag of
    0 => Right (TUnit, Element rest (LTESucc reflexive))
    1 => Right (TBool, Element rest (LTESucc reflexive))
    2 =>
      case rest of
        [] => Left "unexpected EOF reading byte"
        (b1 :: r1) =>
          case widthFromCode b1 of
            Nothing => Left ("invalid width code " ++ show b1)
            Just w =>
              case r1 of
                [] => Left "unexpected EOF reading byte"
                (b2 :: r2) =>
                  case signedFromCode b2 of
                    Nothing => Left ("invalid signed code " ++ show b2)
                    Just s => Right (TInt w s, Element r2 (LTESucc (lteSuccRight (lteSuccRight reflexive))))
    3 => Right (TF64, Element rest (LTESucc reflexive))
    4 => Right (TChar, Element rest (LTESucc reflexive))
    5 => Right (TBig, Element rest (LTESucc reflexive))
    6 => Right (TStr, Element rest (LTESucc reflexive))
    7 => Right (TBuilder, Element rest (LTESucc reflexive))
    8 => Right (THandle, Element rest (LTESucc reflexive))
    9 =>
      bindE (decodeNatBound rest) $ \(sid, Element r1 q) =>
      Right (TSum sid, Element r1 (LTESucc q))
    10 =>
      bindE (decodeNatBound rest) $ \(n, Element r1 q) =>
      bindE (decodeTyListAcc n r1 (rec r1 (LTESucc q))) $ \(ts, Element r2 q2) =>
      Right (TProd ts, Element r2 (LTESucc (transitive q2 q)))
    11 =>
      bindE (decodeNatBound rest) $ \(rk, Element r1 q) =>
      bindE (decodeTyAcc r1 (rec r1 (LTESucc q))) $ \(el, Element r2 p2) =>
      Right (TArray rk el, Element r2 (transitive p2 (lteSuccRight q)))
    12 =>
      bindE (decodeNatBound rest) $ \(rk, Element r1 q) =>
      bindE (decodeTyAcc r1 (rec r1 (LTESucc q))) $ \(el, Element r2 p2) =>
      Right (TLArray rk el, Element r2 (transitive p2 (lteSuccRight q)))
    13 => Right (TBuffer, Element rest (LTESucc reflexive))
    14 =>
      bindE (decodeTyAcc rest (rec rest (LTESucc reflexive))) $ \(el, Element r1 p1) =>
      Right (TIORef el, Element r1 (lteSuccRight p1))
    15 =>
      bindE (decodeTyAcc rest (rec rest (LTESucc reflexive))) $ \(el, Element r1 p1) =>
      Right (TIOArray el, Element r1 (lteSuccRight p1))
    16 =>
      bindE (decodeNatBound rest) $ \(cid, Element r1 q) =>
      Right (TClosure cid, Element r1 (LTESucc q))
    17 =>
      bindE (decodeTyAcc rest (rec rest (LTESucc reflexive))) $ \(el, Element r1 p1) =>
      Right (TMemo el, Element r1 (lteSuccRight p1))
    18 =>
      bindE (decodeTyAcc rest (rec rest (LTESucc reflexive))) $ \(el, Element r1 p1) =>
      Right (THolePtr el, Element r1 (lteSuccRight p1))
    19 => Right (TReuseTok, Element rest (LTESucc reflexive))
    20 =>
      bindE (decodeNatBound rest) $ \(fid, Element r1 q) =>
      Right (TForeign fid, Element r1 (LTESucc q))
    21 => Right (TF32, Element rest (LTESucc reflexive))
    22 => Right (TF16, Element rest (LTESucc reflexive))
    23 => Right (TBF16, Element rest (LTESucc reflexive))
    24 => Right (TF8E4M3, Element rest (LTESucc reflexive))
    25 => Right (TF8E5M2, Element rest (LTESucc reflexive))
    26 =>
      case rest of
        [] => Left "unexpected EOF reading byte"
        (b1 :: r1) =>
          case packed4FromCode b1 of
            Nothing => Left ("invalid packed4 code " ++ show b1)
            Just k  => Right (TPacked4 k, Element r1 (LTESucc (lteSuccRight reflexive)))
    27 =>
      bindE (decodeNatBound rest) $ \(n, Element r1 q) =>
      bindE (decodeTyAcc r1 (rec r1 (LTESucc q))) $ \(el, Element r2 p2) =>
      Right (TVec n el, Element r2 (transitive p2 (lteSuccRight q)))
    _  => Left ("unknown Ty tag " ++ show tag)

decodeTyListAcc Z bs _ = Right ([], Element bs reflexive)
decodeTyListAcc (S n) bs (Access rec) =
  bindE (decodeTyAcc bs (Access rec)) $ \(t, Element r1 p1) =>
  bindE (decodeTyListAcc n r1 (rec r1 p1)) $ \(ts, Element r2 q2) =>
  Right (t :: ts, Element r2 (transitive q2 (lteSuccLeft p1)))

public export
decodeTy : List Bits8 -> Either String (Ty, List Bits8)
decodeTy bs =
  bindE (decodeTyAcc bs (sizeAccessible bs)) $ \(t, Element r _) =>
  Right (t, r)

-- Loc, ConstVal, HoleKind, ArgPayload

public export
encodeLoc : Loc -> List Bits8
encodeLoc l = encodeString l.file ++ encodeNat l.line ++ encodeNat l.col

public export
decodeLoc : List Bits8 -> Either String (Loc, List Bits8)
decodeLoc bs =
  bindE (decodeString bs) $ \(f, r1) =>
  bindE (decodeNat r1) $ \(ln, r2) =>
  bindE (decodeNat r2) $ \(cl, r3) =>
  Right (MkLoc f ln cl, r3)

public export
encodeConst : ConstVal -> List Bits8
encodeConst CUnit         = [0]
encodeConst (CBool b)     = 1 :: encodeBool b
encodeConst (CBits w s n) = 2 :: widthCode w :: signedCode s :: encodeInteger n
encodeConst (CF64 bits)   = 3 :: encodeBits64LE bits
encodeConst (CChar c)     = 4 :: encodeChar c
encodeConst (CBig n)      = 5 :: encodeInteger n
encodeConst (CStr s)      = 6 :: encodeString s
encodeConst (CAtom s c)   = 7 :: encodeNat s ++ encodeNat c
encodeConst CEmptyBuilder = [8]
encodeConst CNullToken    = [9]

public export
decodeConst : List Bits8 -> Either String (ConstVal, List Bits8)
decodeConst bs =
  bindE (decodeByte bs) $ \(tag, rest) =>
  case tag of
    0 => Right (CUnit, rest)
    1 => bindE (decodeBool rest) $ \(b, r1) => Right (CBool b, r1)
    2 =>
      bindE (decodeTag "width" widthFromCode rest) $ \(w, r1) =>
      bindE (decodeTag "signed" signedFromCode r1) $ \(s, r2) =>
      bindE (decodeInteger r2) $ \(n, r3) =>
      Right (CBits w s n, r3)
    3 => bindE (decodeBits64LE rest) $ \(bits, r1) => Right (CF64 bits, r1)
    4 => bindE (decodeChar rest) $ \(c, r1) => Right (CChar c, r1)
    5 => bindE (decodeInteger rest) $ \(n, r1) => Right (CBig n, r1)
    6 => bindE (decodeString rest) $ \(s, r1) => Right (CStr s, r1)
    7 =>
      bindE (decodeNat rest) $ \(s, r1) =>
      bindE (decodeNat r1) $ \(c, r2) =>
      Right (CAtom s c, r2)
    8 => Right (CEmptyBuilder, rest)
    9 => Right (CNullToken, rest)
    _ => Left ("unknown ConstVal tag " ++ show tag)

public export
encodeHoleKind : HoleKind -> List Bits8
encodeHoleKind HoleRoot      = [0]
encodeHoleKind (HoleField i) = 1 :: encodeNat i
encodeHoleKind HoleFill      = [2]
encodeHoleKind HoleTake      = [3]

public export
decodeHoleKind : List Bits8 -> Either String (HoleKind, List Bits8)
decodeHoleKind bs =
  bindE (decodeByte bs) $ \(tag, rest) =>
  case tag of
    0 => Right (HoleRoot, rest)
    1 => bindE (decodeNat rest) $ \(i, r1) => Right (HoleField i, r1)
    2 => Right (HoleFill, rest)
    3 => Right (HoleTake, rest)
    _ => Left ("unknown HoleKind tag " ++ show tag)

public export
encodeArg : ArgPayload -> List Bits8
encodeArg ArgNone               = [0]
encodeArg (ArgConst c)          = 1 :: encodeConst c
encodeArg (ArgParamSlot i m)    = 2 :: encodeNat i ++ [ownershipCode m]
encodeArg (ArgAlu a)            = 3 :: encodeAluOp a
encodeArg (ArgCast c)           = [4, castOpCode c]
encodeArg (ArgGuard g c l)      = 5 :: guardKindCode g :: crashCauseCode c :: encodeLoc l
encodeArg (ArgCrash c l)        = 6 :: crashCauseCode c :: encodeLoc l
encodeArg (ArgUnreachable b)    = 7 :: encodeBool b
encodeArg (ArgCall i nm)        = 8 :: encodeNat i ++ encodeString nm
encodeArg (ArgExtSym i nm)      = 9 :: encodeNat i ++ encodeString nm
encodeArg (ArgRegion r)         = 10 :: encodeNat r
encodeArg (ArgJump r)           = 11 :: encodeNat r
encodeArg (ArgSwitch arms d)    = 12 :: encodeList (encodePair encodeInteger encodeNat) arms ++ encodeNat d
encodeArg (ArgWait r c)         = 13 :: encodeNat r ++ encodeNat c
encodeArg (ArgCon s c m)        = 14 :: encodeNat s ++ encodeNat c ++ encodeBits64LE m
encodeArg (ArgField s c f)      = 15 :: encodeNat s ++ encodeNat c ++ encodeNat f
encodeArg (ArgLambda c r)       = 16 :: encodeNat c ++ encodeNat r
encodeArg (ArgMemoDelay b r)    = 17 :: encodeBool b ++ encodeNat r
encodeArg (ArgMemoForce m l)    = 18 :: memoModeCode m :: encodeLoc l
encodeArg (ArgArrayBuild rk r)  = 19 :: encodeNat rk ++ encodeNat r
encodeArg (ArgArrayView rk)     = 20 :: encodeNat rk
encodeArg (ArgRange ax r)       = 21 :: axisKindCode ax :: encodeNat r
encodeArg (ArgReduce ac r)      = 22 :: acOpCode ac :: encodeNat r
encodeArg (ArgAlloc ak)         = [23, allocKindCode ak]
encodeArg (ArgLoad lm)          = [24, loadModeCode lm]
encodeArg (ArgStore sm)         = [25, storeModeCode sm]
encodeArg (ArgArrayUpdate r)    = 26 :: encodeNat r
encodeArg (ArgDrop dk)          = [27, dropKindCode dk]
encodeArg (ArgReuse s c m)      = 28 :: encodeNat s ++ encodeNat c ++ encodeBits64LE m
encodeArg (ArgHole hk)          = 29 :: encodeHoleKind hk
encodeArg (ArgFrame fk n)       = 30 :: frameKindCode fk :: encodeNat n
encodeArg (ArgBarrier sc)       = [31, memScopeCode sc]
encodeArg (ArgAtomic sc ch)     = [32, memScopeCode sc, cacheHintCode ch]
encodeArg (ArgMma sh dt)        = [33, mmaShapeCode sh, mmaDTypeCode dt]
encodeArg (ArgShuffle sm)       = [34, shuffleModeCode sm]
encodeArg (ArgAsyncCopy ak)     = [35, asyncCopyKindCode ak]

public export
decodeArg : List Bits8 -> Either String (ArgPayload, List Bits8)
decodeArg bs =
  bindE (decodeByte bs) $ \(tag, rest) =>
  case tag of
    0  => Right (ArgNone, rest)
    1  => bindE (decodeConst rest) $ \(c, r1) => Right (ArgConst c, r1)
    2  =>
      bindE (decodeNat rest) $ \(i, r1) =>
      bindE (decodeTag "ownership" ownershipFromCode r1) $ \(m, r2) =>
      Right (ArgParamSlot i m, r2)
    3  => bindE (decodeAluOp rest) $ \(a, r1) => Right (ArgAlu a, r1)
    4  => bindE (decodeTag "cast" castOpFromCode rest) $ \(c, r1) => Right (ArgCast c, r1)
    5  =>
      bindE (decodeTag "guard" guardKindFromCode rest) $ \(g, r1) =>
      bindE (decodeTag "crash" crashCauseFromCode r1) $ \(c, r2) =>
      bindE (decodeLoc r2) $ \(l, r3) =>
      Right (ArgGuard g c l, r3)
    6  =>
      bindE (decodeTag "crash" crashCauseFromCode rest) $ \(c, r1) =>
      bindE (decodeLoc r1) $ \(l, r2) =>
      Right (ArgCrash c l, r2)
    7  => bindE (decodeBool rest) $ \(b, r1) => Right (ArgUnreachable b, r1)
    8  => bindE (decodeNat rest) $ \(i, r1) => bindE (decodeString r1) $ \(nm, r2) => Right (ArgCall i nm, r2)
    9  => bindE (decodeNat rest) $ \(i, r1) => bindE (decodeString r1) $ \(nm, r2) => Right (ArgExtSym i nm, r2)
    10 => bindE (decodeNat rest) $ \(r, r1) => Right (ArgRegion r, r1)
    11 => bindE (decodeNat rest) $ \(r, r1) => Right (ArgJump r, r1)
    12 =>
      bindE (decodeList (decodePair decodeInteger decodeNat) rest) $ \(arms, r1) =>
      bindE (decodeNat r1) $ \(d, r2) =>
      Right (ArgSwitch arms d, r2)
    13 => bindE (decodeNat rest) $ \(r, r1) => bindE (decodeNat r1) $ \(c, r2) => Right (ArgWait r c, r2)
    14 =>
      bindE (decodeNat rest) $ \(s, r1) =>
      bindE (decodeNat r1) $ \(c, r2) =>
      bindE (decodeBits64LE r2) $ \(m, r3) =>
      Right (ArgCon s c m, r3)
    15 =>
      bindE (decodeNat rest) $ \(s, r1) =>
      bindE (decodeNat r1) $ \(c, r2) =>
      bindE (decodeNat r2) $ \(f, r3) =>
      Right (ArgField s c f, r3)
    16 => bindE (decodeNat rest) $ \(c, r1) => bindE (decodeNat r1) $ \(r, r2) => Right (ArgLambda c r, r2)
    17 => bindE (decodeBool rest) $ \(b, r1) => bindE (decodeNat r1) $ \(r, r2) => Right (ArgMemoDelay b r, r2)
    18 => bindE (decodeTag "memo" memoModeFromCode rest) $ \(m, r1) =>
          bindE (decodeLoc r1) $ \(l, r2) => Right (ArgMemoForce m l, r2)
    19 => bindE (decodeNat rest) $ \(rk, r1) => bindE (decodeNat r1) $ \(r, r2) => Right (ArgArrayBuild rk r, r2)
    20 => bindE (decodeNat rest) $ \(rk, r1) => Right (ArgArrayView rk, r1)
    21 =>
      bindE (decodeTag "axis" axisKindFromCode rest) $ \(ax, r1) =>
      bindE (decodeNat r1) $ \(r, r2) =>
      Right (ArgRange ax r, r2)
    22 =>
      bindE (decodeTag "acop" acOpFromCode rest) $ \(ac, r1) =>
      bindE (decodeNat r1) $ \(r, r2) =>
      Right (ArgReduce ac r, r2)
    23 => bindE (decodeTag "alloc" allocKindFromCode rest) $ \(ak, r1) => Right (ArgAlloc ak, r1)
    24 => bindE (decodeTag "load" loadModeFromCode rest) $ \(lm, r1) => Right (ArgLoad lm, r1)
    25 => bindE (decodeTag "store" storeModeFromCode rest) $ \(sm, r1) => Right (ArgStore sm, r1)
    26 => bindE (decodeNat rest) $ \(r, r1) => Right (ArgArrayUpdate r, r1)
    27 => bindE (decodeTag "drop" dropKindFromCode rest) $ \(dk, r1) => Right (ArgDrop dk, r1)
    28 =>
      bindE (decodeNat rest) $ \(s, r1) =>
      bindE (decodeNat r1) $ \(c, r2) =>
      bindE (decodeBits64LE r2) $ \(m, r3) =>
      Right (ArgReuse s c m, r3)
    29 => bindE (decodeHoleKind rest) $ \(hk, r1) => Right (ArgHole hk, r1)
    30 =>
      bindE (decodeTag "frame" frameKindFromCode rest) $ \(fk, r1) =>
      bindE (decodeNat r1) $ \(n, r2) =>
      Right (ArgFrame fk n, r2)
    31 => bindE (decodeTag "scope" memScopeFromCode rest) $ \(sc, r1) => Right (ArgBarrier sc, r1)
    32 =>
      bindE (decodeTag "scope" memScopeFromCode rest) $ \(sc, r1) =>
      bindE (decodeTag "cache" cacheHintFromCode r1) $ \(ch, r2) =>
      Right (ArgAtomic sc ch, r2)
    33 =>
      bindE (decodeTag "mma_shape" mmaShapeFromCode rest) $ \(sh, r1) =>
      bindE (decodeTag "mma_dtype" mmaDTypeFromCode r1) $ \(dt, r2) =>
      Right (ArgMma sh dt, r2)
    34 => bindE (decodeTag "shuffle" shuffleModeFromCode rest) $ \(sm, r1) => Right (ArgShuffle sm, r1)
    35 => bindE (decodeTag "async_copy" asyncCopyKindFromCode rest) $ \(ak, r1) => Right (ArgAsyncCopy ak, r1)
    _  => Left ("unknown ArgPayload tag " ++ show tag)

-- UOpNode, RegionNode, FnGraph

public export
encodeNode : UOpNode -> List Bits8
encodeNode nd =
     encodeNat nd.nodeId
  ++ [opCode nd.op]
  ++ encodeBits16LE nd.flags
  ++ encodeTy nd.ty
  ++ encodeNat nd.home
  ++ encodeList encodeNat nd.src
  ++ encodeArg nd.arg

public export
decodeInstruction : Op -> ArgPayload -> Either String Instruction
decodeInstruction OpConst (ArgConst x0) = Right (InstConst x0)
decodeInstruction OpParam (ArgParamSlot x0 x1) = Right (InstParam x0 x1)
decodeInstruction OpAlu (ArgAlu x0) = Right (InstAlu x0)
decodeInstruction OpCast (ArgCast x0) = Right (InstCast x0)
decodeInstruction OpWhere ArgNone = Right InstWhere
decodeInstruction OpGuard (ArgGuard x0 x1 x2) = Right (InstGuard x0 x1 x2)
decodeInstruction OpJoin (ArgRegion x0) = Right (InstJoin x0)
decodeInstruction OpLoop (ArgRegion x0) = Right (InstLoop x0)
decodeInstruction OpSwitch (ArgSwitch x0 x1) = Right (InstSwitch x0 x1)
decodeInstruction OpWait (ArgWait x0 x1) = Right (InstWait x0 x1)
decodeInstruction OpCon (ArgCon x0 x1 x2) = Right (InstCon x0 x1 x2)
decodeInstruction OpField (ArgField x0 x1 x2) = Right (InstField x0 x1 x2)
decodeInstruction OpTag ArgNone = Right InstTag
decodeInstruction OpLambda (ArgLambda x0 x1) = Right (InstLambda x0 x1)
decodeInstruction OpApply ArgNone = Right InstApply
decodeInstruction OpMemoDelay (ArgMemoDelay x0 x1) = Right (InstMemoDelay x0 x1)
decodeInstruction OpMemoForce (ArgMemoForce x0 x1) = Right (InstMemoForce x0 x1)
decodeInstruction OpArrayBuild (ArgArrayBuild x0 x1) = Right (InstArrayBuild x0 x1)
decodeInstruction OpArrayIndex ArgNone = Right InstArrayIndex
decodeInstruction OpArrayView (ArgArrayView x0) = Right (InstArrayView x0)
decodeInstruction OpRange (ArgRange x0 x1) = Right (InstRange x0 x1)
decodeInstruction OpReduce (ArgReduce x0 x1) = Right (InstReduce x0 x1)
decodeInstruction OpBarrier (ArgBarrier x0) = Right (InstBarrier x0)
decodeInstruction OpAlloc (ArgAlloc x0) = Right (InstAlloc x0)
decodeInstruction OpLoad (ArgLoad x0) = Right (InstLoad x0)
decodeInstruction OpStore (ArgStore x0) = Right (InstStore x0)
decodeInstruction OpExchange (ArgAtomic x0 x1) = Right (InstExchange x0 x1)
decodeInstruction OpMma (ArgMma x0 x1) = Right (InstMma x0 x1)
decodeInstruction OpArrayUpdate (ArgArrayUpdate x0) = Right (InstArrayUpdate x0)
decodeInstruction OpShuffle (ArgShuffle x0) = Right (InstShuffle x0)
decodeInstruction OpAsyncCopy (ArgAsyncCopy x0) = Right (InstAsyncCopy x0)
decodeInstruction OpDup ArgNone = Right InstDup
decodeInstruction OpDrop (ArgDrop x0) = Right (InstDrop x0)
decodeInstruction OpIsUnique ArgNone = Right InstIsUnique
decodeInstruction OpReset ArgNone = Right InstReset
decodeInstruction OpReuse (ArgReuse x0 x1 x2) = Right (InstReuse x0 x1 x2)
decodeInstruction OpHole (ArgHole x0) = Right (InstHole x0)
decodeInstruction OpFrameOp (ArgFrame x0 x1) = Right (InstFrameOp x0 x1)
decodeInstruction OpCall (ArgCall x0 x1) = Right (InstCall x0 x1)
decodeInstruction OpTailCall (ArgCall x0 x1) = Right (InstTailCall x0 x1)
decodeInstruction OpExtCall (ArgExtSym x0 x1) = Right (InstExtCall x0 x1)
decodeInstruction OpReturn ArgNone = Right InstReturn
decodeInstruction OpJump (ArgJump x0) = Right (InstJump x0)
decodeInstruction OpCrash (ArgCrash x0 x1) = Right (InstCrash x0 x1)
decodeInstruction OpUnreachable (ArgUnreachable x0) = Right (InstUnreachable x0)
decodeInstruction o _ = Left ("mismatched argument for " ++ show o)

public export
decodeNode : List Bits8 -> Either String (UOpNode, List Bits8)
decodeNode bs =
  bindE (decodeNat bs) $ \(nid, r1) =>
  bindE (decodeTag "op" opFromCode r1) $ \(op, r2) =>
  bindE (decodeBits16LE r2) $ \(fl, r3) =>
  bindE (decodeTy r3) $ \(t, r4) =>
  bindE (decodeNat r4) $ \(hm, r5) =>
  bindE (decodeList decodeNat r5) $ \(srcs, r6) =>
  bindE (decodeArg r6) $ \(a, r7) =>
  bindE (decodeInstruction op a) $ \ins =>
  Right (MkUOpNode nid fl t hm srcs ins, r7)

public export
encodeRegion : RegionNode -> List Bits8
encodeRegion rn =
     encodeNat rn.rgnId
  ++ encodeMaybe encodeNat rn.parent
  ++ [rgnKindCode rn.kind]
  ++ encodeList encodeNat rn.params
  ++ encodeList encodeNat rn.stmts
  ++ encodeNat rn.term

public export
decodeRegion : List Bits8 -> Either String (RegionNode, List Bits8)
decodeRegion bs =
  bindE (decodeNat bs) $ \(rid, r1) =>
  bindE (decodeMaybe decodeNat r1) $ \(par, r2) =>
  bindE (decodeTag "rgn_kind" rgnKindFromCode r2) $ \(knd, r3) =>
  bindE (decodeList decodeNat r3) $ \(ps, r4) =>
  bindE (decodeList decodeNat r4) $ \(ss, r5) =>
  bindE (decodeNat r5) $ \(tm, r6) =>
  Right (MkRegionNode rid par knd ps ss tm, r6)

public export
encodeFnBody : FnGraph -> List Bits8
encodeFnBody fg =
     encodeString fg.fnName
  ++ encodeList (encodePair encodeTy (\m => [ownershipCode m])) fg.params
  ++ encodeTy fg.retTy
  ++ encodeNat fg.root
  ++ encodeList encodeNode fg.nodes
  ++ encodeList encodeRegion fg.regions

public export
decodeFnBody : List Bits8 -> Either String (FnGraph, List Bits8)
decodeFnBody bs =
  bindE (decodeString bs) $ \(nm, r1) =>
  bindE (decodeList (decodePair decodeTy (decodeTag "ownership" ownershipFromCode)) r1) $ \(ps, r2) =>
  bindE (decodeTy r2) $ \(rt, r3) =>
  bindE (decodeNat r3) $ \(root, r4) =>
  bindE (decodeList decodeNode r4) $ \(nds, r5) =>
  bindE (decodeList decodeRegion r5) $ \(rgs, r6) =>
  Right (MkFnGraph nm ps rt root nds rgs, r6)

public export
encodeFn : FnGraph -> List Bits8
encodeFn fg = uirMagic ++ encodeFnBody fg

public export
decodeFn : List Bits8 -> Either String FnGraph
decodeFn (0x55 :: 0x49 :: 0x52 :: 0x01 :: rest) =
  bindE (decodeFnBody rest) $ \(fg, trailing) =>
  case trailing of
    [] => Right fg
    _  => Left "trailing bytes after FnGraph"
decodeFn _ = Left "bad UIR magic header"

||| Canonical module-level `.uir` binary container (`"UIRM"`, version 1) shared
||| between `compiler/front/` and `compiler/uop/`.
public export
uirModMagic : List Bits8
uirModMagic = [0x55, 0x49, 0x52, 0x4D, 0x01]

public export
record UIRModule where
  constructor MkUIRModule
  entryName : String
  sums      : List (Nat, List (List Ty))
  fns       : List FnGraph

public export
Eq UIRModule where
  a == b = a.entryName == b.entryName && a.sums == b.sums && a.fns == b.fns

public export
encodeSumDecl : (Nat, List (List Ty)) -> List Bits8
encodeSumDecl = encodePair encodeNat (encodeList (encodeList encodeTy))

public export
decodeSumDecl : List Bits8 -> Either String ((Nat, List (List Ty)), List Bits8)
decodeSumDecl = decodePair decodeNat (decodeList (decodeList decodeTy))

public export
encodeModule : UIRModule -> List Bits8
encodeModule m =
     uirModMagic
  ++ encodeString m.entryName
  ++ encodeList encodeSumDecl m.sums
  ++ encodeList encodeFnBody m.fns

public export
decodeModule : List Bits8 -> Either String UIRModule
decodeModule (0x55 :: 0x49 :: 0x52 :: 0x4D :: 0x01 :: rest) =
  bindE (decodeString rest) $ \(entry, r1) =>
  bindE (decodeList decodeSumDecl r1) $ \(sums, r2) =>
  bindE (decodeList decodeFnBody r2) $ \(fns, trailing) =>
  case trailing of
    [] => Right (MkUIRModule entry sums fns)
    _  => Left "trailing bytes after UIRModule"
decodeModule _ = Left "bad UIRM magic header"

-- Validated boundary decoders: parse untrusted wire bytes and verify all
-- structural, phase, dominance, closure-signature, and type invariants once
-- at the boundary before graphs enter trusted middle-end/emitter clients.

public export
decodeVerifiedFn : Phase -> TypeEnv -> List FnSig -> List Bits8 -> Either String VerifiedFn
decodeVerifiedFn ph tenv sigs bs =
  bindE (decodeFn bs) $ \fg =>
  case verifyFn ph tenv sigs fg of
    Left err => Left (show err)
    Right vf => Right vf

||| Cross-function closure-family consistency check over all functions in a
||| `UIRModule` (merges `closId` arg types, return type, and explicit-param
||| `OwnershipMode` compatibility across `m.fns`).
public export
verifyModuleClosures : UIRModule -> Either VerifyError ()
verifyModuleClosures m = verifyFnClosures m.fns

public export
decodeVerifiedModule : Phase -> List Bits8 -> Either String (UIRModule, List VerifiedFn)
decodeVerifiedModule ph bs =
  bindE (decodeModule bs) $ \m =>
  bindE (checkUniqueSums SS.empty m.sums) $ \_ =>
  bindE (checkUniqueFnNames SS.empty m.fns) $ \_ =>
  let ix = moduleVerifyIndex m.sums m.fns
  in bindE (verifyAll ix m.fns) $ \vfns =>
     case verifyModuleClosures m of
       Left err => Left (show err)
       Right () => Right (m, vfns)
  where
    checkUniqueSums : SS.SortedSet Nat -> List (Nat, List (List Ty)) -> Either String ()
    checkUniqueSums _ [] = Right ()
    checkUniqueSums seen ((sid, _) :: rest) =
      if SS.contains sid seen
        then Left ("duplicate sumId #" ++ show sid ++ " in UIRModule")
        else checkUniqueSums (SS.insert sid seen) rest

    checkUniqueFnNames : SS.SortedSet String -> List FnGraph -> Either String ()
    checkUniqueFnNames _ [] = Right ()
    checkUniqueFnNames seen (f :: rest) =
      if SS.contains f.fnName seen
        then Left ("duplicate function name @" ++ f.fnName ++ " in UIRModule")
        else checkUniqueFnNames (SS.insert f.fnName seen) rest

    verifyAll : VerifyIndex -> List FnGraph -> Either String (List VerifiedFn)
    verifyAll _  []        = Right []
    verifyAll ix (f :: fs) =
      case verifyFnWith ph ix f of
        Left err => Left (show (ErrInFunction f.fnName err))
        Right vf =>
          bindE (verifyAll ix fs) $ \rest =>
          Right (vf :: rest)
