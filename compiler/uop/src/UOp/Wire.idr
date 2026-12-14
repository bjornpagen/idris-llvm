-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Canonical binary UIR codec with structural block arguments.
|||
||| Defines the byte-level interchange contract between `compiler/front/` and
||| `compiler/uop/`, with total encoder/decoder pairs for every IR entity.
module UOp.Wire

import Control.WellFounded
import Data.Bits
import Data.DPair
import Data.List
import Data.Nat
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

||| A function body has the same layout in every enclosing container.
public export
wireVersion : Bits8
wireVersion = 14

public export
uirMagic : List Bits8
uirMagic = [0x55, 0x49, 0x52, wireVersion]

public export
readWirePrefix : String -> List Bits8 -> List Bits8 -> Either String (List Bits8)
readWirePrefix _ [] bytes = Right bytes
readWirePrefix err (_ :: _) [] = Left err
readWirePrefix err (x :: xs) (b :: bs) =
  if x == b then readWirePrefix err xs bs else Left err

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

-- Each nonzero quotient is strictly smaller than the input. Use that
-- value as a structural bound, consuming one step per output byte.
export
encodeNat : Nat -> List Bits8
encodeNat n = go n (cast n)
  where
    go : Nat -> Integer -> List Bits8
    go Z _ = [0]
    go (S k) x = if x < 128 then [cast x]
                 else (cast (x `mod` 128) .|. 0x80) :: go k (x `div` 128)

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
      bs = encodeIntegerMag (cast mag) mag
  in encodeBool neg ++ encodeNat (length bs) ++ bs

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

encodeTy t@(TInt w s) = cast (tyTag t) :: [widthCode w, signedCode s]
encodeTy t@(TSum k) = cast (tyTag t) :: encodeNat k
encodeTy t@(TProd xs) = cast (tyTag t) :: encodeNat (length xs) ++ encodeTyElems xs
encodeTy t@(TArray r a) = cast (tyTag t) :: encodeNat r ++ encodeTy a
encodeTy t@(TLArray r a) = cast (tyTag t) :: encodeNat r ++ encodeTy a
encodeTy t@(TIORef a) = cast (tyTag t) :: encodeTy a
encodeTy t@(TIOArray a) = cast (tyTag t) :: encodeTy a
encodeTy t@(TClosure k) = cast (tyTag t) :: encodeNat k
encodeTy t@(TMemo a) = cast (tyTag t) :: encodeTy a
encodeTy t@(THolePtr a) = cast (tyTag t) :: encodeTy a
encodeTy t@(TPacked4 k) = cast (tyTag t) :: [packed4Code k]
encodeTy t@(TVec n a) = cast (tyTag t) :: encodeNat n ++ encodeTy a
encodeTy t = [cast (tyTag t)]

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

-- Loc, ConstVal, HoleKind, instruction fields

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
encodeFormation : Formation -> List Bits8
encodeFormation FreshCell = [0]
encodeFormation StaticCell = [1]
encodeFormation (OpenFields m _) = 2 :: encodeBits64LE m

public export
openFormation : Bits64 -> List Bits8 -> Either String (Formation, List Bits8)
openFormation m rest with (m == 0) proof empty
  _ | True = Left "empty field mask"
  _ | False = Right (OpenFields m empty, rest)

public export
decodeFormation : List Bits8 -> Either String (Formation, List Bits8)
decodeFormation (0 :: bs) = Right (FreshCell, bs)
decodeFormation (1 :: bs) = Right (StaticCell, bs)
decodeFormation (2 :: bs) = bindE (decodeBits64LE bs) $ \(m, rest) => openFormation m rest
decodeFormation _ = Left "invalid constructor formation"

public export
encodeReusePlan : ReusePlan -> List Bits8
encodeReusePlan (TryReuse m) = 0 :: encodeBits64LE m
encodeReusePlan RetagCell = [1]
encodeReusePlan (SameCtor m) = 2 :: encodeBits64LE m

public export
decodeReusePlan : List Bits8 -> Either String (ReusePlan, List Bits8)
decodeReusePlan (0 :: bs) = bindE (decodeBits64LE bs) $ \(m, rest) => Right (TryReuse m, rest)
decodeReusePlan (1 :: bs) = Right (RetagCell, bs)
decodeReusePlan (2 :: bs) = bindE (decodeBits64LE bs) $ \(m, rest) => Right (SameCtor m, rest)
decodeReusePlan _ = Left "invalid reuse plan"

public export
fpCode : FpContract -> Bits8
fpCode (MkFpContract a b c d e) =
  (if a then 1 else 0) .|. (if b then 2 else 0) .|. (if c then 4 else 0) .|.
  (if d then 8 else 0) .|. (if e then 16 else 0)

public export
fpFromCode : Bits8 -> Maybe FpContract
fpFromCode b =
  if b < 32 then Just (MkFpContract ((b .&. 1) /= 0) ((b .&. 2) /= 0)
                                    ((b .&. 4) /= 0) ((b .&. 8) /= 0) ((b .&. 16) /= 0))
            else Nothing

public export
encodeFields : Instruction -> List Bits8
encodeFields InstWhere = []
encodeFields InstTag = []
encodeFields InstApply = []
encodeFields InstArrayIndex = []
encodeFields InstDup = []
encodeFields InstIsUnique = []
encodeFields (InstReset ReleaseFields) = [0]
encodeFields (InstReset (TakeFields s c)) = 1 :: (encodeNat s ++ encodeNat c)
encodeFields InstReturn = []
encodeFields (InstConst c)          = encodeConst c
encodeFields (InstAlu a)            = encodeAluOp a
encodeFields (InstCast c)           = [castOpCode c]
encodeFields (InstGuard g c l)      = guardKindCode g :: crashCauseCode c :: encodeLoc l
encodeFields (InstCrash c l)        = crashCauseCode c :: encodeLoc l
encodeFields (InstCall nm)          = encodeString nm
encodeFields (InstTailCall nm)      = encodeString nm
encodeFields (InstExtCall (BuiltinCall s)) = encodeNat (S (symId s))
encodeFields (InstExtCall (RustCall key)) = encodeNat Z ++ encodeString key
encodeFields (InstJump r)           = encodeNat r
encodeFields (InstSwitch arms d)    = encodeList (encodePair encodeInteger encodeNat) arms ++ encodeNat d
encodeFields (InstCon s c m)        = encodeNat s ++ encodeNat c ++ encodeFormation m
encodeFields (InstField s c f)      = encodeNat s ++ encodeNat c ++ encodeNat f
encodeFields (InstLambda c r)       = encodeNat c ++ encodeNat r
encodeFields (InstMemoDelay b r)    = encodeBool b ++ encodeNat r
encodeFields (InstMemoForce l)      = encodeLoc l
encodeFields (InstArrayBuild rk r)  = encodeNat rk ++ encodeNat r
encodeFields (InstArrayView rk)     = encodeNat rk
encodeFields (InstRange ax r)       = axisKindCode ax :: encodeNat r
encodeFields (InstReduce ac fp r)   = acOpCode ac.operation :: fpCode fp :: (encodeTy ac.stateTy ++ encodeNat r)
encodeFields (InstAlloc ak)         = [allocKindCode ak]
encodeFields InstLoad = []
encodeFields InstStore = []
encodeFields (InstArrayUpdate r)    = encodeNat r
encodeFields (InstDrop dk)          = [dropKindCode dk]
encodeFields (InstReuse s c m)      = encodeNat s ++ encodeNat c ++ encodeReusePlan m
encodeFields (InstHole hk)          = encodeHoleKind hk
encodeFields (InstFrameOp fk n)       = frameKindCode fk :: encodeNat n
encodeFields (InstBarrier sc)       = [memScopeCode sc]
encodeFields (InstExchange sc ch)     = [memScopeCode sc, cacheHintCode ch]
encodeFields (InstShuffle sm)       = [shuffleModeCode sm]

public export
decodeFields : Op -> List Bits8 -> Either String (Instruction, List Bits8)
decodeFields op rest = case op of
    OpWhere => Right (InstWhere, rest)
    OpTag => Right (InstTag, rest)
    OpApply => Right (InstApply, rest)
    OpArrayIndex => Right (InstArrayIndex, rest)
    OpDup => Right (InstDup, rest)
    OpIsUnique => Right (InstIsUnique, rest)
    OpReset => case rest of
      0 :: r => Right (InstReset ReleaseFields, r)
      1 :: r => bindE (decodeNat r) $ \(s, r1) =>
                bindE (decodeNat r1) $ \(c, r2) =>
                Right (InstReset (TakeFields s c), r2)
      _ => Left "invalid reset disposition"
    OpReturn => Right (InstReturn, rest)
    OpConst => bindE (decodeConst rest) $ \(c, r1) => Right (InstConst c, r1)
    OpAlu => bindE (decodeAluOp rest) $ \(a, r1) => Right (InstAlu a, r1)
    OpCast => bindE (decodeTag "cast" castOpFromCode rest) $ \(c, r1) => Right (InstCast c, r1)
    OpGuard =>
      bindE (decodeTag "guard" guardKindFromCode rest) $ \(g, r1) =>
      bindE (decodeTag "crash" crashCauseFromCode r1) $ \(c, r2) =>
      bindE (decodeLoc r2) $ \(l, r3) =>
      Right (InstGuard g c l, r3)
    OpCrash =>
      bindE (decodeTag "crash" crashCauseFromCode rest) $ \(c, r1) =>
      bindE (decodeLoc r1) $ \(l, r2) =>
      Right (InstCrash c l, r2)
    OpCall => bindE (decodeString rest) $ \(nm, r1) => Right (InstCall nm, r1)
    OpTailCall => bindE (decodeString rest) $ \(nm, r1) => Right (InstTailCall nm, r1)
    OpExtCall => bindE (decodeNat rest) $ \(tag, r1) =>
      case tag of
        Z => bindE (decodeString r1) $ \(key, r2) => Right (InstExtCall (RustCall key), r2)
        S i => case symFromId i of
          Nothing => Left ("unknown runtime primitive #" ++ show i)
          Just s => Right (InstExtCall (BuiltinCall s), r1)
    OpJump => bindE (decodeNat rest) $ \(r, r1) => Right (InstJump r, r1)
    OpSwitch =>
      bindE (decodeList (decodePair decodeInteger decodeNat) rest) $ \(arms, r1) =>
      bindE (decodeNat r1) $ \(d, r2) =>
      Right (InstSwitch arms d, r2)
    OpCon =>
      bindE (decodeNat rest) $ \(s, r1) =>
      bindE (decodeNat r1) $ \(c, r2) =>
      bindE (decodeFormation r2) $ \(m, r3) =>
      Right (InstCon s c m, r3)
    OpField =>
      bindE (decodeNat rest) $ \(s, r1) =>
      bindE (decodeNat r1) $ \(c, r2) =>
      bindE (decodeNat r2) $ \(f, r3) =>
      Right (InstField s c f, r3)
    OpLambda => bindE (decodeNat rest) $ \(c, r1) => bindE (decodeNat r1) $ \(r, r2) => Right (InstLambda c r, r2)
    OpMemoDelay => bindE (decodeBool rest) $ \(b, r1) => bindE (decodeNat r1) $ \(r, r2) => Right (InstMemoDelay b r, r2)
    OpMemoForce => bindE (decodeLoc rest) $ \(l, r1) => Right (InstMemoForce l, r1)
    OpArrayBuild => bindE (decodeNat rest) $ \(rk, r1) => bindE (decodeNat r1) $ \(r, r2) => Right (InstArrayBuild rk r, r2)
    OpArrayView => bindE (decodeNat rest) $ \(rk, r1) => Right (InstArrayView rk, r1)
    OpRange =>
      bindE (decodeTag "axis" axisKindFromCode rest) $ \(ax, r1) =>
      bindE (decodeNat r1) $ \(r, r2) =>
      Right (InstRange ax r, r2)
    OpReduce =>
      bindE (decodeTag "acop" acOpFromCode rest) $ \(ac, r1) =>
      bindE (decodeTag "reduction arithmetic" fpFromCode r1) $ \(fp, more) =>
      bindE (decodeTy more) $ \(t, tail) =>
      bindE (decodeNat tail) $ \(r, r2) =>
      case scalarStep ac t of
        Just step => Right (InstReduce step fp r, r2)
        Nothing => Left "invalid reduction combiner for accumulator"
    OpAlloc => bindE (decodeTag "alloc" allocKindFromCode rest) $ \(ak, r1) => Right (InstAlloc ak, r1)
    OpLoad => Right (InstLoad, rest)
    OpStore => Right (InstStore, rest)
    OpArrayUpdate => bindE (decodeNat rest) $ \(r, r1) => Right (InstArrayUpdate r, r1)
    OpDrop => bindE (decodeTag "drop" dropKindFromCode rest) $ \(dk, r1) => Right (InstDrop dk, r1)
    OpReuse =>
      bindE (decodeNat rest) $ \(s, r1) =>
      bindE (decodeNat r1) $ \(c, r2) =>
      bindE (decodeReusePlan r2) $ \(m, r3) =>
      Right (InstReuse s c m, r3)
    OpHole => bindE (decodeHoleKind rest) $ \(hk, r1) => Right (InstHole hk, r1)
    OpFrameOp =>
      bindE (decodeTag "frame" frameKindFromCode rest) $ \(fk, r1) =>
      bindE (decodeNat r1) $ \(n, r2) =>
      Right (InstFrameOp fk n, r2)
    OpBarrier => bindE (decodeTag "scope" memScopeFromCode rest) $ \(sc, r1) => Right (InstBarrier sc, r1)
    OpExchange =>
      bindE (decodeTag "scope" memScopeFromCode rest) $ \(sc, r1) =>
      bindE (decodeTag "cache" cacheHintFromCode r1) $ \(ch, r2) =>
      Right (InstExchange sc ch, r2)
    OpShuffle => bindE (decodeTag "shuffle" shuffleModeFromCode rest) $ \(sm, r1) => Right (InstShuffle sm, r1)

-- Decode the payload before deciding if a result annotation exists.
-- A constructor already names its sum and a reduction carries its step.
public export
encodeResult : UOpNode -> List Bits8
encodeResult nd = case intrinsicResult nd.instr of
  Just _ => []
  Nothing => encodeTy nd.ty

public export
decodeResult : Instruction -> List Bits8 -> Either String (Ty, List Bits8)
decodeResult ins rest = case intrinsicResult ins of
  Just ty => Right (ty, rest)
  Nothing => decodeTy rest

public export
encodeNode : UOpNode -> List Bits8
encodeNode nd =
     encodeNat nd.nodeId
  ++ [opCode nd.op]
  ++ encodeNat nd.home
  ++ encodeList encodeNat nd.src
  ++ encodeFields nd.instr
  ++ encodeResult nd

public export
decodeNode : List Bits8 -> Either String (UOpNode, List Bits8)
decodeNode bs =
  bindE (decodeNat bs) $ \(nid, r1) =>
  bindE (decodeTag "op" opFromCode r1) $ \(op, r2) =>
  bindE (decodeNat r2) $ \(hm, r3) =>
  bindE (decodeList decodeNat r3) $ \(srcs, r4) =>
  bindE (decodeFields op r4) $ \(ins, r5) =>
  bindE (decodeResult ins r5) $ \(ty, r6) =>
  bindE (readNode nid ty hm srcs ins) $ \nd => Right (nd, r6)

public export
encodeParameter : (Ty, OwnershipMode) -> List Bits8
encodeParameter (t, m) = encodeTy t ++ [ownershipCode m]

public export
decodeParameter : List Bits8 -> Either String ((Ty, OwnershipMode), List Bits8)
decodeParameter bs =
  bindE (decodeTy bs) $ \(ty, r) =>
  bindE (decodeTag "ownership" ownershipFromCode r) $ \(mode, rest) =>
  Right ((ty, mode), rest)

public export
encodeClosSig : ClosSig -> List Bits8
encodeClosSig sig = encodeList encodeParameter sig.argParams ++ encodeTy sig.resTy

public export
decodeClosSig : List Bits8 -> Either String (ClosSig, List Bits8)
decodeClosSig bs =
  bindE (decodeList decodeParameter bs) $ \(ps, r) =>
  bindE (decodeTy r) $ \(ty, rest) =>
  Right (MkClosSig ps ty, rest)

||| The enclosing block and argument order determine home and slot.
||| The root's arguments are also the entire parameter signature.
public export
encodeBlockArg : BlockArg -> List Bits8
encodeBlockArg (MkBlockArg arg ty mode) =
  encodeNat arg ++ encodeParameter (ty, mode)

public export
decodeBlockArg : List Bits8 -> Either String (BlockArg, List Bits8)
decodeBlockArg bs =
  bindE (decodeNat bs) $ \(arg, r1) =>
  bindE (decodeParameter r1) $ \((ty, mode), r2) =>
  Right (MkBlockArg arg ty mode, r2)

public export
encodeRegion : RegionNode -> List Bits8
encodeRegion rn =
     encodeNat rn.rgnId
  ++ encodeMaybe encodeNat rn.parent
  ++ [rgnKindCode rn.kind]
  ++ encodeList encodeBlockArg rn.args
  ++ encodeList (encodePair encodeNat encodeNat) rn.decls
  ++ encodeList encodeNat rn.stmts
  ++ encodeNat rn.term

public export
decodeRegion : List Bits8 -> Either String (RegionNode, List Bits8)
decodeRegion bs =
  bindE (decodeNat bs) $ \(rid, r1) =>
  bindE (decodeMaybe decodeNat r1) $ \(par, r2) =>
  bindE (decodeTag "rgn_kind" rgnKindFromCode r2) $ \(knd, r3) =>
  bindE (decodeList decodeBlockArg r3) $ \(args, r4) =>
  bindE (decodeList (decodePair decodeNat decodeNat) r4) $ \(decls, r5) =>
  bindE (decodeList decodeNat r5) $ \(ss, r6) =>
  bindE (decodeNat r6) $ \(tm, r7) =>
  Right (MkRegionNode rid par knd args decls ss tm, r7)

public export
encodeFnBody : FnGraph -> List Bits8
encodeFnBody fg =
     encodeString fg.fnName
  ++ encodeTy fg.retTy
  ++ encodeNat fg.root
  ++ encodeList encodeNode fg.nodes
  ++ encodeList encodeRegion fg.regions

public export
decodeFnBody : List Bits8 -> Either String (FnGraph, List Bits8)
decodeFnBody bs =
  bindE (decodeString bs) $ \(nm, r1) =>
  bindE (decodeTy r1) $ \(rt, r2) =>
  bindE (decodeNat r2) $ \(root, r3) =>
  bindE (decodeList decodeNode r3) $ \(nds, r4) =>
  bindE (decodeList decodeRegion r4) $ \(rgs, r5) =>
  Right (MkFnGraph nm rt root nds rgs, r5)

public export
encodeFn : FnGraph -> List Bits8
encodeFn fg = uirMagic ++ encodeFnBody fg

public export
decodeFn : List Bits8 -> Either String FnGraph
decodeFn bytes =
  bindE (readWirePrefix "invalid UIR magic or version" uirMagic bytes) $ \rest =>
  bindE (decodeFnBody rest) $ \(fg, trailing) =>
  case trailing of
    [] => Right fg
    _  => Left "trailing bytes after FnGraph"

||| Canonical module-level `.uir` binary container (`"UIRM"`) shared
||| between `compiler/front/` and `compiler/uop/`.
public export
uirModMagic : List Bits8
uirModMagic = [0x55, 0x49, 0x52, 0x4D, wireVersion]

public export
encodeSumDecl : (Nat, List (List Ty)) -> List Bits8
encodeSumDecl = encodePair encodeNat (encodeList (encodeList encodeTy))

public export
decodeSumDecl : List Bits8 -> Either String ((Nat, List (List Ty)), List Bits8)
decodeSumDecl = decodePair decodeNat (decodeList (decodeList decodeTy))

||| Frame the module's function bodies. A buffered writer can emit the
||| header with an empty tail, then encode one function at a time.
public export
encodeModuleHeader : UIRModule -> List Bits8 -> List Bits8
encodeModuleHeader m bodies =
     uirModMagic
  ++ encodeString m.entryName
  ++ encodeList encodeSumDecl m.sums
  ++ encodeList encodeClosSig m.closures
  ++ encodeNat (length m.fns)
  ++ bodies

public export
encodeModule : UIRModule -> List Bits8
encodeModule m = encodeModuleHeader m (encodeListElems encodeFnBody m.fns)

public export
decodeModule : List Bits8 -> Either String UIRModule
decodeModule bytes =
  bindE (readWirePrefix "invalid UIRM magic or version" uirModMagic bytes) $ \rest =>
  bindE (decodeString rest) $ \(entry, r1) =>
  bindE (decodeList decodeSumDecl r1) $ \(sums, r2) =>
  bindE (decodeList decodeClosSig r2) $ \(families, r3) =>
  bindE (decodeList decodeFnBody r3) $ \(fns, trailing) =>
  case trailing of
    [] => Right (MkUIRModule entry sums families fns)
    _  => Left "trailing bytes after UIRModule"

||| Linkage certifies the exact signatures and graph list. Entry selection
||| is specific to an executable or library and is checked by admitSource.
public export
record VerifiedModule (0 ph : Phase) (0 imports : RustRegistry) where
  constructor MkVerifiedModule
  mod : UIRModule
  0 linked : LinkedProof ph imports mod

export
verifyModule : (ph : Phase) -> (imports : RustRegistry) -> UIRModule -> Either VerifyError (VerifiedModule ph imports)
verifyModule ph imports m = do
  ok <- checkLinked ph imports m
  Right (MkVerifiedModule m ok)

public export
decodeVerifiedFn : Phase -> TypeEnv -> ClosEnv -> List FnSig -> List Bits8 -> Either String VerifiedFn
decodeVerifiedFn ph tenv closures sigs bs =
  bindE (decodeFn bs) $ \fg =>
  case verifyFn ph tenv closures sigs fg of
    Left err => Left (show err)
    Right vf => Right vf

export
decodeVerifiedModule : (ph : Phase) -> (imports : RustRegistry) -> List Bits8 ->
                       Either String (VerifiedModule ph imports)
decodeVerifiedModule ph imports bs = do
  m <- decodeModule bs
  Right checked <- pure (verifyModule ph imports m) | Left e => Left (show e)
  Right checked

public export
data Product = ProgramImage | LibraryImage (List Bits8)

||| Only programs enter through a nullary call. Libraries keep the parameter
||| and result types of the first export, checked against the ABI at emission.
export
imageEntry : Product -> String -> (a -> List (Ty, OwnershipMode)) -> Maybe a -> Either String a
imageEntry _ "" _ _ = Left "missing entry name"
imageEntry _ name _ Nothing = Left ("missing entry function @" ++ name)
imageEntry ProgramImage name params (Just fn) =
  case params fn of
    [] => Right fn
    _ => Left ("program entry @" ++ name ++ " requires arguments")
imageEntry (LibraryImage _) _ _ (Just fn) = Right fn

||| Both lowering and replay use the actual import registry and the same
||| function index for resolving the entry, calls and closure families.
export
data SourceGraph : (0 imports : RustRegistry) -> Type where
  Admitted : Product -> String -> VerifiedModule PhPreDefunc imports -> SourceGraph imports

export
(.product) : SourceGraph imports -> Product
(.product) (Admitted p _ _) = p

export
(.origin) : SourceGraph imports -> String
(.origin) (Admitted _ name _) = name

export
(.input) : SourceGraph imports -> VerifiedModule PhPreDefunc imports
(.input) (Admitted _ _ m) = m

export
admitSource : (imports : RustRegistry) -> Product -> String -> UIRModule ->
              Either String (SourceGraph imports)
admitSource imports product source m with (moduleVerifyIndex imports m) proof indexed
  _ | Left e = Left (show e)
  _ | Right ix = do
    _ <- imageEntry product m.entryName (.params) (signatureAt ix m.entryName)
    Right linked <- pure (checkIndexed PhPreDefunc imports m ix indexed)
      | Left e => Left (show e)
    Right (Admitted product source (MkVerifiedModule m linked))
