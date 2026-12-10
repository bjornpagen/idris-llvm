-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact canonical binary `.uir` wire codec (magic `UIR\x01`).
|||
||| Defines the byte-level interchange contract between Idris (`compiler/front/`)
||| and C++ (`core/`), with total encoder/decoder pairs for every IR entity.
module UOp.Wire

import Data.Bits
import Data.List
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

-- Primitive byte-stream codecs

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

public export
encodeBits16LE : Bits16 -> List Bits8
encodeBits16LE v =
  let b0 : Bits8 = cast (v .&. 0xFF)
      b1 : Bits8 = cast ((v `div` 256) .&. 0xFF)
  in [b0, b1]

public export
decodeBits16LE : List Bits8 -> Either String (Bits16, List Bits8)
decodeBits16LE (b0 :: b1 :: bs) =
  let v : Bits16 = cast b0 + cast b1 * 256
  in Right (v, bs)
decodeBits16LE _ = Left "unexpected EOF reading u16"

public export
encodeBits64LE : Bits64 -> List Bits8
encodeBits64LE v = go 8 (cast {to = Integer} v)
  where
    go : Nat -> Integer -> List Bits8
    go Z _ = []
    go (S k) n = cast (n `mod` 256) :: go k (n `div` 256)

public export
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

||| Canonical unsigned LEB128-style varint over `Nat` (bounded by bit length).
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

public export
encodeNat : Nat -> List Bits8
encodeNat n = encodeBits64LE (cast {to = Bits64} (cast {to = Integer} n))

public export
decodeNat : List Bits8 -> Either String (Nat, List Bits8)
decodeNat bs = do
  (v, rest) <- decodeBits64LE bs
  Right (cast (cast {to = Integer} v), rest)

public export
encodeInteger : Integer -> List Bits8
encodeInteger x =
  let neg = x < 0
      mag = abs x
      cnt = magBytesCount mag
      bs  = encodeIntegerMag cnt mag
  in encodeBool neg ++ encodeNat cnt ++ bs

public export
decodeInteger : List Bits8 -> Either String (Integer, List Bits8)
decodeInteger bs = do
  (neg, bs1) <- decodeBool bs
  (cnt, bs2) <- decodeNat bs1
  (mag, bs3) <- readMag cnt 1 0 bs2
  Right (if neg then negate mag else mag, bs3)
  where
    readMag : Nat -> Integer -> Integer -> List Bits8 -> Either String (Integer, List Bits8)
    readMag Z _ acc rest = Right (acc, rest)
    readMag (S k) mul acc [] = Left "unexpected EOF reading integer magnitude"
    readMag (S k) mul acc (b :: rest) =
      readMag k (mul * 256) (acc + cast b * mul) rest

public export
encodeChar : Char -> List Bits8
encodeChar c = encodeNat (cast (ord c))

public export
decodeChar : List Bits8 -> Either String (Char, List Bits8)
decodeChar bs = do
  (cp, rest) <- decodeNat bs
  Right (chr (cast cp), rest)

public export
encodeList : (a -> List Bits8) -> List a -> List Bits8
encodeList f xs = encodeNat (length xs) ++ concatMap f xs

public export
decodeList : (List Bits8 -> Either String (a, List Bits8)) -> List Bits8 -> Either String (List a, List Bits8)
decodeList f bs = do
  (n, rest) <- decodeNat bs
  go n rest []
  where
    go : Nat -> List Bits8 -> List a -> Either String (List a, List Bits8)
    go Z r acc = Right (reverse acc, r)
    go (S k) r acc = do
      (x, r1) <- f r
      go k r1 (x :: acc)

public export
encodeString : String -> List Bits8
encodeString s = encodeList encodeChar (unpack s)

public export
decodeString : List Bits8 -> Either String (String, List Bits8)
decodeString bs = do
  (cs, rest) <- decodeList decodeChar bs
  Right (pack cs, rest)

public export
encodePair : (a -> List Bits8) -> (b -> List Bits8) -> (a, b) -> List Bits8
encodePair fa fb (x, y) = fa x ++ fb y

public export
decodePair : (List Bits8 -> Either String (a, List Bits8)) ->
             (List Bits8 -> Either String (b, List Bits8)) ->
             List Bits8 -> Either String ((a, b), List Bits8)
decodePair fa fb bs = do
  (x, bs1) <- fa bs
  (y, bs2) <- fb bs1
  Right ((x, y), bs2)

public export
encodeMaybe : (a -> List Bits8) -> Maybe a -> List Bits8
encodeMaybe _ Nothing  = [0]
encodeMaybe f (Just x) = 1 :: f x

public export
decodeMaybe : (List Bits8 -> Either String (a, List Bits8)) -> List Bits8 -> Either String (Maybe a, List Bits8)
decodeMaybe _ (0 :: bs) = Right (Nothing, bs)
decodeMaybe f (1 :: bs) = do
  (x, rest) <- f bs
  Right (Just x, rest)
decodeMaybe _ _ = Left "invalid maybe tag"

-- Enum wire codecs (single-source via `UOp.Bits`, `UOp.ExtSym`, `UOp.Op`)

decodeTag : String -> (Bits8 -> Maybe a) -> List Bits8 -> Either String (a, List Bits8)
decodeTag nm f bs = do
  (b, rest) <- decodeByte bs
  case f b of
    Nothing => Left ("invalid " ++ nm ++ " code " ++ show b)
    Just x  => Right (x, rest)

public export
encodeTy : Ty -> List Bits8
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

encodeTyElems []        = []
encodeTyElems (t :: ts) = encodeTy t ++ encodeTyElems ts

decodeTyBounded : Nat -> List Bits8 -> Either String (Ty, List Bits8)
decodeTyListBounded : Nat -> Nat -> List Bits8 -> List Ty -> Either String (List Ty, List Bits8)

decodeTyBounded Z _ = Left "type nesting bound exceeded"
decodeTyBounded (S k) bs = do
  (tag, rest) <- decodeByte bs
  case tag of
    0 => Right (TUnit, rest)
    1 => Right (TBool, rest)
    2 => do
      (w, r1) <- decodeTag "width" widthFromCode rest
      (s, r2) <- decodeTag "signed" signedFromCode r1
      Right (TInt w s, r2)
    3 => Right (TF64, rest)
    4 => Right (TChar, rest)
    5 => Right (TBig, rest)
    6 => Right (TStr, rest)
    7 => Right (TBuilder, rest)
    8 => Right (THandle, rest)
    9 => do (sid, r1) <- decodeNat rest; Right (TSum sid, r1)
    10 => do
      (n, r1) <- decodeNat rest
      (ts, r2) <- decodeTyListBounded k n r1 []
      Right (TProd ts, r2)
    11 => do
      (rk, r1) <- decodeNat rest
      (el, r2) <- decodeTyBounded k r1
      Right (TArray rk el, r2)
    12 => do
      (rk, r1) <- decodeNat rest
      (el, r2) <- decodeTyBounded k r1
      Right (TLArray rk el, r2)
    13 => Right (TBuffer, rest)
    14 => do (el, r1) <- decodeTyBounded k rest; Right (TIORef el, r1)
    15 => do (el, r1) <- decodeTyBounded k rest; Right (TIOArray el, r1)
    16 => do (cid, r1) <- decodeNat rest; Right (TClosure cid, r1)
    17 => do (el, r1) <- decodeTyBounded k rest; Right (TMemo el, r1)
    18 => do (el, r1) <- decodeTyBounded k rest; Right (THolePtr el, r1)
    19 => Right (TReuseTok, rest)
    20 => do (fid, r1) <- decodeNat rest; Right (TForeign fid, r1)
    _  => Left ("unknown Ty tag " ++ show tag)

decodeTyListBounded _ Z rest acc = Right (reverse acc, rest)
decodeTyListBounded k (S n) rest acc = do
  (t, r1) <- decodeTyBounded k rest
  decodeTyListBounded k n r1 (t :: acc)

public export
decodeTy : List Bits8 -> Either String (Ty, List Bits8)
decodeTy bs = decodeTyBounded (S (length bs)) bs

-- Loc, ConstVal, HoleKind, ArgPayload

public export
encodeLoc : Loc -> List Bits8
encodeLoc l = encodeString l.file ++ encodeNat l.line ++ encodeNat l.col

public export
decodeLoc : List Bits8 -> Either String (Loc, List Bits8)
decodeLoc bs = do
  (f, r1) <- decodeString bs
  (ln, r2) <- decodeNat r1
  (cl, r3) <- decodeNat r2
  Right (MkLoc f ln cl, r3)

public export
encodeConst : ConstVal -> List Bits8
encodeConst CUnit         = [0]
encodeConst (CBool b)     = 1 :: encodeBool b
encodeConst (CBits w s n) = 2 :: widthCode w :: signedCode s :: encodeInteger (maskBits w n)
encodeConst (CF64 bits)   = 3 :: encodeBits64LE bits
encodeConst (CChar c)     = 4 :: encodeChar c
encodeConst (CBig n)      = 5 :: encodeInteger n
encodeConst (CStr s)      = 6 :: encodeString s
encodeConst (CAtom s c)   = 7 :: encodeNat s ++ encodeNat c
encodeConst CEmptyBuilder = [8]
encodeConst CNullToken    = [9]

public export
decodeConst : List Bits8 -> Either String (ConstVal, List Bits8)
decodeConst bs = do
  (tag, rest) <- decodeByte bs
  case tag of
    0 => Right (CUnit, rest)
    1 => do (b, r1) <- decodeBool rest; Right (CBool b, r1)
    2 => do
      (w, r1) <- decodeTag "width" widthFromCode rest
      (s, r2) <- decodeTag "signed" signedFromCode r1
      (n, r3) <- decodeInteger r2
      Right (CBits w s n, r3)
    3 => do (bits, r1) <- decodeBits64LE rest; Right (CF64 bits, r1)
    4 => do (c, r1) <- decodeChar rest; Right (CChar c, r1)
    5 => do (n, r1) <- decodeInteger rest; Right (CBig n, r1)
    6 => do (s, r1) <- decodeString rest; Right (CStr s, r1)
    7 => do
      (s, r1) <- decodeNat rest
      (c, r2) <- decodeNat r1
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
decodeHoleKind bs = do
  (tag, rest) <- decodeByte bs
  case tag of
    0 => Right (HoleRoot, rest)
    1 => do (i, r1) <- decodeNat rest; Right (HoleField i, r1)
    2 => Right (HoleFill, rest)
    3 => Right (HoleTake, rest)
    _ => Left ("unknown HoleKind tag " ++ show tag)

public export
encodeArg : ArgPayload -> List Bits8
encodeArg ArgNone               = [0]
encodeArg (ArgConst c)          = 1 :: encodeConst c
encodeArg (ArgParamSlot i m)    = 2 :: encodeNat i ++ [ownershipCode m]
encodeArg (ArgAlu a)            = [3, aluOpCode a]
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
encodeArg (ArgMemoForce m)      = [18, memoModeCode m]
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

public export
decodeArg : List Bits8 -> Either String (ArgPayload, List Bits8)
decodeArg bs = do
  (tag, rest) <- decodeByte bs
  case tag of
    0  => Right (ArgNone, rest)
    1  => do (c, r1) <- decodeConst rest; Right (ArgConst c, r1)
    2  => do
      (i, r1) <- decodeNat rest
      (m, r2) <- decodeTag "ownership" ownershipFromCode r1
      Right (ArgParamSlot i m, r2)
    3  => do (a, r1) <- decodeTag "alu" aluOpFromCode rest; Right (ArgAlu a, r1)
    4  => do (c, r1) <- decodeTag "cast" castOpFromCode rest; Right (ArgCast c, r1)
    5  => do
      (g, r1) <- decodeTag "guard" guardKindFromCode rest
      (c, r2) <- decodeTag "crash" crashCauseFromCode r1
      (l, r3) <- decodeLoc r2
      Right (ArgGuard g c l, r3)
    6  => do
      (c, r1) <- decodeTag "crash" crashCauseFromCode rest
      (l, r2) <- decodeLoc r1
      Right (ArgCrash c l, r2)
    7  => do (b, r1) <- decodeBool rest; Right (ArgUnreachable b, r1)
    8  => do (i, r1) <- decodeNat rest; (nm, r2) <- decodeString r1; Right (ArgCall i nm, r2)
    9  => do (i, r1) <- decodeNat rest; (nm, r2) <- decodeString r1; Right (ArgExtSym i nm, r2)
    10 => do (r, r1) <- decodeNat rest; Right (ArgRegion r, r1)
    11 => do (r, r1) <- decodeNat rest; Right (ArgJump r, r1)
    12 => do
      (arms, r1) <- decodeList (decodePair decodeInteger decodeNat) rest
      (d, r2) <- decodeNat r1
      Right (ArgSwitch arms d, r2)
    13 => do (r, r1) <- decodeNat rest; (c, r2) <- decodeNat r1; Right (ArgWait r c, r2)
    14 => do
      (s, r1) <- decodeNat rest
      (c, r2) <- decodeNat r1
      (m, r3) <- decodeBits64LE r2
      Right (ArgCon s c m, r3)
    15 => do
      (s, r1) <- decodeNat rest
      (c, r2) <- decodeNat r1
      (f, r3) <- decodeNat r2
      Right (ArgField s c f, r3)
    16 => do (c, r1) <- decodeNat rest; (r, r2) <- decodeNat r1; Right (ArgLambda c r, r2)
    17 => do (b, r1) <- decodeBool rest; (r, r2) <- decodeNat r1; Right (ArgMemoDelay b r, r2)
    18 => do (m, r1) <- decodeTag "memo" memoModeFromCode rest; Right (ArgMemoForce m, r1)
    19 => do (rk, r1) <- decodeNat rest; (r, r2) <- decodeNat r1; Right (ArgArrayBuild rk r, r2)
    20 => do (rk, r1) <- decodeNat rest; Right (ArgArrayView rk, r1)
    21 => do
      (ax, r1) <- decodeTag "axis" axisKindFromCode rest
      (r, r2) <- decodeNat r1
      Right (ArgRange ax r, r2)
    22 => do
      (ac, r1) <- decodeTag "acop" acOpFromCode rest
      (r, r2) <- decodeNat r1
      Right (ArgReduce ac r, r2)
    23 => do (ak, r1) <- decodeTag "alloc" allocKindFromCode rest; Right (ArgAlloc ak, r1)
    24 => do (lm, r1) <- decodeTag "load" loadModeFromCode rest; Right (ArgLoad lm, r1)
    25 => do (sm, r1) <- decodeTag "store" storeModeFromCode rest; Right (ArgStore sm, r1)
    26 => do (r, r1) <- decodeNat rest; Right (ArgArrayUpdate r, r1)
    27 => do (dk, r1) <- decodeTag "drop" dropKindFromCode rest; Right (ArgDrop dk, r1)
    28 => do
      (s, r1) <- decodeNat rest
      (c, r2) <- decodeNat r1
      (m, r3) <- decodeBits64LE r2
      Right (ArgReuse s c m, r3)
    29 => do (hk, r1) <- decodeHoleKind rest; Right (ArgHole hk, r1)
    30 => do
      (fk, r1) <- decodeTag "frame" frameKindFromCode rest
      (n, r2) <- decodeNat r1
      Right (ArgFrame fk n, r2)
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
decodeNode : List Bits8 -> Either String (UOpNode, List Bits8)
decodeNode bs = do
  (nid, r1)  <- decodeNat bs
  (op, r2)   <- decodeTag "op" opFromCode r1
  (fl, r3)   <- decodeBits16LE r2
  (t, r4)    <- decodeTy r3
  (hm, r5)   <- decodeNat r4
  (srcs, r6) <- decodeList decodeNat r5
  (a, r7)    <- decodeArg r6
  Right (MkUOpNode nid op fl t hm srcs a, r7)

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
decodeRegion bs = do
  (rid, r1) <- decodeNat bs
  (par, r2) <- decodeMaybe decodeNat r1
  (knd, r3) <- decodeTag "rgn_kind" rgnKindFromCode r2
  (ps, r4)  <- decodeList decodeNat r3
  (ss, r5)  <- decodeList decodeNat r4
  (tm, r6)  <- decodeNat r5
  Right (MkRegionNode rid par knd ps ss tm, r6)

public export
encodeFn : FnGraph -> List Bits8
encodeFn fg =
     uirMagic
  ++ encodeString fg.fnName
  ++ encodeList (encodePair encodeTy (\m => [ownershipCode m])) fg.params
  ++ encodeTy fg.retTy
  ++ encodeNat fg.root
  ++ encodeList encodeNode fg.nodes
  ++ encodeList encodeRegion fg.regions

public export
decodeFn : List Bits8 -> Either String FnGraph
decodeFn (0x55 :: 0x49 :: 0x52 :: 0x01 :: rest) = do
  (nm, r1)   <- decodeString rest
  (ps, r2)   <- decodeList (decodePair decodeTy (decodeTag "ownership" ownershipFromCode)) r1
  (rt, r3)   <- decodeTy r2
  (root, r4) <- decodeNat r3
  (nds, r5)  <- decodeList decodeNode r4
  (rgs, r6)  <- decodeList decodeRegion r5
  case r6 of
    [] => Right (MkFnGraph nm ps rt root nds rgs)
    _  => Left "trailing bytes after FnGraph"
decodeFn _ = Left "bad UIR magic header"
