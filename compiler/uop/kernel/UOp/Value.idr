-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| What the scalar operations compute on constants. Only a result that is the
||| same on every machine is written down: no rounded floating-point one is.
module UOp.Value

import Data.Bits
import Data.List.Quantifiers
import UOp.Bits
import UOp.Op
import UOp.Literal
import UOp.Types

%default total

||| The constants of each type. No scalar operation reads what a unit, a text
||| or an atom holds.
data Value : Ty -> Type where
  VUnit : Value TUnit
  VBool : Bool -> Value TBool
  VBits : (w : Width) -> (s : Signedness) -> BitsWord w -> Value (TInt w s)
  VF64  : Bits64 -> Value TF64
  VChar : Char -> Value TChar
  VFin  : (bound : Bits64) -> (val : Bits64) -> Value (TFin bound)
  VBig  : Integer -> Value TBig
  VStr  : Value TStr
  VAtom : Value (TSum sid)

word : (w : Width) -> (s : Signedness) -> Integer -> Value (TInt w s)
word w s x = VBits w s (bitsWord w x)

onWord : (Width -> Integer -> Integer) -> Value (TInt w s) -> Maybe (Value (TInt w s))
onWord f (VBits w s a) = Just (word w s (f w (rawBits a)))

onWords : (Width -> Signedness -> Integer -> Integer -> Integer) -> Value (TInt w s) -> Value (TInt w s) -> Maybe (Value (TInt w s))
onWords f (VBits w s a) (VBits _ _ b) = Just (word w s (f w s (rawBits a) (rawBits b)))

testWords : (Width -> Integer -> Integer -> Bool) -> Value (TInt w s) -> Value (TInt w s) -> Maybe (Value TBool)
testWords f (VBits w _ a) (VBits _ _ b) = Just (VBool (f w (rawBits a) (rawBits b)))

-- Numeric equality differs from literal identity for signed zero and NaNs.
numericF64Eq : Bits64 -> Bits64 -> Bool
numericF64Eq a b =
  let x = a .&. doubleMagMask
      y = b .&. doubleMagMask in
  x <= doubleExpMask && y <= doubleExpMask && (a == b || (x == 0 && y == 0))

alu1 : AluUnaryTyping op a t -> Value a -> Maybe (Value t)
alu1 (AUTInt op) v = case op of
  AluNeg    => onWord bitNeg v
  AluBitNot => onWord bitNot v
  AluPopcnt => onWord bitPopcnt v
  AluClz    => onWord bitClz v
  AluCtz    => onWord bitCtz v
  AluBswap  => onWord bitBswap v
  _         => Nothing
alu1 AUTNot (VBool b) = Just (VBool (not b))
alu1 (AUTFloat AluFNeg) (VF64 x) = Just (VF64 (xor x doubleSignBit))
alu1 _ _ = Nothing

alu2 : AluBinTyping op a b t -> Value a -> Value b -> Maybe (Value t)
alu2 (ABTInt op) a b = case op of
  AluAdd   => onWords (\w, _ => bitAdd w) a b
  AluSub   => onWords (\w, _ => bitSub w) a b
  AluMul   => onWords (\w, _ => bitMul w) a b
  AluAnd   => onWords (\w, _ => bitAnd w) a b
  AluOr    => onWords (\w, _ => bitOr w) a b
  AluXor   => onWords (\w, _ => bitXor w) a b
  AluRotl  => onWords (\w, _ => bitRotl w) a b
  AluMulHi => onWords bitMulHi a b
  _        => Nothing
alu2 (ABTIntOrFloatInt AluMin) a b = onWords bitMin a b
alu2 (ABTIntOrFloatInt AluMax) a b = onWords bitMax a b
alu2 (ABTShift AluShlS Signed)   a b = onWords bitShl a b
alu2 (ABTShift AluShlU Unsigned) a b = onWords bitShl a b
alu2 (ABTShift AluShrS Signed)   a b = onWords bitShr a b
alu2 (ABTShift AluShrU Unsigned) a b = onWords bitShr a b
alu2 (ABTEqNeInt AluEq) a b = testWords bitEq a b
alu2 (ABTEqNeInt AluNe) a b = testWords (\w, x, y => not (bitEq w x y)) a b
alu2 (ABTEqNeBool AluEq) (VBool a) (VBool b) = Just (VBool (a == b))
alu2 (ABTEqNeBool AluNe) (VBool a) (VBool b) = Just (VBool (a /= b))
alu2 (ABTEqNeChar AluEq) (VChar a) (VChar b) = Just (VBool (a == b))
alu2 (ABTEqNeChar AluNe) (VChar a) (VChar b) = Just (VBool (a /= b))
alu2 (ABTEqNeFin AluEq) (VFin _ a) (VFin _ b) = Just (VBool (a == b))
alu2 (ABTEqNeFin AluNe) (VFin _ a) (VFin _ b) = Just (VBool (a /= b))
alu2 (ABTSignedCmp AluSLt Signed)   a b = testWords bitSLt a b
alu2 (ABTSignedCmp AluSLe Signed)   a b = testWords bitSLe a b
alu2 (ABTSignedCmp AluULt Unsigned) a b = testWords bitULt a b
alu2 (ABTSignedCmp AluULe Unsigned) a b = testWords bitULe a b
alu2 (ABTFloatCmp AluFEq) (VF64 a) (VF64 b) = Just (VBool (numericF64Eq a b))
alu2 (ABTFloatCmp AluFNe) (VF64 a) (VF64 b) = Just (VBool (not (numericF64Eq a b)))
alu2 _ _ _ = Nothing

divide : AluOp -> Value (TInt w s) -> Value (TInt w s) -> Maybe (Value (TInt w s))
divide op (VBits w s a) (VBits _ _ b) = nonZeroWord b >>= \nz => case op of
  AluUDiv      => Just (VBits w s (bitUDivChecked w a nz))
  AluURem      => Just (VBits w s (bitURemChecked w a nz))
  AluEuclidDiv => Just (VBits w s (fst (bitEuclidDivModChecked w a nz)))
  AluEuclidMod => Just (VBits w s (snd (bitEuclidDivModChecked w a nz)))
  _            => Nothing

alu3 : {op : AluOp} -> AluTernaryTyping op a b c t -> Value a -> Value b -> Value c -> Maybe (Value t)
alu3 {op = AluLop3 imm} ATTLop3 (VBits w s a) (VBits _ _ b) (VBits _ _ c) = Just (word w s (bitLop3 w imm (rawBits a) (rawBits b) (rawBits c)))
alu3 ATTPrmt (VBits _ s a) (VBits _ _ b) (VBits _ _ c) = Just (word W32 s (bitPrmt (rawBits a) (rawBits b) (rawBits c)))
alu3 _ _ _ _ = Nothing

scalarAlu : {op : AluOp} -> AluTyping op ts t -> All Value ts -> Maybe (Value t)
scalarAlu (ATUnary ty) [a] = alu1 ty a
scalarAlu (ATBin ty) [a, b] = alu2 ty a b
scalarAlu (ATDiv (ADTDiv op _)) [a, b] = divide op a b
scalarAlu (ATTernary ty) [a, b, c] = alu3 ty a b c

bitcast : {b : Ty} -> CanBitcast a b -> Value a -> Maybe (Value b)
bitcast BitcastFinUInt (VFin bound x) = Just (word (finBoundWidth bound) Unsigned (cast x))
bitcast BitcastCharU32 (VChar c)      = Just (word W32 Unsigned (cast (ord c)))
bitcast BitcastI64F64  (VBits _ _ x)  = Just (VF64 (cast (rawBits x)))
bitcast BitcastIntSign (VBits w _ x) {b = TInt _ s} = Just (VBits w s x)
bitcast BitcastF64I64  (VF64 x)      {b = TInt _ s} = Just (word W64 s (cast x))
bitcast _ _ = Nothing

finite : {w : Width} -> {s : Signedness} -> Value a -> Maybe (Value (TInt w s))
finite (VF64 x) = word w s <$> finiteF64ToBits w x
finite _ = Nothing

scalarCast : {b : Ty} -> CastTyping op a b -> Value a -> Maybe (Value b)
scalarCast (CTBitcast ok) v = bitcast ok v
scalarCast CTUIntFin (VBits _ _ x) {b = TFin bound} =
  let v : Bits64 = cast (rawBits x) in toMaybe (v < bound) (VFin bound v)
scalarCast CTZExt (VBits w1 _ x) {b = TInt w2 s} = Just (word w2 s (castZExtBits w1 w2 (rawBits x)))
scalarCast CTSExt (VBits w1 _ x) {b = TInt w2 s} = Just (word w2 s (castSExtBits w1 w2 (rawBits x)))
scalarCast CTTrunc (VBits w1 _ x) {b = TInt w2 s} = Just (word w2 s (castTruncBits w1 w2 (rawBits x)))
scalarCast CTNumWiden (VBits w s x) = Just (VBig (interpWord w s x))
scalarCast CTFinWiden (VFin _ x) = Just (VBig (cast x))
scalarCast CTIntChar (VBits w s x) = Just (VChar (chr (cast (intToCharCode w s (rawBits x)))))
scalarCast CTNumNarrow (VBig n) {b = TInt w s} = Just (word w s n)
scalarCast CTFPToSI v {b = TInt _ _} = finite v
scalarCast CTFPToUI v {b = TInt _ _} = finite v
scalarCast _ _ = Nothing

constant : (c : ConstVal) -> Value (constTy c)
constant CUnit         = VUnit
constant (CBool b)     = VBool b
constant (CBits w s n) = word w s n
constant (CF64 bits)   = VF64 bits
constant (CChar c)     = VChar c
constant (CBig n)      = VBig n
constant (CStr _)      = VStr
constant (CAtom _ _)   = VAtom
constant (CFin b v)    = VFin b v

written : Value t -> Maybe ConstVal
written (VBits w s n) = Just (canonicalBits w s (rawBits n))
written (VBool b) = Just (CBool b)
written (VChar c) = Just (CChar c)
written (VFin b v) = toMaybe (isValidFinBound b && v < b) (CFin b v)
written (VBig n) = Just (CBig n)
written (VF64 b) = Just (CF64 b)
written _ = Nothing

constants : (cs : List ConstVal) -> All Value (map UOp.Literal.constTy cs)
constants [] = []
constants (c :: cs) = constant c :: constants cs

finConstInRange : ConstVal -> Bool
finConstInRange (CFin b v) = isValidFinBound b && v < b
finConstInRange _          = True

public export
foldAlu : AluOp -> Ty -> List ConstVal -> Maybe ConstVal
foldAlu op t cs =
  if all finConstInRange cs
    then decideAluTyping op (map constTy cs) t >>= \ty => scalarAlu ty (constants cs) >>= written
    else Nothing

public export
foldCast : CastOp -> Ty -> ConstVal -> Maybe ConstVal
foldCast op t c =
  if finConstInRange c
    then decideCastTyping op (constTy c) t >>= \ty => scalarCast ty (constant c) >>= written
    else Nothing
