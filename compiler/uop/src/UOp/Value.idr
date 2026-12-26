-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Values by type, and what the scalar operations compute on them. The
||| evaluator and the constant folder both read this one definition.
module UOp.Value

import Data.Bits
import Data.List.Quantifiers
import Data.Vect
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

||| What an object of the heap holds. An address says which, so no access can
||| take one object for another.
public export
data Kind = Cells | Arrays Ty | Memos Ty | Holes

||| Two kinds that are one. An address and an object meet here.
public export
sameKind : (a, b : Kind) -> Maybe (a = b)
sameKind Cells Cells = Just Refl
sameKind Holes Holes = Just Refl
sameKind (Arrays a) (Arrays b) = case decEqTy a b of
  Yes Refl => Just Refl
  No _     => Nothing
sameKind (Memos a) (Memos b) = case decEqTy a b of
  Yes Refl => Just Refl
  No _     => Nothing
sameKind _ _ = Nothing

||| One numbering serves every kind, so a number names one object for good.
public export
record Addr (0 k : Kind) where
  constructor At
  number : Nat

public export
Eq (Addr k) where
  a == b = a.number == b.number

public export
Show (Addr k) where
  show a = "@" ++ show a.number

||| The types whose value is a row of elements in the heap.
public export
data Row : Ty -> Ty -> Type where
  OfArray  : Row (TLArray n e) e
  OfShared : Row (TIOArray e) e
  OfRef    : Row (TIORef e) e
  OfBuffer : Row TBuffer (TInt W8 Unsigned)

||| The values of each type. A sum's type names the sum, not the constructor or
||| its fields, and a function's type names its family, not its body. What comes
||| out of a cell, a destination or a closure is therefore a value with its type.
public export
data Value : Ty -> Type

||| A value with its type.
public export
Val : Type
Val = DPair Ty Value

data Value : Ty -> Type where
  VUnit    : Value TUnit
  VBool    : Bool -> Value TBool
  VBits    : (w : Width) -> (s : Signedness) -> BitsWord w -> Value (TInt w s)
  VF64     : Bits64 -> Value TF64
  VF32     : Bits32 -> Value TF32
  VF16     : Bits16 -> Value TF16
  VBF16    : Bits16 -> Value TBF16
  VChar    : Char -> Value TChar
  VFin     : (bound : Bits64) -> (val : Bits64) -> Value (TFin bound)
  VBig     : Integer -> Value TBig
  VStr     : List Char -> Value TStr
  VBuilder : List Char -> Value TBuilder
  ||| A constructor without a cell: it has no fields, or its sum is never counted.
  VPlain   : (sumId : Nat) -> (ctorId : Nat) -> List Val -> Value (TSum sumId)
  VCell    : Addr Cells -> Value (TSum sumId)
  VArray   : {e : Ty} -> Row t e -> Addr (Arrays e) -> Value t
  ||| Borrowed coordinates over a backing row, each extent with its stride.
  VView    : {e : Ty} -> Addr (Arrays e) -> Integer -> Vect n (Integer, Integer) -> Value (TArray n e)
  VHole    : Addr Holes -> Value (THolePtr t)
  VMemo    : Addr (Memos t) -> Value (TMemo t)
  -- A body number is local to its creator, even after a call returns.
  VClosure : FnGraph -> RegionId -> List Val -> Value (TClosure c)
  VToken   : Maybe (Addr Cells) -> Value TReuseTok

||| A normalized fixed-width integer.
public export
word : (w : Width) -> (s : Signedness) -> Integer -> Value (TInt w s)
word w s x = VBits w s (bitsWord w x)

public export
mkVBits : Width -> Signedness -> Integer -> Val
mkVBits w s x = (TInt w s ** word w s x)

||| The number that a word stands for under its type's sign.
public export
number : Value (TInt w s) -> Integer
number (VBits w s x) = interpWord w s x

public export
eqVal : Val -> Val -> Bool
eqValList : List Val -> List Val -> Bool

eqVal (_ ** VUnit) (_ ** VUnit) = True
eqVal (_ ** VBool a) (_ ** VBool b) = a == b
eqVal (_ ** VBits w s a) (_ ** VBits v q b) = w == v && s == q && rawBits a == rawBits b
eqVal (_ ** VF64 a) (_ ** VF64 b) = eqF64Bits a b
eqVal (_ ** VF32 a) (_ ** VF32 b) = a == b
eqVal (_ ** VF16 a) (_ ** VF16 b) = a == b
eqVal (_ ** VBF16 a) (_ ** VBF16 b) = a == b
eqVal (_ ** VChar a) (_ ** VChar b) = a == b
eqVal (_ ** VFin m a) (_ ** VFin n b) = m == n && a == b
eqVal (_ ** VBig a) (_ ** VBig b) = a == b
eqVal (_ ** VStr a) (_ ** VStr b) = a == b
eqVal (_ ** VBuilder a) (_ ** VBuilder b) = a == b
eqVal (_ ** VPlain s c xs) (_ ** VPlain t d ys) = s == t && c == d && eqValList xs ys
eqVal (TSum s ** VCell a) (TSum t ** VCell b) = s == t && a == b
eqVal (t ** VArray _ a) (u ** VArray _ b) = t == u && a.number == b.number
eqVal (TArray _ e ** VView a o xs) (TArray _ d ** VView b p ys) = e == d && a.number == b.number && o == p && toList xs == toList ys
eqVal (THolePtr t ** VHole a) (THolePtr u ** VHole b) = t == u && a == b
eqVal (TMemo t ** VMemo a) (TMemo u ** VMemo b) = t == u && a.number == b.number
eqVal (TClosure c ** VClosure f r xs) (TClosure d ** VClosure g q ys) = c == d && r == q && f == g && eqValList xs ys
eqVal (_ ** VToken a) (_ ** VToken b) = a == b
eqVal _ _ = False

eqValList [] [] = True
eqValList (x :: xs) (y :: ys) = eqVal x y && eqValList xs ys
eqValList _ _ = False

public export
Eq (DPair Ty Value) where
  (==) = eqVal

public export
Show (Value t) where
  show VUnit = "()"
  show (VBool b) = show b
  show (VBits w s n) = show s ++ show w ++ "#" ++ show (interpWord w s n)
  show (VF64 b) = "f64@0x" ++ show b
  show (VF32 b) = "f32@0x" ++ show b
  show (VF16 b) = "f16@0x" ++ show b
  show (VBF16 b) = "bf16@0x" ++ show b
  show (VChar c) = show c
  show (VFin b v) = "fin<" ++ show b ++ ">#" ++ show v
  show (VBig n) = "big#" ++ show n
  show (VStr s) = "\"" ++ pack s ++ "\""
  show (VBuilder s) = "builder(\"" ++ pack s ++ "\")"
  show (VPlain sid cid _) = "atom#" ++ show sid ++ "." ++ show cid
  show (VCell a) = "cell" ++ show a
  show (VArray _ a) = "arr" ++ show a
  show (VView a off _) = "view" ++ show a ++ "+" ++ show off
  show (VHole a) = "hole" ++ show a
  show (VMemo a) = "memo" ++ show a
  show (VClosure fg r _) = "clos@" ++ fg.fnName ++ ".r" ++ show r
  show (VToken Nothing) = "tok(null)"
  show (VToken (Just a)) = "tok(" ++ show a ++ ")"

-- Pure dual-host IEEE-754 binary64 <-> Double bit conversions

e1, e2, e4, e8, e16, e32, e64, e128, e256, e512 : Double
e1   = 2.0
e2   = e1 * e1
e4   = e2 * e2
e8   = e4 * e4
e16  = e8 * e8
e32  = e16 * e16
e64  = e32 * e32
e128 = e64 * e64
e256 = e128 * e128
e512 = e256 * e256

m1, m2, m4, m8, m16, m32, m64, m128, m256, m512 : Double
m1   = 0.5
m2   = m1 * m1
m4   = m2 * m2
m8   = m4 * m4
m16  = m8 * m8
m32  = m16 * m16
m64  = m32 * m32
m128 = m64 * m64
m256 = m128 * m128
m512 = m256 * m256

minNormalDouble : Double
minNormalDouble = m512 * (m256 * m128 * m64 * m32 * m16 * m8 * m4 * m2)

pow2_26, pow2_52 : Double
pow2_26 = e16 * e8 * e2
pow2_52 = pow2_26 * pow2_26

scaleDown : (Double, Int) -> Double -> Double -> Int -> (Double, Int)
scaleDown (v, e) thresh inv k = if v >= thresh then (v * inv, e + k) else (v, e)

scaleUp : (Double, Int) -> Double -> Double -> Int -> (Double, Int)
scaleUp (v, e) thresh mul k = if v < thresh then (v * mul, e - k) else (v, e)

int52ToBits64 : Double -> Bits64
int52ToBits64 d =
  let hiD = floor (d / pow2_26)
      loD = d - hiD * pow2_26
      hi : Bits64 = cast {to = Bits64} (the Int (cast hiD))
      lo : Bits64 = cast {to = Bits64} (the Int (cast loD))
  in shiftL hi 26 .|. lo

scalePow2 : Double -> Int -> Double
scalePow2 v e =
  if e >= 0 then
    let k : Bits64 = cast e
        v1 = if (k .&. 1)   /= 0 then v  * e1   else v
        v2 = if (k .&. 2)   /= 0 then v1 * e2   else v1
        v3 = if (k .&. 4)   /= 0 then v2 * e4   else v2
        v4 = if (k .&. 8)   /= 0 then v3 * e8   else v3
        v5 = if (k .&. 16)  /= 0 then v4 * e16  else v4
        v6 = if (k .&. 32)  /= 0 then v5 * e32  else v5
        v7 = if (k .&. 64)  /= 0 then v6 * e64  else v6
        v8 = if (k .&. 128) /= 0 then v7 * e128 else v7
        v9 = if (k .&. 256) /= 0 then v8 * e256 else v8
    in if (k .&. 512) /= 0 then v9 * e512 else v9
  else
    let k : Bits64 = cast (negate e)
        v1 = if (k .&. 512) /= 0 then v  * m512 else v
        v2 = if (k .&. 256) /= 0 then v1 * m256 else v1
        v3 = if (k .&. 128) /= 0 then v2 * m128 else v2
        v4 = if (k .&. 64)  /= 0 then v3 * m64  else v3
        v5 = if (k .&. 32)  /= 0 then v4 * m32  else v4
        v6 = if (k .&. 16)  /= 0 then v5 * m16  else v5
        v7 = if (k .&. 8)   /= 0 then v6 * m8   else v6
        v8 = if (k .&. 4)   /= 0 then v7 * m4   else v7
        v9 = if (k .&. 2)   /= 0 then v8 * m2   else v8
    in if (k .&. 1) /= 0 then v9 * m1 else v9

||| Pure bit-exact IEEE-754 binary64 encoding from `Double`.
public export
doubleToF64Bits : Double -> Bits64
doubleToF64Bits x =
  if x /= x then f64QuietNaNBits
  else if x == 0.0 then if (1.0 / x) < 0.0 then f64NegZeroBits else f64PosZeroBits
  else if (x - x) /= 0.0 then if x > 0.0 then f64PosInfBits else f64NegInfBits
  else
    let sign : Bits64 = if x < 0.0 then doubleSignBit else 0
        ax = abs x
    in if ax < minNormalDouble
         then
           let scaled = ((ax * e512) * e512) * (e32 * e16 * e2)
           in sign .|. int52ToBits64 scaled
         else
           let (norm, ex) =
                 if ax >= 1.0
                   then
                     let s1 = scaleDown (ax, 0) e512 m512 512
                         s2 = scaleDown s1 e256 m256 256
                         s3 = scaleDown s2 e128 m128 128
                         s4 = scaleDown s3 e64 m64 64
                         s5 = scaleDown s4 e32 m32 32
                         s6 = scaleDown s5 e16 m16 16
                         s7 = scaleDown s6 e8 m8 8
                         s8 = scaleDown s7 e4 m4 4
                         s9 = scaleDown s8 e2 m2 2
                     in scaleDown s9 e1 m1 1
                   else
                     let s1 = scaleUp (ax, 0) m512 e512 512
                         s2 = scaleUp s1 m256 e256 256
                         s3 = scaleUp s2 m128 e128 128
                         s4 = scaleUp s3 m64 e64 64
                         s5 = scaleUp s4 m32 e32 32
                         s6 = scaleUp s5 m16 e16 16
                         s7 = scaleUp s6 m8 e8 8
                         s8 = scaleUp s7 m4 e4 4
                         s9 = scaleUp s8 m2 e2 2
                         s10 = scaleUp s9 m1 e1 1
                     in scaleUp s10 1.0 e1 1
               be : Bits64 = cast {to = Bits64} (ex + 1023)
               mant = int52ToBits64 ((norm - 1.0) * pow2_52)
           in sign .|. shiftL be 52 .|. mant

||| Pure bit-exact IEEE-754 binary64 decoding to `Double`.
public export
f64BitsToDouble : Bits64 -> Double
f64BitsToDouble bits =
  let neg  = (bits .&. doubleSignBit) /= 0
      expB = shiftR (bits .&. doubleExpMask) 52
      frac = bits .&. 0x000FFFFFFFFFFFFF
  in if expB == 0x7FF
       then if frac /= 0
              then 0.0 / 0.0
              else if neg then (-1.0) / 0.0 else 1.0 / 0.0
       else if expB == 0 && frac == 0
              then if neg then (-1.0) * 0.0 else 0.0
       else
         let fracHi : Double = cast {to = Double} (shiftR frac 26)
             fracLo : Double = cast {to = Double} (frac .&. 0x3FFFFFF)
             mant52 : Double = fracHi * pow2_26 + fracLo
             mag : Double =
               if expB == 0
                 then ((mant52 * m512) * m512) * (m32 * m16 * m2)
                 else scalePow2 (1.0 + mant52 / pow2_52) (cast expB - 1023)
         in if neg then negate mag else mag

isNaNF64Bits : Bits64 -> Bool
isNaNF64Bits b = (b .&. doubleMagMask) > doubleExpMask

f64UnOp : (Double -> Double) -> Bits64 -> Bits64
f64UnOp f a = doubleToF64Bits (f (f64BitsToDouble a))

f64BinOp : (Double -> Double -> Double) -> Bits64 -> Bits64 -> Bits64
f64BinOp f a b = doubleToF64Bits (f (f64BitsToDouble a) (f64BitsToDouble b))

f64MinBits : Bits64 -> Bits64 -> Bits64
f64MinBits a b =
  if isNaNF64Bits a then b
  else if isNaNF64Bits b then a
  else let da = f64BitsToDouble a
           db = f64BitsToDouble b
       in if da == 0.0 && db == 0.0
            then if a == f64NegZeroBits || b == f64NegZeroBits then f64NegZeroBits else f64PosZeroBits
            else if da <= db then a else b

f64MaxBits : Bits64 -> Bits64 -> Bits64
f64MaxBits a b =
  if isNaNF64Bits a then b
  else if isNaNF64Bits b then a
  else let da = f64BitsToDouble a
           db = f64BitsToDouble b
       in if da == 0.0 && db == 0.0
            then if a == f64PosZeroBits || b == f64PosZeroBits then f64PosZeroBits else f64NegZeroBits
            else if da >= db then a else b

||| Why a well-typed scalar operation gives no value.
public export
data ScalarFault = DivisionByZero | NotFinite | Unmodelled

public export
Eq ScalarFault where
  DivisionByZero == DivisionByZero = True
  NotFinite      == NotFinite      = True
  Unmodelled     == Unmodelled     = True
  _              == _              = False

public export
Show ScalarFault where
  show DivisionByZero = "unguarded division by zero"
  show NotFinite      = "nonfinite integer conversion"
  show Unmodelled     = "no reference semantics"

||| An exact result is the same on every machine, so the folder may write it
||| down. A modelled one is for the evaluator only: doubles, and the nibble table.
public export
data Result : Ty -> Type where
  Exact    : Value t -> Result t
  Modelled : Value t -> Result t
  Stuck    : ScalarFault -> Result t

onWord : (Width -> Integer -> Integer) -> Value (TInt w s) -> Result (TInt w s)
onWord f (VBits w s a) = Exact (word w s (f w (rawBits a)))

onWords : (Width -> Signedness -> Integer -> Integer -> Integer) -> Value (TInt w s) -> Value (TInt w s) -> Result (TInt w s)
onWords f (VBits w s a) (VBits _ _ b) = Exact (word w s (f w s (rawBits a) (rawBits b)))

testWords : (Width -> Integer -> Integer -> Bool) -> Value (TInt w s) -> Value (TInt w s) -> Result TBool
testWords f (VBits w _ a) (VBits _ _ b) = Exact (VBool (f w (rawBits a) (rawBits b)))

-- Only binary64 arithmetic is modelled.
onDouble : {t : Ty} -> (Bits64 -> Result r) -> Value t -> Result r
onDouble f v = case decEqTy t TF64 of
  Yes Refl => let VF64 x = v in f x
  No _     => Stuck Unmodelled

double : {t : Ty} -> Bits64 -> Result t
double x = case decEqTy t TF64 of
  Yes Refl => Modelled (VF64 x)
  No _     => Stuck Unmodelled

float1 : {t : Ty} -> (Double -> Double) -> Value t -> Result t
float1 f = onDouble (double . f64UnOp f)

float2 : {t : Ty} -> (Bits64 -> Bits64 -> Bits64) -> Value t -> Value t -> Result t
float2 f a b = onDouble (\x => onDouble (double . f x) b) a

testDoubles : {t : Ty} -> (Bits64 -> Bits64 -> Result TBool) -> Value t -> Value t -> Result TBool
testDoubles f a b = onDouble (\x => onDouble (f x) b) a

-- Numeric equality differs from literal identity for signed zero and NaNs.
numericF64Eq : Bits64 -> Bits64 -> Bool
numericF64Eq a b =
  let x = a .&. doubleMagMask
      y = b .&. doubleMagMask in
  x <= doubleExpMask && y <= doubleExpMask && (a == b || (x == 0 && y == 0))

ordered : (Double -> Double -> Bool) -> Bits64 -> Bits64 -> Result TBool
ordered f a b = Modelled (VBool (not (isNaNF64Bits a || isNaNF64Bits b) && f (f64BitsToDouble a) (f64BitsToDouble b)))

alu1 : {a : Ty} -> AluUnaryTyping op a t -> Value a -> Result t
alu1 AUTNeg v = onWord bitNeg v
alu1 AUTBitNot v = onWord bitNot v
alu1 AUTPopcnt v = onWord bitPopcnt v
alu1 AUTClz v = onWord bitClz v
alu1 AUTCtz v = onWord bitCtz v
alu1 AUTBswap v = onWord bitBswap v
alu1 AUTNot (VBool b) = Exact (VBool (not b))
alu1 AUTFNeg v = case decEqTy a TF64 of
  Yes Refl => let VF64 x = v in Exact (VF64 (xor x doubleSignBit))
  No _     => Stuck Unmodelled
alu1 AUTSqrt v = float1 sqrt v
alu1 AUTSin v = float1 sin v
alu1 AUTCos v = float1 cos v
alu1 AUTTan v = float1 tan v
alu1 AUTASin v = float1 asin v
alu1 AUTACos v = float1 acos v
alu1 AUTATan v = float1 atan v
alu1 AUTExp v = float1 exp v
alu1 AUTLog v = float1 log v
alu1 AUTFloor v = float1 floor v
alu1 AUTCeil v = float1 ceiling v
alu1 AUTRecip v = float1 (1.0 /) v
alu1 AUTExp2 v = float1 (pow 2.0) v
alu1 AUTLog2 v = float1 (\x => log x / log 2.0) v
alu1 AUTRsqrt v = float1 (\x => 1.0 / sqrt x) v
alu1 AUTSplat _ = Stuck Unmodelled

alu2 : {a, t : Ty} -> AluBinTyping op a b t -> Value a -> Value b -> Result t
alu2 ABTAdd a b = onWords (\w, _ => bitAdd w) a b
alu2 ABTSub a b = onWords (\w, _ => bitSub w) a b
alu2 ABTMul a b = onWords (\w, _ => bitMul w) a b
alu2 ABTAnd a b = onWords (\w, _ => bitAnd w) a b
alu2 ABTOr a b = onWords (\w, _ => bitOr w) a b
alu2 ABTXor a b = onWords (\w, _ => bitXor w) a b
alu2 ABTMin a b = onWords bitMin a b
alu2 ABTMax a b = onWords bitMax a b
alu2 ABTRotl a b = onWords (\w, _ => bitRotl w) a b
alu2 ABTMulHi a b = onWords bitMulHi a b
alu2 ABTEqInt a b = testWords bitEq a b
alu2 ABTNeInt a b = testWords (\w, x, y => not (bitEq w x y)) a b
alu2 ABTShlS a b = onWords bitShl a b
alu2 ABTShrS a b = onWords bitShr a b
alu2 ABTSLt a b = testWords bitSLt a b
alu2 ABTSLe a b = testWords bitSLe a b
alu2 ABTShlU a b = onWords bitShl a b
alu2 ABTShrU a b = onWords bitShr a b
alu2 ABTULt a b = testWords bitULt a b
alu2 ABTULe a b = testWords bitULe a b
alu2 ABTMinFloat a b = float2 f64MinBits a b
alu2 ABTMaxFloat a b = float2 f64MaxBits a b
alu2 ABTFAdd a b = float2 (f64BinOp (+)) a b
alu2 ABTFSub a b = float2 (f64BinOp (-)) a b
alu2 ABTFMul a b = float2 (f64BinOp (*)) a b
alu2 ABTFDiv a b = float2 (f64BinOp (/)) a b
alu2 ABTFPow a b = float2 (f64BinOp pow) a b
alu2 ABTEqBool (VBool a) (VBool b) = Exact (VBool (a == b))
alu2 ABTEqChar (VChar a) (VChar b) = Exact (VBool (a == b))
alu2 ABTEqFin (VFin _ a) (VFin _ b) = Exact (VBool (a == b))
alu2 ABTNeBool (VBool a) (VBool b) = Exact (VBool (a /= b))
alu2 ABTNeChar (VChar a) (VChar b) = Exact (VBool (a /= b))
alu2 ABTNeFin (VFin _ a) (VFin _ b) = Exact (VBool (a /= b))
alu2 ABTFEq a b = testDoubles (\x, y => Exact (VBool (numericF64Eq x y))) a b
alu2 ABTFNe a b = testDoubles (\x, y => Exact (VBool (not (numericF64Eq x y)))) a b
alu2 ABTFLt a b = testDoubles (ordered (<)) a b
alu2 ABTFLe a b = testDoubles (ordered (<=)) a b
alu2 (ABTLut4 {wTbl} {wDst}) (VBits _ _ i) (VBits _ _ table) {t = TInt _ s} =
  Modelled (word wDst s (bitShr wTbl Unsigned (rawBits table) (rawBits i `mod` 16 * 4)))
alu2 ABTExtract _ _ = Stuck Unmodelled
alu2 ABTZipLo _ _ = Stuck Unmodelled
alu2 ABTZipHi _ _ = Stuck Unmodelled

divide : (Width -> Integer -> Integer -> Integer) -> Value (TInt w s) -> Value (TInt w s) -> Result (TInt w s)
divide f a b@(VBits _ _ d) = if rawBits d == 0 then Stuck DivisionByZero else onWords (\w, _ => f w) a b

aluDiv : AluDivTyping op t -> Value t -> Value t -> Result t
aluDiv ADTUDiv a b = divide bitUDiv a b
aluDiv ADTURem a b = divide bitURem a b
aluDiv ADTEuclidDiv a b = divide bitEuclidDiv a b
aluDiv ADTEuclidMod a b = divide bitEuclidMod a b

fused : Cast Integer b => Cast b Integer => Format -> (b -> Value t) -> b -> b -> b -> Result t
fused f wrap a b c = Modelled (wrap (cast (fusedBits f (cast a) (cast b) (cast c))))

alu3 : {op : AluOp} -> AluTernaryTyping op a b c t -> Value a -> Value b -> Value c -> Result t
alu3 ATTFma (VF64 a) (VF64 b) (VF64 c) = fused binary64 VF64 a b c
alu3 ATTFma (VF32 a) (VF32 b) (VF32 c) = fused binary32 VF32 a b c
alu3 ATTFma (VF16 a) (VF16 b) (VF16 c) = fused binary16 VF16 a b c
alu3 ATTFma (VBF16 a) (VBF16 b) (VBF16 c) = fused bfloat16 VBF16 a b c
alu3 ATTFma _ _ _ = Stuck Unmodelled
alu3 {op = AluLop3 imm} ATTLop3 (VBits w s a) (VBits _ _ b) (VBits _ _ c) = Exact (word w s (bitLop3 w imm (rawBits a) (rawBits b) (rawBits c)))
alu3 ATTPrmt (VBits _ s a) (VBits _ _ b) (VBits _ _ c) = Exact (word W32 s (bitPrmt (rawBits a) (rawBits b) (rawBits c)))
alu3 ATTInsert _ _ _ = Stuck Unmodelled

public export
scalarAlu : {op : AluOp} -> {ts : List Ty} -> {t : Ty} -> AluTyping op ts t -> All Value ts -> Result t
scalarAlu (ATUnary ty) [a] = alu1 ty a
scalarAlu (ATBin ty) [a, b] = alu2 ty a b
scalarAlu (ATDiv ty) [a, b] = aluDiv ty a b
scalarAlu (ATTernary ty) [a, b, c] = alu3 ty a b c

bitcast : {b : Ty} -> CanBitcast a b -> Value a -> Result b
bitcast BitcastIntSign (VBits w _ x) {b = TInt _ s} = Exact (VBits w s x)
bitcast BitcastI64F64 (VBits _ _ x) = Exact (VF64 (cast (rawBits x)))
bitcast BitcastF64I64 (VF64 x) {b = TInt _ s} = Exact (word W64 s (cast x))
bitcast BitcastI32F32 (VBits _ _ x) = Exact (VF32 (cast (rawBits x)))
bitcast BitcastF32I32 (VF32 x) {b = TInt _ s} = Exact (word W32 s (cast x))
bitcast BitcastI16F16 (VBits _ _ x) = Exact (VF16 (cast (rawBits x)))
bitcast BitcastF16I16 (VF16 x) {b = TInt _ s} = Exact (word W16 s (cast x))
bitcast BitcastI16BF16 (VBits _ _ x) = Exact (VBF16 (cast (rawBits x)))
bitcast BitcastBF16I16 (VBF16 x) {b = TInt _ s} = Exact (word W16 s (cast x))
bitcast BitcastI8F8E4M3 _ = Stuck Unmodelled
bitcast BitcastF8E4M3I8 _ = Stuck Unmodelled
bitcast BitcastI8F8E5M2 _ = Stuck Unmodelled
bitcast BitcastF8E5M2I8 _ = Stuck Unmodelled
bitcast BitcastI8Packed4 _ = Stuck Unmodelled
bitcast BitcastPacked4I8 _ = Stuck Unmodelled
bitcast BitcastCharU32 (VChar c) = Exact (word W32 Unsigned (cast (ord c)))
bitcast BitcastFinUInt (VFin bound x) = Exact (word (finBoundWidth bound) Unsigned (cast x))
bitcast BitcastUIntFin (VBits _ _ x) {b = TFin bound} = Exact (VFin bound (cast (rawBits x)))

finite : {w : Width} -> {s : Signedness} -> Bits64 -> Result (TInt w s)
finite b = case finiteF64ToBits w b of
  Just x  => Exact (word w s x)
  Nothing => Stuck NotFinite

public export
scalarCast : {a, b : Ty} -> CastTyping op a b -> Value a -> Result b
scalarCast (CTBitcast ok) v = bitcast ok v
scalarCast CTZExt (VBits w1 _ x) {b = TInt w2 s} = Exact (word w2 s (castZExtBits w1 w2 (rawBits x)))
scalarCast CTSExt (VBits w1 _ x) {b = TInt w2 s} = Exact (word w2 s (castSExtBits w1 w2 (rawBits x)))
scalarCast CTTrunc (VBits w1 _ x) {b = TInt w2 s} = Exact (word w2 s (castTruncBits w1 w2 (rawBits x)))
scalarCast CTNumWiden (VBits w s x) = Exact (VBig (interpWord w s x))
scalarCast CTFinWiden (VFin _ x) = Exact (VBig (cast x))
scalarCast CTIntChar (VBits w s x) = Exact (VChar (chr (cast (intToCharCode w s (rawBits x)))))
scalarCast CTNumNarrow (VBig n) {b = TInt w s} = Exact (word w s n)
scalarCast CTSIToFP (VBits w _ x) = double (doubleToF64Bits (cast (toSignedWord w x)))
scalarCast CTUIToFP (VBits _ _ x) = double (doubleToF64Bits (cast (rawBits x)))
scalarCast CTFPToSI v {b = TInt _ _} = onDouble finite v
scalarCast CTFPToUI v {b = TInt _ _} = onDouble finite v
scalarCast CTNumWidenFloat _ = Stuck Unmodelled
scalarCast CTNumNarrowFloat _ = Stuck Unmodelled

||| One step of a reduction.
public export
combine : {t : Ty} -> AcOp -> Value t -> Value t -> Result t
combine AcAnd (VBool a) (VBool b) = Exact (VBool (a && b))
combine AcOr  (VBool a) (VBool b) = Exact (VBool (a || b))
combine AcXor (VBool a) (VBool b) = Exact (VBool (a /= b))
combine op a@(VBits _ _ _) b = case op of
  AcAdd => alu2 ABTAdd a b
  AcMul => alu2 ABTMul a b
  AcMin => alu2 ABTMin a b
  AcMax => alu2 ABTMax a b
  AcAnd => alu2 ABTAnd a b
  AcOr  => alu2 ABTOr a b
  AcXor => alu2 ABTXor a b
combine AcAdd a b = float2 (f64BinOp (+)) a b
combine AcMul a b = float2 (f64BinOp (*)) a b
combine AcMin a b = float2 f64MinBits a b
combine AcMax a b = float2 f64MaxBits a b
combine _ _ _ = Stuck Unmodelled

public export
constant : (c : ConstVal) -> Value (constTy c)
constant CUnit           = VUnit
constant (CBool b)       = VBool b
constant (CBits w s n)   = word w s n
constant (CF64 bits)     = VF64 bits
constant (CChar c)       = VChar c
constant (CBig n)        = VBig n
constant (CStr s)        = VStr (unpack s)
constant (CAtom sid cid) = VPlain sid cid []
constant (CFin b v)      = VFin b v

||| A literal is one scalar, never a borrowed cell or a token.
public export
literal : Value t -> Maybe ConstVal
literal (VBits w s n) = Just (canonicalBits w s (rawBits n))
literal (VBool b) = Just (CBool b)
literal (VChar c) = Just (CChar c)
literal (VFin b v) = Just (CFin b v)
literal (VBig n) = Just (CBig n)
literal (VF64 b) = Just (CF64 b)
literal _ = Nothing

public export
written : Result t -> Maybe ConstVal
written (Exact v)  = literal v
written (Modelled _) = Nothing
written (Stuck _)  = Nothing

constants : (cs : List ConstVal) -> All Value (map UOp.Typed.constTy cs)
constants [] = []
constants (c :: cs) = constant c :: constants cs

public export
foldAlu : AluOp -> Ty -> List ConstVal -> Maybe ConstVal
foldAlu op t cs = decideAluTyping op (map constTy cs) t >>= \ty => written (scalarAlu ty (constants cs))

public export
foldCast : CastOp -> Ty -> ConstVal -> Maybe ConstVal
foldCast op t c = decideCastTyping op (constTy c) t >>= \ty => written (scalarCast ty (constant c))
