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
import UOp.Literal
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
  VCell    : Addr Cells -> Value (TSum sid)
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

-- Exact binary powers (2^k, 2^-k, bitmask, exponent) from 512 down to 1.
pow2Desc : List (Bits64, Int, Double, Double)
pow2Desc = fst (foldl step ([], 2.0, 0.5) (the (List Int) [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]))
  where
    step : (List (Bits64, Int, Double, Double), Double, Double) -> Int ->
           (List (Bits64, Int, Double, Double), Double, Double)
    step (acc, e, m) k = ((cast k, k, e, m) :: acc, e * e, m * m)

scalePow2 : Double -> Int -> Double
scalePow2 v e =
  if e >= 0 then
    let k : Bits64 = cast e
    in foldl (\acc, (bit, _, mul, _) => if (k .&. bit) /= 0 then acc * mul else acc) v (reverse pow2Desc)
  else
    let k : Bits64 = cast (negate e)
    in foldl (\acc, (bit, _, _, inv) => if (k .&. bit) /= 0 then acc * inv else acc) v pow2Desc

pow2_26, pow2_52, subnormStep1, subnormStep2, subnormInv : Double
pow2_26 = 67108864.0
pow2_52 = pow2_26 * pow2_26
subnormStep1 = scalePow2 1.0 512
subnormStep2 = scalePow2 1.0 562
subnormInv = scalePow2 (scalePow2 1.0 (-512)) (-562)
minNormalDouble : Double
minNormalDouble = subnormInv * pow2_52

int52ToBits64 : Double -> Bits64
int52ToBits64 d =
  let hiD = floor (d / pow2_26)
      loD = d - hiD * pow2_26
      hi : Bits64 = cast {to = Bits64} (the Int (cast hiD))
      lo : Bits64 = cast {to = Bits64} (the Int (cast loD))
  in shiftL hi 26 .|. lo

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
         then sign .|. int52ToBits64 (ax * subnormStep1 * subnormStep2)
         else
           let (norm, ex) =
                 if ax >= 1.0
                   then foldl (\(v, e), (_, k, thresh, inv) => if v >= thresh then (v * inv, e + k) else (v, e)) (ax, 0) pow2Desc
                   else let (v, e) = foldl (\(v, e), (_, k, mul, thresh) => if v < thresh then (v * mul, e - k) else (v, e)) (ax, 0) pow2Desc
                        in if v < 1.0 then (v * 2.0, e - 1) else (v, e)
               be : Bits64 = cast {to = Bits64} (ex + 1023)
           in sign .|. shiftL be 52 .|. int52ToBits64 ((norm - 1.0) * pow2_52)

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
         let mant52 : Double = cast (shiftR frac 26) * pow2_26 + cast (frac .&. 0x3FFFFFF)
             mag : Double =
               if expB == 0
                 then mant52 * subnormInv
                 else scalePow2 (1.0 + mant52 / pow2_52) (cast expB - 1023)
         in if neg then negate mag else mag

isNaNF64Bits : Bits64 -> Bool
isNaNF64Bits b = (b .&. doubleMagMask) > doubleExpMask

f64Extremum : Bool -> Bits64 -> Bits64 -> Bits64
f64Extremum pickMax a b =
  if isNaNF64Bits a then b
  else if isNaNF64Bits b then a
  else let da = f64BitsToDouble a
           db = f64BitsToDouble b
       in if da == 0.0 && db == 0.0
            then let z = if pickMax then f64PosZeroBits else f64NegZeroBits
                 in if a == z || b == z then z else if pickMax then f64NegZeroBits else f64PosZeroBits
            else if (if pickMax then da >= db else da <= db) then a else b

||| Why a well-typed scalar operation gives no value.
public export
data ScalarFault = DivisionByZero | NotFinite | OutOfFinRange | Unmodelled

public export
Eq ScalarFault where
  DivisionByZero == DivisionByZero = True
  NotFinite      == NotFinite      = True
  OutOfFinRange  == OutOfFinRange  = True
  Unmodelled     == Unmodelled     = True
  _              == _              = False

public export
Show ScalarFault where
  show DivisionByZero = "unguarded division by zero"
  show NotFinite      = "nonfinite integer conversion"
  show OutOfFinRange  = "finite bound violation"
  show Unmodelled     = "no reference semantics"

||| An exact result is the same on every machine, so the folder may write it
||| down. A modelled one is for the evaluator only: doubles, and the nibble table.
public export
data Result : Ty -> Type where
  Exact    : Value t -> Result t
  Modelled : Value t -> Result t
  Stuck    : ScalarFault -> Result t

public export
onWord : (Width -> Integer -> Integer) -> Value (TInt w s) -> Result (TInt w s)
onWord f (VBits w s a) = Exact (word w s (f w (rawBits a)))

public export
onWords : (Width -> Signedness -> Integer -> Integer -> Integer) -> Value (TInt w s) -> Value (TInt w s) -> Result (TInt w s)
onWords f (VBits w s a) (VBits _ _ b) = Exact (word w s (f w s (rawBits a) (rawBits b)))

public export
testWords : (Width -> Integer -> Integer -> Bool) -> Value (TInt w s) -> Value (TInt w s) -> Result TBool
testWords f (VBits w _ a) (VBits _ _ b) = Exact (VBool (f w (rawBits a) (rawBits b)))

-- Only binary64 arithmetic is modelled.
public export
onDouble : {t : Ty} -> (Bits64 -> Result r) -> Value t -> Result r
onDouble f v = case decEqTy t TF64 of
  Yes Refl => let VF64 x = v in f x
  No _     => Stuck Unmodelled

double : {t : Ty} -> Bits64 -> Result t
double x = case decEqTy t TF64 of
  Yes Refl => Modelled (VF64 x)
  No _     => Stuck Unmodelled

float1 : {t : Ty} -> (Double -> Double) -> Value t -> Result t
float1 f = onDouble (\a => double (doubleToF64Bits (f (f64BitsToDouble a))))

float2 : {t : Ty} -> (Bits64 -> Bits64 -> Bits64) -> Value t -> Value t -> Result t
float2 f a b = onDouble (\x => onDouble (double . f x) b) a

f64Bin : (Double -> Double -> Double) -> Bits64 -> Bits64 -> Bits64
f64Bin f a b = doubleToF64Bits (f (f64BitsToDouble a) (f64BitsToDouble b))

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
alu1 (AUTInt op) v = case op of
  AluNeg    => onWord bitNeg v
  AluBitNot => onWord bitNot v
  AluPopcnt => onWord bitPopcnt v
  AluClz    => onWord bitClz v
  AluCtz    => onWord bitCtz v
  AluBswap  => onWord bitBswap v
  _         => Stuck Unmodelled
alu1 AUTNot (VBool b) = Exact (VBool (not b))
alu1 (AUTFloat op) v = case op of
  AluFNeg => case decEqTy a TF64 of
    Yes Refl => let VF64 x = v in Exact (VF64 (xor x doubleSignBit))
    No _     => Stuck Unmodelled
  AluSqrt  => float1 sqrt v
  AluSin   => float1 sin v
  AluCos   => float1 cos v
  AluTan   => float1 tan v
  AluASin  => float1 asin v
  AluACos  => float1 acos v
  AluATan  => float1 atan v
  AluExp   => float1 exp v
  AluLog   => float1 log v
  AluFloor => float1 floor v
  AluCeil  => float1 ceiling v
  AluRecip => float1 (1.0 /) v
  AluExp2  => float1 (pow 2.0) v
  AluLog2  => float1 (\x => log x / log 2.0) v
  AluRsqrt => float1 (\x => 1.0 / sqrt x) v
  _        => Stuck Unmodelled
alu1 AUTSplat _ = Stuck Unmodelled

public export
alu2 : {a, t : Ty} -> AluBinTyping op a b t -> Value a -> Value b -> Result t
alu2 (ABTInt op) a b = case op of
  AluAdd   => onWords (\w, _ => bitAdd w) a b
  AluSub   => onWords (\w, _ => bitSub w) a b
  AluMul   => onWords (\w, _ => bitMul w) a b
  AluAnd   => onWords (\w, _ => bitAnd w) a b
  AluOr    => onWords (\w, _ => bitOr w) a b
  AluXor   => onWords (\w, _ => bitXor w) a b
  AluRotl  => onWords (\w, _ => bitRotl w) a b
  AluMulHi => onWords bitMulHi a b
  _        => Stuck Unmodelled
alu2 (ABTIntOrFloatInt AluMin) a b = onWords bitMin a b
alu2 (ABTIntOrFloatInt AluMax) a b = onWords bitMax a b
alu2 (ABTIntOrFloatFlt AluMin) a b = float2 (f64Extremum False) a b
alu2 (ABTIntOrFloatFlt AluMax) a b = float2 (f64Extremum True) a b
alu2 (ABTShift AluShlS Signed)   a b = onWords bitShl a b
alu2 (ABTShift AluShlU Unsigned) a b = onWords bitShl a b
alu2 (ABTShift AluShrS Signed)   a b = onWords bitShr a b
alu2 (ABTShift AluShrU Unsigned) a b = onWords bitShr a b
alu2 (ABTFloat op) a b = case op of
  AluFAdd => float2 (f64Bin (+)) a b
  AluFSub => float2 (f64Bin (-)) a b
  AluFMul => float2 (f64Bin (*)) a b
  AluFDiv => float2 (f64Bin (/)) a b
  AluFPow => float2 (f64Bin pow) a b
  _       => Stuck Unmodelled
alu2 (ABTEqNeInt AluEq) a b = testWords bitEq a b
alu2 (ABTEqNeInt AluNe) a b = testWords (\w, x, y => not (bitEq w x y)) a b
alu2 (ABTEqNeBool AluEq) (VBool a) (VBool b) = Exact (VBool (a == b))
alu2 (ABTEqNeBool AluNe) (VBool a) (VBool b) = Exact (VBool (a /= b))
alu2 (ABTEqNeChar AluEq) (VChar a) (VChar b) = Exact (VBool (a == b))
alu2 (ABTEqNeChar AluNe) (VChar a) (VChar b) = Exact (VBool (a /= b))
alu2 (ABTEqNeFin AluEq) (VFin _ a) (VFin _ b) = Exact (VBool (a == b))
alu2 (ABTEqNeFin AluNe) (VFin _ a) (VFin _ b) = Exact (VBool (a /= b))
alu2 (ABTSignedCmp AluSLt Signed)   a b = testWords bitSLt a b
alu2 (ABTSignedCmp AluSLe Signed)   a b = testWords bitSLe a b
alu2 (ABTSignedCmp AluULt Unsigned) a b = testWords bitULt a b
alu2 (ABTSignedCmp AluULe Unsigned) a b = testWords bitULe a b
alu2 (ABTFloatCmp AluFEq) a b = testDoubles (\x, y => Exact (VBool (numericF64Eq x y))) a b
alu2 (ABTFloatCmp AluFNe) a b = testDoubles (\x, y => Exact (VBool (not (numericF64Eq x y)))) a b
alu2 (ABTFloatCmp AluFLt) a b = testDoubles (ordered (<)) a b
alu2 (ABTFloatCmp AluFLe) a b = testDoubles (ordered (<=)) a b
alu2 (ABTLut4 {wTbl} {wDst}) (VBits _ _ i) (VBits _ _ table) {t = TInt _ s} =
  Modelled (word wDst s (bitShr wTbl Unsigned (rawBits table) (rawBits i `mod` 16 * 4)))
alu2 _ _ _ = Stuck Unmodelled

public export
divide : AluOp -> Value (TInt w s) -> Value (TInt w s) -> Result (TInt w s)
divide op (VBits w s a) (VBits _ _ b) = case nonZeroWord b of
  Nothing => Stuck DivisionByZero
  Just nz => case op of
    AluUDiv      => Exact (VBits w s (bitUDivChecked w a nz))
    AluURem      => Exact (VBits w s (bitURemChecked w a nz))
    AluEuclidDiv => Exact (VBits w s (fst (bitEuclidDivModChecked w a nz)))
    AluEuclidMod => Exact (VBits w s (snd (bitEuclidDivModChecked w a nz)))
    _            => Stuck Unmodelled

public export
aluDiv : AluDivTyping op t -> Value t -> Value t -> Result t
aluDiv (ADTDiv op _) a b = divide op a b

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

bitcastSign : {b : Ty} -> CanBitcast a b -> Value a -> Result b
bitcastSign {b = TInt _ s} BitcastIntSign (VBits w _ x) = Exact (VBits w s x)
bitcastSign {b = TInt _ s} BitcastF64I64  (VF64 x)      = Exact (word W64 s (cast x))
bitcastSign {b = TInt _ s} BitcastF32I32  (VF32 x)      = Exact (word W32 s (cast x))
bitcastSign {b = TInt _ s} BitcastF16I16  (VF16 x)      = Exact (word W16 s (cast x))
bitcastSign {b = TInt _ s} BitcastBF16I16 (VBF16 x)     = Exact (word W16 s (cast x))
bitcastSign _ _ = Stuck Unmodelled

public export
bitcast : {b : Ty} -> CanBitcast a b -> Value a -> Result b
bitcast BitcastFinUInt (VFin bound x) = Exact (word (finBoundWidth bound) Unsigned (cast x))
bitcast BitcastCharU32 (VChar c)      = Exact (word W32 Unsigned (cast (ord c)))
bitcast BitcastI64F64  (VBits _ _ x)  = Exact (VF64 (cast (rawBits x)))
bitcast BitcastI32F32  (VBits _ _ x)  = Exact (VF32 (cast (rawBits x)))
bitcast BitcastI16F16  (VBits _ _ x)  = Exact (VF16 (cast (rawBits x)))
bitcast BitcastI16BF16 (VBits _ _ x)  = Exact (VBF16 (cast (rawBits x)))
bitcast op             v              = bitcastSign op v

public export
finite : {w : Width} -> {s : Signedness} -> Bits64 -> Result (TInt w s)
finite b = case finiteF64ToBits w b of
  Just x  => Exact (word w s x)
  Nothing => Stuck NotFinite

public export
rawResultBits : Result (TInt w s) -> Either ScalarFault Integer
rawResultBits (Exact (VBits _ _ x))    = Right (rawBits x)
rawResultBits (Modelled (VBits _ _ x)) = Right (rawBits x)
rawResultBits (Stuck f)                = Left f

public export
scalarCast : {a, b : Ty} -> CastTyping op a b -> Value a -> Result b
scalarCast (CTBitcast ok) v = bitcast ok v
scalarCast CTUIntFin (VBits _ _ x) {b = TFin bound} =
  let v : Bits64 = cast (rawBits x) in
  if v < bound then Exact (VFin bound v) else Stuck OutOfFinRange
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
scalarCast _ _ = Stuck Unmodelled

||| Checked narrowing of an unsigned machine word into `TFin bound` backed by
||| a certified `FinBoundSource bound`; still fails closed with `OutOfFinRange`
||| if runtime bits violate `bound`.
public export
narrowFinChecked : {bound : Bits64} -> FinBoundSource bound ->
                   Value (TInt (finBoundWidth bound) Unsigned) -> Result (TFin bound)
narrowFinChecked {bound} src = scalarCast (CTUIntFin {b = bound} {valid = finBoundSourceValid src})

||| One step of a reduction.
public export
combine : {t : Ty} -> AcOp -> Value t -> Value t -> Result t
combine AcAnd (VBool a) (VBool b) = Exact (VBool (a && b))
combine AcOr  (VBool a) (VBool b) = Exact (VBool (a || b))
combine AcXor (VBool a) (VBool b) = Exact (VBool (a /= b))
combine op a@(VBits _ _ _) b = case op of
  AcAdd => alu2 (ABTInt AluAdd) a b
  AcMul => alu2 (ABTInt AluMul) a b
  AcMin => alu2 (ABTIntOrFloatInt AluMin) a b
  AcMax => alu2 (ABTIntOrFloatInt AluMax) a b
  AcAnd => alu2 (ABTInt AluAnd) a b
  AcOr  => alu2 (ABTInt AluOr) a b
  AcXor => alu2 (ABTInt AluXor) a b
combine AcAdd a b = float2 (f64Bin (+)) a b
combine AcMul a b = float2 (f64Bin (*)) a b
combine AcMin a b = float2 (f64Extremum False) a b
combine AcMax a b = float2 (f64Extremum True) a b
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
literal (VFin b v) = if isValidFinBound b && v < b then Just (CFin b v) else Nothing
literal (VBig n) = Just (CBig n)
literal (VF64 b) = Just (CF64 b)
literal _ = Nothing

public export
written : Result t -> Maybe ConstVal
written (Exact v)  = literal v
written (Modelled _) = Nothing
written (Stuck _)  = Nothing

public export
constants : (cs : List ConstVal) -> All Value (map UOp.Literal.constTy cs)
constants [] = []
constants (c :: cs) = constant c :: constants cs

public export
finConstInRange : ConstVal -> Bool
finConstInRange (CFin b v) = isValidFinBound b && v < b
finConstInRange _          = True

public export
foldAlu : AluOp -> Ty -> List ConstVal -> Maybe ConstVal
foldAlu op t cs =
  if all finConstInRange cs
    then decideAluTyping op (map constTy cs) t >>= \ty => written (scalarAlu ty (constants cs))
    else Nothing

public export
foldCast : CastOp -> Ty -> ConstVal -> Maybe ConstVal
foldCast op t c =
  if finConstInRange c
    then decideCastTyping op (constTy c) t >>= \ty => written (scalarCast ty (constant c))
    else Nothing
