-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact fixed-width machine arithmetic, total shifts, Euclidean division,
||| Unicode scalar conversion, and IEEE-754 bit-level predicates matching
||| runtime/Numeric/Inline.h.
module UOp.Bits

import Data.Bits

%default total

||| Storage widths for machine integers and closed-height numeral families.
||| Irregular widths such as i7 or i15 are unrepresentable.
public export
data Width = W8 | W16 | W32 | W64

public export
Eq Width where
  W8  == W8  = True
  W16 == W16 = True
  W32 == W32 = True
  W64 == W64 = True
  _   == _   = False

public export
decEqWidth : (a, b : Width) -> Dec (a = b)
decEqWidth W8  W8  = Yes Refl
decEqWidth W16 W16 = Yes Refl
decEqWidth W32 W32 = Yes Refl
decEqWidth W64 W64 = Yes Refl
decEqWidth W8  W16 = No (\case Refl impossible)
decEqWidth W8  W32 = No (\case Refl impossible)
decEqWidth W8  W64 = No (\case Refl impossible)
decEqWidth W16 W8  = No (\case Refl impossible)
decEqWidth W16 W32 = No (\case Refl impossible)
decEqWidth W16 W64 = No (\case Refl impossible)
decEqWidth W32 W8  = No (\case Refl impossible)
decEqWidth W32 W16 = No (\case Refl impossible)
decEqWidth W32 W64 = No (\case Refl impossible)
decEqWidth W64 W8  = No (\case Refl impossible)
decEqWidth W64 W16 = No (\case Refl impossible)
decEqWidth W64 W32 = No (\case Refl impossible)

public export
Show Width where
  show W8  = "8"
  show W16 = "16"
  show W32 = "32"
  show W64 = "64"

public export
widthBits : Width -> Nat
widthBits W8  = 8
widthBits W16 = 16
widthBits W32 = 32
widthBits W64 = 64

public export
widthCode : Width -> Bits8
widthCode W8  = 0
widthCode W16 = 1
widthCode W32 = 2
widthCode W64 = 3

public export
widthFromCode : Bits8 -> Maybe Width
widthFromCode 0 = Just W8
widthFromCode 1 = Just W16
widthFromCode 2 = Just W32
widthFromCode 3 = Just W64
widthFromCode _ = Nothing

public export
widthMod : Width -> Integer
widthMod W8  = 256
widthMod W16 = 65536
widthMod W32 = 4294967296
widthMod W64 = 18446744073709551616

public export
widthSignBit : Width -> Integer
widthSignBit W8  = 128
widthSignBit W16 = 32768
widthSignBit W32 = 2147483648
widthSignBit W64 = 9223372036854775808

public export
data Signedness = Signed | Unsigned

public export
Eq Signedness where
  Signed   == Signed   = True
  Unsigned == Unsigned = True
  _        == _        = False

public export
decEqSignedness : (a, b : Signedness) -> Dec (a = b)
decEqSignedness Signed   Signed   = Yes Refl
decEqSignedness Unsigned Unsigned = Yes Refl
decEqSignedness Signed   Unsigned = No (\case Refl impossible)
decEqSignedness Unsigned Signed   = No (\case Refl impossible)

public export
Show Signedness where
  show Signed   = "i"
  show Unsigned = "u"

public export
signedCode : Signedness -> Bits8
signedCode Signed   = 0
signedCode Unsigned = 1

public export
signedFromCode : Bits8 -> Maybe Signedness
signedFromCode 0 = Just Signed
signedFromCode 1 = Just Unsigned
signedFromCode _ = Nothing

||| Normalize an integer into the exact unsigned range `[0, 2^w)`.
public export
maskBits : Width -> Integer -> Integer
maskBits w x =
  let m = widthMod w
      r = x `mod` m
  in if r < 0 then r + m else r

||| Interpret raw unsigned bits `[0, 2^w)` as a two's-complement signed integer.
public export
toSigned : Width -> Integer -> Integer
toSigned w raw =
  let u = maskBits w raw
  in if u >= widthSignBit w then u - widthMod w else u

||| Interpret raw bits according to signedness.
public export
interpBits : Width -> Signedness -> Integer -> Integer
interpBits w Signed   raw = toSigned w raw
interpBits w Unsigned raw = maskBits w raw

toBits64 : Width -> Integer -> Bits64
toBits64 w x = cast (maskBits w x)

fromBits64 : Width -> Bits64 -> Integer
fromBits64 w b = maskBits w (cast b)

-- Exact fixed-width arithmetic

public export
bitNeg : Width -> Integer -> Integer
bitNeg w a = maskBits w (negate (maskBits w a))

public export
bitNot : Width -> Integer -> Integer
bitNot w a = fromBits64 w (complement (toBits64 w a))

public export
bitAdd : Width -> Integer -> Integer -> Integer
bitAdd w a b = maskBits w (maskBits w a + maskBits w b)

public export
bitSub : Width -> Integer -> Integer -> Integer
bitSub w a b = maskBits w (maskBits w a - maskBits w b)

public export
bitMul : Width -> Integer -> Integer -> Integer
bitMul w a b = maskBits w (maskBits w a * maskBits w b)

public export
bitAnd : Width -> Integer -> Integer -> Integer
bitAnd w a b = fromBits64 w (toBits64 w a .&. toBits64 w b)

public export
bitOr : Width -> Integer -> Integer -> Integer
bitOr w a b = fromBits64 w (toBits64 w a .|. toBits64 w b)

public export
bitXor : Width -> Integer -> Integer -> Integer
bitXor w a b = fromBits64 w (xor (toBits64 w a) (toBits64 w b))

||| Exact fixed-width population count (number of 1-bits in `[0, widthBits w)`).
public export
bitPopcnt : Width -> Integer -> Integer
bitPopcnt w a = go (widthBits w) (toBits64 w a) 0
  where
    go : Nat -> Bits64 -> Integer -> Integer
    go Z     _ acc = acc
    go (S k) v acc = go k (shiftR v 1) (acc + cast (v .&. 1))

shr64 : Nat -> Bits64 -> Bits64
shr64 Z     v = v
shr64 (S k) v = shr64 k (shiftR v 1)

shl64 : Nat -> Bits64 -> Bits64
shl64 Z     v = v
shl64 (S k) v = shl64 k (shiftL v 1)

||| Exact fixed-width count leading zeros (`0` -> `widthBits w`).
public export
bitClz : Width -> Integer -> Integer
bitClz w a =
  let bw = widthBits w
      v  = toBits64 w a
  in go bw v 0
  where
    go : Nat -> Bits64 -> Integer -> Integer
    go Z     _ acc = acc
    go (S k) v acc =
      if (shr64 k v .&. 1) /= 0 then acc else go k v (acc + 1)

||| Exact fixed-width count trailing zeros (`0` -> `widthBits w`).
public export
bitCtz : Width -> Integer -> Integer
bitCtz w a = go (widthBits w) (toBits64 w a) 0
  where
    go : Nat -> Bits64 -> Integer -> Integer
    go Z     _ acc = acc
    go (S k) v acc = if (v .&. 1) /= 0 then acc else go k (shiftR v 1) (acc + 1)

||| Exact fixed-width byte swap.
public export
bitBswap : Width -> Integer -> Integer
bitBswap W8  a = maskBits W8 a
bitBswap W16 a =
  let v = toBits64 W16 a
  in fromBits64 W16 ((shiftL (v .&. 0x00FF) 8) .|. (shiftR (v .&. 0xFF00) 8))
bitBswap W32 a =
  let v = toBits64 W32 a
  in fromBits64 W32
       (shiftL (v .&. 0x000000FF) 24
        .|. shiftL (v .&. 0x0000FF00) 8
        .|. shiftR (v .&. 0x00FF0000) 8
        .|. shiftR (v .&. 0xFF000000) 24)
bitBswap W64 a =
  let v = toBits64 W64 a
  in fromBits64 W64
       (shiftL (v .&. 0x00000000000000FF) 56
        .|. shiftL (v .&. 0x000000000000FF00) 40
        .|. shiftL (v .&. 0x0000000000FF0000) 24
        .|. shiftL (v .&. 0x00000000FF000000) 8
        .|. shiftR (v .&. 0x000000FF00000000) 8
        .|. shiftR (v .&. 0x0000FF0000000000) 24
        .|. shiftR (v .&. 0x00FF000000000000) 40
        .|. shiftR (v .&. 0xFF00000000000000) 56)

||| Exact fixed-width rotate-left (`b` taken modulo `widthBits w`).
public export
bitRotl : Width -> Integer -> Integer -> Integer
bitRotl w a b =
  let bw : Integer = cast (widthBits w)
      k  : Nat     = cast (maskBits w b `mod` bw)
      v  = toBits64 w a
  in if k == 0 then fromBits64 w v
     else fromBits64 w (shl64 k v .|. shr64 (minus (widthBits w) k) v)

||| Exact high half of widening multiplication (`(a * b) >> widthBits w`).
public export
bitMulHi : Width -> Signedness -> Integer -> Integer -> Integer
bitMulHi w s a b =
  let va = interpBits w s a
      vb = interpBits w s b
      m  = widthMod w
      p  = va * vb
      q  = if p >= 0 then p `div` m
           else let q0 = p `div` m; r0 = p `mod` m in if r0 == 0 then q0 else q0 - 1
  in maskBits w q

||| Exact 3-input bitwise truth-table LUT matching PTX `lop3.b32` (generalized to any `Width`).
||| Index `idx = (a_i << 2) | (b_i << 1) | c_i`; output bit `i = (imm >> idx) & 1`.
public export
bitLop3 : Width -> Bits8 -> Integer -> Integer -> Integer -> Integer
bitLop3 w imm a b c =
  let va = toBits64 w a
      vb = toBits64 w b
      vc = toBits64 w c
      na = complement va
      nb = complement vb
      nc = complement vc
      term : Bits8 -> Bits64 -> Bits64
      term bit mask = if (imm .&. bit) /= 0 then mask else 0
      res = term 0x01 (na .&. nb .&. nc)
        .|. term 0x02 (na .&. nb .&. vc)
        .|. term 0x04 (na .&. vb .&. nc)
        .|. term 0x08 (na .&. vb .&. vc)
        .|. term 0x10 (va .&. nb .&. nc)
        .|. term 0x20 (va .&. nb .&. vc)
        .|. term 0x40 (va .&. vb .&. nc)
        .|. term 0x80 (va .&. vb .&. vc)
  in fromBits64 w res

||| Exact 32-bit 4-byte permute matching PTX `prmt.b32` default mode.
public export
bitPrmt : Integer -> Integer -> Integer -> Integer
bitPrmt a b sel =
  let src64 : Bits64 = toBits64 W32 a .|. shiftL (toBits64 W32 b) 32
      s32   : Bits64 = toBits64 W32 sel
      pick : Bits64 -> Bits64
      pick nib =
        let idx : Nat = cast (nib .&. 7)
            raw = shr64 (idx * 8) src64 .&. 0xFF
        in if (nib .&. 8) /= 0
             then if (raw .&. 0x80) /= 0 then 0xFF else 0x00
             else raw
      b0 = pick (s32 .&. 0xF)
      b1 = pick (shiftR s32 4 .&. 0xF)
      b2 = pick (shiftR s32 8 .&. 0xF)
      b3 = pick (shiftR s32 12 .&. 0xF)
  in fromBits64 W32 (b0 .|. shiftL b1 8 .|. shiftL b2 16 .|. shiftL b3 24)

||| Unsigned division (caller has guarded `b /= 0`).
public export
bitUDiv : Width -> Integer -> Integer -> Integer
bitUDiv w a b =
  let ua = maskBits w a
      ub = maskBits w b
  in if ub == 0 then 0 else maskBits w (ua `div` ub)

||| Unsigned remainder (caller has guarded `b /= 0`).
public export
bitURem : Width -> Integer -> Integer -> Integer
bitURem w a b =
  let ua = maskBits w a
      ub = maskBits w b
  in if ub == 0 then 0 else maskBits w (ua `mod` ub)

||| Truncating division toward zero on mathematical integers (`b /= 0`).
truncDivMod : Integer -> Integer -> (Integer, Integer)
truncDivMod a b =
  let sa : Integer = if a < 0 then -1 else 1
      sb : Integer = if b < 0 then -1 else 1
      aa = abs a
      ab = abs b
      q = (sa * sb) * (aa `div` ab)
      r = sa * (aa `mod` ab)
  in (q, r)

||| Euclidean quotient and remainder matching runtime/Numeric/Inline.h.
||| Remainder always lies in `[0, |b|)`; `INT_MIN / -1` wraps to `(INT_MIN, 0)`.
public export
bitEuclidDivMod : Width -> Integer -> Integer -> (Integer, Integer)
bitEuclidDivMod w a b =
  let sa = toSigned w a
      sb = toSigned w b
      minVal = negate (widthSignBit w)
  in if sb == 0 then (0, 0)
     else if sa == minVal && sb == (-1) then (maskBits w minVal, 0)
     else
       let (q, r) = truncDivMod sa sb
       in if r < 0 then
            if sb > 0 then (maskBits w (q - 1), maskBits w (r + sb))
            else (maskBits w (q + 1), maskBits w (r - sb))
          else (maskBits w q, maskBits w r)

public export
bitEuclidDiv : Width -> Integer -> Integer -> Integer
bitEuclidDiv w a b = fst (bitEuclidDivMod w a b)

public export
bitEuclidMod : Width -> Integer -> Integer -> Integer
bitEuclidMod w a b = snd (bitEuclidDivMod w a b)

pow2 : Nat -> Integer
pow2 Z     = 1
pow2 (S k) = 2 * pow2 k

||| Total logical left shift by an unsigned shift count.
movedLeft : Width -> Integer -> Integer -> Integer
movedLeft w a places =
  let bw : Integer = cast (widthBits w)
      p = maskBits w places
  in if p >= bw then 0
     else maskBits w (maskBits w a * pow2 (cast p))

||| Total right shift by an unsigned shift count (arithmetic if `Signed`, logical if `Unsigned`).
movedRight : Width -> Signedness -> Integer -> Integer -> Integer
movedRight w Unsigned a places =
  let bw : Integer = cast (widthBits w)
      p = maskBits w places
  in if p >= bw then 0
     else maskBits w (maskBits w a `div` pow2 (cast p))
movedRight w Signed a places =
  let bw : Integer = cast (widthBits w)
      p = maskBits w places
      sa = toSigned w a
  in if p >= bw then
       if sa < 0 then maskBits w (-1) else 0
     else
       let d = pow2 (cast p)
           shifted = if sa >= 0
                       then sa `div` d
                       else
                         let q = sa `div` d
                             r = sa `mod` d
                         in if r < 0 then q - 1 else q
       in maskBits w shifted

||| Total Idris shift matching runtime/Numeric/Inline.h.
||| Negative signed shift amounts reverse direction; `INT_MIN` shifts out everything.
public export
bitShl : Width -> Signedness -> Integer -> Integer -> Integer
bitShl w Unsigned a amt = movedLeft w a amt
bitShl w Signed   a amt =
  let sAmt = toSigned w amt
  in if sAmt < 0
       then movedRight w Signed a (bitNeg w amt)
       else movedLeft w a amt

public export
bitShr : Width -> Signedness -> Integer -> Integer -> Integer
bitShr w Unsigned a amt = movedRight w Unsigned a amt
bitShr w Signed   a amt =
  let sAmt = toSigned w amt
  in if sAmt < 0
       then movedLeft w a (bitNeg w amt)
       else movedRight w Signed a amt

-- Comparisons and min/max

public export
bitEq : Width -> Integer -> Integer -> Bool
bitEq w a b = maskBits w a == maskBits w b

public export
bitSLt : Width -> Integer -> Integer -> Bool
bitSLt w a b = toSigned w a < toSigned w b

public export
bitSLe : Width -> Integer -> Integer -> Bool
bitSLe w a b = toSigned w a <= toSigned w b

public export
bitULt : Width -> Integer -> Integer -> Bool
bitULt w a b = maskBits w a < maskBits w b

public export
bitULe : Width -> Integer -> Integer -> Bool
bitULe w a b = maskBits w a <= maskBits w b

public export
bitMin : Width -> Signedness -> Integer -> Integer -> Integer
bitMin w Signed   a b = if bitSLe w a b then maskBits w a else maskBits w b
bitMin w Unsigned a b = if bitULe w a b then maskBits w a else maskBits w b

public export
bitMax : Width -> Signedness -> Integer -> Integer -> Integer
bitMax w Signed   a b = if bitSLe w a b then maskBits w b else maskBits w a
bitMax w Unsigned a b = if bitULe w a b then maskBits w b else maskBits w a

-- Integer casts

public export
castZExtBits : Width -> Width -> Integer -> Integer
castZExtBits fromW toW a = maskBits toW (maskBits fromW a)

public export
castSExtBits : Width -> Width -> Integer -> Integer
castSExtBits fromW toW a = maskBits toW (toSigned fromW a)

public export
castTruncBits : Width -> Width -> Integer -> Integer
castTruncBits fromW toW a = maskBits toW (maskBits fromW a)

-- Code points in the surrogate interval have no character value.
public export
unicodeLimit, surrogateStart, surrogateEnd : Integer
unicodeLimit = 0x110000
surrogateStart = 0xD800
surrogateEnd = 0xE000

public export
isUnicodeScalar : Integer -> Bool
isUnicodeScalar u =
  u >= 0 && u < unicodeLimit && (u < surrogateStart || u >= surrogateEnd)

public export
intToCharCode : Width -> Signedness -> Integer -> Integer
intToCharCode w s raw =
  let u = interpBits w s raw in if isUnicodeScalar u then u else 0

-- Text sign predicate and IEEE-754 binary64 bit tests matching Inline.h

public export
minusLeadsInt : Width -> Signedness -> Integer -> Bool
minusLeadsInt w Signed   raw = toSigned w raw < 0
minusLeadsInt _ Unsigned _   = False

public export
doubleExpMask : Bits64
doubleExpMask = 0x7FF0000000000000

public export
doubleMagMask : Bits64
doubleMagMask = 0x7FFFFFFFFFFFFFFF

public export
doubleSignBit : Bits64
doubleSignBit = 0x8000000000000000

||| True iff IEEE-754 binary64 bit pattern is finite (neither Inf nor NaN).
public export
isFiniteF64Bits : Bits64 -> Bool
isFiniteF64Bits b = (b .&. doubleExpMask) /= doubleExpMask

||| Truncate the unsigned magnitude before applying the sign and wrapping.
||| The significand is positive even as a signed word, so a negative
||| exponent shifts in zeros. For subnormals the entire word shifts out.
public export
finiteF64ToBits : Width -> Bits64 -> Maybe Integer
finiteF64ToBits w bits =
  if not (isFiniteF64Bits bits) then Nothing
  else let power : Integer = cast (shiftR (bits .&. doubleExpMask) 52) - 1075
           significand = (bits .&. 0x000fffffffffffff) .|. 0x0010000000000000
           magnitude = bitShl W64 Signed (cast significand) power
       in Just (if bits .&. doubleSignBit == 0 then maskBits w magnitude else bitNeg w magnitude)

||| True iff IEEE-754 binary64 decimal text begins with '-' (sign set and not NaN).
public export
minusLeadsF64Bits : Bits64 -> Bool
minusLeadsF64Bits b =
  let signSet = (b .&. doubleSignBit) /= 0
      mag     = b .&. doubleMagMask
      isNan   = mag > doubleExpMask
  in signSet && not isNan

||| Exact IEEE-754 binary64 bit equality (distinguishes -0.0 from +0.0, reflexive on NaN).
public export
eqF64Bits : Bits64 -> Bits64 -> Bool
eqF64Bits a b = a == b

||| Canonical IEEE-754 binary64 bit encodings for common constants.
public export
f64PosZeroBits : Bits64
f64PosZeroBits = 0x0000000000000000

public export
f64NegZeroBits : Bits64
f64NegZeroBits = 0x8000000000000000

public export
f64PosInfBits : Bits64
f64PosInfBits = 0x7FF0000000000000

public export
f64NegInfBits : Bits64
f64NegInfBits = 0xFFF0000000000000

public export
f64QuietNaNBits : Bits64
f64QuietNaNBits = 0x7FF8000000000000
