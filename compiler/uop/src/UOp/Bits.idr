-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact fixed-width machine arithmetic, total shifts, Euclidean division,
||| Unicode scalar conversion, and IEEE-754 bit-level predicates matching
||| runtime/rust/numeric/.
module UOp.Bits

import Data.Bits
import Data.DPair
import Data.Maybe
import Decidable.Equality

%default total

||| Storage widths for machine integers and closed-height numeral families.
||| Irregular widths such as i7 or i15 are unrepresentable.
public export
data Width = W8 | W16 | W32 | W64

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
DecEq Width where
  decEq = decEqWidth

public export
Eq Width where
  a == b = case decEqWidth a b of
    Yes _ => True
    No  _ => False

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
widthFromCode : Bits8 -> Maybe Width
widthFromCode b =
  case decEq b 0 of
    Yes _ => Just W8
    No  _ => case decEq b 1 of
      Yes _ => Just W16
      No  _ => case decEq b 2 of
        Yes _ => Just W32
        No  _ => case decEq b 3 of
          Yes _ => Just W64
          No  _ => Nothing

||| Each width has one canonical wire byte recognized by `widthFromCode`.
public export
widthTag : (w : Width) -> Subset Bits8 (\b => widthFromCode b = Just w)
widthTag W8  = Element 0 Refl
widthTag W16 = Element 1 Refl
widthTag W32 = Element 2 Refl
widthTag W64 = Element 3 Refl

public export
widthCode : Width -> Bits8
widthCode w = let Element b _ = widthTag w in b

public export
0 widthCodeRoundtrip : (w : Width) -> widthFromCode (widthCode w) = Just w
widthCodeRoundtrip w with (widthTag w)
  _ | Element _ ok = ok

public export
0 widthFromCodeCanon : (b : Bits8) -> (w : Width) -> widthFromCode b = Just w -> widthCode w = b
widthFromCodeCanon b w eq with (decEq b 0)
  _ | Yes p = case eq of Refl => sym p
  _ | No _ with (decEq b 1)
    _ | Yes p = case eq of Refl => sym p
    _ | No _ with (decEq b 2)
      _ | Yes p = case eq of Refl => sym p
      _ | No _ with (decEq b 3)
        _ | Yes p = case eq of Refl => sym p
        _ | No _ = absurd eq

public export
0 widthCodeInj : (a, b : Width) -> widthCode a = widthCode b -> a = b
widthCodeInj a b eq =
  justInj (trans (sym (widthCodeRoundtrip a)) (trans (cong widthFromCode eq) (widthCodeRoundtrip b)))
  where
    justInj : {0 x, y : t} -> Just x = Just y -> x = y
    justInj Refl = Refl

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
0 widthBitsPos : (w : Width) -> (widthBits w > 0) = True
widthBitsPos W8  = Refl
widthBitsPos W16 = Refl
widthBitsPos W32 = Refl
widthBitsPos W64 = Refl

public export
0 widthModPos : (w : Width) -> (widthMod w > 0) = True
widthModPos W8  = Refl
widthModPos W16 = Refl
widthModPos W32 = Refl
widthModPos W64 = Refl

public export
0 widthModTwiceSign : (w : Width) -> widthMod w = 2 * widthSignBit w
widthModTwiceSign W8  = Refl
widthModTwiceSign W16 = Refl
widthModTwiceSign W32 = Refl
widthModTwiceSign W64 = Refl

public export
0 widthModPow2 : (w : Width) -> widthMod w = shiftL (the Integer 1) (widthBits w)
widthModPow2 W8  = Refl
widthModPow2 W16 = Refl
widthModPow2 W32 = Refl
widthModPow2 W64 = Refl

public export
data Signedness = Signed | Unsigned

public export
decEqSignedness : (a, b : Signedness) -> Dec (a = b)
decEqSignedness Signed   Signed   = Yes Refl
decEqSignedness Unsigned Unsigned = Yes Refl
decEqSignedness Signed   Unsigned = No (\case Refl impossible)
decEqSignedness Unsigned Signed   = No (\case Refl impossible)

public export
DecEq Signedness where
  decEq = decEqSignedness

public export
Eq Signedness where
  a == b = case decEqSignedness a b of
    Yes _ => True
    No  _ => False

public export
Show Signedness where
  show Signed   = "i"
  show Unsigned = "u"

public export
signedFromCode : Bits8 -> Maybe Signedness
signedFromCode b =
  case decEq b 0 of
    Yes _ => Just Signed
    No  _ => case decEq b 1 of
      Yes _ => Just Unsigned
      No  _ => Nothing

||| Each signedness has one canonical wire byte recognized by `signedFromCode`.
public export
signedTag : (s : Signedness) -> Subset Bits8 (\b => signedFromCode b = Just s)
signedTag Signed   = Element 0 Refl
signedTag Unsigned = Element 1 Refl

public export
signedCode : Signedness -> Bits8
signedCode s = let Element b _ = signedTag s in b

public export
0 signedCodeRoundtrip : (s : Signedness) -> signedFromCode (signedCode s) = Just s
signedCodeRoundtrip s with (signedTag s)
  _ | Element _ ok = ok

public export
0 signedFromCodeCanon : (b : Bits8) -> (s : Signedness) -> signedFromCode b = Just s -> signedCode s = b
signedFromCodeCanon b s eq with (decEq b 0)
  _ | Yes p = case eq of Refl => sym p
  _ | No _ with (decEq b 1)
    _ | Yes p = case eq of Refl => sym p
    _ | No _ = absurd eq

public export
0 signedCodeInj : (a, b : Signedness) -> signedCode a = signedCode b -> a = b
signedCodeInj a b eq =
  justInj (trans (sym (signedCodeRoundtrip a)) (trans (cong signedFromCode eq) (signedCodeRoundtrip b)))
  where
    justInj : {0 x, y : t} -> Just x = Just y -> x = y
    justInj Refl = Refl

||| Normalize an integer into the exact unsigned range `[0, 2^w)`.
public export
maskBits : Width -> Integer -> Integer
maskBits w x = x `mod` widthMod w

toSignedNorm : Width -> Integer -> Integer
toSignedNorm w u = if u >= widthSignBit w then u - widthMod w else u

||| Interpret raw unsigned bits `[0, 2^w)` as a two's-complement signed integer.
public export
toSigned : Width -> Integer -> Integer
toSigned w raw = toSignedNorm w (maskBits w raw)

||| Interpret raw bits according to signedness.
public export
interpBits : Width -> Signedness -> Integer -> Integer
interpBits w Signed   raw = toSigned w raw
interpBits w Unsigned raw = maskBits w raw

||| Fixed-width unsigned word normalized to `[0, 2^w)`.
||| Its constructor is private to `UOp.Bits`; every value is built through
||| `bitsWord` or a closed `BitsWord` operation so unnormalized payloads are
||| unrepresentable outside this module.
export
data BitsWord : Width -> Type where
  MkBitsWord : (raw : Integer) -> BitsWord w

||| Construct a normalized fixed-width word by reducing modulo `2^w`.
export
bitsWord : (w : Width) -> Integer -> BitsWord w
bitsWord w x = MkBitsWord (maskBits w x)

||| Canonical zero word at any width.
export
zeroWord : {0 w : Width} -> BitsWord w
zeroWord = MkBitsWord 0

||| Extract the normalized unsigned payload in `[0, 2^w)`.
export
rawBits : {0 w : Width} -> BitsWord w -> Integer
rawBits (MkBitsWord r) = r

||| Interpret a normalized word as a two's-complement signed integer.
export
toSignedWord : (w : Width) -> BitsWord w -> Integer
toSignedWord w (MkBitsWord r) = toSignedNorm w r

||| Interpret a normalized word according to signedness.
export
interpWord : (w : Width) -> Signedness -> BitsWord w -> Integer
interpWord w Signed   (MkBitsWord r) = toSignedNorm w r
interpWord _ Unsigned (MkBitsWord r) = r

export
decEqBitsWord : {0 w : Width} -> (a, b : BitsWord w) -> Dec (a = b)
decEqBitsWord (MkBitsWord a) (MkBitsWord b) =
  case decEq a b of
    Yes Refl => Yes Refl
    No  neq  => No (\case Refl => neq Refl)

export
DecEq (BitsWord w) where
  decEq = decEqBitsWord

export
Eq (BitsWord w) where
  MkBitsWord a == MkBitsWord b = a == b

export
Show (BitsWord w) where
  show (MkBitsWord r) = show r

export
0 bitsWordInj : {0 w : Width} -> (a, b : BitsWord w) -> rawBits a = rawBits b -> a = b
bitsWordInj (MkBitsWord _) (MkBitsWord _) Refl = Refl

export
0 rawBitsOfWord : (w : Width) -> (x : Integer) -> rawBits (bitsWord w x) = maskBits w x
rawBitsOfWord _ _ = Refl

export
0 bitsWordFromRaw : {w : Width} -> (x : BitsWord w) ->
                    (0 norm : maskBits w (rawBits x) = rawBits x) ->
                    bitsWord w (rawBits x) = x
bitsWordFromRaw (MkBitsWord _) norm = cong MkBitsWord norm

||| Normalized fixed-width word proven nonzero.
||| Division and remainder operations accept `NonZeroWord w` so division by
||| zero is unrepresentable at call sites.
export
data NonZeroWord : Width -> Type where
  MkNonZeroWord : (word : BitsWord w) -> (0 nz : (rawBits word == 0) = False) -> NonZeroWord w

||| Parse a `BitsWord w` at the boundary into a `NonZeroWord w`.
export
nonZeroWord : {0 w : Width} -> BitsWord w -> Maybe (NonZeroWord w)
nonZeroWord word with (rawBits word == 0) proof eq
  _ | True  = Nothing
  _ | False = Just (MkNonZeroWord word eq)

export
nonZeroVal : {0 w : Width} -> NonZeroWord w -> BitsWord w
nonZeroVal (MkNonZeroWord word _) = word

export
0 nonZeroProof : {0 w : Width} -> (d : NonZeroWord w) -> (rawBits (nonZeroVal d) == 0) = False
nonZeroProof (MkNonZeroWord _ nz) = nz

export
0 nonZeroWordRoundtrip : {0 w : Width} -> (d : NonZeroWord w) ->
                         nonZeroWord (nonZeroVal d) = Just d
nonZeroWordRoundtrip (MkNonZeroWord word nz) with (rawBits word == 0)
  nonZeroWordRoundtrip (MkNonZeroWord word Refl) | False = Refl

export
0 nonZeroWordZero : {0 w : Width} -> nonZeroWord (zeroWord {w}) = Nothing
nonZeroWordZero = Refl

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

clz64 : Bits64 -> Integer
clz64 v =
  if v == 0 then 64
  else
    let (n1, v1) = if (v  .&. 0xFFFFFFFF00000000) == 0 then (32,     shiftL v  32) else (0,  v)
        (n2, v2) = if (v1 .&. 0xFFFF000000000000) == 0 then (n1 + 16, shiftL v1 16) else (n1, v1)
        (n3, v3) = if (v2 .&. 0xFF00000000000000) == 0 then (n2 + 8,  shiftL v2 8)  else (n2, v2)
        (n4, v4) = if (v3 .&. 0xF000000000000000) == 0 then (n3 + 4,  shiftL v3 4)  else (n3, v3)
        (n5, v5) = if (v4 .&. 0xC000000000000000) == 0 then (n4 + 2,  shiftL v4 2)  else (n4, v4)
    in if (v5 .&. 0x8000000000000000) == 0 then n5 + 1 else n5

||| Exact fixed-width count leading zeros (`0` -> `widthBits w`).
public export
bitClz : Width -> Integer -> Integer
bitClz w a = clz64 (toBits64 w a) - (64 - cast (widthBits w))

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
||| Integer division by the positive radix already rounds negative products down.
public export
bitMulHi : Width -> Signedness -> Integer -> Integer -> Integer
bitMulHi w s a b =
  maskBits w ((interpBits w s a * interpBits w s b) `div` widthMod w)

public export
0 mulHiRadix : (w : Width) -> (s : Signedness) -> (a, b : Integer) ->
  let radix = shiftL (the Integer 1) (widthBits w) in
  bitMulHi w s a b = ((interpBits w s a * interpBits w s b) `div` radix) `mod` radix
mulHiRadix W8  s a b = Refl
mulHiRadix W16 s a b = Refl
mulHiRadix W32 s a b = Refl
mulHiRadix W64 s a b = Refl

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

||| Unsigned division with a statically nonzero divisor (no zero-divisor branch).
export
bitUDivChecked : (w : Width) -> BitsWord w -> NonZeroWord w -> BitsWord w
bitUDivChecked w (MkBitsWord ua) (MkNonZeroWord (MkBitsWord ub) _) =
  MkBitsWord (maskBits w (ua `div` ub))

||| Unsigned remainder with a statically nonzero divisor (no zero-divisor branch).
export
bitURemChecked : (w : Width) -> BitsWord w -> NonZeroWord w -> BitsWord w
bitURemChecked w (MkBitsWord ua) (MkNonZeroWord (MkBitsWord ub) _) =
  MkBitsWord (maskBits w (ua `mod` ub))

||| Euclidean quotient and remainder with a statically nonzero divisor,
||| matching runtime/rust/numeric/. Remainder always lies in `[0, |b|)`;
||| `INT_MIN / -1` wraps to `(INT_MIN, 0)`.
export
bitEuclidDivModChecked : (w : Width) -> BitsWord w -> NonZeroWord w -> (BitsWord w, BitsWord w)
bitEuclidDivModChecked w (MkBitsWord ua) (MkNonZeroWord (MkBitsWord ub) _) =
  let sa = toSignedNorm w ua
      sb = toSignedNorm w ub
      minVal = negate (widthSignBit w)
  in if sa == minVal && sb == (-1) then (bitsWord w minVal, zeroWord)
     else
       let (q, r) = truncDivMod sa sb
       in if r < 0 then
            if sb > 0 then (bitsWord w (q - 1), bitsWord w (r + sb))
            else (bitsWord w (q + 1), bitsWord w (r - sb))
          else (bitsWord w q, bitsWord w r)

export
bitEuclidDivChecked : (w : Width) -> BitsWord w -> NonZeroWord w -> BitsWord w
bitEuclidDivChecked w a b = fst (bitEuclidDivModChecked w a b)

export
bitEuclidModChecked : (w : Width) -> BitsWord w -> NonZeroWord w -> BitsWord w
bitEuclidModChecked w a b = snd (bitEuclidDivModChecked w a b)

||| Unsigned division (caller has guarded `b /= 0`).
public export
bitUDiv : Width -> Integer -> Integer -> Integer
bitUDiv w a b =
  case nonZeroWord (bitsWord w b) of
    Nothing => 0
    Just d  => rawBits (bitUDivChecked w (bitsWord w a) d)

||| Unsigned remainder (caller has guarded `b /= 0`).
public export
bitURem : Width -> Integer -> Integer -> Integer
bitURem w a b =
  case nonZeroWord (bitsWord w b) of
    Nothing => 0
    Just d  => rawBits (bitURemChecked w (bitsWord w a) d)

||| Euclidean quotient and remainder matching runtime/rust/numeric/.
||| Remainder always lies in `[0, |b|)`; `INT_MIN / -1` wraps to `(INT_MIN, 0)`.
public export
bitEuclidDivMod : Width -> Integer -> Integer -> (Integer, Integer)
bitEuclidDivMod w a b =
  case nonZeroWord (bitsWord w b) of
    Nothing => (0, 0)
    Just d  => let (q, r) = bitEuclidDivModChecked w (bitsWord w a) d
               in (rawBits q, rawBits r)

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
     else maskBits w (sa `div` pow2 (cast p))

||| Total Idris shift matching runtime/rust/numeric/.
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

||| Zero-extend a normalized word to a strictly wider width.
export
castZExtWord : (fromW, toW : Width) ->
               {auto 0 ok : widthBits fromW < widthBits toW = True} ->
               BitsWord fromW -> BitsWord toW
castZExtWord _ toW (MkBitsWord r) = MkBitsWord (maskBits toW r)

||| Sign-extend a normalized word to a strictly wider width.
export
castSExtWord : (fromW, toW : Width) ->
               {auto 0 ok : widthBits fromW < widthBits toW = True} ->
               BitsWord fromW -> BitsWord toW
castSExtWord fromW toW (MkBitsWord r) = MkBitsWord (maskBits toW (toSignedNorm fromW r))

||| Truncate a normalized word to a strictly narrower width.
export
castTruncWord : (fromW, toW : Width) ->
                {auto 0 ok : widthBits toW < widthBits fromW = True} ->
                BitsWord fromW -> BitsWord toW
castTruncWord _ toW (MkBitsWord r) = MkBitsWord (maskBits toW r)

public export
castZExtBits : Width -> Width -> Integer -> Integer
castZExtBits fromW toW a = maskBits toW (maskBits fromW a)

public export
castSExtBits : Width -> Width -> Integer -> Integer
castSExtBits fromW toW a = maskBits toW (toSigned fromW a)

public export
castTruncBits : Width -> Width -> Integer -> Integer
castTruncBits fromW toW a = maskBits toW (maskBits fromW a)

export
0 castZExtWordSpec : (fromW, toW : Width) ->
                     {auto 0 ok : widthBits fromW < widthBits toW = True} ->
                     (a : Integer) ->
                     rawBits (castZExtWord fromW toW (bitsWord fromW a)) = castZExtBits fromW toW a
castZExtWordSpec _ _ _ = Refl

export
0 castSExtWordSpec : (fromW, toW : Width) ->
                     {auto 0 ok : widthBits fromW < widthBits toW = True} ->
                     (a : Integer) ->
                     rawBits (castSExtWord fromW toW (bitsWord fromW a)) = castSExtBits fromW toW a
castSExtWordSpec _ _ _ = Refl

export
0 castTruncWordSpec : (fromW, toW : Width) ->
                      {auto 0 ok : widthBits toW < widthBits fromW = True} ->
                      (a : Integer) ->
                      rawBits (castTruncWord fromW toW (bitsWord fromW a)) = castTruncBits fromW toW a
castTruncWordSpec _ _ _ = Refl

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

public export
0 intToCharCodeValid : (w : Width) -> (s : Signedness) -> (raw : Integer) ->
                       isUnicodeScalar (intToCharCode w s raw) = True
intToCharCodeValid w s raw with (isUnicodeScalar (interpBits w s raw)) proof eq
  _ | True  = eq
  _ | False = Refl

-- IEEE-754 binary64 bit tests matching runtime/rust/numeric/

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

export
finiteF64ToWord : (w : Width) -> Bits64 -> Maybe (BitsWord w)
finiteF64ToWord w bits = map (bitsWord w) (finiteF64ToBits w bits)

public export
0 finiteF64ToBitsSpec : (w : Width) -> (bits : Bits64) ->
                        isJust (finiteF64ToBits w bits) = isFiniteF64Bits bits
finiteF64ToBitsSpec w bits with (isFiniteF64Bits bits)
  _ | False = Refl
  _ | True  = Refl

export
0 finiteF64ToWordSpec : (w : Width) -> (bits : Bits64) ->
                        isJust (finiteF64ToWord w bits) = isFiniteF64Bits bits
finiteF64ToWordSpec w bits with (isFiniteF64Bits bits)
  _ | False = Refl
  _ | True  = Refl

-- Erased modular arithmetic specification laws

public export
0 maskZero : (w : Width) -> maskBits w 0 = 0
maskZero W8  = Refl
maskZero W16 = Refl
maskZero W32 = Refl
maskZero W64 = Refl

public export
0 maskOne : (w : Width) -> maskBits w 1 = 1
maskOne W8  = Refl
maskOne W16 = Refl
maskOne W32 = Refl
maskOne W64 = Refl

||| Primitive modular-arithmetic laws for built-in `Integer` operations
||| (`mod`, `+`, `-`, `*`, `negate`, `<`, `<=`) that do not reduce on symbolic
||| variables. All fields are erased (quantity 0).
public export
record IntModLaws where
  constructor MkIntModLaws
  0 maskIdem    : (w : Width) -> (x : Integer) -> maskBits w (maskBits w x) = maskBits w x
  0 maskRangeLo : (w : Width) -> (x : Integer) -> (0 <= maskBits w x) = True
  0 maskRangeHi : (w : Width) -> (x : Integer) -> (maskBits w x < widthMod w) = True
  0 maskNeg     : (w : Width) -> (a : Integer) ->
                  maskBits w (negate (maskBits w a)) = maskBits w (negate a)
  0 maskAddL    : (w : Width) -> (a, b : Integer) ->
                  maskBits w (maskBits w a + b) = maskBits w (a + b)
  0 maskAddR    : (w : Width) -> (a, b : Integer) ->
                  maskBits w (a + maskBits w b) = maskBits w (a + b)
  0 maskSubL    : (w : Width) -> (a, b : Integer) ->
                  maskBits w (maskBits w a - b) = maskBits w (a - b)
  0 maskSubR    : (w : Width) -> (a, b : Integer) ->
                  maskBits w (a - maskBits w b) = maskBits w (a - b)
  0 maskMulL    : (w : Width) -> (a, b : Integer) ->
                  maskBits w (maskBits w a * b) = maskBits w (a * b)
  0 maskMulR    : (w : Width) -> (a, b : Integer) ->
                  maskBits w (a * maskBits w b) = maskBits w (a * b)
  0 addComm     : (a, b : Integer) -> a + b = b + a
  0 mulComm     : (a, b : Integer) -> a * b = b * a
  0 addZeroR    : (a : Integer) -> a + 0 = a
  0 subZeroR    : (a : Integer) -> a - 0 = a
  0 subSelf     : (a : Integer) -> a - a = 0
  0 mulOneR     : (a : Integer) -> a * 1 = a
  0 mulZeroR    : (a : Integer) -> a * 0 = 0
  0 negNeg      : (a : Integer) -> negate (negate a) = a

public export
0 bitAddComm : (0 laws : IntModLaws) -> (w : Width) -> (a, b : Integer) ->
               bitAdd w a b = bitAdd w b a
bitAddComm laws w a b = cong (maskBits w) (laws.addComm (maskBits w a) (maskBits w b))

public export
0 bitAddZeroR : (0 laws : IntModLaws) -> (w : Width) -> (a : Integer) ->
                bitAdd w a 0 = maskBits w a
bitAddZeroR laws w a =
  trans (cong (\x => maskBits w (maskBits w a + x)) (maskZero w)) $
  trans (cong (maskBits w) (laws.addZeroR (maskBits w a)))
        (laws.maskIdem w a)

public export
0 bitAddMask : (0 laws : IntModLaws) -> (w : Width) -> (a, b : Integer) ->
               bitAdd w a b = maskBits w (a + b)
bitAddMask laws w a b =
  trans (laws.maskAddL w a (maskBits w b)) (laws.maskAddR w a b)

public export
0 bitSubZeroR : (0 laws : IntModLaws) -> (w : Width) -> (a : Integer) ->
                bitSub w a 0 = maskBits w a
bitSubZeroR laws w a =
  trans (cong (\x => maskBits w (maskBits w a - x)) (maskZero w)) $
  trans (cong (maskBits w) (laws.subZeroR (maskBits w a)))
        (laws.maskIdem w a)

public export
0 bitSubSelf : (0 laws : IntModLaws) -> (w : Width) -> (a : Integer) ->
               bitSub w a a = 0
bitSubSelf laws w a =
  trans (cong (maskBits w) (laws.subSelf (maskBits w a)))
        (maskZero w)

public export
0 bitSubMask : (0 laws : IntModLaws) -> (w : Width) -> (a, b : Integer) ->
               bitSub w a b = maskBits w (a - b)
bitSubMask laws w a b =
  trans (laws.maskSubL w a (maskBits w b)) (laws.maskSubR w a b)

public export
0 bitMulComm : (0 laws : IntModLaws) -> (w : Width) -> (a, b : Integer) ->
               bitMul w a b = bitMul w b a
bitMulComm laws w a b = cong (maskBits w) (laws.mulComm (maskBits w a) (maskBits w b))

public export
0 bitMulZeroR : (0 laws : IntModLaws) -> (w : Width) -> (a : Integer) ->
                bitMul w a 0 = 0
bitMulZeroR laws w a =
  trans (cong (\x => maskBits w (maskBits w a * x)) (maskZero w)) $
  trans (cong (maskBits w) (laws.mulZeroR (maskBits w a)))
        (maskZero w)

public export
0 bitMulOneR : (0 laws : IntModLaws) -> (w : Width) -> (a : Integer) ->
               bitMul w a 1 = maskBits w a
bitMulOneR laws w a =
  trans (cong (\x => maskBits w (maskBits w a * x)) (maskOne w)) $
  trans (cong (maskBits w) (laws.mulOneR (maskBits w a)))
        (laws.maskIdem w a)

public export
0 bitMulMask : (0 laws : IntModLaws) -> (w : Width) -> (a, b : Integer) ->
               bitMul w a b = maskBits w (a * b)
bitMulMask laws w a b =
  trans (laws.maskMulL w a (maskBits w b)) (laws.maskMulR w a b)

public export
0 bitNegInvol : (0 laws : IntModLaws) -> (w : Width) -> (a : Integer) ->
                bitNeg w (bitNeg w a) = maskBits w a
bitNegInvol laws w a =
  trans (cong (\x => maskBits w (negate x)) (laws.maskIdem w (negate (maskBits w a)))) $
  trans (laws.maskNeg w (negate (maskBits w a))) $
  trans (cong (maskBits w) (laws.negNeg (maskBits w a)))
        (laws.maskIdem w a)

export
0 bitsWordMaskIdem : (0 laws : IntModLaws) -> (w : Width) -> (a : Integer) ->
                     bitsWord w (rawBits (bitsWord w a)) = bitsWord w a
bitsWordMaskIdem laws w a = bitsWordInj _ _ (laws.maskIdem w a)
