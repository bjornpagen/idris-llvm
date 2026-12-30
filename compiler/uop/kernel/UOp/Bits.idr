-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact fixed-width machine arithmetic, total shifts, Euclidean division,
||| Unicode scalar conversion, and IEEE-754 bit-level predicates matching
||| runtime/rust/numeric/.
module UOp.Bits

import Data.Bits
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total

-- Single-source wire-code table decoding, converse canonicality, and
-- distinct-code roundtrip proof shared across `UOp.Bits`, `UOp.Types`,
-- `UOp.Op`, `UOp.ExtSym`, `UOp.Wire`, and `UOp.Proofs`.

public export
decodeCodeTable : (a -> Bits8) -> List a -> Bits8 -> Maybe a
decodeCodeTable _    []        _ = Nothing
decodeCodeTable code (x :: xs) b =
  case decEq (code x) b of
    Yes _ => Just x
    No  _ => decodeCodeTable code xs b

public export
0 decodeCodeTableCanon : (code : a -> Bits8) -> (xs : List a) -> (b : Bits8) -> (x : a) ->
                         decodeCodeTable code xs b = Just x -> code x = b
decodeCodeTableCanon _    []        _ _ prf = absurd prf
decodeCodeTableCanon code (y :: ys) b x prf with (decEq (code y) b)
  _ | Yes eq = case prf of Refl => eq
  _ | No  _  = decodeCodeTableCanon code ys b x prf

public export
0 codeNotIn : (a -> Bits8) -> Bits8 -> List a -> Bool
codeNotIn _    _ []        = True
codeNotIn code b (y :: ys) = case decEq (code y) b of
  Yes _ => False
  No  _ => codeNotIn code b ys

public export
0 distinctCodes : (a -> Bits8) -> List a -> Bool
distinctCodes _    []        = True
distinctCodes code (y :: ys) = codeNotIn code (code y) ys && distinctCodes code ys

public export
0 codeNotInElim : (code : a -> Bits8) -> (b : Bits8) -> (xs : List a) ->
                  codeNotIn code b xs = True -> Elem x xs -> code x = b -> Void
codeNotInElim code b (y :: ys) prf el eq with (decEq (code y) b)
  _ | Yes _  = absurd prf
  _ | No neq = case el of
    Here       => neq eq
    There rest => codeNotInElim code b ys prf rest eq

public export
0 codeTableRoundtrip : (code : a -> Bits8) -> (xs : List a) ->
                       distinctCodes code xs = True -> (x : a) -> Elem x xs ->
                       decodeCodeTable code xs (code x) = Just x
codeTableRoundtrip code (y :: ys) prf x el with (codeNotIn code (code y) ys) proof hni
  _ | False = absurd prf
  _ | True with (decEq (code y) (code x))
    _ | Yes eq = case el of
      Here       => Refl
      There rest => void (codeNotInElim code (code y) ys hni rest (sym eq))
    _ | No neq = case el of
      Here       => void (neq Refl)
      There rest => codeTableRoundtrip code ys prf x rest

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
widthCode : Width -> Bits8
widthCode W8  = 0
widthCode W16 = 1
widthCode W32 = 2
widthCode W64 = 3

public export
allWidths : List Width
allWidths = [W8, W16, W32, W64]

public export
widthFromCode : Bits8 -> Maybe Width
widthFromCode = decodeCodeTable widthCode allWidths

public export
0 widthCodeRoundtrip : (w : Width) -> widthFromCode (widthCode w) = Just w
widthCodeRoundtrip W8  = Refl
widthCodeRoundtrip W16 = Refl
widthCodeRoundtrip W32 = Refl
widthCodeRoundtrip W64 = Refl

public export
0 widthFromCodeCanon : (b : Bits8) -> (w : Width) -> widthFromCode b = Just w -> widthCode w = b
widthFromCodeCanon = decodeCodeTableCanon widthCode allWidths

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
signedCode : Signedness -> Bits8
signedCode Signed   = 0
signedCode Unsigned = 1

public export
allSignedness : List Signedness
allSignedness = [Signed, Unsigned]

public export
signedFromCode : Bits8 -> Maybe Signedness
signedFromCode = decodeCodeTable signedCode allSignedness

public export
0 signedCodeRoundtrip : (s : Signedness) -> signedFromCode (signedCode s) = Just s
signedCodeRoundtrip Signed   = Refl
signedCodeRoundtrip Unsigned = Refl

public export
0 signedFromCodeCanon : (b : Bits8) -> (s : Signedness) -> signedFromCode b = Just s -> signedCode s = b
signedFromCodeCanon = decodeCodeTableCanon signedCode allSignedness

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
0 rejectZero : {0 w : Width} -> (x : BitsWord w) -> rawBits x = 0 -> nonZeroWord x = Nothing
rejectZero x eq with (rawBits x == 0) proof zero
  _ | True  = Refl
  _ | False = absurd (trans (sym zero) (cong (== 0) eq))

export
0 rawBitsWord : (w : Width) -> (n : Integer) -> rawBits (bitsWord w n) = maskBits w n
rawBitsWord _ _ = Refl

export
0 rawZeroWord : (w : Width) -> rawBits (UOp.Bits.zeroWord {w}) = 0
rawZeroWord _ = Refl

export
0 bitsWordRawEq : (w : Width) -> (x : BitsWord w) ->
                  maskBits w (rawBits x) = rawBits x ->
                  bitsWord w (rawBits x) = x
bitsWordRawEq w (MkBitsWord r) eq = cong MkBitsWord eq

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
  let bw = widthBits w
      v  = shiftL (maskBits w a) (cast (maskBits w b `mod` cast bw))
  in maskBits w (v + shiftR v bw)

||| Exact high half of widening multiplication (`(a * b) >> widthBits w`).
||| Integer division by the positive radix already rounds negative products down.
public export
bitMulHi : Width -> Signedness -> Integer -> Integer -> Integer
bitMulHi w s a b =
  maskBits w ((interpBits w s a * interpBits w s b) `div` widthMod w)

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

||| Total logical left shift by an unsigned shift count.
movedLeft : Width -> Integer -> Integer -> Integer
movedLeft w a places =
  let bw : Integer = cast (widthBits w)
      p = maskBits w places
  in if p >= bw then 0
     else maskBits w (maskBits w a * shiftL 1 (cast p))

||| Total right shift by an unsigned shift count (arithmetic if `Signed`, logical if `Unsigned`).
movedRight : Width -> Signedness -> Integer -> Integer -> Integer
movedRight w Unsigned a places =
  let bw : Integer = cast (widthBits w)
      p = maskBits w places
  in if p >= bw then 0
     else maskBits w (maskBits w a `div` shiftL 1 (cast p))
movedRight w Signed a places =
  let bw : Integer = cast (widthBits w)
      p = maskBits w places
      sa = toSigned w a
  in if p >= bw then
       if sa < 0 then maskBits w (-1) else 0
     else maskBits w (sa `div` shiftL 1 (cast p))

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

-- Comparisons, extrema, and integer casts

public export
bitEq : Width -> Integer -> Integer -> Bool
bitEq w a b = maskBits w a == maskBits w b

public export
bitLt : Width -> Signedness -> Integer -> Integer -> Bool
bitLt w s a b = interpBits w s a < interpBits w s b

public export
bitLe : Width -> Signedness -> Integer -> Integer -> Bool
bitLe w s a b = interpBits w s a <= interpBits w s b

public export
bitSLt : Width -> Integer -> Integer -> Bool
bitSLt w = bitLt w Signed

public export
bitSLe : Width -> Integer -> Integer -> Bool
bitSLe w = bitLe w Signed

public export
bitULt : Width -> Integer -> Integer -> Bool
bitULt w = bitLt w Unsigned

public export
bitULe : Width -> Integer -> Integer -> Bool
bitULe w = bitLe w Unsigned

bitExtremum : Bool -> Width -> Signedness -> Integer -> Integer -> Integer
bitExtremum pickMax w s a b =
  if (if pickMax then not (bitLe w s a b) else bitLe w s a b) then maskBits w a else maskBits w b

public export
bitMin : Width -> Signedness -> Integer -> Integer -> Integer
bitMin = bitExtremum False

public export
bitMax : Width -> Signedness -> Integer -> Integer -> Integer
bitMax = bitExtremum True

public export
castUnsignedBits : Width -> Width -> Integer -> Integer
castUnsignedBits fromW toW a = maskBits toW (maskBits fromW a)

public export
castZExtBits : Width -> Width -> Integer -> Integer
castZExtBits = castUnsignedBits

public export
castSExtBits : Width -> Width -> Integer -> Integer
castSExtBits fromW toW a = maskBits toW (toSigned fromW a)

public export
castTruncBits : Width -> Width -> Integer -> Integer
castTruncBits = castUnsignedBits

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

||| A binary format: its stored fraction bits, its sign bit, and the unit
||| `2^-unit`, its least subnormal, of which each finite value is a multiple.
export
record Format where
  constructor MkFormat
  frac, unit : Nat
  sign : Integer

export
binary16, bfloat16, binary32, binary64 : Format
binary16 = MkFormat 10   24 0x8000
bfloat16 = MkFormat  7  133 0x8000
binary32 = MkFormat 23  149 0x80000000
binary64 = MkFormat 52 1074 0x8000000000000000

infOf : Format -> Integer
infOf f = f.sign - shiftL 1 f.frac

export
unitsOf : Format -> Integer -> Integer
unitsOf f x =
  let size = x `mod` f.sign
      one = shiftL 1 f.frac
      scale = integerToNat (shiftR size f.frac)
      n = if scale == 0 then size else shiftL (size `mod` one + one) (minus scale 1)
  in if x >= f.sign then negate n else n

||| The bits of `n / 2^scale`, rounded once with a tie to even. `below` is
||| the sign of a zero `n`. Consecutive patterns are consecutive values, so
||| a carry out of the fraction needs no case of its own.
||| A number beyond the listed powers is infinite in every format here.
export
roundBits : Format -> (below : Bool) -> (n : Integer) -> (scale : Nat) -> Integer
roundBits f below n scale =
  let size = shiftL (abs n) (S f.unit)
      lead = foldl (\k, d => if shiftR size (k + d) == 0 then k else k + d) 0
               [4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1]
      cut = max scale (minus lead (S f.frac))
      odd = shiftR size (S cut) `mod` 2
      near = shiftR (size + shiftL 1 cut - 1 + odd) (S cut) + shiftL (natToInteger (minus cut scale)) f.frac
  in (if n < 0 || (n == 0 && below) then f.sign else 0) + min (infOf f) near

||| `a * b + c` rounded once.
export
fusedBits : Format -> (a, b, c : Integer) -> Integer
fusedBits f a b c =
  let inf = infOf f
      nan = inf + shiftL 1 (minus f.frac 1)
      size : Integer -> Integer
      size x = x `mod` f.sign
      flips = (a >= f.sign) /= (b >= f.sign)
      units = unitsOf f
  in if size a > inf || size b > inf || size c > inf then nan
     else if size a == inf || size b == inf then
       if size a == 0 || size b == 0 || (size c == inf && (c >= f.sign) /= flips) then nan
       else if flips then f.sign + inf else inf
     else if size c == inf then c
     else roundBits f (flips && c >= f.sign) (units a * units b + shiftL (units c) f.unit) (f.unit + f.unit)

public export
0 maskZero : (w : Width) -> maskBits w 0 = 0
maskZero W8  = Refl
maskZero W16 = Refl
maskZero W32 = Refl
maskZero W64 = Refl
