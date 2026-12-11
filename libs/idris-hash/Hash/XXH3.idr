-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| XXH3's 128-bit hash of a byte array, seed 0 and the default secret, as
||| LLVM's `xxh3_128bits` computes it. It is a library of its own because
||| the frontend and the type checker both hash: one copy, which both
||| import.
|||
||| Every read is typed inside the bytes it reads. The length is taken
||| apart once, by a view whose cases are the hash's ranges, each holding
||| the bounds its reads need; a conditional round and the long hash's loop
||| over stripes decide by their own comparisons, whose evidence types the
||| reads they guard. No read is checked again, and none can be past the
||| end. Every word of the secret the hash reads is a constant, read once.
module Hash.XXH3

import Array
import Control.WellFounded
import Data.Bits
import Data.Fin
import Data.List1
import Data.Nat
import Data.Nat.Order.Properties
import Data.So

%default total

||| XXH3's 128-bit hash of a byte sequence: its low and high 64 bits.
public export
record Hash128 where
  constructor MkHash128
  low : Bits64
  high : Bits64

-- XXH3's 128-bit variant, seed 0 and the default secret, as LLVM's
-- `xxh3_128bits` computes it, in plain Idris over Bits64, whose arithmetic
-- is modulo 2^64: both hosts run it, Chez at stage 0, where a primitive
-- of ours would have no meaning, and idris-llvm after, with the same values.
-- The word operations are base's `Data.Bits` on `Bits64`.

-- A shift's amount is a `Fin 64`, as `Data.Bits` takes it: every shift
-- the hash makes is by a constant, written where it is made.
shr : Bits64 -> Fin 64 -> Bits64
shr = shiftR

shl : Bits64 -> Fin 64 -> Bits64
shl = shiftL

xor64 : Bits64 -> Bits64 -> Bits64
xor64 = xor

and64 : Bits64 -> Bits64 -> Bits64
and64 = (.&.)

or64 : Bits64 -> Bits64 -> Bits64
or64 = (.|.)

prime32_1, prime32_2, prime32_3 : Bits64
prime32_1 = 0x9E3779B1
prime32_2 = 0x85EBCA77
prime32_3 = 0xC2B2AE3D

prime64_1, prime64_2, prime64_3, prime64_4, prime64_5 : Bits64
prime64_1 = 11400714785074694791
prime64_2 = 14029467366897019727
prime64_3 = 1609587929392839161
prime64_4 = 9650029242287828579
prime64_5 = 2870177450012600261

primeMx1, primeMx2 : Bits64
primeMx1 = 0x165667919E3779F9
primeMx2 = 0x9FB21C651E98DF25

------------------------------------------------------------------------------
-- Bounds
------------------------------------------------------------------------------

||| A fact between numerals, decided where it is written: `a` is at most
||| `b`.
0 atMost : (a, b : Nat) -> {auto 0 holds : So (a < S b)} -> LTE a b
atMost a b = fromLteSucc (ltOpReflectsLT a (S b) holds)

||| What a comparison that failed says: `m` is no less than `n`.
0 notBelow : (m, n : Nat) -> So (not (m < n)) -> LTE n m
notBelow m Z _ = LTEZero
notBelow Z (S n) prf = absurd prf
notBelow (S m) (S n) prf = LTESucc (notBelow m n prf)

||| What a comparison that held says: `n` is below the successor of `k`.
0 below : (n, k : Nat) -> So (n < S k) -> LTE n k
below n k holds = fromLteSucc (ltOpReflectsLT n (S k) holds)

||| The first `w` of `big` bytes from `at`, which are inside the `n`.
0 leading : LTE w big -> LTE (at + big) n -> LTE (at + w) n
leading {at} {w} {big} inner outer = transitive (plusLteMonotoneLeft at w big inner) outer

||| `w` bytes `off` into `big` bytes from `at`, which are inside the `n`.
0 inside : LTE (off + w) big -> LTE (at + big) n -> LTE ((at + off) + w) n
inside {at} {off} {w} {big} {n} inner outer =
  replace {p = \m => LTE m n} (plusAssociative at off w)
    (transitive (plusLteMonotoneLeft at (off + w) big inner) outer)

||| `w` bytes that end `k` bytes before the end of the `n`.
0 fromEnd : (k, w : Nat) -> LTE w k -> LTE k n -> LTE (minus n k + w) n
fromEnd {n} k w wk kn =
  replace {p = LTE (minus n k + w)} (plusMinusLte k n kn) (plusLteMonotoneLeft (minus n k) w k wk)

||| What is left past a stripe is less than what was left before it.
0 fewer : (n, at : Nat) -> LTE (at + 64) n -> LT (minus n (at + 64)) (minus n at)
fewer n at fits =
  replace {p = \m => LT m (minus n at)} (minusMinusMinusPlus n at 64)
    (minusPosLT 64 (minus n at) (LTESucc LTEZero)
      (replace {p = \m => LTE m (minus n at)} (minusPlus {n = 64} at) (minusLteMonotone {p = at} fits)))

------------------------------------------------------------------------------
-- Reading
------------------------------------------------------------------------------

||| One byte at `at` inside `n` means `at < n`.
0 oneMore : LTE (k + 1) n -> LT k n
oneMore {k} fits = replace {p = \m => LTE m n} (plusCommutative k 1) fits

||| The byte at `at`, widened to 64 bits: direct 1D read, no `Index` cell.
byteAt : Vector n Bits8 -> (at : Nat) -> (0 _ : LTE (at + 1) n) -> Bits64
byteAt v at fits = cast (index1 v (natToFinLT at {prf = oneMore fits}))

||| The little-endian 32-bit word of the four bytes from `at`, unrolled with no
||| recursion or `Index` allocation.
word32 : Vector n Bits8 -> (at : Nat) -> (0 _ : LTE (at + 4) n) -> Bits64
word32 v at fits =
  or64 (or64 (byteAt v at (leading (atMost 1 4) fits))
             (shl (byteAt v (at + 1) (inside (atMost 2 4) fits)) 8))
       (or64 (shl (byteAt v (at + 2) (inside (atMost 3 4) fits)) 16)
             (shl (byteAt v (at + 3) (inside (atMost 4 4) fits)) 24))

||| The little-endian 64-bit word of the eight bytes from `at`, unrolled as two
||| 32-bit halves with no recursion or `Index` allocation.
word64 : Vector n Bits8 -> (at : Nat) -> (0 _ : LTE (at + 8) n) -> Bits64
word64 v at fits =
  or64 (word32 v at (leading (atMost 4 8) fits))
       (shl (word32 v (at + 4) (inside (atMost 8 8) fits)) 32)

||| Sixteen bytes as two little-endian words, as the hash reads them.
Block : Type
Block = (Bits64, Bits64)

||| The block of the sixteen bytes from `at`.
block : Vector n Bits8 -> (at : Nat) -> (0 _ : LTE (at + 16) n) -> Block
block v at fits =
  (word64 v at (leading (atMost 8 16) fits), word64 v (at + 8) (inside (atMost 16 16) fits))

||| Eight words of the long hash, as it reads a stripe of the input, its
||| secret and its accumulators: four pairs of neighbours held flat with no
||| `Vect` spine or `Block` pairs.
record Lanes where
  constructor MkLanes
  l0, l1, l2, l3, l4, l5, l6, l7 : Bits64

||| The stripe of the sixty-four bytes from `at`.
stripeAt : Vector n Bits8 -> (at : Nat) -> (0 _ : LTE (at + 64) n) -> Lanes
stripeAt v at fits =
  MkLanes
    (word64 v at        (leading (atMost 8  64) fits))
    (word64 v (at + 8)  (inside  (atMost 16 64) fits))
    (word64 v (at + 16) (inside  (atMost 24 64) fits))
    (word64 v (at + 24) (inside  (atMost 32 64) fits))
    (word64 v (at + 32) (inside  (atMost 40 64) fits))
    (word64 v (at + 40) (inside  (atMost 48 64) fits))
    (word64 v (at + 48) (inside  (atMost 56 64) fits))
    (word64 v (at + 56) (inside  (atMost 64 64) fits))

------------------------------------------------------------------------------
-- The secret
------------------------------------------------------------------------------

||| The default secret, pseudorandom bytes taken from FARSH.
secret : Vector 192 Bits8
secret = Array.fromList
  [ 0xb8, 0xfe, 0x6c, 0x39, 0x23, 0xa4, 0x4b, 0xbe, 0x7c, 0x01, 0x81, 0x2c, 0xf7, 0x21, 0xad, 0x1c
  , 0xde, 0xd4, 0x6d, 0xe9, 0x83, 0x90, 0x97, 0xdb, 0x72, 0x40, 0xa4, 0xa4, 0xb7, 0xb3, 0x67, 0x1f
  , 0xcb, 0x79, 0xe6, 0x4e, 0xcc, 0xc0, 0xe5, 0x78, 0x82, 0x5a, 0xd0, 0x7d, 0xcc, 0xff, 0x72, 0x21
  , 0xb8, 0x08, 0x46, 0x74, 0xf7, 0x43, 0x24, 0x8e, 0xe0, 0x35, 0x90, 0xe6, 0x81, 0x3a, 0x26, 0x4c
  , 0x3c, 0x28, 0x52, 0xbb, 0x91, 0xc3, 0x00, 0xcb, 0x88, 0xd0, 0x65, 0x8b, 0x1b, 0x53, 0x2e, 0xa3
  , 0x71, 0x64, 0x48, 0x97, 0xa2, 0x0d, 0xf9, 0x4e, 0x38, 0x19, 0xef, 0x46, 0xa9, 0xde, 0xac, 0xd8
  , 0xa8, 0xfa, 0x76, 0x3f, 0xe3, 0x9c, 0x34, 0x3f, 0xf9, 0xdc, 0xbb, 0xc7, 0xc7, 0x0b, 0x4f, 0x1d
  , 0x8a, 0x51, 0xe0, 0x4b, 0xcd, 0xb4, 0x59, 0x31, 0xc8, 0x9f, 0x7e, 0xc9, 0xd9, 0x78, 0x73, 0x64
  , 0xea, 0xc5, 0xac, 0x83, 0x34, 0xd3, 0xeb, 0xc3, 0xc5, 0x81, 0xa0, 0xff, 0xfa, 0x13, 0x63, 0xeb
  , 0x17, 0x0d, 0xdd, 0x51, 0xb7, 0xf0, 0xda, 0x49, 0xd3, 0x16, 0x55, 0x26, 0x29, 0xd4, 0x68, 0x9e
  , 0x2b, 0x16, 0xbe, 0x58, 0x7d, 0x47, 0xa1, 0xfc, 0x8f, 0xf8, 0xb8, 0xd1, 0x7a, 0xd0, 0x31, 0xce
  , 0x45, 0xcb, 0x3a, 0x8f, 0x95, 0x16, 0x04, 0x28, 0xaf, 0xd7, 0xfb, 0xca, 0xbb, 0x4b, 0x40, 0x7e ]

||| The secret's little-endian 32-bit word from a numeral offset.
secretWord32 : (at : Nat) -> {auto 0 fits : So (at + 4 < S 192)} -> Bits64
secretWord32 at = word32 secret at (atMost (at + 4) 192)

||| The secret's little-endian 64-bit word from a numeral offset.
secretWord64 : (at : Nat) -> {auto 0 fits : So (at + 8 < S 192)} -> Bits64
secretWord64 at = word64 secret at (atMost (at + 8) 192)

||| The secret's 32 bytes from a numeral offset, as two blocks: the key a
||| round of the mid-size hashes mixes its two blocks of the input with.
RoundKey : Type
RoundKey = (Block, Block)

roundKey : (at : Nat) -> {auto 0 fits : So (at + 32 < S 192)} -> RoundKey
roundKey at =
  let 0 whole = atMost (at + 32) 192 in
  (block secret at (leading (atMost 16 32) whole), block secret (at + 16) (inside (atMost 32 32) whole))

||| The secret's stripe from a numeral offset.
secretLanes : (at : Nat) -> {auto 0 fits : So (at + 64 < S 192)} -> Lanes
secretLanes at = stripeAt secret at (atMost (at + 64) 192)

-- The secret's words each range of the hash reads, each a constant.

||| What one to three bytes are flipped with, low and high.
tinyFlip : Block
tinyFlip = (xor64 (secretWord32 0) (secretWord32 4), xor64 (secretWord32 8) (secretWord32 12))

||| What four to eight bytes are flipped with.
smallFlip : Bits64
smallFlip = xor64 (secretWord64 16) (secretWord64 24)

||| What nine to sixteen bytes are flipped with, low and high.
shortFlip : Block
shortFlip = (xor64 (secretWord64 32) (secretWord64 40), xor64 (secretWord64 48) (secretWord64 56))

||| The keys of the mid-size hashes' rounds, by their offsets.
key0, key32, key64, key96, key3, key35, key67, key103 : RoundKey
key0 = roundKey 0
key32 = roundKey 32
key64 = roundKey 64
key96 = roundKey 96
key3 = roundKey 3
key35 = roundKey 35
key67 = roundKey 67
key103 = roundKey 103

||| The secret each stripe of a block is accumulated with, in the order of
||| the block's sixteen stripes.
stripeKeys : List1 Lanes
stripeKeys =
  secretLanes 0 ::: [ secretLanes 8, secretLanes 16, secretLanes 24, secretLanes 32, secretLanes 40
                    , secretLanes 48, secretLanes 56, secretLanes 64, secretLanes 72, secretLanes 80
                    , secretLanes 88, secretLanes 96, secretLanes 104, secretLanes 112, secretLanes 120 ]

||| The secret a block's accumulators are scrambled with, after its last
||| stripe; that of the input's last 64 bytes; and those the two halves of
||| the hash merge the accumulators with.
scrambleKey, lastKey, lowKey, highKey : Lanes
scrambleKey = secretLanes 128
lastKey = secretLanes 121
lowKey = secretLanes 11
highKey = secretLanes 117

------------------------------------------------------------------------------
-- Mixing
------------------------------------------------------------------------------

low32 : Bits64 -> Bits64
low32 x = and64 x 0xFFFFFFFF

||| The 128-bit product of two words, by 32-bit halves, as the reference's
||| portable path computes it.
mult128 : Bits64 -> Bits64 -> Hash128
mult128 lhs rhs =
  let loLo = low32 lhs * low32 rhs
      hiLo = shr lhs 32 * low32 rhs
      loHi = low32 lhs * shr rhs 32
      hiHi = shr lhs 32 * shr rhs 32
      cross = shr loLo 32 + low32 hiLo + loHi
      upper = shr hiLo 32 + shr cross 32 + hiHi
      lower = or64 (shl cross 32) (low32 loLo)
  in MkHash128 lower upper

||| The 128-bit product folded to 64 bits by exclusive or.
fold64 : Bits64 -> Bits64 -> Bits64
fold64 a b = let p = mult128 a b in xor64 p.low p.high

avalanche64 : Bits64 -> Bits64
avalanche64 h0 =
  let h1 = xor64 h0 (shr h0 33)
      h2 = h1 * prime64_2
      h3 = xor64 h2 (shr h2 29)
      h4 = h3 * prime64_3
  in xor64 h4 (shr h4 32)

avalanche3 : Bits64 -> Bits64
avalanche3 h0 =
  let h1 = xor64 h0 (shr h0 37)
      h2 = h1 * primeMx1
  in xor64 h2 (shr h2 32)

byteswap32 : Bits64 -> Bits64
byteswap32 x =
  or64 (or64 (shl (and64 x 0xFF) 24) (shl (and64 (shr x 8) 0xFF) 16))
       (or64 (shl (and64 (shr x 16) 0xFF) 8) (and64 (shr x 24) 0xFF))

byteswap64 : Bits64 -> Bits64
byteswap64 x = or64 (shl (byteswap32 (low32 x)) 32) (byteswap32 (shr x 32))

||| A 32-bit word rotated left by 13 bits, the one rotation the hash makes.
rotl32by13 : Bits64 -> Bits64
rotl32by13 x = low32 (or64 (shl x 13) (shr (low32 x) 19))

||| A block of the input mixed with a block of the secret.
mix16 : Block -> Block -> Bits64
mix16 (i0, i1) (s0, s1) = fold64 (xor64 s0 i0) (xor64 s1 i1)

||| Two blocks of the input mixed into the accumulators with a round's key.
mix32 : Hash128 -> Block -> Block -> RoundKey -> Hash128
mix32 acc b1 b2 (k1, k2) =
  let low1 = acc.low + mix16 b1 k1
      low2 = xor64 low1 (fst b2 + snd b2)
      high1 = acc.high + mix16 b2 k2
      high2 = xor64 high1 (fst b1 + snd b1)
  in MkHash128 low2 high2

||| The last step of the mid-size hashes.
finishMid : Hash128 -> Bits64 -> Hash128
finishMid acc len =
  let low = acc.low + acc.high
      high = acc.low * prime64_1 + acc.high * prime64_4 + len * prime64_2
  in MkHash128 (avalanche3 low) (0 - avalanche3 high)

laneProd : Bits64 -> Bits64
laneProd k = low32 k * shr k 32

||| One 64-byte stripe accumulated with its secret.
accumulateStripe : Lanes -> Lanes -> Lanes -> Lanes
accumulateStripe a d k =
  MkLanes
    (a.l0 + d.l1 + laneProd (xor64 d.l0 k.l0)) (a.l1 + d.l0 + laneProd (xor64 d.l1 k.l1))
    (a.l2 + d.l3 + laneProd (xor64 d.l2 k.l2)) (a.l3 + d.l2 + laneProd (xor64 d.l3 k.l3))
    (a.l4 + d.l5 + laneProd (xor64 d.l4 k.l4)) (a.l5 + d.l4 + laneProd (xor64 d.l5 k.l5))
    (a.l6 + d.l7 + laneProd (xor64 d.l6 k.l6)) (a.l7 + d.l6 + laneProd (xor64 d.l7 k.l7))

scrambleLane : Bits64 -> Bits64 -> Bits64
scrambleLane a k = xor64 (xor64 a (shr a 47)) k * prime32_1

||| The accumulators scrambled with the secret.
scramble : Lanes -> Lanes
scramble a =
  let k = scrambleKey in
  MkLanes
    (scrambleLane a.l0 k.l0) (scrambleLane a.l1 k.l1)
    (scrambleLane a.l2 k.l2) (scrambleLane a.l3 k.l3)
    (scrambleLane a.l4 k.l4) (scrambleLane a.l5 k.l5)
    (scrambleLane a.l6 k.l6) (scrambleLane a.l7 k.l7)

||| The accumulators merged into one word, with the secret `key`.
mergeLanes : Lanes -> Lanes -> Bits64 -> Bits64
mergeLanes a k start =
  let s0 = start + fold64 (xor64 a.l0 k.l0) (xor64 a.l1 k.l1)
      s1 = s0    + fold64 (xor64 a.l2 k.l2) (xor64 a.l3 k.l3)
      s2 = s1    + fold64 (xor64 a.l4 k.l4) (xor64 a.l5 k.l5)
      s3 = s2    + fold64 (xor64 a.l6 k.l6) (xor64 a.l7 k.l7)
  in avalanche3 s3

------------------------------------------------------------------------------
-- The ranges
------------------------------------------------------------------------------

||| An input's length, as the range of the hash it takes: no bytes, one,
||| two or three, then four to eight, nine to sixteen, seventeen to 128,
||| 129 to 240, and more, each with its bounds.
data Size : Nat -> Type where
  Zero : Size 0
  One : Size 1
  Two : Size 2
  Three : Size 3
  Small : (0 low : LTE 4 n) -> (0 high : LTE n 8) -> Size n
  Short : (0 low : LTE 9 n) -> (0 high : LTE n 16) -> Size n
  Mid : (0 low : LTE 17 n) -> (0 high : LTE n 128) -> Size n
  Wide : (0 low : LTE 129 n) -> (0 high : LTE n 240) -> Size n
  Long : (0 low : LTE 241 n) -> Size n

||| The range of a length: the comparisons that choose it, its bounds their
||| evidence.
size : (n : Nat) -> Size n
size Z = Zero
size (S Z) = One
size (S (S Z)) = Two
size (S (S (S Z))) = Three
size (S (S (S (S m)))) = fromFour m
  where
    -- Four bytes and `m` more, so at least four by the length's form.
    fromFour : (m : Nat) -> Size (4 + m)
    fromFour m = case choose (4 + m < 9) of
      Left high => Small (lteAddRight {m} 4) (below (4 + m) 8 high)
      Right low => case choose (4 + m < 17) of
        Left high => Short (notBelow (4 + m) 9 low) (below (4 + m) 16 high)
        Right low => case choose (4 + m < 129) of
          Left high => Mid (notBelow (4 + m) 17 low) (below (4 + m) 128 high)
          Right low => case choose (4 + m < 241) of
            Left high => Wide (notBelow (4 + m) 129 low) (below (4 + m) 240 high)
            Right low => Long (notBelow (4 + m) 241 low)

||| The hash of no bytes: the secret's words alone.
nothing : Hash128
nothing =
  MkHash128 (avalanche64 (xor64 (secretWord64 64) (secretWord64 72)))
            (avalanche64 (xor64 (secretWord64 80) (secretWord64 88)))

||| The hash of one to three bytes: the first, the middle and the last.
tiny : (first, middle, last : Bits8) -> (len : Bits64) -> Hash128
tiny first middle last len =
  let combinedl = or64 (or64 (shl (cast first) 16) (shl (cast middle) 24)) (or64 (cast last) (shl len 8))
      combinedh = rotl32by13 (byteswap32 combinedl)
  in MkHash128 (avalanche64 (xor64 combinedl (fst tinyFlip))) (avalanche64 (xor64 combinedh (snd tinyFlip)))

||| The hash of four to eight bytes: the first four and the last four.
small : (n : Nat) -> Vector n Bits8 -> (0 _ : LTE 4 n) -> Hash128
small n v four =
  let len = the Bits64 (cast n)
      inputLo = word32 v 0 four
      inputHi = word32 v (minus n 4) (fromEnd 4 4 reflexive four)
      input64 = inputLo + shl inputHi 32
      keyed = xor64 input64 smallFlip
      m = mult128 keyed (prime64_1 + shl len 2)
      high1 = m.high + shl m.low 1
      low1 = xor64 m.low (shr high1 3)
      low2 = xor64 low1 (shr low1 35)
      low3 = low2 * primeMx2
      low4 = xor64 low3 (shr low3 28)
  in MkHash128 low4 (avalanche3 high1)

||| The hash of nine to sixteen bytes: the first eight and the last eight.
short : (n : Nat) -> Vector n Bits8 -> (0 _ : LTE 9 n) -> Hash128
short n v nine =
  let 0 eight = lteSuccLeft nine in
  let len = the Bits64 (cast n)
      inputLo = word64 v 0 eight
      inputHi = word64 v (minus n 8) (fromEnd 8 8 reflexive eight)
      m = mult128 (xor64 (xor64 inputLo inputHi) (fst shortFlip)) prime64_1
      mLow = m.low + shl (len - 1) 54
      inputHi' = xor64 inputHi (snd shortFlip)
      mHigh = m.high + inputHi' + low32 inputHi' * (prime32_2 - 1)
      mLow' = xor64 mLow (byteswap64 mHigh)
      h = mult128 mLow' prime64_2
      hHigh = h.high + mHigh * prime64_2
  in MkHash128 (avalanche3 h.low) (avalanche3 hHigh)

||| A round of the mid-size hashes on the block `f` bytes from the front
||| and the block that ends `f` bytes from the back.
midRound : (n : Nat) -> Vector n Bits8 -> (f : Nat) -> (0 _ : LTE (f + 16) n) -> RoundKey -> Hash128 -> Hash128
midRound n v f fits key acc =
  let 0 width = replace {p = LTE 16} (plusCommutative 16 f) (lteAddRight 16) in
  mix32 acc (block v f fits) (block v (minus n (f + 16)) (fromEnd (f + 16) 16 width fits)) key

||| The hash of seventeen to 128 bytes: a round on each pair of blocks from
||| the front and the back the length reaches, the outermost first.
mid : (n : Nat) -> Vector n Bits8 -> (0 _ : LTE 17 n) -> Hash128
mid n v low =
  let acc0 = MkHash128 (cast n * prime64_1) 0
      acc1 = case choose (96 < n) of
               Left past => midRound n v 48 (transitive (atMost 64 97) (ltOpReflectsLT 96 n past)) key96 acc0
               Right _ => acc0
      acc2 = case choose (64 < n) of
               Left past => midRound n v 32 (transitive (atMost 48 65) (ltOpReflectsLT 64 n past)) key64 acc1
               Right _ => acc1
      acc3 = case choose (32 < n) of
               Left past => midRound n v 16 (transitive (atMost 32 33) (ltOpReflectsLT 32 n past)) key32 acc2
               Right _ => acc2
  in finishMid (midRound n v 0 (lteSuccLeft low) key0 acc3) (cast n)

||| The hash of 129 to 240 bytes: rounds on the first 128 bytes, then one
||| on each further 32 the length reaches, then one on the last 32.
wide : (n : Nat) -> Vector n Bits8 -> (0 _ : LTE 129 n) -> Hash128
wide n v low =
  let 0 front = lteSuccLeft low in
  let 0 last = transitive (atMost 32 129) low in
  let acc0 = MkHash128 (cast n * prime64_1) 0
      acc1 = mix32 (mix32 (mix32 (mix32 acc0
               (block v 0 (transitive (atMost 16 128) front)) (block v 16 (transitive (atMost 32 128) front)) key0)
               (block v 32 (transitive (atMost 48 128) front)) (block v 48 (transitive (atMost 64 128) front)) key32)
               (block v 64 (transitive (atMost 80 128) front)) (block v 80 (transitive (atMost 96 128) front)) key64)
               (block v 96 (transitive (atMost 112 128) front)) (block v 112 front) key96
      acc2 = MkHash128 (avalanche3 acc1.low) (avalanche3 acc1.high)
      acc3 = case choose (159 < n) of
               Left past =>
                 let 0 reach = ltOpReflectsLT 159 n past in
                 mix32 acc2 (block v 128 (transitive (atMost 144 160) reach)) (block v 144 reach) key3
               Right _ => acc2
      acc4 = case choose (191 < n) of
               Left past =>
                 let 0 reach = ltOpReflectsLT 191 n past in
                 mix32 acc3 (block v 160 (transitive (atMost 176 192) reach)) (block v 176 reach) key35
               Right _ => acc3
      acc5 = case choose (223 < n) of
               Left past =>
                 let 0 reach = ltOpReflectsLT 223 n past in
                 mix32 acc4 (block v 192 (transitive (atMost 208 224) reach)) (block v 208 reach) key67
               Right _ => acc4
      acc6 = mix32 acc5 (block v (minus n 16) (fromEnd 16 16 reflexive (transitive (atMost 16 32) last)))
               (block v (minus n 32) (fromEnd 32 16 (atMost 16 32) last)) key103
  in finishMid acc6 (cast n)

||| The whole stripes from `at` on that end before the last byte, each
||| accumulated with the next of its block's keys, a scramble after the
||| block's last: the loop's own comparison, a stripe at a time, is the
||| evidence that the stripe is inside the input.
stripes : (n : Nat) -> Vector n Bits8 -> Lanes -> List1 Lanes -> (at : Nat) -> (0 _ : Accessible LT (minus n at)) -> Lanes
stripes n v acc (key ::: keys) at (Access rec) = case choose (at + 64 < n) of
  Left more =>
    let 0 fits = lteSuccLeft (ltOpReflectsLT (at + 64) n more) in
    let acc' = accumulateStripe acc (stripeAt v at fits) key in
    case keys of
      k :: ks => stripes n v acc' (k ::: ks) (at + 64) (rec (minus n (at + 64)) (fewer n at fits))
      [] => stripes n v (scramble acc') stripeKeys (at + 64) (rec (minus n (at + 64)) (fewer n at fits))
  Right _ => acc

||| The hash of more than 240 bytes: every whole stripe before the last
||| byte, in order, a block of sixteen at a time with a scramble after each
||| block, then the last 64 bytes.
long : (n : Nat) -> Vector n Bits8 -> (0 _ : LTE 241 n) -> Hash128
long n v low =
  let acc0 = MkLanes prime32_3 prime64_1 prime64_2 prime64_3 prime64_4 prime32_2 prime64_5 prime32_1
      acc1 = stripes n v acc0 stripeKeys 0 (wellFounded (minus n 0))
      acc2 = accumulateStripe acc1 (stripeAt v (minus n 64) (fromEnd 64 64 reflexive (transitive (atMost 64 241) low))) lastKey
      len = the Bits64 (cast n)
  in MkHash128 (mergeLanes acc2 lowKey (len * prime64_1))
               (mergeLanes acc2 highKey (complement (len * prime64_2)))

||| The hash of an input of a length, by its range.
sized : (n : Nat) -> Vector n Bits8 -> Size n -> Hash128
sized _ v Zero = nothing
sized _ v One = let b = index1 v 0 in tiny b b b 1
sized _ v Two = let b1 = index1 v 1 in tiny (index1 v 0) b1 b1 2
sized _ v Three = tiny (index1 v 0) (index1 v 1) (index1 v 2) 3
sized n v (Small low _) = small n v low
sized n v (Short low _) = short n v low
sized n v (Mid low _) = mid n v low
sized n v (Wide low _) = wide n v low
sized n v (Long low) = long n v low

||| The hash of the bytes, its length read off their extents.
hashOf : Vector n Bits8 -> Extents [<n] -> Hash128
hashOf v [<m] = sized m v (size m)

||| XXH3's 128-bit hash, seed 0 and the default secret, of the bytes.
export
xxh3_128 : Vector n Bits8 -> Hash128
xxh3_128 v = hashOf v (shape v)

||| Fast, deterministic, zero-allocation 64-bit hash of a string's Unicode
||| scalar values using XXH3's prime multipliers and `avalanche3` finalizer.
||| Produces identical values on stock Chez and idris-llvm without allocating
||| intermediate character lists. `prim__strIndex` is marked `partial` in
||| upstream Prelude (no bounds-indexed variant exists), while `go` visits
||| strictly `0 <= i < prim__strLength s`.
export
hashString : String -> Bits64
hashString s =
  let len = prim__strLength s
      seed = xor64 (cast len * prime64_1) prime64_5
  in avalanche3 (go seed 0 (cast len))
  where
    go : Bits64 -> Int -> Nat -> Bits64
    go acc _ Z = acc
    go acc i (S left) =
      let c : Bits64 = cast (ord (assert_total (prim__strIndex s i)))
          h = xor64 (acc + c + prime64_5) (shr acc 31)
      in go (h * prime64_1) (i + 1) left
