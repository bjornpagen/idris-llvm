-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked quantization & shared-memory swizzle soundness proofs:
|||   1. Generalized CuTe `Swizzle<B,M,S>` (`Swizzle<3,4,3>` & `Swizzle<2,4,3>`):
|||      involution, bijectivity, 16B alignment preservation (`M >= 4`), and zero 32-bank conflicts.
|||   2. Exhaustive `E2M1` (`Fin 16`) bit-exact unpack proofs:
|||      Low-Byte-Zero FP16 LUT (`0x3E3C3800`/`0x46444240`) & TPU v7 9-op bitwise `E2M1 -> E4M3FN`.
|||   3. Integer-Exact Microscaling (`arXiv:2611.00486`): `m * 2^s <= 96 < 127` (exact signed `int8`).
module UOp.Proof.Quant

import Data.Bits
import Data.Fin
import Data.Nat
import Data.Vect

%default total

-- 1. Generalized CuTe `Swizzle<B,M,S>` Involution, Bijection, 16B Alignment & 32-Bank Freedom

public export
record SwizzleBijection (a : Type) where
  constructor MkSwizzleBijection
  fwd, inv   : a -> a
  0 leftInv  : (x : a) -> inv (fwd x) = x
  0 rightInv : (y : a) -> fwd (inv y) = y

public export xorBool : Bool -> Bool -> Bool
xorBool False y = y; xorBool True y = not y

0 xorBoolInvR : (x, y : Bool) -> xorBool (xorBool x y) y = x
xorBoolInvR False False = Refl; xorBoolInvR False True = Refl; xorBoolInvR True False = Refl; xorBoolInvR True True = Refl

0 xorBoolInjL : (x, y, z : Bool) -> xorBool x z = xorBool y z -> x = y
xorBoolInjL x y z eq = trans (sym (xorBoolInvR x z)) (trans (cong (`xorBool` z) eq) (xorBoolInvR y z))

0 xorBoolInjR : (x, y, z : Bool) -> xorBool z x = xorBool z y -> x = y
xorBoolInjR False False False _  = Refl; xorBoolInjR False False True  _  = Refl
xorBoolInjR False True  False eq = absurd eq; xorBoolInjR False True  True  eq = absurd eq
xorBoolInjR True  False False eq = absurd eq; xorBoolInjR True  False True  eq = absurd eq
xorBoolInjR True  True  False _  = Refl; xorBoolInjR True  True  True  _  = Refl

||| Valid CuTe `Swizzle<B,M,S>` carrying `B <= S` so overlapping swizzles are unrepresentable.
public export
record SwizzleCfg where
  constructor MkSwizzleCfg
  bits, mBase, shift : Nat
  0 bitsLeShift      : LTE bits shift

public export swizzle343 : SwizzleCfg; swizzle343 = MkSwizzleCfg 3 4 3 (LTESucc (LTESucc (LTESucc LTEZero)))
public export swizzle243 : SwizzleCfg; swizzle243 = MkSwizzleCfg 2 4 3 (LTESucc (LTESucc LTEZero))

natToFinEq : (k, w : Nat) -> Maybe (j : Fin w ** finToNat j = k)
natToFinEq _ Z = Nothing; natToFinEq Z (S _) = Just (FZ ** Refl)
natToFinEq (S k) (S w) = map (\(j ** p) => (FS j ** cong S p)) (natToFinEq k w)

public export
swizzleSrc : (cfg : SwizzleCfg) -> (w : Nat) -> (i : Fin w) -> Maybe (Fin w)
swizzleSrc cfg w i = case isLTE cfg.mBase (finToNat i) of
  No _  => Nothing
  Yes _ => case isLTE (S (finToNat i)) (cfg.mBase + cfg.bits) of
    No _  => Nothing
    Yes _ => map DPair.fst (natToFinEq (finToNat i + cfg.shift) w)

public export swizzleBit : (cfg : SwizzleCfg) -> {w : Nat} -> Vect w Bool -> Fin w -> Bool
swizzleBit cfg x i = maybe (index i x) (\j => xorBool (index i x) (index j x)) (swizzleSrc cfg w i)

public export swizzle : (cfg : SwizzleCfg) -> {w : Nat} -> Vect w Bool -> Vect w Bool
swizzle cfg x = tabulate (swizzleBit cfg x)

0 indexTab : {w : Nat} -> (f : Fin w -> a) -> (i : Fin w) -> index i (tabulate f) = f i
indexTab _ FZ = Refl; indexTab f (FS k) = indexTab (f . FS) k

0 plusLteMono : {x, y, u, v : Nat} -> LTE x y -> LTE u v -> LTE (x + u) (y + v)
plusLteMono LTEZero uv = lteAddL _ uv
  where lteAddL : (k : Nat) -> LTE u v -> LTE u (k + v)
        lteAddL Z p = p; lteAddL (S k) p = lteSuccRight (lteAddL k p)
plusLteMono (LTESucc xy) uv = LTESucc (plusLteMono xy uv)

0 swizzleSrcTwiceNothing :
  (cfg : SwizzleCfg) -> (w : Nat) -> (i, j : Fin w) ->
  swizzleSrc cfg w i = Just j -> swizzleSrc cfg w j = Nothing
swizzleSrcTwiceNothing cfg w i j eq with (isLTE cfg.mBase (finToNat i))
  _ | No _     = absurd eq
  _ | Yes mLeI with (isLTE (S (finToNat i)) (cfg.mBase + cfg.bits))
    _ | No _  = absurd eq
    _ | Yes _ with (natToFinEq (finToNat i + cfg.shift) w)
      _ | Nothing        = absurd eq
      _ | Just (j' ** p) =
        let mbLeJ : LTE (cfg.mBase + cfg.bits) (finToNat j)
            mbLeJ = rewrite sym (injective eq) in rewrite p in plusLteMono mLeI cfg.bitsLeShift
        in checkJ mbLeJ
        where checkJ : LTE (cfg.mBase + cfg.bits) (finToNat j) -> swizzleSrc cfg w j = Nothing
              checkJ mbLe with (isLTE cfg.mBase (finToNat j))
                _ | No _  = Refl
                _ | Yes _ with (isLTE (S (finToNat j)) (cfg.mBase + cfg.bits))
                  _ | No _    = Refl
                  _ | Yes jLt = void (succNotLTEpred (transitive jLt mbLe))

0 swizzleSrcBelowM :
  (cfg : SwizzleCfg) -> (w : Nat) -> (i : Fin w) ->
  (0 ltM : LTE (S (finToNat i)) cfg.mBase) -> swizzleSrc cfg w i = Nothing
swizzleSrcBelowM cfg w i ltM with (isLTE cfg.mBase (finToNat i))
  _ | No _     = Refl
  _ | Yes mLeI = void (succNotLTEpred (transitive ltM mLeI))

0 vectExt : {w : Nat} -> {xs, ys : Vect w a} -> ((i : Fin w) -> index i xs = index i ys) -> xs = ys
vectExt {xs = []} {ys = []} _ = Refl; vectExt {xs = _ :: _} {ys = _ :: _} f = cong2 (::) (f FZ) (vectExt (\i => f (FS i)))

0 swizzleIndexEq :
  (cfg : SwizzleCfg) -> {w : Nat} -> (x : Vect w Bool) -> (i : Fin w) ->
  (r : Maybe (Fin w)) -> (0 _ : swizzleSrc cfg w i = r) ->
  index i (swizzle cfg x) = maybe (index i x) (\j => xorBool (index i x) (index j x)) r
swizzleIndexEq cfg x i r eq = rewrite indexTab (swizzleBit cfg x) i in rewrite sym eq in Refl

||| Universal involution: for EVERY valid `Swizzle<B,M,S>` (`B <= S`) and address `x`,
||| `swizzle (swizzle x) = x`.
public export
0 swizzleInvolution : (cfg : SwizzleCfg) -> {w : Nat} -> (x : Vect w Bool) -> swizzle cfg (swizzle cfg x) = x
swizzleInvolution cfg x = vectExt step
  where
    step : (i : Fin w) -> index i (swizzle cfg (swizzle cfg x)) = index i x
    step i with (swizzleSrc cfg w i) proof eq
      _ | Nothing = trans (swizzleIndexEq cfg (swizzle cfg x) i Nothing eq) (swizzleIndexEq cfg x i Nothing eq)
      _ | Just j  =
        let hiEq = swizzleIndexEq cfg x i (Just j) eq
            hjEq = swizzleIndexEq cfg x j Nothing (swizzleSrcTwiceNothing cfg w i j eq)
        in trans (swizzleIndexEq cfg (swizzle cfg x) i (Just j) eq)
                 (rewrite hiEq in rewrite hjEq in xorBoolInvR (index i x) (index j x))

||| Every valid `Swizzle<B,M,S>` (`B <= S`) is an exact self-inverse bijection.
public export swizzleBijective : (cfg : SwizzleCfg) -> {w : Nat} -> SwizzleBijection (Vect w Bool)
swizzleBijective cfg = MkSwizzleBijection (swizzle cfg) (swizzle cfg) (swizzleInvolution cfg) (swizzleInvolution cfg)

public export swizzle343Bijective : SwizzleBijection (Vect 10 Bool); swizzle343Bijective = swizzleBijective swizzle343
public export swizzle243Bijective : SwizzleBijection (Vect 9 Bool);  swizzle243Bijective = swizzleBijective swizzle243

-- Exact `mod 16` via linear `doubleNat` + 16B alignment preservation (`M >= 4`)

public export bitNat : Bool -> Nat; bitNat False = 0; bitNat True = 1
public export doubleNat : Nat -> Nat; doubleNat Z = Z; doubleNat (S k) = S (S (doubleNat k))
public export bitsToNat : Vect w Bool -> Nat; bitsToNat [] = 0; bitsToNat (b :: bs) = bitNat b + doubleNat (bitsToNat bs)
public export mod2Nat : Nat -> Bool; mod2Nat Z = False; mod2Nat (S Z) = True; mod2Nat (S (S k)) = mod2Nat k
public export div2Nat : Nat -> Nat; div2Nat Z = Z; div2Nat (S Z) = Z; div2Nat (S (S k)) = S (div2Nat k)

public export 0 divMod2Sound : (n : Nat) -> bitNat (mod2Nat n) + doubleNat (div2Nat n) = n
divMod2Sound Z = Refl; divMod2Sound (S Z) = Refl
divMod2Sound (S (S k)) = step (mod2Nat k) (div2Nat k) (divMod2Sound k)
  where step : (b : Bool) -> (q : Nat) -> bitNat b + doubleNat q = k -> bitNat b + S (S (doubleNat q)) = S (S k)
        step False _ ih = cong (S . S) ih; step True _ ih = cong (S . S) ih

0 mod2Double : (b : Bool) -> (n : Nat) -> mod2Nat (bitNat b + doubleNat n) = b
mod2Double False Z = Refl; mod2Double True Z = Refl
mod2Double False (S n) = mod2Double False n; mod2Double True (S n) = mod2Double True n

0 div2Double : (b : Bool) -> (n : Nat) -> div2Nat (bitNat b + doubleNat n) = n
div2Double False Z = Refl; div2Double True Z = Refl
div2Double False (S n) = cong S (div2Double False n); div2Double True (S n) = cong S (div2Double True n)

public export mod16Nat : Nat -> Nat
mod16Nat n =
  let b0 = mod2Nat n; q1 = div2Nat n; b1 = mod2Nat q1; q2 = div2Nat q1
      b2 = mod2Nat q2; q3 = div2Nat q2; b3 = mod2Nat q3
  in bitsToNat [b0, b1, b2, b3]

0 mod16Bits : (b0, b1, b2, b3 : Bool) -> (rest : Vect r Bool) ->
              mod16Nat (bitsToNat (b0 :: b1 :: b2 :: b3 :: rest)) = bitsToNat [b0, b1, b2, b3]
mod16Bits b0 b1 b2 b3 rest =
  rewrite mod2Double b0 (bitsToNat (b1 :: b2 :: b3 :: rest)) in rewrite div2Double b0 (bitsToNat (b1 :: b2 :: b3 :: rest)) in
  rewrite mod2Double b1 (bitsToNat (b2 :: b3 :: rest))       in rewrite div2Double b1 (bitsToNat (b2 :: b3 :: rest)) in
  rewrite mod2Double b2 (bitsToNat (b3 :: rest))             in rewrite div2Double b2 (bitsToNat (b3 :: rest)) in
  rewrite mod2Double b3 (bitsToNat rest) in Refl

0 mod16PreservedByLow4 :
  {r : Nat} -> (xs, ys : Vect (4 + r) Bool) ->
  (index FZ xs = index FZ ys) -> (index (FS FZ) xs = index (FS FZ) ys) ->
  (index (FS (FS FZ)) xs = index (FS (FS FZ)) ys) -> (index (FS (FS (FS FZ))) xs = index (FS (FS (FS FZ))) ys) ->
  mod16Nat (bitsToNat xs) = mod16Nat (bitsToNat ys)
mod16PreservedByLow4 (x0::x1::x2::x3::xr) (y0::y1::y2::y3::yr) e0 e1 e2 e3 =
  rewrite mod16Bits x0 x1 x2 x3 xr in rewrite mod16Bits y0 y1 y2 y3 yr in
  rewrite e0 in rewrite e1 in rewrite e2 in rewrite e3 in Refl

||| Universal 16-byte vector-alignment preservation (`M >= 4`):
||| `(swizzle cfg x) mod 16 = x mod 16` for EVERY `cfg` with `M >= 4` and address `x`,
||| licensing `vec4`/`float4`/`cp.async.cg` 16B alignment with ZERO smem padding.
public export
0 swizzlePreservesMod16 :
  (cfg : SwizzleCfg) -> (0 mGe4 : LTE 4 cfg.mBase) -> {r : Nat} -> (x : Vect (4 + r) Bool) ->
  mod16Nat (bitsToNat (swizzle cfg x)) = mod16Nat (bitsToNat x)
swizzlePreservesMod16 cfg mGe4 x =
  mod16PreservedByLow4 (swizzle cfg x) x
    (swizzleIndexEq cfg x FZ Nothing (swizzleSrcBelowM cfg (4 + r) FZ (transitive (LTESucc LTEZero) mGe4)))
    (swizzleIndexEq cfg x (FS FZ) Nothing (swizzleSrcBelowM cfg (4 + r) (FS FZ) (transitive (LTESucc (LTESucc LTEZero)) mGe4)))
    (swizzleIndexEq cfg x (FS (FS FZ)) Nothing (swizzleSrcBelowM cfg (4 + r) (FS (FS FZ)) (transitive (LTESucc (LTESucc (LTESucc LTEZero))) mGe4)))
    (swizzleIndexEq cfg x (FS (FS (FS FZ))) Nothing (swizzleSrcBelowM cfg (4 + r) (FS (FS (FS FZ))) mGe4))

public export 0 swizzle343PreservesMod16 : (x : Vect 10 Bool) -> mod16Nat (bitsToNat (swizzle UOp.Proof.Quant.swizzle343 x)) = mod16Nat (bitsToNat x)
swizzle343PreservesMod16 = swizzlePreservesMod16 swizzle343 (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))

public export 0 swizzle243PreservesMod16 : (x : Vect 9 Bool) -> mod16Nat (bitsToNat (swizzle UOp.Proof.Quant.swizzle243 x)) = mod16Nat (bitsToNat x)
swizzle243PreservesMod16 = swizzlePreservesMod16 swizzle243 (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))

-- Zero bank conflicts across all 32 shared-memory banks (`bank = (addr / 4) mod 32 = bits [2..6]`)

public export bank5 : Vect (7 + r) Bool -> Vect 5 Bool
bank5 (_ :: _ :: b2 :: b3 :: b4 :: b5 :: b6 :: _) = [b2, b3, b4, b5, b6]

0 vect5Eq : {a0,a1,a2,a3,a4,b0,b1,b2,b3,b4 : Bool} ->
            the (Vect 5 Bool) [a0,a1,a2,a3,a4] = [b0,b1,b2,b3,b4] -> (a0 = b0, a1 = b1, a2 = b2, a3 = b3, a4 = b4)
vect5Eq Refl = (Refl, Refl, Refl, Refl, Refl)

||| `Swizzle<3,4,3>` 32-bank zero-conflict theorem (128B row & 8-row x 16B `ldmatrix` column).
public export
0 swizzle343ZeroBankConflicts :
  ( (b0, b1, r0, r1, r2 : Bool) -> (u, v : Vect 5 Bool) ->
    bank5 (swizzle UOp.Proof.Quant.swizzle343 (b0 :: b1 :: u ++ [r0, r1, r2])) =
    bank5 (swizzle UOp.Proof.Quant.swizzle343 (b0 :: b1 :: v ++ [r0, r1, r2])) -> u = v
  , (b0, b1, c0, c1, c2 : Bool) -> (w1, w2 : Vect 2 Bool) -> (r1, r2 : Vect 3 Bool) ->
    bank5 (swizzle UOp.Proof.Quant.swizzle343 (b0 :: b1 :: w1 ++ [c0, c1, c2] ++ r1)) =
    bank5 (swizzle UOp.Proof.Quant.swizzle343 (b0 :: b1 :: w2 ++ [c0, c1, c2] ++ r2)) -> (w1 = w2, r1 = r2) )
swizzle343ZeroBankConflicts =
  ( \b0, b1, r0, r1, r2, [u0,u1,u2,u3,u4], [v0,v1,v2,v3,v4], eq =>
      let (e0, e1, e2, e3, e4) = vect5Eq eq
      in rewrite e0 in rewrite e1 in rewrite xorBoolInjL u2 v2 r0 e2 in
         rewrite xorBoolInjL u3 v3 r1 e3 in rewrite xorBoolInjL u4 v4 r2 e4 in Refl
  , \b0, b1, c0, c1, c2, [x0,x1], [y0,y1], [p0,p1,p2], [q0,q1,q2], eq =>
      let (e0, e1, e2, e3, e4) = vect5Eq eq
      in ( rewrite e0 in rewrite e1 in Refl
         , rewrite xorBoolInjR p0 q0 c0 e2 in rewrite xorBoolInjR p1 q1 c1 e3 in
           rewrite xorBoolInjR p2 q2 c2 e4 in Refl ) )

||| `Swizzle<2,4,3>` 32-bank zero-conflict theorem (128B row-pair & 8-row x 16B column on 64B stride).
public export
0 swizzle243ZeroBankConflicts :
  ( (b0, b1, rh0, rh1 : Bool) -> (u, v : Vect 5 Bool) ->
    bank5 (swizzle UOp.Proof.Quant.swizzle243 (b0 :: b1 :: u ++ [rh0, rh1])) =
    bank5 (swizzle UOp.Proof.Quant.swizzle243 (b0 :: b1 :: v ++ [rh0, rh1])) -> u = v
  , (b0, b1, c0, c1 : Bool) -> (w1, w2 : Vect 2 Bool) -> (r1, r2 : Vect 3 Bool) ->
    bank5 (swizzle UOp.Proof.Quant.swizzle243 (b0 :: b1 :: w1 ++ [c0, c1] ++ r1)) =
    bank5 (swizzle UOp.Proof.Quant.swizzle243 (b0 :: b1 :: w2 ++ [c0, c1] ++ r2)) -> (w1 = w2, r1 = r2) )
swizzle243ZeroBankConflicts =
  ( \b0, b1, rh0, rh1, [u0,u1,u2,u3,u4], [v0,v1,v2,v3,v4], eq =>
      let (e0, e1, e2, e3, e4) = vect5Eq eq
      in rewrite e0 in rewrite e1 in rewrite xorBoolInjL u2 v2 rh0 e2 in
         rewrite xorBoolInjL u3 v3 rh1 e3 in rewrite e4 in Refl
  , \b0, b1, c0, c1, [x0,x1], [y0,y1], [p0,p1,p2], [q0,q1,q2], eq =>
      let (e0, e1, e2, e3, e4) = vect5Eq eq
      in ( rewrite e0 in rewrite e1 in Refl
         , rewrite e4 in rewrite xorBoolInjR p1 q1 c0 e2 in rewrite xorBoolInjR p2 q2 c1 e3 in Refl ) )

-- 2. Universal `E2M1` (`Fin 16`) Bit-Exact Unpack Proofs (FP16 LUT & TPU v7 `E4M3FN`)

public export
record SignedMag where
  constructor MkSignedMag
  neg : Bool
  mag : Integer

pow2Nat : Nat -> Nat; pow2Nat Z = 1; pow2Nat (S k) = 2 * pow2Nat k
pow2Int : Nat -> Integer; pow2Int Z = 1; pow2Int (S k) = 2 * pow2Int k
public export nibbleBits8 : Fin 16 -> Bits8; nibbleBits8 n = cast (finToNat n)

||| Formula-derived OCP MX v1.0 `2 * |E2M1|` directly from `(E1, E0, M)` bits.
public export e2m1Formula : (e1, e0, m : Bool) -> Nat
e2m1Formula e1 e0 m = case bitNat e0 + 2 * bitNat e1 of Z => bitNat m; S e' => (2 + bitNat m) * pow2Nat e'

public export e2m1TwiceMag : Fin 16 -> Nat
e2m1TwiceMag n = let k = finToNat n; q1 = div2Nat k in e2m1Formula (mod2Nat (div2Nat q1)) (mod2Nat q1) (mod2Nat k)

public export e2m1Sign : Fin 16 -> Bool
e2m1Sign n = mod2Nat (div2Nat (div2Nat (div2Nat (finToNat n))))

||| Exact IEEE 754 FP16 decoder in units of `2^-24` (`Nothing` on Inf/NaN).
public export decodeFP16x2p24 : Bits16 -> Maybe SignedMag
decodeFP16x2p24 h =
  let s = (h .&. 0x8000) /= 0; e = cast {to = Nat} ((h `shiftR` 10) .&. 0x1F); m = cast {to = Integer} (h .&. 0x03FF)
  in if e == 31 then Nothing else case e of Z => Just (MkSignedMag s m); S e' => Just (MkSignedMag s ((1024 + m) * pow2Int e'))

||| Exact OCP FP8 `E4M3FN` decoder in units of `2^-9` (`Nothing` on NaN `0x7F`/`0xFF`).
public export decodeE4M3FNx2p9 : Bits8 -> Maybe SignedMag
decodeE4M3FNx2p9 x =
  let s = (x .&. 0x80) /= 0; e = cast {to = Nat} ((x `shiftR` 3) .&. 0x0F); m = cast {to = Integer} (x .&. 0x07)
  in if e == 15 && m == 7 then Nothing else case e of Z => Just (MkSignedMag s m); S e' => Just (MkSignedMag s ((8 + m) * pow2Int e'))

public export e2m1Fp16Lut0 : Bits32; e2m1Fp16Lut0 = 0x3E3C3800
public export e2m1Fp16Lut1 : Bits32; e2m1Fp16Lut1 = 0x46444240

public export lut8SelectByte : Bits32 -> Bits32 -> Bits8 -> Bits8
lut8SelectByte lut0 lut1 idx =
  let word = if idx < 4 then lut0 else lut1
      sh : Fin 32; sh = case idx .&. 3 of 0 => 0; 1 => 8; 2 => 16; _ => 24
  in cast ((word `shiftR` sh) .&. 0xFF)

public export unpackE2M1ViaLutFP16 : Fin 16 -> Bits16
unpackE2M1ViaLutFP16 n =
  let b = nibbleBits8 n
      hiByte = lut8SelectByte e2m1Fp16Lut0 e2m1Fp16Lut1 (b .&. 0x07) .|. ((b .&. 0x08) `shiftL` 4)
  in (cast {to = Bits16} hiByte) `shiftL` 8

public export e2m1ValX2p24 : Fin 16 -> SignedMag
e2m1ValX2p24 n = MkSignedMag (e2m1Sign n) (cast (e2m1TwiceMag n) * 8388608)

||| Exhaustive Low-Byte-Zero FP16 LUT identity across all 16 E2M1 encodings (`Fin 16`):
||| low byte is always `0x00` and `(LUT0 = 0x3E3C3800, LUT1 = 0x46444240)` matches exact IEEE FP16.
public export
0 e2m1LowByteZeroFp16Exact :
  (n : Fin 16) ->
  ( unpackE2M1ViaLutFP16 n .&. 0x00FF = 0
  , decodeFP16x2p24 (unpackE2M1ViaLutFP16 n) = Just (e2m1ValX2p24 n) )
e2m1LowByteZeroFp16Exact 0  = (Refl, Refl); e2m1LowByteZeroFp16Exact 1  = (Refl, Refl); e2m1LowByteZeroFp16Exact 2  = (Refl, Refl); e2m1LowByteZeroFp16Exact 3  = (Refl, Refl)
e2m1LowByteZeroFp16Exact 4  = (Refl, Refl); e2m1LowByteZeroFp16Exact 5  = (Refl, Refl); e2m1LowByteZeroFp16Exact 6  = (Refl, Refl); e2m1LowByteZeroFp16Exact 7  = (Refl, Refl)
e2m1LowByteZeroFp16Exact 8  = (Refl, Refl); e2m1LowByteZeroFp16Exact 9  = (Refl, Refl); e2m1LowByteZeroFp16Exact 10 = (Refl, Refl); e2m1LowByteZeroFp16Exact 11 = (Refl, Refl)
e2m1LowByteZeroFp16Exact 12 = (Refl, Refl); e2m1LowByteZeroFp16Exact 13 = (Refl, Refl); e2m1LowByteZeroFp16Exact 14 = (Refl, Refl); e2m1LowByteZeroFp16Exact 15 = (Refl, Refl)

||| TPU v7 Ironwood 9-op pure bitwise VPU unpack: 8x E2M1 (1 VREG lane) -> 8x E4M3FN (`* 2^-6`).
public export tpuV7UnpackVregLane : Bits32 -> (Bits32, Bits32)
tpuV7UnpackVregLane w =
  ( ((w .&. 0x08080808) `shiftL` 4) .|. ((w .&. 0x07070707) `shiftL` 2)
  ,  (w .&. 0x80808080)             .|. ((w .&. 0x70707070) `shiftR` 2) )

public export tpuV7UnpackEvenByte : Bits8 -> Bits8; tpuV7UnpackEvenByte b = ((b .&. 0x08) `shiftL` 4) .|. ((b .&. 0x07) `shiftL` 2)
public export tpuV7UnpackOddByte  : Bits8 -> Bits8; tpuV7UnpackOddByte  b =  (b .&. 0x80)             .|. ((b .&. 0x70) `shiftR` 2)
public export e2m1ScaledNeg6X2p9  : Fin 16 -> SignedMag; e2m1ScaledNeg6X2p9 n = MkSignedMag (e2m1Sign n) (cast (e2m1TwiceMag n) * 4)

||| Exhaustive TPU v7 Ironwood 9-op bitwise `E2M1 -> E4M3FN` theorem across all 16 nibbles:
||| matches exact `E2M1(n) * 2^-6` (never NaN, preserves `-0.0` & subnormal `+-0.5`) on even & odd lanes.
public export
0 tpuV7E2M1ToE4M3FNExact :
  (n : Fin 16) ->
  ( decodeE4M3FNx2p9 (tpuV7UnpackEvenByte (nibbleBits8 n)) = Just (e2m1ScaledNeg6X2p9 n)
  , tpuV7UnpackOddByte (nibbleBits8 n `shiftL` 4) = tpuV7UnpackEvenByte (nibbleBits8 n)
  , cast (Builtin.fst (tpuV7UnpackVregLane (cast (nibbleBits8 n))) .&. 0xFF) = tpuV7UnpackEvenByte (nibbleBits8 n)
  , cast (Builtin.snd (tpuV7UnpackVregLane (cast (nibbleBits8 n) `shiftL` 4)) .&. 0xFF) = tpuV7UnpackEvenByte (nibbleBits8 n) )
tpuV7E2M1ToE4M3FNExact 0  = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 1  = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 2  = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 3  = (Refl, Refl, Refl, Refl)
tpuV7E2M1ToE4M3FNExact 4  = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 5  = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 6  = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 7  = (Refl, Refl, Refl, Refl)
tpuV7E2M1ToE4M3FNExact 8  = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 9  = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 10 = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 11 = (Refl, Refl, Refl, Refl)
tpuV7E2M1ToE4M3FNExact 12 = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 13 = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 14 = (Refl, Refl, Refl, Refl); tpuV7E2M1ToE4M3FNExact 15 = (Refl, Refl, Refl, Refl)

-- 3. Integer-Exact Microscaling (`arXiv:2611.00486`): `m * 2^s <= 96 < 127`

public export shiftPow2 : Fin 4 -> Nat
shiftPow2 0 = 1; shiftPow2 1 = 2; shiftPow2 2 = 4; shiftPow2 3 = 8

0 lteFromDiff : (a, d, b : Nat) -> (0 _ : a + d = b) -> LTE a b
lteFromDiff a d _ Refl = lteAddRight a

0 multLteMono : {x, y, u, v : Nat} -> LTE x y -> LTE u v -> LTE (x * u) (y * v)
multLteMono {x = Z} {y} _ _ = LTEZero; multLteMono {x = S x} {y = S y} (LTESucc xy) uv = plusLteMono uv (multLteMono xy uv)

0 e2m1FormulaLe12 : (e1, e0, m : Bool) -> LTE (e2m1Formula e1 e0 m) 12
e2m1FormulaLe12 False False False = lteFromDiff 0  12 12 Refl; e2m1FormulaLe12 False False True = lteFromDiff 1  11 12 Refl
e2m1FormulaLe12 False True  False = lteFromDiff 2  10 12 Refl; e2m1FormulaLe12 False True  True = lteFromDiff 3   9 12 Refl
e2m1FormulaLe12 True  False False = lteFromDiff 4   8 12 Refl; e2m1FormulaLe12 True  False True = lteFromDiff 6   6 12 Refl
e2m1FormulaLe12 True  True  False = lteFromDiff 8   4 12 Refl; e2m1FormulaLe12 True  True  True = lteFromDiff 12  0 12 Refl

0 shiftPow2Le8 : (s : Fin 4) -> LTE (shiftPow2 s) 8
shiftPow2Le8 0 = lteFromDiff 1 7 8 Refl; shiftPow2Le8 1 = lteFromDiff 2 6 8 Refl
shiftPow2Le8 2 = lteFromDiff 4 4 8 Refl; shiftPow2Le8 3 = lteFromDiff 8 0 8 Refl

||| Integer-Exact Microscaling (`arXiv:2611.00486`) Overflow-Freedom Theorem:
||| for EVERY E2M1 magnitude `m = 2*|E2M1(n)| in {0,1,2,3,4,6,8,12}` and shift `s in 0..3`,
||| `m * 2^s <= 96 < 127` (fits bit-exact into signed `int8`, zero overflow).
public export
0 integerExactMicroscalingFitsInt8 :
  (n : Fin 16) -> (s : Fin 4) ->
  ( LTE (e2m1TwiceMag n * shiftPow2 s) 96
  , LTE (S (e2m1TwiceMag n * shiftPow2 s)) 127 )
integerExactMicroscalingFitsInt8 n s =
  let le96 : LTE (e2m1TwiceMag n * shiftPow2 s) 96
      le96 = multLteMono (e2m1FormulaLe12 _ _ _) (shiftPow2Le8 s)
  in (le96, transitive (LTESucc le96) (lteFromDiff 97 30 127 Refl))
