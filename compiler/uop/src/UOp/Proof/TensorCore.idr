-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked hardware Tensor Core fragment bijections and 32-bank
||| shared-memory XOR swizzle zero-bank-conflict theorems for our two GPU
||| backends:
||| - Apple Metal `simdgroup_matrix` (8x8x8, 32-lane SIMDgroup)
||| - NVIDIA Ampere `sm_86` `mma.sync.aligned.m16n8k16` (F16 -> F32, 32-lane warp)
|||
||| Coordinates are factored through exact LSB-first bit-tuple bijections
||| `Fin (2^k) <-> BitsK`, eliminating case explosions while checking every
||| lane and element bit against the hardware ISA.
module UOp.Proof.TensorCore

import Data.Fin

%default total

-- 1. Exact Bijection Combinators & LSB-First `Fin (2^k) <-> BitsK` Isomorphisms

public export
record Bijection (a, b : Type) where
  constructor MkBijection
  fwd        : a -> b
  inv        : b -> a
  0 leftInv  : (x : a) -> inv (fwd x) = x
  0 rightInv : (y : b) -> fwd (inv y) = y

public export
bijInv : Bijection a b -> Bijection b a
bijInv b = MkBijection b.inv b.fwd b.rightInv b.leftInv

public export
bijComp : Bijection a b -> Bijection b c -> Bijection a c
bijComp ab bc = MkBijection
  (\x => bc.fwd (ab.fwd x))
  (\z => ab.inv (bc.inv z))
  (\x => rewrite bc.leftInv (ab.fwd x) in ab.leftInv x)
  (\z => rewrite ab.rightInv (bc.inv z) in bc.rightInv z)

public export
bijPair : Bijection a1 b1 -> Bijection a2 b2 -> Bijection (a1, a2) (b1, b2)
bijPair p q = MkBijection
  (\(x, y) => (p.fwd x, q.fwd y))
  (\(u, v) => (p.inv u, q.inv v))
  (\(x, y) => rewrite p.leftInv x in rewrite q.leftInv y in Refl)
  (\(u, v) => rewrite p.rightInv u in rewrite q.rightInv v in Refl)

public export
double : Nat -> Nat
double Z     = Z
double (S k) = S (S (double k))

public export
splitLSB : {n : Nat} -> Fin (double n) -> (Bool, Fin n)
splitLSB {n = S _} FZ          = (False, FZ)
splitLSB {n = S _} (FS FZ)     = (True,  FZ)
splitLSB {n = S _} (FS (FS k)) = let (b, q) = splitLSB k in (b, FS q)

public export
joinLSB : {n : Nat} -> (Bool, Fin n) -> Fin (double n)
joinLSB (b,     FS q) = FS (FS (joinLSB (b, q)))
joinLSB (False, FZ)   = FZ
joinLSB (True,  FZ)   = FS FZ

public export
0 joinSplitLSB : {n : Nat} -> (x : Fin (double n)) -> joinLSB (splitLSB x) = x
joinSplitLSB {n = S _} FZ          = Refl
joinSplitLSB {n = S _} (FS FZ)     = Refl
joinSplitLSB {n = S _} (FS (FS k)) with (splitLSB k) proof eq
  _ | (b, q) = cong (FS . FS) (trans (cong joinLSB (sym eq)) (joinSplitLSB k))

public export
0 splitJoinLSB : {n : Nat} -> (p : (Bool, Fin n)) -> splitLSB (joinLSB p) = p
splitJoinLSB (False, FZ)   = Refl
splitJoinLSB (True,  FZ)   = Refl
splitJoinLSB (b,     FS q) = rewrite splitJoinLSB (b, q) in Refl

public export
bijSplitLSB : {n : Nat} -> Bijection (Fin (double n)) (Bool, Fin n)
bijSplitLSB = MkBijection splitLSB joinLSB joinSplitLSB splitJoinLSB

public export
Bits1 : Type
Bits1 = Bool

public export
Bits2 : Type
Bits2 = (Bool, Bool)

public export
Bits3 : Type
Bits3 = (Bool, Bool, Bool)

public export
Bits4 : Type
Bits4 = (Bool, Bool, Bool, Bool)

public export
Bits5 : Type
Bits5 = (Bool, Bool, Bool, Bool, Bool)

public export
bijFin2 : Bijection (Fin 2) Bits1
bijFin2 = MkBijection
  (\x => case x of FZ => False; FS FZ => True)
  (\b => if b then FS FZ else FZ)
  (\x => case x of FZ => Refl; FS FZ => Refl)
  (\b => case b of False => Refl; True => Refl)

public export
bijId : Bijection a a
bijId = MkBijection id id (\_ => Refl) (\_ => Refl)

public export
bijFin4 : Bijection (Fin 4) Bits2
bijFin4 = bijComp (bijSplitLSB {n = 2}) (bijPair bijId bijFin2)

public export
bijFin8 : Bijection (Fin 8) Bits3
bijFin8 = bijComp (bijSplitLSB {n = 4}) (bijPair bijId bijFin4)

public export
bijFin16 : Bijection (Fin 16) Bits4
bijFin16 = bijComp (bijSplitLSB {n = 8}) (bijPair bijId bijFin8)

public export
bijFin32 : Bijection (Fin 32) Bits5
bijFin32 = bijComp (bijSplitLSB {n = 16}) (bijPair bijId bijFin16)

-- 2. Apple Metal `simdgroup_matrix` (8, 8, 8) Exact Fragment Bijections
--    frag_a = (("k1", "m0", "m1", "k2", "m2"), ("k0",))  -> (m, k)
--    frag_b = (("n1", "k0", "k1", "n2", "k2"), ("n0",))  -> (k, n)
--    frag_c = (("n1", "m0", "m1", "n2", "m2"), ("n0",))  -> (m, n)
--    All three Metal 8x8 fragments share the identical `(row, col)` register
--    bijection `row = (l1, l2, l4)`, `col = (e0, l0, l3)`.

public export
metal8x8Bits : Bijection (Bits5, Bits1) (Bits3, Bits3)
metal8x8Bits = MkBijection
  (\((c1, r0, r1, c2, r2), c0) => ((r0, r1, r2), (c0, c1, c2)))
  (\((r0, r1, r2), (c0, c1, c2)) => ((c1, r0, r1, c2, r2), c0))
  (\((_, _, _, _, _), _) => Refl)
  (\((_, _, _), (_, _, _)) => Refl)

public export
metal8x8Bij : Bijection (Fin 32, Fin 2) (Fin 8, Fin 8)
metal8x8Bij = bijComp (bijPair bijFin32 bijFin2) (bijComp metal8x8Bits (bijInv (bijPair bijFin8 bijFin8)))

public export
metalFragA : (lane : Fin 32) -> (elem : Fin 2) -> (Fin 8, Fin 8)
metalFragA l e = metal8x8Bij.fwd (l, e)

public export
invMetalA : (Fin 8, Fin 8) -> (Fin 32, Fin 2)
invMetalA = metal8x8Bij.inv

public export
metalFragB : (lane : Fin 32) -> (elem : Fin 2) -> (Fin 8, Fin 8)
metalFragB l e = metal8x8Bij.fwd (l, e)

public export
invMetalB : (Fin 8, Fin 8) -> (Fin 32, Fin 2)
invMetalB = metal8x8Bij.inv

public export
metalFragC : (lane : Fin 32) -> (elem : Fin 2) -> (Fin 8, Fin 8)
metalFragC l e = metal8x8Bij.fwd (l, e)

public export
invMetalC : (Fin 8, Fin 8) -> (Fin 32, Fin 2)
invMetalC = metal8x8Bij.inv

0 rightInvPair : (bij : Bijection (a, b) c) -> (y : c) ->
                 bij.fwd (Builtin.fst (bij.inv y), Builtin.snd (bij.inv y)) = y
rightInvPair bij y with (bij.inv y) proof eq
  _ | (l, e) = trans (cong bij.fwd (sym eq)) (bij.rightInv y)

public export
0 metalFragA_bijective :
  ((l : Fin 32) -> (e : Fin 2) -> invMetalA (metalFragA l e) = (l, e),
   (m, k : Fin 8) ->
   metalFragA (Builtin.fst (invMetalA (m, k))) (Builtin.snd (invMetalA (m, k))) = (m, k))
metalFragA_bijective = (\l, e => metal8x8Bij.leftInv (l, e), \m, k => rightInvPair metal8x8Bij (m, k))

public export
0 metalFragB_bijective :
  ((l : Fin 32) -> (e : Fin 2) -> invMetalB (metalFragB l e) = (l, e),
   (k, n : Fin 8) ->
   metalFragB (Builtin.fst (invMetalB (k, n))) (Builtin.snd (invMetalB (k, n))) = (k, n))
metalFragB_bijective = (\l, e => metal8x8Bij.leftInv (l, e), \k, n => rightInvPair metal8x8Bij (k, n))

public export
0 metalFragC_bijective :
  ((l : Fin 32) -> (e : Fin 2) -> invMetalC (metalFragC l e) = (l, e),
   (m, n : Fin 8) ->
   metalFragC (Builtin.fst (invMetalC (m, n))) (Builtin.snd (invMetalC (m, n))) = (m, n))
metalFragC_bijective = (\l, e => metal8x8Bij.leftInv (l, e), \m, n => rightInvPair metal8x8Bij (m, n))

||| In Metal 8x8x8, every lane shares the exact same `m`-row between A and C,
||| and every `(lane, elem)` shares the exact same `n`-col between B and C.
public export
0 metalRowColAligned :
  (l : Fin 32) -> (e : Fin 2) ->
  (Builtin.fst (metalFragA l e) = Builtin.fst (metalFragC l e),
   Builtin.snd (metalFragB l e) = Builtin.snd (metalFragC l e))
metalRowColAligned _ _ = (Refl, Refl)

||| Exact `k`-coordinate coverage across all 8x8x8 multiply-accumulate triples:
||| every `(m, n, k)` resolves to unique A, B, and C fragment coordinates with
||| matching reduction index `k`.
public export
0 metalKCoverage :
  (m, n, k : Fin 8) ->
  (Builtin.snd (metalFragA (Builtin.fst (invMetalA (m, k))) (Builtin.snd (invMetalA (m, k)))) = k,
   Builtin.fst (metalFragB (Builtin.fst (invMetalB (k, n))) (Builtin.snd (invMetalB (k, n)))) = k,
   metalFragC (Builtin.fst (invMetalC (m, n))) (Builtin.snd (invMetalC (m, n))) = (m, n))
metalKCoverage m n k =
  ( cong Builtin.snd (rightInvPair metal8x8Bij (m, k))
  , cong Builtin.fst (rightInvPair metal8x8Bij (k, n))
  , rightInvPair metal8x8Bij (m, n)
  )

-- 3. NVIDIA Ampere `sm_86` `mma.sync.aligned.m16n8k16` (F16 -> F32) Bijections
--    frag_a = (("k1", "k2", "m0", "m1", "m2"), ("k0", "m3", "k3"))
--    frag_b = (("k1", "k2", "n0", "n1", "n2"), ("k0", "k3"))
--    frag_c = (("n1", "n2", "m0", "m1", "m2"), ("n0", "m3"))

public export
ampereABits : Bijection (Bits5, Bits3) (Bits4, Bits4)
ampereABits = MkBijection
  (\((k1, k2, m0, m1, m2), (k0, m3, k3)) => ((m0, m1, m2, m3), (k0, k1, k2, k3)))
  (\((m0, m1, m2, m3), (k0, k1, k2, k3)) => ((k1, k2, m0, m1, m2), (k0, m3, k3)))
  (\((_, _, _, _, _), (_, _, _)) => Refl)
  (\((_, _, _, _), (_, _, _, _)) => Refl)

public export
ampereBBits : Bijection (Bits5, Bits2) (Bits4, Bits3)
ampereBBits = MkBijection
  (\((k1, k2, n0, n1, n2), (k0, k3)) => ((k0, k1, k2, k3), (n0, n1, n2)))
  (\((k0, k1, k2, k3), (n0, n1, n2)) => ((k1, k2, n0, n1, n2), (k0, k3)))
  (\((_, _, _, _, _), (_, _)) => Refl)
  (\((_, _, _, _), (_, _, _)) => Refl)

public export
ampereCBits : Bijection (Bits5, Bits2) (Bits4, Bits3)
ampereCBits = MkBijection
  (\((n1, n2, m0, m1, m2), (n0, m3)) => ((m0, m1, m2, m3), (n0, n1, n2)))
  (\((m0, m1, m2, m3), (n0, n1, n2)) => ((n1, n2, m0, m1, m2), (n0, m3)))
  (\((_, _, _, _, _), (_, _)) => Refl)
  (\((_, _, _, _), (_, _, _)) => Refl)

public export
ampereABij : Bijection (Fin 32, Fin 8) (Fin 16, Fin 16)
ampereABij = bijComp (bijPair bijFin32 bijFin8) (bijComp ampereABits (bijInv (bijPair bijFin16 bijFin16)))

public export
ampereBBij : Bijection (Fin 32, Fin 4) (Fin 16, Fin 8)
ampereBBij = bijComp (bijPair bijFin32 bijFin4) (bijComp ampereBBits (bijInv (bijPair bijFin16 bijFin8)))

public export
ampereCBij : Bijection (Fin 32, Fin 4) (Fin 16, Fin 8)
ampereCBij = bijComp (bijPair bijFin32 bijFin4) (bijComp ampereCBits (bijInv (bijPair bijFin16 bijFin8)))

public export
ampereFragA : (lane : Fin 32) -> (elem : Fin 8) -> (Fin 16, Fin 16)
ampereFragA l e = ampereABij.fwd (l, e)

public export
invAmpereA : (Fin 16, Fin 16) -> (Fin 32, Fin 8)
invAmpereA = ampereABij.inv

public export
ampereFragB : (lane : Fin 32) -> (elem : Fin 4) -> (Fin 16, Fin 8)
ampereFragB l e = ampereBBij.fwd (l, e)

public export
invAmpereB : (Fin 16, Fin 8) -> (Fin 32, Fin 4)
invAmpereB = ampereBBij.inv

public export
ampereFragC : (lane : Fin 32) -> (elem : Fin 4) -> (Fin 16, Fin 8)
ampereFragC l e = ampereCBij.fwd (l, e)

public export
invAmpereC : (Fin 16, Fin 8) -> (Fin 32, Fin 4)
invAmpereC = ampereCBij.inv

public export
0 ampereFragA_bijective :
  ((l : Fin 32) -> (e : Fin 8) -> invAmpereA (ampereFragA l e) = (l, e),
   (m, k : Fin 16) ->
   ampereFragA (Builtin.fst (invAmpereA (m, k))) (Builtin.snd (invAmpereA (m, k))) = (m, k))
ampereFragA_bijective = (\l, e => ampereABij.leftInv (l, e), \m, k => rightInvPair ampereABij (m, k))

public export
0 ampereFragB_bijective :
  ((l : Fin 32) -> (e : Fin 4) -> invAmpereB (ampereFragB l e) = (l, e),
   (k : Fin 16) -> (n : Fin 8) ->
   ampereFragB (Builtin.fst (invAmpereB (k, n))) (Builtin.snd (invAmpereB (k, n))) = (k, n))
ampereFragB_bijective = (\l, e => ampereBBij.leftInv (l, e), \k, n => rightInvPair ampereBBij (k, n))

public export
0 ampereFragC_bijective :
  ((l : Fin 32) -> (e : Fin 4) -> invAmpereC (ampereFragC l e) = (l, e),
   (m : Fin 16) -> (n : Fin 8) ->
   ampereFragC (Builtin.fst (invAmpereC (m, n))) (Builtin.snd (invAmpereC (m, n))) = (m, n))
ampereFragC_bijective = (\l, e => ampereCBij.leftInv (l, e), \m, n => rightInvPair ampereCBij (m, n))

||| Map a B-fragment element `e : Fin 4` (`(k0, k3)`) to the corresponding
||| low-half (`m3 = False`) or high-half (`m3 = True`) A-fragment element `Fin 8`.
public export
ampereAElemForB : (m3 : Bool) -> Fin 4 -> Fin 8
ampereAElemForB m3 e =
  let (k0, k3) = bijFin4.fwd e
  in bijFin8.inv (k0, m3, k3)

||| Ampere `m16n8k16` K-lockstep theorem: for EVERY warp lane `l : Fin 32`,
||| BOTH `m`-halves (`m3 = False` and `m3 = True`), and EVERY B element `e : Fin 4`,
||| `snd (ampereFragA l (ampereAElemForB m3 e)) = fst (ampereFragB l e)`.
public export
0 ampereKLockstep :
  (l : Fin 32) -> (m3 : Bool) -> (e : Fin 4) ->
  Builtin.snd (ampereFragA l (ampereAElemForB m3 e)) = Builtin.fst (ampereFragB l e)
ampereKLockstep l m3 e with (bijFin32.fwd l)
  _ | (k1, k2, _, _, _) with (bijFin4.fwd e)
    _ | (k0, k3) =
      rewrite bijFin8.rightInv (k0, m3, k3) in Refl

-- 4. 32-Bank Shared-Memory XOR Swizzle Zero-Bank-Conflict Theorem

public export
xorBit : Bool -> Bool -> Bool
xorBit False b = b
xorBit True  b = not b

0 xorBitInvL : (a, b : Bool) -> xorBit a (xorBit a b) = b
xorBitInvL False _     = Refl
xorBitInvL True  False = Refl
xorBitInvL True  True  = Refl

0 xorBitComm : (a, b : Bool) -> xorBit a b = xorBit b a
xorBitComm False False = Refl
xorBitComm False True  = Refl
xorBitComm True  False = Refl
xorBitComm True  True  = Refl

public export
xor5 : Bits5 -> Bits5 -> Bits5
xor5 (a0, a1, a2, a3, a4) (b0, b1, b2, b3, b4) =
  (xorBit a0 b0, xorBit a1 b1, xorBit a2 b2, xorBit a3 b3, xorBit a4 b4)

0 xor5InvL : (r, c : Bits5) -> xor5 r (xor5 r c) = c
xor5InvL (r0, r1, r2, r3, r4) (c0, c1, c2, c3, c4) =
  rewrite xorBitInvL r0 c0 in
  rewrite xorBitInvL r1 c1 in
  rewrite xorBitInvL r2 c2 in
  rewrite xorBitInvL r3 c3 in
  rewrite xorBitInvL r4 c4 in Refl

0 xor5Comm : (r, c : Bits5) -> xor5 r c = xor5 c r
xor5Comm (r0, r1, r2, r3, r4) (c0, c1, c2, c3, c4) =
  rewrite xorBitComm r0 c0 in
  rewrite xorBitComm r1 c1 in
  rewrite xorBitComm r2 c2 in
  rewrite xorBitComm r3 c3 in
  rewrite xorBitComm r4 c4 in Refl

||| 32-bank shared-memory XOR swizzle (`bank = row XOR col`).
public export
xorSwizzle : (row : Fin 32) -> (col : Fin 32) -> Fin 32
xorSwizzle r c = bijFin32.inv (xor5 (bijFin32.fwd r) (bijFin32.fwd c))

0 xorSwizzleInvL : (r, c : Fin 32) -> xorSwizzle r (xorSwizzle r c) = c
xorSwizzleInvL r c =
  rewrite bijFin32.rightInv (xor5 (bijFin32.fwd r) (bijFin32.fwd c)) in
  rewrite xor5InvL (bijFin32.fwd r) (bijFin32.fwd c) in
  bijFin32.leftInv c

0 xorSwizzleComm : (r, c : Fin 32) -> xorSwizzle r c = xorSwizzle c r
xorSwizzleComm r c = cong bijFin32.inv (xor5Comm (bijFin32.fwd r) (bijFin32.fwd c))

||| Zero bank conflicts on row loads: fixing any row `r`, distinct columns
||| `c1 /= c2` always map to distinct shared-memory banks.
public export
0 xorSwizzleRowInjective : (r, c1, c2 : Fin 32) -> xorSwizzle r c1 = xorSwizzle r c2 -> c1 = c2
xorSwizzleRowInjective r c1 c2 eq =
  trans (sym (xorSwizzleInvL r c1)) (trans (cong (xorSwizzle r) eq) (xorSwizzleInvL r c2))

||| Zero 32-way bank conflicts on transposed column loads: fixing any column `c`,
||| distinct rows `r1 /= r2` always map to distinct shared-memory banks.
public export
0 xorSwizzleColInjective : (r1, r2, c : Fin 32) -> xorSwizzle r1 c = xorSwizzle r2 c -> r1 = r2
xorSwizzleColInjective r1 r2 c eq =
  xorSwizzleRowInjective c r1 r2 (trans (xorSwizzleComm c r1) (trans eq (xorSwizzleComm r2 c)))
