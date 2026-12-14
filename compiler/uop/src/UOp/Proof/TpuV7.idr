-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked hardware proofs for Google TPU v7 (Ironwood+, `TPU7x` ONLY):
||| - Exact Ironwood+ (`TPU7x`) hardware profile constants & roofline identities:
|||   2 TensorCores + 4 SparseCores, 64 MiB VMEM/TensorCore (128 MiB/chip),
|||   192 GB HBM3e @ 7.38 TB/s, 1.2 TB/s 3D-torus ICI, 2,307 BF16 / 4,614 FP8 TFLOP/s,
|||   widened 256x256 MXU composed of 2x2 128x128 sub-tiles, and (8, 128) VREGs
||| - Exact `(8, 128)` VREG sublane/lane tiling bijection (`Fin 8 x Fin 128 <-> Fin 1024`)
|||   and general 2D VMEM tile coordinate injectivity/coverage
||| - Widened `256x256` FP8 MXU & `2x2` `128x128` sub-tile composition bijections,
|||   divisibility chain (`256 | n => 128 | n => 8 | n`), and K-blocked accumulation
||| - Static VMEM double-buffer + phase-overlay spatial/temporal non-overlap
|||   and explicit SRAM capacity bound (zero hardware cache fallback)
||| - Linear QTT (`1`) DMA, 3D-torus ICI remote-semaphore, AND asymmetric SparseCore
|||   Push vs Pull completion typestate proofs (Pull guarantees destination visibility;
|||   Push guarantees source-read completion only and requires receiver `WaitWrite`).
module UOp.Proof.TpuV7

import Data.Fin
import Data.List
import Data.List.Elem
import Data.Nat
import UOp.Proof.TensorCore
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.Types
import UOp.TargetProofs

%default total

-- 1. Ironwood+ (`TPU7x`) Hardware Profile Constants & O(1) Compile-Time Identities

public export
v7TensorCoresPerChip : Nat
v7TensorCoresPerChip = 2

public export
v7SparseCoresPerChip : Nat
v7SparseCoresPerChip = 4

public export
v7Sublanes : Nat
v7Sublanes = 8

public export
v7Lanes : Nat
v7Lanes = 128

public export
v7VregElems : Nat
v7VregElems = 1024

public export
v7SubTileDim : Nat
v7SubTileDim = 128

public export
v7MxuDim : Nat
v7MxuDim = 256

public export
v7MxuSubTilesPerAxis : Nat
v7MxuSubTilesPerAxis = 2

public export
v7VregsPerSubTile : Nat
v7VregsPerSubTile = 16

public export
v7VregsPerMxuTile : Nat
v7VregsPerMxuTile = 64

public export
v7HbmCapacityGB : Nat
v7HbmCapacityGB = 192

public export
v7HbmBwGBs : Nat
v7HbmBwGBs = 7380

public export
v7IciBwGBs : Nat
v7IciBwGBs = 1200

public export
v7IciTorusAxes : Nat
v7IciTorusAxes = 3

public export
v7IciLinksPerChip : Nat
v7IciLinksPerChip = 6

public export
v7Bf16Tflops : Nat
v7Bf16Tflops = 2307

public export
v7Fp8Tflops : Nat
v7Fp8Tflops = 4614

public export
v7VmemPerCoreMiB : Nat
v7VmemPerCoreMiB = 64

public export
v7VmemPerChipMiB : Nat
v7VmemPerChipMiB = 128

public export
v7VmemPerCoreBytes : Nat
v7VmemPerCoreBytes = 67108864

public export
v7VmemPerChipBytes : Nat
v7VmemPerChipBytes = 134217728

public export
v7Mxu128Fp8TileKiB : Nat
v7Mxu128Fp8TileKiB = 16

public export
v7Mxu128F32AccumKiB : Nat
v7Mxu128F32AccumKiB = 64

public export
v7Mxu256Fp8TileKiB : Nat
v7Mxu256Fp8TileKiB = 64

public export
v7Mxu256F32AccumKiB : Nat
v7Mxu256F32AccumKiB = 256

-- Exact `Integer` mirrors for large byte/FLOP totals so compile-time `Refl` stays O(1).
public export
v7VmemPerCoreBytesI : Integer
v7VmemPerCoreBytesI = 67108864

public export
v7VmemPerChipBytesI : Integer
v7VmemPerChipBytesI = 134217728

public export
v7HbmBwGBsI : Integer
v7HbmBwGBsI = 7380

public export
v7IciBwGBsI : Integer
v7IciBwGBsI = 1200

public export
v7Bf16TflopsI : Integer
v7Bf16TflopsI = 2307

public export
v7Fp8TflopsI : Integer
v7Fp8TflopsI = 4614

||| Single source of truth for Google TPU v7 (Ironwood+, `TPU7x`) architectural limits.
public export
record TpuV7Profile where
  constructor MkTpuV7Profile
  archName          : String
  tensorCores       : Nat
  sparseCores       : Nat
  sublanes          : Nat
  lanes             : Nat
  vregElems         : Nat
  subTileDim        : Nat
  mxuDim            : Nat
  hbmCapacityGB     : Nat
  hbmBwGBs          : Nat
  iciBwGBs          : Nat
  bf16Tflops        : Nat
  fp8Tflops         : Nat
  vmemPerCoreBytes  : Nat
  vmemPerChipBytes  : Nat
  iciTorusAxes      : Nat
  iciLinksPerChip   : Nat

public export
tpuV7Ironwood : TpuV7Profile
tpuV7Ironwood = MkTpuV7Profile
  "tpu-v7-ironwood"
  v7TensorCoresPerChip
  v7SparseCoresPerChip
  v7Sublanes
  v7Lanes
  v7VregElems
  v7SubTileDim
  v7MxuDim
  v7HbmCapacityGB
  v7HbmBwGBs
  v7IciBwGBs
  v7Bf16Tflops
  v7Fp8Tflops
  v7VmemPerCoreBytes
  v7VmemPerChipBytes
  v7IciTorusAxes
  v7IciLinksPerChip

||| Compile-time hardware identity witnesses for TPU v7 Ironwood (`TPU7x`):
||| - `8 * 128 = 1024` elements per VREG; `16` VREGs per `128x128` sub-tile; `64` VREGs per `256x256` MXU
||| - Widened `256x256` MXU = `2 x 2` composition of `128x128` sub-tiles (`2 * 128 = 256`)
||| - 2 TensorCores * 64 MiB VMEM = 128 MiB/chip (`67,108,864 B/core`, `134,217,728 B/chip`)
||| - 4 SparseCores + 6 bidirectional 3D-torus ICI links @ 1.2 TB/s
||| - Exact 2x FP8-over-BF16 peak (`2 * 2,307 = 4,614 TFLOP/s`) and FP8 ridge point `> 625 FLOP/B`
public export
0 v7HardwareIdentities :
  ( UOp.Proof.TpuV7.v7Sublanes * UOp.Proof.TpuV7.v7Lanes = UOp.Proof.TpuV7.v7VregElems
  , UOp.Proof.TpuV7.v7SubTileDim = UOp.Proof.TpuV7.v7Lanes
  , UOp.Proof.TpuV7.v7MxuSubTilesPerAxis * UOp.Proof.TpuV7.v7SubTileDim = UOp.Proof.TpuV7.v7MxuDim
  , UOp.Proof.TpuV7.v7VregsPerSubTile * UOp.Proof.TpuV7.v7Sublanes = UOp.Proof.TpuV7.v7SubTileDim
  , 4 * UOp.Proof.TpuV7.v7VregsPerSubTile = UOp.Proof.TpuV7.v7VregsPerMxuTile
  , UOp.Proof.TpuV7.v7TensorCoresPerChip * UOp.Proof.TpuV7.v7VmemPerCoreMiB = UOp.Proof.TpuV7.v7VmemPerChipMiB
  , UOp.Proof.TpuV7.v7IciLinksPerChip = 2 * UOp.Proof.TpuV7.v7IciTorusAxes
  , 4 * UOp.Proof.TpuV7.v7Mxu128Fp8TileKiB = UOp.Proof.TpuV7.v7Mxu128F32AccumKiB
  , 4 * UOp.Proof.TpuV7.v7Mxu256Fp8TileKiB = UOp.Proof.TpuV7.v7Mxu256F32AccumKiB
  , 2 * UOp.Proof.TpuV7.v7Bf16TflopsI = UOp.Proof.TpuV7.v7Fp8TflopsI
  , 64 * 1024 * 1024 = UOp.Proof.TpuV7.v7VmemPerCoreBytesI
  , 2 * UOp.Proof.TpuV7.v7VmemPerCoreBytesI = UOp.Proof.TpuV7.v7VmemPerChipBytesI
  , 625 * UOp.Proof.TpuV7.v7HbmBwGBsI + 1500 = UOp.Proof.TpuV7.v7Fp8TflopsI * 1000
  , 6 * 200 = UOp.Proof.TpuV7.v7IciBwGBsI
  )
v7HardwareIdentities =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)

-- 2. Erased Arithmetic & Divisibility Combinators (Zero Runtime Unary Cost)

public export
0 natEqSound : (a, b : Nat) -> (a == b) = True -> a = b
natEqSound Z     Z     _ = Refl
natEqSound Z     (S _) p = absurd p
natEqSound (S _) Z     p = absurd p
natEqSound (S a) (S b) p = cong S (natEqSound a b p)

public export
record Divides (d : Nat) (n : Nat) where
  constructor MkDivides
  quotient : Nat
  0 exact  : quotient * d = n

||| O(1) boundary parser certifying `Divides d n` with an erased (`0`) proof.
public export
parseDivides : (d, n : Nat) -> Maybe (Divides d n)
parseDivides Z _ = Nothing
parseDivides (S dm) n =
  let q = natDiv n (S dm)
  in case decideBool (q * S dm == n) of
       IsTrue eq => Just (MkDivides q (natEqSound (q * S dm) n eq))
       IsFalse _ => Nothing

||| Zero-cost proof-carrying `(8, 128)` VREG tile alignment witness.
||| Unaligned or zero-sized VMEM tiles are unrepresentable.
public export
record AlignedVregTile (rows, cols : Nat) where
  constructor MkAlignedVregTile
  0 posRows    : LTE 1 rows
  0 posCols    : LTE 1 cols
  0 rowsDiv8   : Divides 8 rows
  0 colsDiv128 : Divides 128 cols

||| Parse and certify `(8, 128)` VREG alignment once at the compiler boundary.
public export
parseAlignedVregTile : (rows, cols : Nat) -> Maybe (AlignedVregTile rows cols)
parseAlignedVregTile rows cols =
  case decideBool (1 <= rows) of
    IsFalse _ => Nothing
    IsTrue pr =>
      case decideBool (1 <= cols) of
        IsFalse _ => Nothing
        IsTrue pc =>
          case (parseDivides 8 rows, parseDivides 128 cols) of
            (Just d8, Just d128) =>
              Just (MkAlignedVregTile (lteBoolSound 1 rows pr) (lteBoolSound 1 cols pc) d8 d128)
            _ => Nothing

-- 3. `(8, 128)` VREG Sublane/Lane Tiling Bijection (`Fin 8 x Fin 128 <-> Fin 1024`)
--    Factored through one polymorphic `bijSplitPow2` over unambiguous `BitVec k`,
--    avoiding N-tuple Pair/DPair ambiguity and keeping compilation < 2s.

public export
data BitVec : Nat -> Type where
  BVNil  : BitVec Z
  BVCons : Bool -> BitVec k -> BitVec (S k)

public export
iterDouble : Nat -> Nat -> Nat
iterDouble Z     n = n
iterDouble (S k) n = double (iterDouble k n)

bijFin1 : Bijection (Fin 1) ()
bijFin1 = MkBijection
  (\_ => ())
  (\() => FZ)
  (\case FZ => Refl)
  (\() => Refl)

bijDropUnit : Bijection (a, ()) a
bijDropUnit = MkBijection
  (\(x, ()) => x)
  (\x => (x, ()))
  (\(_, ()) => Refl)
  (\_ => Refl)

bijSwap : Bijection (a, b) (b, a)
bijSwap = MkBijection
  (\(x, y) => (y, x))
  (\(y, x) => (x, y))
  (\(_, _) => Refl)
  (\(_, _) => Refl)

||| Exact LSB-first power-of-2 radix split bijection:
||| `x : Fin (2^k * n)` <-> `(lowBits : BitVec k, high : Fin n)` with `x = high * 2^k + lowBits`.
export
bijSplitPow2 : (k : Nat) -> {n : Nat} -> Bijection (Fin (iterDouble k n)) (BitVec k, Fin n)
bijSplitPow2 Z = MkBijection
  (\x => (BVNil, x))
  (\(BVNil, x) => x)
  (\_ => Refl)
  (\(BVNil, _) => Refl)
bijSplitPow2 (S k) =
  bijComp (bijSplitLSB {n = iterDouble k n})
          (bijComp (bijPair bijId (bijSplitPow2 k)) regroup)
  where
    regroup : Bijection (Bool, (BitVec k, Fin n)) (BitVec (S k), Fin n)
    regroup = MkBijection
      (\(b, (bs, hi)) => (BVCons b bs, hi))
      (\(BVCons b bs, hi) => (b, (bs, hi)))
      (\(_, (_, _)) => Refl)
      (\(BVCons _ _, _) => Refl)

||| Exact bijection `Fin (2^k) <-> BitVec k` (specialization of `bijSplitPow2` at `n = 1`).
export
bijPow2Bits : (k : Nat) -> Bijection (Fin (iterDouble k 1)) (BitVec k)
bijPow2Bits k = bijComp (bijSplitPow2 k {n = 1}) (bijComp (bijPair bijId bijFin1) bijDropUnit)

||| Universal radix-2^k product bijection:
||| `(high : Fin n, low : Fin (2^k)) <-> Fin (2^k * n)` (`flat = high * 2^k + low`).
export
bijRadixPow2 : (k : Nat) -> {n : Nat} ->
               Bijection (Fin n, Fin (iterDouble k 1)) (Fin (iterDouble k n))
bijRadixPow2 k {n} =
  bijComp (bijPair bijId (bijPow2Bits k))
          (bijComp bijSwap (bijInv (bijSplitPow2 k {n})))

||| Exact bijection between `(sublane : Fin 8, lane : Fin 128)` and flat VREG
||| element slot `Fin 1024` across all `8 * 128 = 1024` vector elements
||| (`flat = sublane * 128 + lane`).
export
vregTileBij : Bijection (Fin 8, Fin 128) (Fin 1024)
vregTileBij = bijRadixPow2 7 {n = 8}

export
vregEncode : (sublane : Fin 8) -> (lane : Fin 128) -> Fin 1024
vregEncode s l = vregTileBij.fwd (s, l)

export
vregDecode : Fin 1024 -> (Fin 8, Fin 128)
vregDecode = vregTileBij.inv

rightInvPairTpu : (bij : Bijection (a, b) c) -> (y : c) ->
                  bij.fwd (Builtin.fst (bij.inv y), Builtin.snd (bij.inv y)) = y
rightInvPairTpu bij y with (bij.inv y) proof eq
  _ | (u, v) = trans (cong bij.fwd (sym eq)) (bij.rightInv y)

||| Bijectivity of `(8, 128)` VREG sublane/lane tiling:
||| zero collided coordinates (left inverse) and zero missed elements (right inverse).
export
vregTileBijective :
  ((s : Fin 8) -> (l : Fin 128) -> vregDecode (vregEncode s l) = (s, l),
   (x : Fin 1024) -> vregEncode (Builtin.fst (vregDecode x)) (Builtin.snd (vregDecode x)) = x)
vregTileBijective = (\s, l => vregTileBij.leftInv (s, l), rightInvPairTpu vregTileBij)

||| Injectivity (zero collisions): equal flat VREG slots imply identical `(sublane, lane)`.
export
vregTileNoCollision :
  (s1, s2 : Fin 8) -> (l1, l2 : Fin 128) ->
  vregEncode s1 l1 = vregEncode s2 l2 -> (s1 = s2, l1 = l2)
vregTileNoCollision s1 s2 l1 l2 eq =
  let eqPair : ((s1, l1) = (s2, l2))
      eqPair = trans (sym (vregTileBij.leftInv (s1, l1)))
                     (trans (cong vregDecode eq) (vregTileBij.leftInv (s2, l2)))
  in (cong Builtin.fst eqPair, cong Builtin.snd eqPair)

||| Surjectivity (zero missed elements): every flat VREG slot `x : Fin 1024`
||| is hit by an explicit `(sublane, lane)` coordinate pair.
export
vregTileSurjective :
  (x : Fin 1024) -> (s : Fin 8 ** (l : Fin 128 ** vregEncode s l = x))
vregTileSurjective x =
  (Builtin.fst (vregDecode x) ** (Builtin.snd (vregDecode x) ** rightInvPairTpu vregTileBij x))

||| General arbitrary-shape 2D VMEM `(8, 128)` tile coordinate decomposition:
||| every `(row, col)` splits uniquely into `((rowTile, sublane), (colTile, lane))`
||| with `sublane < 8`, `lane < 128`, exact reconstruction, and zero collisions.
public export
vmem2DTilingBijective :
  ( (r, c : Nat) ->
      ( Builtin.fst (divModTile 7 r) * 8 + Builtin.snd (divModTile 7 r) = r
      , LTE (S (Builtin.snd (divModTile 7 r))) 8
      , Builtin.fst (divModTile 127 c) * 128 + Builtin.snd (divModTile 127 c) = c
      , LTE (S (Builtin.snd (divModTile 127 c))) 128
      )
  , (tr1, s1, tr2, s2, tc1, l1, tc2, l2 : Nat) ->
    LTE (S s1) 8 -> LTE (S s2) 8 -> LTE (S l1) 128 -> LTE (S l2) 128 ->
    tr1 * 8 + s1 = tr2 * 8 + s2 -> tc1 * 128 + l1 = tc2 * 128 + l2 ->
    (tr1 = tr2, s1 = s2, tc1 = tc2, l1 = l2)
  )
vmem2DTilingBijective =
  ( \r, c =>
      ( tileSplitRoundtrip 7 r
      , tileSplitModLt 7 r
      , tileSplitRoundtrip 127 c
      , tileSplitModLt 127 c
      )
  , \tr1, s1, tr2, s2, tc1, l1, tc2, l2, ls1, ls2, ll1, ll2, eqr, eqc =>
      let (etr, es) = tileSplitInjective 7 tr1 s1 tr2 s2 ls1 ls2 eqr
          (etc, el) = tileSplitInjective 127 tc1 l1 tc2 l2 ll1 ll2 eqc
      in (etr, es, etc, el)
  )

-- 4. Widened `256x256` Ironwood MXU & `2x2` `128x128` Sub-Tile Composition Bijections

||| Exact 1D halving bijection composing two `128`-element halves into `256`.
export
mxuAxis256Bij : Bijection (Fin 2, Fin 128) (Fin 256)
mxuAxis256Bij = bijRadixPow2 7 {n = 2}

||| Exact `2x2` sub-tile composition bijection mapping four `128x128` sub-tiles
||| `((quadR : Fin 2, quadC : Fin 2), (r128 : Fin 128, c128 : Fin 128))`
||| onto every coordinate `(Fin 256, Fin 256)` of the widened Ironwood `256x256` MXU.
export
mxu2x2SubTileBij : Bijection ((Fin 2, Fin 2), (Fin 128, Fin 128)) (Fin 256, Fin 256)
mxu2x2SubTileBij = bijComp shuffle (bijPair mxuAxis256Bij mxuAxis256Bij)
  where
    shuffle : Bijection ((Fin 2, Fin 2), (Fin 128, Fin 128)) ((Fin 2, Fin 128), (Fin 2, Fin 128))
    shuffle = MkBijection
      (\((qr, qc), (r, c)) => ((qr, r), (qc, c)))
      (\((qr, r), (qc, c)) => ((qr, qc), (r, c)))
      (\((_, _), (_, _)) => Refl)
      (\((_, _), (_, _)) => Refl)

||| Exact row bijection partitioning `128` sub-tile rows into `16` VREG sublane-groups of `8`.
export
mxuRow128Bij : Bijection (Fin 16, Fin 8) (Fin 128)
mxuRow128Bij = bijRadixPow2 3 {n = 16}

||| Exact row bijection partitioning `256` widened MXU rows into `32` VREG sublane-groups of `8`.
export
mxuRow256Bij : Bijection (Fin 32, Fin 8) (Fin 256)
mxuRow256Bij = bijRadixPow2 3 {n = 32}

||| Exact bijection between `16` `(8, 128)` VREGs and one `128x128` sub-tile.
export
mxuTile128VregBij : Bijection (Fin 16, Fin 1024) (Fin 128, Fin 128)
mxuTile128VregBij =
  bijComp (bijPair bijId (bijInv vregTileBij))
          (bijComp assoc3 (bijPair mxuRow128Bij bijId))
  where
    assoc3 : Bijection (Fin 16, (Fin 8, Fin 128)) ((Fin 16, Fin 8), Fin 128)
    assoc3 = MkBijection
      (\(g, (s, l)) => ((g, s), l))
      (\((g, s), l) => (g, (s, l)))
      (\(_, (_, _)) => Refl)
      (\((_, _), _) => Refl)

||| Exact bijection between `32 x 2 = 64` `(8, 128)` VREGs and all `256 x 256`
||| elements of one widened Ironwood native FP8 systolic MXU tile.
export
mxuTile256VregBij : Bijection ((Fin 32, Fin 2), Fin 1024) (Fin 256, Fin 256)
mxuTile256VregBij =
  bijComp (bijPair bijId (bijInv vregTileBij))
          (bijComp regroup (bijPair mxuRow256Bij mxuAxis256Bij))
  where
    regroup : Bijection ((Fin 32, Fin 2), (Fin 8, Fin 128)) ((Fin 32, Fin 8), (Fin 2, Fin 128))
    regroup = MkBijection
      (\((gr, gc), (s, l)) => ((gr, s), (gc, l)))
      (\((gr, s), (gc, l)) => ((gr, gc), (s, l)))
      (\((_, _), (_, _)) => Refl)
      (\((_, _), (_, _)) => Refl)

export
mxuFromVreg : (vregIdx : Fin 16) -> (elem : Fin 1024) -> (Fin 128, Fin 128)
mxuFromVreg g e = mxuTile128VregBij.fwd (g, e)

export
mxuToVreg : (Fin 128, Fin 128) -> (Fin 16, Fin 1024)
mxuToVreg = mxuTile128VregBij.inv

export
mxu256FromVreg : (vregGrid : (Fin 32, Fin 2)) -> (elem : Fin 1024) -> (Fin 256, Fin 256)
mxu256FromVreg g e = mxuTile256VregBij.fwd (g, e)

export
mxu256ToVreg : (Fin 256, Fin 256) -> ((Fin 32, Fin 2), Fin 1024)
mxu256ToVreg = mxuTile256VregBij.inv

export
mxu2x2Encode : (Fin 2, Fin 2) -> (Fin 128, Fin 128) -> (Fin 256, Fin 256)
mxu2x2Encode q rc = mxu2x2SubTileBij.fwd (q, rc)

export
mxu2x2Decode : (Fin 256, Fin 256) -> ((Fin 2, Fin 2), (Fin 128, Fin 128))
mxu2x2Decode = mxu2x2SubTileBij.inv

||| Every `(m, n, k) : Fin 256 x Fin 256 x Fin 256` systolic FP8 MAC triple resolves
||| uniquely into `(Fin 32, Fin 2)` VREG grid coordinates for A, B, and accumulator C
||| AND into `2x2` `128x128` sub-tile coordinates with matching reduction index `k`.
export
mxu256SystolicKCoverage :
  (m, n, k : Fin 256) ->
  ( Builtin.snd (mxu256FromVreg (Builtin.fst (mxu256ToVreg (m, k))) (Builtin.snd (mxu256ToVreg (m, k)))) = k
  , Builtin.fst (mxu256FromVreg (Builtin.fst (mxu256ToVreg (k, n))) (Builtin.snd (mxu256ToVreg (k, n)))) = k
  , mxu256FromVreg (Builtin.fst (mxu256ToVreg (m, n))) (Builtin.snd (mxu256ToVreg (m, n))) = (m, n)
  , mxu2x2Encode (Builtin.fst (mxu2x2Decode (m, n))) (Builtin.snd (mxu2x2Decode (m, n))) = (m, n)
  )
mxu256SystolicKCoverage m n k =
  ( cong Builtin.snd (rightInvPairTpu mxuTile256VregBij (m, k))
  , cong Builtin.fst (rightInvPairTpu mxuTile256VregBij (k, n))
  , rightInvPairTpu mxuTile256VregBij (m, n)
  , rightInvPairTpu mxu2x2SubTileBij (m, n)
  )

||| Proof-carrying `128x128` MXU sub-tile shape descriptor (`M`, `N`, `K` positive multiples of `128`).
public export
record MxuTileShape (m, n, k : Nat) where
  constructor MkMxuTileShape
  0 posM : LTE 1 m
  0 posN : LTE 1 n
  0 posK : LTE 1 k
  0 divM : Divides 128 m
  0 divN : Divides 128 n
  0 divK : Divides 128 k

||| Proof-carrying widened `256x256` Ironwood native MXU shape descriptor
||| (`M`, `N`, `K` positive multiples of `256` = `2 x 128`).
public export
record Mxu256TileShape (m, n, k : Nat) where
  constructor MkMxu256TileShape
  0 posM    : LTE 1 m
  0 posN    : LTE 1 n
  0 posK    : LTE 1 k
  0 div256M : Divides 256 m
  0 div256N : Divides 256 n
  0 div256K : Divides 256 k

public export
parseMxuTileShape : (m, n, k : Nat) -> Maybe (MxuTileShape m n k)
parseMxuTileShape m n k =
  case (decideBool (1 <= m), decideBool (1 <= n), decideBool (1 <= k)) of
    (IsTrue pm, IsTrue pn, IsTrue pk) =>
      case (parseDivides 128 m, parseDivides 128 n, parseDivides 128 k) of
        (Just dm, Just dn, Just dk) =>
          Just (MkMxuTileShape (lteBoolSound 1 m pm) (lteBoolSound 1 n pn) (lteBoolSound 1 k pk) dm dn dk)
        _ => Nothing
    _ => Nothing

public export
parseMxu256TileShape : (m, n, k : Nat) -> Maybe (Mxu256TileShape m n k)
parseMxu256TileShape m n k =
  case (decideBool (1 <= m), decideBool (1 <= n), decideBool (1 <= k)) of
    (IsTrue pm, IsTrue pn, IsTrue pk) =>
      case (parseDivides 256 m, parseDivides 256 n, parseDivides 256 k) of
        (Just dm, Just dn, Just dk) =>
          Just (MkMxu256TileShape (lteBoolSound 1 m pm) (lteBoolSound 1 n pn) (lteBoolSound 1 k pk) dm dn dk)
        _ => Nothing
    _ => Nothing

||| Divisibility chain: `256 | n => 128 | n` (`q * 256 = (q * 2) * 128`).
public export
div256ImpliesDiv128 : Divides 256 n -> Divides 128 n
div256ImpliesDiv128 (MkDivides q eq) =
  MkDivides (q * 2) (trans (sym (multAssociative q 2 128)) eq)

||| Divisibility chain: `128 | n => 8 | n` (`q * 128 = (q * 16) * 8`).
public export
div128ImpliesDiv8 : Divides 128 n -> Divides 8 n
div128ImpliesDiv8 (MkDivides q eq) =
  MkDivides (q * 16) (trans (sym (multAssociative q 16 8)) eq)

||| Every widened `256x256` Ironwood MXU tile refines cleanly to `2x2` `128x128` sub-tiles.
public export
mxu256ImpliesSubTile : Mxu256TileShape m n k -> MxuTileShape m n k
mxu256ImpliesSubTile (MkMxu256TileShape pm pn pk dm dn dk) =
  MkMxuTileShape pm pn pk (div256ImpliesDiv128 dm) (div256ImpliesDiv128 dn) (div256ImpliesDiv128 dk)

||| Every `128x128` MXU sub-tile (and therefore every `256x256` Ironwood MXU tile)
||| automatically guarantees `(8, 128)` VREG alignment for A `[M, K]`, B `[K, N]`, C `[M, N]`.
public export
mxuImpliesVregAligned :
  MxuTileShape m n k ->
  (AlignedVregTile m k, AlignedVregTile k n, AlignedVregTile m n)
mxuImpliesVregAligned (MkMxuTileShape pm pn pk dm dn dk) =
  ( MkAlignedVregTile pm pk (div128ImpliesDiv8 dm) dk
  , MkAlignedVregTile pk pn (div128ImpliesDiv8 dk) dn
  , MkAlignedVregTile pm pn (div128ImpliesDiv8 dm) dn
  )

public export
mxu256ImpliesVregAligned :
  Mxu256TileShape m n k ->
  (AlignedVregTile m k, AlignedVregTile k n, AlignedVregTile m n)
mxu256ImpliesVregAligned s = mxuImpliesVregAligned (mxu256ImpliesSubTile s)

-- K-blocked systolic accumulation invariance over any associative ReduceMonoid

public export
foldRange : ReduceMonoid a -> (start : Nat) -> (len : Nat) -> (Nat -> a) -> a
foldRange mon _ Z     _ = mon.ident
foldRange mon s (S k) f = mon.op (f s) (foldRange mon (S s) k f)

public export
foldBlocked : ReduceMonoid a -> (start : Nat) -> (blocks : Nat) -> (blkSz : Nat) -> (Nat -> a) -> a
foldBlocked mon _ Z     _     _ = mon.ident
foldBlocked mon s (S b) blkSz f =
  mon.op (foldRange mon s blkSz f) (foldBlocked mon (s + blkSz) b blkSz f)

plusZeroRightTpu : (a : Nat) -> a + 0 = a
plusZeroRightTpu Z     = Refl
plusZeroRightTpu (S k) = cong S (plusZeroRightTpu k)

plusSuccRightTpu : (a, b : Nat) -> a + S b = S (a + b)
plusSuccRightTpu Z     _ = Refl
plusSuccRightTpu (S a) b = cong S (plusSuccRightTpu a b)

foldRangeSplit :
  (mon : ReduceMonoid a) -> (s, aLen, bLen : Nat) -> (f : Nat -> a) ->
  mon.op (foldRange mon s aLen f) (foldRange mon (s + aLen) bLen f)
    = foldRange mon s (aLen + bLen) f
foldRangeSplit mon s Z bLen f =
  rewrite plusZeroRightTpu s in mon.leftId (foldRange mon s bLen f)
foldRangeSplit mon s (S k) bLen f =
  rewrite mon.assoc (f s) (foldRange mon (S s) k f) (foldRange mon (s + S k) bLen f) in
  rewrite plusSuccRightTpu s k in
  cong (mon.op (f s)) (foldRangeSplit mon (S s) k bLen f)

foldBlockedEqFlat :
  (mon : ReduceMonoid a) -> (s, blocks, blkSz : Nat) -> (f : Nat -> a) ->
  foldBlocked mon s blocks blkSz f = foldRange mon s (blocks * blkSz) f
foldBlockedEqFlat _   _ Z     _     _ = Refl
foldBlockedEqFlat mon s (S b) blkSz f =
  rewrite foldBlockedEqFlat mon (s + blkSz) b blkSz f in
  foldRangeSplit mon s blkSz (b * blkSz) f

||| Universal `128`-wide sub-tile K-accumulation theorem.
public export
mxu128KBlockAccumSound :
  (mon : ReduceMonoid a) -> (kBlocks : Nat) -> (f : Nat -> a) ->
  foldBlocked mon 0 kBlocks 128 f = foldRange mon 0 (kBlocks * 128) f
mxu128KBlockAccumSound mon kBlocks f = foldBlockedEqFlat mon 0 kBlocks 128 f

||| Universal `256`-wide Ironwood MXU K-accumulation theorem AND exact equivalence
||| to `2 * kBlocks` consecutive `128`-wide sub-tile passes.
public export
mxu256KBlockAccumSound :
  (mon : ReduceMonoid a) -> (kBlocks : Nat) -> (f : Nat -> a) ->
  ( foldBlocked mon 0 kBlocks 256 f = foldRange mon 0 (kBlocks * 256) f
  , foldBlocked mon 0 kBlocks 256 f = foldBlocked mon 0 (kBlocks * 2) 128 f
  )
mxu256KBlockAccumSound mon kBlocks f =
  let eq256 = foldBlockedEqFlat mon 0 kBlocks 256 f
      eq128 = foldBlockedEqFlat mon 0 (kBlocks * 2) 128 f
      eqMul : ((kBlocks * 2) * 128 = kBlocks * 256)
      eqMul = sym (multAssociative kBlocks 2 128)
  in ( eq256
     , trans eq256 (trans (cong (\n => foldRange mon 0 n f) (sym eqMul)) (sym eq128))
     )

-- 5. Static VMEM Double-Buffer + Phase-Overlay Non-Overlap & Capacity Bound

||| Half-open byte span `[base, base + size)` inside explicit on-chip VMEM SRAM.
public export
record VmemSpan where
  constructor MkVmemSpan
  base : Nat
  size : Nat

public export
Eq VmemSpan where
  a == b = a.base == b.base && a.size == b.size

public export
spanEnd : VmemSpan -> Nat
spanEnd s = s.base + s.size

||| Membership of byte address `addr` in half-open span `[base, base + size)`.
public export
record InSpan (addr : Nat) (s : VmemSpan) where
  constructor MkInSpan
  0 geBase : LTE s.base addr
  0 ltEnd  : LTE (S addr) (spanEnd s)

||| Proof witness that two VMEM spans are spatially disjoint (zero byte aliasing).
public export
data Disjoint : VmemSpan -> VmemSpan -> Type where
  DisjointLR : (0 ok : LTE (spanEnd a) b.base) -> Disjoint a b
  DisjointRL : (0 ok : LTE (spanEnd b) a.base) -> Disjoint a b

public export
disjointSym : Disjoint a b -> Disjoint b a
disjointSym (DisjointLR ok) = DisjointRL ok
disjointSym (DisjointRL ok) = DisjointLR ok

||| Fundamental non-overlap theorem: no VMEM byte address can belong to two `Disjoint` spans.
public export
0 disjointNoOverlap : (addr : Nat) -> Disjoint a b -> InSpan addr a -> InSpan addr b -> Void
disjointNoOverlap addr (DisjointLR endLeBase) (MkInSpan _ ltA) (MkInSpan geB _) =
  succNotLTEpred (transitive (transitive ltA endLeBase) geB)
disjointNoOverlap addr (DisjointRL endLeBase) (MkInSpan geA _) (MkInSpan _ ltB) =
  succNotLTEpred (transitive (transitive ltB endLeBase) geA)

||| Splitting a contiguous region `[base, base + s1 + s2)` into two consecutive
||| sub-buffers yields spatially `Disjoint` spans.
public export
splitSpanDisjoint : (base, s1, s2 : Nat) ->
                    Disjoint (MkVmemSpan base s1) (MkVmemSpan (base + s1) s2)
splitSpanDisjoint _ _ _ = DisjointLR reflexive

||| Lifetime classification inside a persistent multi-phase megakernel:
||| - `Resident`: live across all phases (double-buffered DMA stages, FP32 accumulator)
||| - `OnlyPhase p`: scratchpad live exclusively during temporal phase `p`
public export
data PhaseLifetime = Resident | OnlyPhase Nat

public export
Eq PhaseLifetime where
  Resident    == Resident    = True
  OnlyPhase a == OnlyPhase b = a == b
  _           == _           = False

public export
activeAtPhase : Nat -> PhaseLifetime -> Bool
activeAtPhase _ Resident      = True
activeAtPhase t (OnlyPhase p) = t == p

||| Sound coexistence witness for two VMEM allocations: either spatially disjoint
||| OR temporally confined to distinct barrier-separated megakernel phases.
public export
data CoexistSafe : VmemSpan -> PhaseLifetime -> VmemSpan -> PhaseLifetime -> Type where
  SpatialDisjoint  : Disjoint s1 s2 -> CoexistSafe s1 l1 s2 l2
  TemporalDisjoint : (0 neq : p1 = p2 -> Void) ->
                     CoexistSafe s1 (OnlyPhase p1) s2 (OnlyPhase p2)

||| Universal non-aliasing theorem for persistent megakernel VMEM:
||| two `CoexistSafe` allocations can NEVER alias at any execution phase `t` and byte `addr`.
public export
0 coexistSafeNoConflict :
  (t, addr : Nat) ->
  CoexistSafe s1 l1 s2 l2 ->
  activeAtPhase t l1 = True -> activeAtPhase t l2 = True ->
  InSpan addr s1 -> InSpan addr s2 -> Void
coexistSafeNoConflict _ addr (SpatialDisjoint disj) _ _ in1 in2 =
  disjointNoOverlap addr disj in1 in2
coexistSafeNoConflict t _ (TemporalDisjoint neq) act1 act2 _ _ =
  neq (trans (sym (natEqSound t _ act1)) (natEqSound t _ act2))

public export
maxNatList : List Nat -> Nat
maxNatList []        = 0
maxNatList (x :: xs) = maximum x (maxNatList xs)

lteMaxLeft : (a, b : Nat) -> LTE a (maximum a b)
lteMaxLeft Z     _     = LTEZero
lteMaxLeft (S a) Z     = reflexive
lteMaxLeft (S a) (S b) = LTESucc (lteMaxLeft a b)

lteMaxRight : (a, b : Nat) -> LTE b (maximum a b)
lteMaxRight Z     _     = reflexive
lteMaxRight (S _) Z     = LTEZero
lteMaxRight (S a) (S b) = LTESucc (lteMaxRight a b)

elemLteMaxNatList : (x : Nat) -> (xs : List Nat) -> Elem x xs -> LTE x (maxNatList xs)
elemLteMaxNatList x (x :: xs) Here      = lteMaxLeft x (maxNatList xs)
elemLteMaxNatList x (y :: xs) (There e) = transitive (elemLteMaxNatList x xs e) (lteMaxRight y (maxNatList xs))

plusLteMonoR : (c : Nat) -> LTE a b -> LTE (c + a) (c + b)
plusLteMonoR Z     le = le
plusLteMonoR (S c) le = LTESucc (plusLteMonoR c le)

||| Static VMEM arena layout for double-buffered DMA + persistent accumulator +
||| phase-disjoint scratchpad overlay (64 MiB/TensorCore, zero hardware cache fallback).
public export
record DoubleBufOverlayPlan where
  constructor MkDoubleBufOverlayPlan
  stageBytes : Nat
  accumBytes : Nat
  phaseBytes : List Nat
  vmemCap    : Nat

public export
Eq DoubleBufOverlayPlan where
  a == b = a.stageBytes == b.stageBytes
        && a.accumBytes == b.accumBytes
        && a.phaseBytes == b.phaseBytes
        && a.vmemCap    == b.vmemCap

public export
stage0Span : DoubleBufOverlayPlan -> VmemSpan
stage0Span p = MkVmemSpan 0 p.stageBytes

public export
stage1Span : DoubleBufOverlayPlan -> VmemSpan
stage1Span p = MkVmemSpan p.stageBytes p.stageBytes

public export
accumSpan : DoubleBufOverlayPlan -> VmemSpan
accumSpan p = MkVmemSpan (p.stageBytes + p.stageBytes) p.accumBytes

public export
overlayBase : DoubleBufOverlayPlan -> Nat
overlayBase p = (p.stageBytes + p.stageBytes) + p.accumBytes

public export
phaseSpan : DoubleBufOverlayPlan -> Nat -> VmemSpan
phaseSpan p sz = MkVmemSpan (overlayBase p) sz

public export
peakVmemBytes : DoubleBufOverlayPlan -> Nat
peakVmemBytes p = overlayBase p + maxNatList p.phaseBytes

||| Proof-carrying VMEM plan whose peak double-buffer + phase-overlay footprint
||| is statically proven `<= vmemCap` (erased `0` capacity proof).
public export
record VerifiedVmemPlan where
  constructor MkVerifiedVmemPlan
  plan      : DoubleBufOverlayPlan
  0 fitsCap : LTE (peakVmemBytes plan) plan.vmemCap

||| O(1) boundary parser verifying VMEM capacity once and returning a proof-carrying plan.
public export
parseVerifiedVmemPlan : DoubleBufOverlayPlan -> Maybe VerifiedVmemPlan
parseVerifiedVmemPlan p =
  case decideBool (peakVmemBytes p <= p.vmemCap) of
    IsTrue ok => Just (MkVerifiedVmemPlan p (lteBoolSound (peakVmemBytes p) p.vmemCap ok))
    IsFalse _ => Nothing

||| Stage 0 and Stage 1 of the double-buffered DMA ring NEVER alias.
public export
doubleBufStagesDisjoint : (p : DoubleBufOverlayPlan) ->
                          Disjoint (stage0Span p) (stage1Span p)
doubleBufStagesDisjoint _ = DisjointLR reflexive

||| Both DMA stages are spatially disjoint from the persistent MXU accumulator.
public export
stagesDisjointAccum : (p : DoubleBufOverlayPlan) ->
                      (Disjoint (stage0Span p) (accumSpan p),
                       Disjoint (stage1Span p) (accumSpan p))
stagesDisjointAccum p =
  ( DisjointLR (lteAddRight p.stageBytes)
  , DisjointLR reflexive
  )

||| Every phase-overlay scratchpad at `overlayBase` is spatially disjoint from
||| both active DMA stages AND the persistent MXU accumulator.
public export
overlayDisjointResident :
  (p : DoubleBufOverlayPlan) -> (sz : Nat) ->
  (Disjoint (stage0Span p) (phaseSpan p sz),
   Disjoint (stage1Span p) (phaseSpan p sz),
   Disjoint (accumSpan p)  (phaseSpan p sz))
overlayDisjointResident p _ =
  ( DisjointLR (transitive (lteAddRight p.stageBytes) (lteAddRight (p.stageBytes + p.stageBytes)))
  , DisjointLR (lteAddRight (p.stageBytes + p.stageBytes))
  , DisjointLR reflexive
  )

||| Distinct barrier-separated phases safely share `overlayBase` with zero conflict.
public export
distinctPhasesCoexist :
  (p : DoubleBufOverlayPlan) -> (sz1, sz2, ph1, ph2 : Nat) ->
  (0 neq : ph1 = ph2 -> Void) ->
  CoexistSafe (phaseSpan p sz1) (OnlyPhase ph1) (phaseSpan p sz2) (OnlyPhase ph2)
distinctPhasesCoexist _ _ _ _ _ neq = TemporalDisjoint neq

||| Universal VMEM capacity bound theorem: for any `VerifiedVmemPlan`,
||| Stage 0, Stage 1, persistent accumulator, and EVERY overlaid phase scratchpad
||| lie strictly within `[0, vmemCap)`.
public export
0 verifiedPlanAllFitCap :
  (vp : VerifiedVmemPlan) ->
  ( LTE (spanEnd (stage0Span vp.plan)) vp.plan.vmemCap
  , LTE (spanEnd (stage1Span vp.plan)) vp.plan.vmemCap
  , LTE (spanEnd (accumSpan  vp.plan)) vp.plan.vmemCap
  , (sz : Nat) -> Elem sz vp.plan.phaseBytes ->
    LTE (spanEnd (phaseSpan vp.plan sz)) vp.plan.vmemCap
  )
verifiedPlanAllFitCap (MkVerifiedVmemPlan p fits) =
  let baseFits : LTE (overlayBase p) p.vmemCap
      baseFits = transitive (lteAddRight (overlayBase p)) fits
      s1Fits   : LTE (p.stageBytes + p.stageBytes) p.vmemCap
      s1Fits   = transitive (lteAddRight (p.stageBytes + p.stageBytes)) baseFits
      s0Fits   : LTE p.stageBytes p.vmemCap
      s0Fits   = transitive (lteAddRight p.stageBytes) s1Fits
  in ( s0Fits
     , s1Fits
     , baseFits
     , \sz, el =>
         transitive (plusLteMonoR (overlayBase p) (elemLteMaxNatList sz p.phaseBytes el)) fits
     )

||| Universal unit-scaling monotonicity (`usedUnits <= capUnits => usedUnits * unit <= capUnits * unit`).
public export
multMonotoneLeft : {a, b : Nat} -> LTE a b -> (k : Nat) -> LTE (a * k) (b * k)
multMonotoneLeft LTEZero      _ = LTEZero
multMonotoneLeft (LTESucc le) k = plusLteMonoR k (multMonotoneLeft le k)

-- 6. Linear DMA & Cross-Chip 3D-Torus ICI Remote-Semaphore Typestate Soundness

public export
data DmaState = DmaIdle | DmaInFlight | DmaReady

public export
Eq DmaState where
  DmaIdle     == DmaIdle     = True
  DmaInFlight == DmaInFlight = True
  DmaReady    == DmaReady    = True
  _           == _           = False

public export
data SemState = SemUnsignaled | SemSignaled

public export
Eq SemState where
  SemUnsignaled == SemUnsignaled = True
  SemSignaled   == SemSignaled   = True
  _             == _             = False

public export
data DmaDir
  = DirHbmToVmem
  | DirVmemToHbm
  | DirIciSend
  | DirIciRecv
  | DirSparseCorePull

public export
Eq DmaDir where
  DirHbmToVmem      == DirHbmToVmem      = True
  DirVmemToHbm      == DirVmemToHbm      = True
  DirIciSend        == DirIciSend        = True
  DirIciRecv        == DirIciRecv        = True
  DirSparseCorePull == DirSparseCorePull = True
  _                 == _                 = False

||| Linear pair whose components must each be consumed exactly once.
public export
data LinPair : Type -> Type -> Type where
  MkLinPair : (1 fst : a) -> (1 snd : b) -> LinPair a b

||| Linear typestate handle for a VMEM DMA buffer + semaphore pair.
||| Constructor is private so external modules can NEVER forge `DmaReady`,
||| read before `waitDmaH`, overwrite while `DmaInFlight`, or leak an active DMA.
export
data DmaHandle : (bufId : Nat) -> (semId : Nat) -> (st : DmaState) -> Type where
  MkDmaHandle : DmaHandle bufId semId st

||| Linear typestate handle for a cross-chip 3D-torus ICI semaphore.
export
data IciSemHandle : (semId : Nat) -> (srcChip : Nat) -> (dstChip : Nat) -> (st : SemState) -> Type where
  MkIciSemHandle : IciSemHandle semId srcChip dstChip st

export
mkIdleDma : (bufId, semId : Nat) -> DmaHandle bufId semId DmaIdle
mkIdleDma _ _ = MkDmaHandle

export
closeDma : (1 _ : DmaHandle bufId semId DmaIdle) -> ()
closeDma MkDmaHandle = ()

export
enqueueDmaH : DmaDir -> (1 _ : DmaHandle b s DmaIdle) -> DmaHandle b s DmaInFlight
enqueueDmaH _ MkDmaHandle = MkDmaHandle

export
waitDmaH : (1 _ : DmaHandle b s DmaInFlight) -> DmaHandle b s DmaReady
waitDmaH MkDmaHandle = MkDmaHandle

export
readVmemH : (1 _ : DmaHandle b s DmaReady) -> DmaHandle b s DmaReady
readVmemH MkDmaHandle = MkDmaHandle

export
releaseDmaH : (1 _ : DmaHandle b s DmaReady) -> DmaHandle b s DmaIdle
releaseDmaH MkDmaHandle = MkDmaHandle

export
mkIciSem : (semId, srcChip, dstChip : Nat) -> IciSemHandle semId srcChip dstChip SemUnsignaled
mkIciSem _ _ _ = MkIciSemHandle

export
closeIciSem : (1 _ : IciSemHandle s src dst SemUnsignaled) -> ()
closeIciSem MkIciSemHandle = ()

export
signalSemH : (1 _ : IciSemHandle s src dst SemUnsignaled) -> IciSemHandle s src dst SemSignaled
signalSemH MkIciSemHandle = MkIciSemHandle

export
waitSemH : (1 _ : IciSemHandle s src dst SemSignaled) -> IciSemHandle s src dst SemUnsignaled
waitSemH MkIciSemHandle = MkIciSemHandle

||| Cross-chip ICI remote RDMA launch: consumes an idle VMEM handle (send semaphore
||| `sendSem`) AND an unsignaled remote receive semaphore `recvSem`, returning
||| `(DmaInFlight, SemSignaled)`.
export
enqueueRemoteDmaH :
  (1 _ : DmaHandle b sendSem DmaIdle) ->
  (1 _ : IciSemHandle recvSem src dst SemUnsignaled) ->
  LinPair (DmaHandle b sendSem DmaInFlight) (IciSemHandle recvSem src dst SemSignaled)
enqueueRemoteDmaH MkDmaHandle MkIciSemHandle = MkLinPair MkDmaHandle MkIciSemHandle

||| Cross-chip ICI remote RDMA completion barrier: consumes `(DmaInFlight, SemSignaled)`,
||| returning `(DmaReady, SemUnsignaled)` ready for VMEM consumption and next reuse.
export
waitRemoteSemH :
  (1 _ : DmaHandle b sendSem DmaInFlight) ->
  (1 _ : IciSemHandle recvSem src dst SemSignaled) ->
  LinPair (DmaHandle b sendSem DmaReady) (IciSemHandle recvSem src dst SemUnsignaled)
waitRemoteSemH MkDmaHandle MkIciSemHandle = MkLinPair MkDmaHandle MkIciSemHandle

||| Machine-checked linear double-buffer ping-pong step:
||| reads ready buffer `buf0`, releases it, launches next async DMA into `buf0`,
||| and waits on prefetched `buf1` — swapping `(DmaReady, DmaInFlight)` to `(DmaInFlight, DmaReady)`.
export
pingPongLinearStep :
  DmaDir ->
  (1 _ : DmaHandle buf0 sem0 DmaReady) ->
  (1 _ : DmaHandle buf1 sem1 DmaInFlight) ->
  LinPair (DmaHandle buf0 sem0 DmaInFlight) (DmaHandle buf1 sem1 DmaReady)
pingPongLinearStep dir h0 h1 =
  let h0Used     = readVmemH h0
      h0Idle     = releaseDmaH h0Used
      h0InFlight = enqueueDmaH dir h0Idle
      h1Ready    = waitDmaH h1
  in MkLinPair h0InFlight h1Ready

-- Small-step formal DMA / ICI typestate relations & impossibility theorems

public export
data DmaAction = ActEnqueue | ActWait | ActRead | ActRelease

public export
data ValidDmaStep : DmaAction -> DmaState -> DmaState -> Type where
  StepEnqueue : ValidDmaStep ActEnqueue DmaIdle     DmaInFlight
  StepWait    : ValidDmaStep ActWait    DmaInFlight DmaReady
  StepRead    : ValidDmaStep ActRead    DmaReady    DmaReady
  StepRelease : ValidDmaStep ActRelease DmaReady    DmaIdle

public export
data ValidDmaTrace : DmaState -> DmaState -> Type where
  TraceNil  : ValidDmaTrace s s
  TraceCons : ValidDmaStep act s1 s2 -> ValidDmaTrace s2 s3 -> ValidDmaTrace s1 s3

public export
readBeforeWaitImpossible : ValidDmaStep ActRead DmaInFlight s' -> Void
readBeforeWaitImpossible step impossible

public export
readIdleImpossible : ValidDmaStep ActRead DmaIdle s' -> Void
readIdleImpossible step impossible

public export
overwriteInFlightImpossible : ValidDmaStep ActEnqueue DmaInFlight s' -> Void
overwriteInFlightImpossible step impossible

public export
overwriteReadyImpossible : ValidDmaStep ActEnqueue DmaReady s' -> Void
overwriteReadyImpossible step impossible

public export
waitIdleImpossible : ValidDmaStep ActWait DmaIdle s' -> Void
waitIdleImpossible step impossible

public export
doubleWaitImpossible : ValidDmaStep ActWait DmaReady s' -> Void
doubleWaitImpossible step impossible

public export
releaseInFlightImpossible : ValidDmaStep ActRelease DmaInFlight s' -> Void
releaseInFlightImpossible step impossible

||| Full legal DMA lifecycle witness: `Idle -> Enqueue -> InFlight -> Wait -> Ready -> Read -> Ready -> Release -> Idle`.
public export
dmaFullCycleTrace : ValidDmaTrace DmaIdle DmaIdle
dmaFullCycleTrace =
  TraceCons StepEnqueue
    (TraceCons StepWait
      (TraceCons StepRead
        (TraceCons StepRelease TraceNil)))

public export
data SemAction = ActSemSignal | ActSemWait

public export
data ValidSemStep : SemAction -> SemState -> SemState -> Type where
  StepSemSignal : ValidSemStep ActSemSignal SemUnsignaled SemSignaled
  StepSemWait   : ValidSemStep ActSemWait   SemSignaled   SemUnsignaled

public export
waitBeforeSignalImpossible : ValidSemStep ActSemWait SemUnsignaled s' -> Void
waitBeforeSignalImpossible step impossible

public export
doubleSignalImpossible : ValidSemStep ActSemSignal SemSignaled s' -> Void
doubleSignalImpossible step impossible

||| Steady-state double-buffer ping-pong invariant: exactly one stage is `DmaReady`
||| (MXU consumer) while the other is `DmaInFlight` (async DMA producer).
public export
data PingPongSafe : DmaState -> DmaState -> Type where
  PPReadyInFlight : PingPongSafe DmaReady DmaInFlight
  PPInFlightReady : PingPongSafe DmaInFlight DmaReady

public export
pingPongNeverSameState : PingPongSafe s0 s1 -> s0 = s1 -> Void
pingPongNeverSameState PPReadyInFlight Refl impossible
pingPongNeverSameState PPInFlightReady Refl impossible

public export
pingPongSwapSafe : PingPongSafe s0 s1 -> PingPongSafe s1 s0
pingPongSwapSafe PPReadyInFlight = PPInFlightReady
pingPongSwapSafe PPInFlightReady = PPReadyInFlight

-- 7. Asymmetric SparseCore Push vs Pull Completion Typestate Soundness
--    Pull: semaphore completion guarantees destination write is visible (`ScDestReady`).
--    Push: sender semaphore guarantees source read only (`ScSrcFree`, `ScDestPending`);
--          receiver MUST execute explicit `WaitWrite` before reading destination!

public export
data ScStreamKind = ScPull | ScPush

public export
data ScSrcState = ScSrcIdle | ScSrcReading | ScSrcFree

public export
data ScDestState = ScDestEmpty | ScDestPending | ScDestReady

||| Linear handle for a SparseCore `Pull` stream (pulling irregular gather/KV into VMEM).
||| `waitScPullDoneH` directly certifies destination visibility (`ScDestReady`).
export
data ScPullHandle : (streamId : Nat) -> (semId : Nat) -> (dstSt : ScDestState) -> Type where
  MkScPullHandle : ScPullHandle streamId semId dstSt

export
mkScPullHandle : (streamId, semId : Nat) -> ScPullHandle streamId semId ScDestEmpty
mkScPullHandle _ _ = MkScPullHandle

export
enqueueScPullH : (1 _ : ScPullHandle sid sem ScDestEmpty) -> ScPullHandle sid sem ScDestPending
enqueueScPullH MkScPullHandle = MkScPullHandle

export
waitScPullDoneH : (1 _ : ScPullHandle sid sem ScDestPending) -> ScPullHandle sid sem ScDestReady
waitScPullDoneH MkScPullHandle = MkScPullHandle

export
readScPullDestH : (1 _ : ScPullHandle sid sem ScDestReady) -> ScPullHandle sid sem ScDestReady
readScPullDestH MkScPullHandle = MkScPullHandle

export
releaseScPullH : (1 _ : ScPullHandle sid sem ScDestReady) -> ScPullHandle sid sem ScDestEmpty
releaseScPullH MkScPullHandle = MkScPullHandle

export
closeScPullH : (1 _ : ScPullHandle sid sem ScDestEmpty) -> ()
closeScPullH MkScPullHandle = ()

||| Linear handle for a SparseCore `Push` stream (pushing indices/updates out).
||| Tracks BOTH source-buffer liveness (`srcSt`) and destination visibility (`dstSt`)
||| independently so waiting on source completion (`ScSrcFree`) NEVER falsely unlocks
||| destination reads without an explicit receiver `WaitWrite` (`ScDestReady`).
export
data ScPushHandle : (streamId : Nat) -> (srcSemId : Nat) -> (dstSemId : Nat) ->
                    (srcSt : ScSrcState) -> (dstSt : ScDestState) -> Type where
  MkScPushHandle : ScPushHandle streamId srcSemId dstSemId srcSt dstSt

export
mkScPushHandle : (streamId, srcSem, dstSem : Nat) ->
                 ScPushHandle streamId srcSem dstSem ScSrcIdle ScDestEmpty
mkScPushHandle _ _ _ = MkScPushHandle

export
enqueueScPushH :
  (1 _ : ScPushHandle sid sSem dSem ScSrcIdle ScDestEmpty) ->
  ScPushHandle sid sSem dSem ScSrcReading ScDestPending
enqueueScPushH MkScPushHandle = MkScPushHandle

||| Sender-side Push completion: guarantees source read is complete (`ScSrcFree`),
||| leaving destination strictly `ScDestPending` (NOT readable yet!).
export
waitScPushSrcDoneH :
  (1 _ : ScPushHandle sid sSem dSem ScSrcReading ScDestPending) ->
  ScPushHandle sid sSem dSem ScSrcFree ScDestPending
waitScPushSrcDoneH MkScPushHandle = MkScPushHandle

||| Sender may immediately recycle the source buffer once `ScSrcFree`, even while
||| destination write is still `ScDestPending`.
export
reuseScPushSrcH :
  (1 _ : ScPushHandle sid sSem dSem ScSrcFree dstSt) ->
  ScPushHandle sid sSem dSem ScSrcIdle dstSt
reuseScPushSrcH MkScPushHandle = MkScPushHandle

||| Mandatory receiver-side `WaitWrite` barrier promoting Push destination to `ScDestReady`.
export
waitScPushWriteH :
  (1 _ : ScPushHandle sid sSem dSem srcSt ScDestPending) ->
  ScPushHandle sid sSem dSem srcSt ScDestReady
waitScPushWriteH MkScPushHandle = MkScPushHandle

||| Destination read is ONLY representable once `dstSt = ScDestReady`.
export
readScPushDestH :
  (1 _ : ScPushHandle sid sSem dSem srcSt ScDestReady) ->
  ScPushHandle sid sSem dSem srcSt ScDestReady
readScPushDestH MkScPushHandle = MkScPushHandle

export
releaseScPushH :
  (1 _ : ScPushHandle sid sSem dSem ScSrcIdle ScDestReady) ->
  ScPushHandle sid sSem dSem ScSrcIdle ScDestEmpty
releaseScPushH MkScPushHandle = MkScPushHandle

export
closeScPushH : (1 _ : ScPushHandle sid sSem dSem ScSrcIdle ScDestEmpty) -> ()
closeScPushH MkScPushHandle = ()

-- Small-step formal SparseCore Push/Pull asymmetry transition relation & impossibility proofs

public export
data ScAction
  = ActScPullEnqueue
  | ActScPullWait
  | ActScPushEnqueue
  | ActScPushWaitSrc
  | ActScPushWaitWrite
  | ActScReadDest

public export
data ValidScStep : ScStreamKind -> ScAction -> (ScSrcState, ScDestState) -> (ScSrcState, ScDestState) -> Type where
  StepScPullEnqueue   : ValidScStep ScPull ActScPullEnqueue   (ScSrcIdle,    ScDestEmpty)   (ScSrcIdle, ScDestPending)
  StepScPullWait      : ValidScStep ScPull ActScPullWait      (ScSrcIdle,    ScDestPending) (ScSrcIdle, ScDestReady)
  StepScPullRead      : ValidScStep ScPull ActScReadDest      (ScSrcIdle,    ScDestReady)   (ScSrcIdle, ScDestReady)
  StepScPushEnqueue   : ValidScStep ScPush ActScPushEnqueue   (ScSrcIdle,    ScDestEmpty)   (ScSrcReading, ScDestPending)
  StepScPushWaitSrc   : ValidScStep ScPush ActScPushWaitSrc   (ScSrcReading, ScDestPending) (ScSrcFree, ScDestPending)
  StepScPushWaitWrite : ValidScStep ScPush ActScPushWaitWrite (srcSt,        ScDestPending) (srcSt, ScDestReady)
  StepScPushRead      : ValidScStep ScPush ActScReadDest      (srcSt,        ScDestReady)   (srcSt, ScDestReady)

||| Key asymmetry theorem: after a Push sender semaphore completes (`ScSrcFree`),
||| reading the destination buffer WITHOUT an explicit receiver `WaitWrite` is IMPOSSIBLE.
public export
scPushReadAfterSrcWaitImpossible :
  ValidScStep ScPush ActScReadDest (ScSrcFree, ScDestPending) next -> Void
scPushReadAfterSrcWaitImpossible step impossible

||| Reading a Pull destination before `ActScPullWait` completes is IMPOSSIBLE.
public export
scPullReadBeforeWaitImpossible :
  ValidScStep ScPull ActScReadDest (ScSrcIdle, ScDestPending) next -> Void
scPullReadBeforeWaitImpossible step impossible

||| Sender-side `ActScPushWaitSrc` alone NEVER promotes destination to `ScDestReady`.
public export
scPushSrcWaitNeverMakesDestReady :
  ValidScStep ScPush ActScPushWaitSrc st (src', ScDestReady) -> Void
scPushSrcWaitNeverMakesDestReady step impossible

||| Contrast with Pull: `ActScPullWait` directly certifies destination visibility (`ScDestReady`).
public export
scPullWaitGuaranteesDestVisible :
  ValidScStep ScPull ActScPullWait (ScSrcIdle, ScDestPending) (ScSrcIdle, ScDestReady)
scPullWaitGuaranteesDestVisible = StepScPullWait

||| Explicit `ActScPushWaitWrite` on a Push stream transitions destination to `ScDestReady`.
public export
scPushWaitWriteEnablesDestRead :
  ValidScStep ScPush ActScPushWaitWrite (ScSrcFree, ScDestPending) (ScSrcFree, ScDestReady)
scPushWaitWriteEnablesDestRead = StepScPushWaitWrite
