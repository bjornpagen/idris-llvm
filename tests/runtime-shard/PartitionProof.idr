-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Machine-checked `%default total` proof of the overflow-safe half-open range
||| partition formula used by `runtime/Shard/Shard.cc` (`partitionRange`):
|||
|||   q     = total / count
|||   r     = total % count
|||   begin = id * q + (if id < r then id else r)
|||   end   = begin + q + (if id < r then 1 else 0)
|||
||| For every `total : Nat`, every nonzero shard count `S c` (`count = S c > 0`),
||| and every shard `id < S c`, this module proves with zero `believe_me` and
||| zero `assert_total`:
|||   1. `begin <= end <= total`
|||   2. Adjacent contiguity `end(id) = begin(S id)` and pairwise disjointness
|||      `i < j -> end(i) <= begin(j)` (zero overlapping writes)
|||   3. Exact full coverage: `begin(0) = 0` and `end(c) = total` (zero gaps)
|||   4. Empty tail shards: `total <= id < S c -> begin(id) = total = end(id)`
module PartitionProof

import Data.Nat

%default total

--------------------------------------------------------------------------------
-- 1. Total Euclidean division witness (`total = quot * S c + rem`, `rem < S c`)
--------------------------------------------------------------------------------

public export
record EuclidDivMod (totalItems : Nat) (c : Nat) where
  constructor MkEuclidDivMod
  quot : Nat
  rem  : Nat
  0 eq : totalItems = quot * S c + rem
  0 remBound : LT rem (S c)

lteAndNotLtEq : (a, b : Nat) -> LTE a b -> Not (LT a b) -> a = b
lteAndNotLtEq Z     Z     LTEZero     _     = Refl
lteAndNotLtEq Z     (S _) LTEZero     notLt = void (notLt (LTESucc LTEZero))
lteAndNotLtEq (S a) (S b) (LTESucc x) notLt =
  cong S (lteAndNotLtEq a b x (\lt => notLt (LTESucc lt)))

public export
euclidDivMod : (totalItems, c : Nat) -> EuclidDivMod totalItems c
euclidDivMod Z c = MkEuclidDivMod Z Z Refl (LTESucc LTEZero)
euclidDivMod (S n) c =
  let MkEuclidDivMod q r eq rb = euclidDivMod n c in
  case isLT (S r) (S c) of
    Yes lt =>
      MkEuclidDivMod q (S r)
        (rewrite eq in plusSuccRightSucc (q * S c) r)
        lt
    No notLt =>
      let 0 srEq : Equal (S r) (S c)
          srEq = lteAndNotLtEq (S r) (S c) rb notLt
          0 step : Equal (S n) (S q * S c + Z)
          step =
            rewrite eq in
            rewrite plusSuccRightSucc (q * S c) r in
            rewrite srEq in
            rewrite plusCommutative (q * S c) (S c) in
            sym (plusZeroRightNeutral (S c + q * S c))
      in MkEuclidDivMod (S q) Z step (LTESucc LTEZero)

multLteMonotoneLeft : (a, b, d : Nat) -> LTE a b -> LTE (a * d) (b * d)
multLteMonotoneLeft Z     _     _ LTEZero     = LTEZero
multLteMonotoneLeft (S a) (S b) d (LTESucc p) =
  plusLteMonotoneLeft d (a * d) (b * d) (multLteMonotoneLeft a b d p)

multGeStep : (q1, q2, d : Nat) -> LT q1 q2 -> LTE (q1 * d + d) (q2 * d)
multGeStep q1 q2 d lt =
  let step : LTE (S q1 * d) (q2 * d)
      step = multLteMonotoneLeft (S q1) q2 d lt
  in rewrite plusCommutative (q1 * d) d in step

ltIrrefl : {x : Nat} -> LT x x -> Void
ltIrrefl {x = Z}     p           = absurd p
ltIrrefl {x = S _}   (LTESucc p) = ltIrrefl p

ltImpossibleFromEq : (q1, q2, r1, r2, c : Nat)
                  -> q1 * S c + r1 = q2 * S c + r2
                  -> LT r1 (S c)
                  -> LT q1 q2
                  -> Void
ltImpossibleFromEq q1 q2 r1 r2 c eq r1Lt q1Lt =
  let h1Raw : LTE (q1 * S c + S r1) (q1 * S c + S c)
      h1Raw = plusLteMonotoneLeft (q1 * S c) (S r1) (S c) r1Lt
      h1 : LT (q1 * S c + r1) (q1 * S c + S c)
      h1 = rewrite plusSuccRightSucc (q1 * S c) r1 in h1Raw
      h2 : LTE (q1 * S c + S c) (q2 * S c)
      h2 = multGeStep q1 q2 (S c) q1Lt
      h3 : LTE (q2 * S c) (q2 * S c + r2)
      h3 = lteAddRight (q2 * S c)
      strict : LT (q1 * S c + r1) (q2 * S c + r2)
      strict = transitive h1 (transitive h2 h3)
      contra : LT (q2 * S c + r2) (q2 * S c + r2)
      contra = replace {p = \x => LT x (q2 * S c + r2)} eq strict
  in ltIrrefl contra

||| Uniqueness of Euclidean division: any `(q, r)` with `total = q * S c + r`
||| and `r < S c` equals `(euclidDivMod total c).quot` and `.rem`.
export
euclidDivModUnique : (q1, r1, q2, r2, c : Nat)
                  -> q1 * S c + r1 = q2 * S c + r2
                  -> LT r1 (S c)
                  -> LT r2 (S c)
                  -> (q1 = q2, r1 = r2)
euclidDivModUnique q1 r1 q2 r2 c eq r1Lt r2Lt =
  case isLT q1 q2 of
    Yes q1Lt => void (ltImpossibleFromEq q1 q2 r1 r2 c eq r1Lt q1Lt)
    No notQ1Lt =>
      case isLT q2 q1 of
        Yes q2Lt => void (ltImpossibleFromEq q2 q1 r2 r1 c (sym eq) r2Lt q2Lt)
        No notQ2Lt =>
          let qEq : Equal q1 q2
              qEq = lteAndNotLtEq q1 q2 (notLTImpliesGTE notQ2Lt) notQ1Lt
              rEq : Equal r1 r2
              rEq = plusLeftCancel (q2 * S c) r1 r2
                      (replace {p = \q => q * S c + r1 = q2 * S c + r2} qEq eq)
          in (qEq, rEq)

--------------------------------------------------------------------------------
-- 2. Exact C partition formula & boolean `<` reflection lemmas
--------------------------------------------------------------------------------

public export
sliceBegin : (q, r, idx : Nat) -> Nat
sliceBegin q r idx = idx * q + (if idx < r then idx else r)

public export
sliceEnd : (q, r, idx : Nat) -> Nat
sliceEnd q r idx = sliceBegin q r idx + q + (if idx < r then 1 else 0)

||| Overflow-safe half-open partition `[begin, end)` for shard `idx` of `S c`
||| shards over `totalItems` elements (exact match to `Shard.cc`).
public export
partitionRange : (totalItems, c, idx : Nat) -> (Nat, Nat)
partitionRange totalItems c idx =
  let dm = euclidDivMod totalItems c in
  (sliceBegin dm.quot dm.rem idx, sliceEnd dm.quot dm.rem idx)

ltBoolTrue : (a, b : Nat) -> LT a b -> (a < b) = True
ltBoolTrue Z     (S _) _           = Refl
ltBoolTrue (S a) (S b) (LTESucc p) = ltBoolTrue a b p

ltBoolFalse : (a, b : Nat) -> LTE b a -> (a < b) = False
ltBoolFalse Z     Z     _           = Refl
ltBoolFalse (S _) Z     _           = Refl
ltBoolFalse (S a) (S b) (LTESucc p) = ltBoolFalse a b p

--------------------------------------------------------------------------------
-- 3. Core partition theorems
--------------------------------------------------------------------------------

||| Exact start coverage: shard 0 always starts at index 0.
export
partitionBeginZero : (totalItems, c : Nat) -> fst (partitionRange totalItems c Z) = Z
partitionBeginZero totalItems c with (euclidDivMod totalItems c)
  _ | MkEuclidDivMod _ Z     _ _ = Refl
  _ | MkEuclidDivMod _ (S _) _ _ = Refl

sliceContiguous : (q, r, idx : Nat) -> sliceEnd q r idx = sliceBegin q r (S idx)
sliceContiguous q r idx =
  case isLT idx r of
    Yes idxLt =>
      let 0 b1 : Equal (idx < r) True
          b1 = ltBoolTrue idx r idxLt
      in case isLT (S idx) r of
        Yes sIdxLt =>
          let 0 b2 : Equal (S idx < r) True
              b2 = ltBoolTrue (S idx) r sIdxLt
          in rewrite b1 in
             rewrite b2 in
             rewrite sym (plusAssociative (idx * q) idx q) in
             rewrite plusCommutative idx q in
             rewrite plusAssociative (idx * q) q idx in
             rewrite plusCommutative (idx * q) q in
             rewrite sym (plusAssociative (q + idx * q) idx 1) in
             rewrite plusCommutative idx 1 in
             Refl
        No notSIdxLt =>
          let 0 b2 : Equal (S idx < r) False
              b2 = ltBoolFalse (S idx) r (notLTImpliesGTE notSIdxLt)
              0 sIdxEq : Equal (S idx) r
              sIdxEq = lteAndNotLtEq (S idx) r idxLt notSIdxLt
          in rewrite b1 in
             rewrite b2 in
             rewrite sym sIdxEq in
             rewrite sym (plusAssociative (idx * q) idx q) in
             rewrite plusCommutative idx q in
             rewrite plusAssociative (idx * q) q idx in
             rewrite plusCommutative (idx * q) q in
             rewrite sym (plusAssociative (q + idx * q) idx 1) in
             rewrite plusCommutative idx 1 in
             Refl
    No notIdxLt =>
      let 0 rLeIdx : LTE r idx
          rLeIdx = notLTImpliesGTE notIdxLt
          0 b1 : Equal (idx < r) False
          b1 = ltBoolFalse idx r rLeIdx
          0 b2 : Equal (S idx < r) False
          b2 = ltBoolFalse (S idx) r (lteSuccRight rLeIdx)
      in rewrite b1 in
         rewrite b2 in
         rewrite plusZeroRightNeutral ((idx * q + r) + q) in
         rewrite sym (plusAssociative (idx * q) r q) in
         rewrite plusCommutative r q in
         rewrite plusAssociative (idx * q) q r in
         rewrite plusCommutative (idx * q) q in
         Refl

||| Adjacent contiguity: shard `idx` ends at the exact index where shard `S idx` begins.
export
partitionContiguous : (totalItems, c, idx : Nat)
                   -> snd (partitionRange totalItems c idx) = fst (partitionRange totalItems c (S idx))
partitionContiguous totalItems c idx with (euclidDivMod totalItems c)
  _ | MkEuclidDivMod q r _ _ = sliceContiguous q r idx

||| Exact end coverage: the last shard (`count - 1 = c`) ends at `totalItems`.
export
partitionEndLast : (totalItems, c : Nat) -> snd (partitionRange totalItems c c) = totalItems
partitionEndLast totalItems c with (euclidDivMod totalItems c)
  _ | MkEuclidDivMod q r eq rb =
    let 0 step : Equal (sliceEnd q r c) (sliceBegin q r (S c))
        step = sliceContiguous q r c
        0 rLeSc : LTE r (S c)
        rLeSc = lteSuccLeft rb
        0 b : Equal (S c < r) False
        b = ltBoolFalse (S c) r rLeSc
    in rewrite step in
       rewrite b in
       rewrite multCommutative (S c) q in
       sym eq

sliceBeginLEEnd : (q, r, idx : Nat) -> LTE (sliceBegin q r idx) (sliceEnd q r idx)
sliceBeginLEEnd q r idx =
  let p : LTE (sliceBegin q r idx) (sliceBegin q r idx + (q + (if idx < r then 1 else 0)))
      p = lteAddRight (sliceBegin q r idx)
  in replace {p = LTE (sliceBegin q r idx)}
       (plusAssociative (sliceBegin q r idx) q (if idx < r then 1 else 0))
       p

||| Every shard's half-open slice satisfies `begin <= end`.
export
partitionBeginLEEnd : (totalItems, c, idx : Nat)
                   -> LTE (fst (partitionRange totalItems c idx))
                          (snd (partitionRange totalItems c idx))
partitionBeginLEEnd totalItems c idx with (euclidDivMod totalItems c)
  _ | MkEuclidDivMod q r _ _ = sliceBeginLEEnd q r idx

sliceBeginStep : (q, r, k : Nat) -> LTE (sliceBegin q r k) (sliceBegin q r (S k))
sliceBeginStep q r k =
  replace {p = LTE (sliceBegin q r k)} (sliceContiguous q r k) (sliceBeginLEEnd q r k)

lteSub : (a, b : Nat) -> LTE a b -> (d : Nat ** b = a + d)
lteSub Z     b     LTEZero     = (b ** Refl)
lteSub (S a) (S b) (LTESucc x) =
  let (d ** eq) = lteSub a b x in
  (d ** cong S eq)

sliceBeginMono : (q, r, i, j : Nat) -> LTE i j -> LTE (sliceBegin q r i) (sliceBegin q r j)
sliceBeginMono q r i j p =
  let (d ** eq) = lteSub i j p in
  rewrite eq in go d
  where
    go : (d : Nat) -> LTE (sliceBegin q r i) (sliceBegin q r (i + d))
    go Z =
      rewrite plusZeroRightNeutral i in
      reflexive
    go (S d) =
      rewrite sym (plusSuccRightSucc i d) in
      transitive (go d) (sliceBeginStep q r (i + d))

||| Pairwise disjointness: if `i < j`, then `end(i) <= begin(j)`.
export
partitionDisjoint : (totalItems, c, i, j : Nat)
                 -> LT i j
                 -> LTE (snd (partitionRange totalItems c i))
                        (fst (partitionRange totalItems c j))
partitionDisjoint totalItems c i j lt with (euclidDivMod totalItems c)
  _ | MkEuclidDivMod q r _ _ =
    rewrite sliceContiguous q r i in
    sliceBeginMono q r (S i) j lt

||| Upper bound: for every shard `idx < S c`, `end(idx) <= totalItems`.
export
partitionEndLETotal : (totalItems, c, idx : Nat)
                   -> LT idx (S c)
                   -> LTE (snd (partitionRange totalItems c idx)) totalItems
partitionEndLETotal totalItems c idx lt with (euclidDivMod totalItems c)
  _ | MkEuclidDivMod q r eq rb =
    let 0 rLeSc : LTE r (S c)
        rLeSc = lteSuccLeft rb
        0 b : Equal (S c < r) False
        b = ltBoolFalse (S c) r rLeSc
        0 endLast : Equal (sliceBegin q r (S c)) totalItems
        endLast =
          rewrite b in
          rewrite multCommutative (S c) q in
          sym eq
    in rewrite sliceContiguous q r idx in
       rewrite sym endLast in
       sliceBeginMono q r (S idx) (S c) lt

||| Empty tail shards: whenever `totalItems <= idx < S c`, shard `idx`
||| receives the empty half-open range `[totalItems, totalItems)`.
export
0 partitionEmptyPastTotal : (totalItems, c, idx : Nat)
                         -> LTE totalItems idx
                         -> LT idx (S c)
                         -> (fst (partitionRange totalItems c idx) = totalItems,
                             snd (partitionRange totalItems c idx) = totalItems)
partitionEmptyPastTotal totalItems c idx le lt with (euclidDivMod totalItems c)
  _ | MkEuclidDivMod q r eq rb =
    let totLtSc : LT totalItems (S c)
        totLtSc = transitive (LTESucc le) lt
        uniq : (q = Z, r = totalItems)
        uniq = euclidDivModUnique q r Z totalItems c (sym eq) rb totLtSc
        qZero : Equal q Z
        qZero = fst uniq
        rTot : Equal r totalItems
        rTot = snd uniq
        bFalse : Equal (idx < totalItems) False
        bFalse = ltBoolFalse idx totalItems le
        beginEq : Equal (sliceBegin q r idx) totalItems
        beginEq =
          rewrite qZero in
          rewrite rTot in
          rewrite multZeroRightZero idx in
          rewrite bFalse in
          Refl
        endEq : Equal (sliceEnd q r idx) totalItems
        endEq =
          rewrite beginEq in
          rewrite qZero in
          rewrite rTot in
          rewrite bFalse in
          rewrite plusZeroRightNeutral totalItems in
          plusZeroRightNeutral totalItems
    in (beginEq, endEq)

--------------------------------------------------------------------------------
-- 4. Bundled master soundness theorem + concrete edge-case witnesses
--------------------------------------------------------------------------------

public export
record PartitionSoundness (totalItems, c, idx : Nat) where
  constructor MkPartitionSoundness
  0 beginLEEnd   : LTE (fst (partitionRange totalItems c idx))
                       (snd (partitionRange totalItems c idx))
  0 endLETotal   : LTE (snd (partitionRange totalItems c idx)) totalItems
  0 contiguous   : snd (partitionRange totalItems c idx) =
                   fst (partitionRange totalItems c (S idx))
  0 startsAtZero : fst (partitionRange totalItems c Z) = Z
  0 endsAtTotal  : snd (partitionRange totalItems c c) = totalItems

export
partitionSound : (totalItems, c, idx : Nat) -> LT idx (S c) -> PartitionSoundness totalItems c idx
partitionSound totalItems c idx lt =
  MkPartitionSoundness
    (partitionBeginLEEnd totalItems c idx)
    (partitionEndLETotal totalItems c idx lt)
    (partitionContiguous totalItems c idx)
    (partitionBeginZero totalItems c)
    (partitionEndLast totalItems c)

-- Concrete compile-time witnesses for zero items, odd tails, and empty shards:
0 witnessZero : partitionRange 0 3 0 = (0, 0)
witnessZero = Refl

0 witnessOddTail : (partitionRange 7 3 0, partitionRange 7 3 1, partitionRange 7 3 2, partitionRange 7 3 3)
                 = ((0, 2), (2, 4), (4, 6), (6, 7))
witnessOddTail = Refl

0 witnessEmptyTail : (partitionRange 3 7 0, partitionRange 3 7 2, partitionRange 3 7 3, partitionRange 3 7 7)
                   = ((0, 1), (2, 3), (3, 3), (3, 3))
witnessEmptyTail = Refl

0 witness129x8 : (partitionRange 129 7 0, partitionRange 129 7 1, partitionRange 129 7 7)
               = ((0, 17), (17, 33), (113, 129))
witness129x8 = Refl
