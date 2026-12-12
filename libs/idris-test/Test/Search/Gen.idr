-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Choice-stream generator monad (`Gen a`) with dependent combinators
||| (`genFin`, `genVect`, constructive `genSorted`, `genOneOf`, `genFreq`) and
||| exact small-scope enumeration over the exact same choice stream.
module Test.Search.Gen

import Array
import Data.Bits
import Data.DPair
import Data.Fin
import Data.Fin.Properties
import Data.List
import Data.Nat
import Data.Nat.Order.Properties
import Data.So
import Data.Vect
import Test.Search.Finite
import Test.Search.Tape

%default total

------------------------------------------------------------------------------
-- Core Choice-Stream Generator Monad
------------------------------------------------------------------------------

||| A generator reading bounded decisions from a `Chooser` and recording them
||| into a `TapeBuilder`. Every execution mode (random search, replay, mutation,
||| shrinking, exact enumeration) drives the exact same `Gen a`.
public export
record Gen (a : Type) where
  constructor MkGen
  runGen : Chooser -> TapeBuilder -> (a, Chooser, TapeBuilder)

public export
Functor Gen where
  map f (MkGen g) = MkGen (\ch, tb =>
    let (x, ch1, tb1) = g ch tb
    in (f x, ch1, tb1))

public export
Applicative Gen where
  pure x = MkGen (\ch, tb => (x, ch, tb))
  (MkGen gf) <*> (MkGen gx) = MkGen (\ch, tb =>
    let (f, ch1, tb1) = gf ch tb
        (x, ch2, tb2) = gx ch1 tb1
    in (f x, ch2, tb2))

public export
Monad Gen where
  (MkGen gx) >>= k = MkGen (\ch, tb =>
    let (x, ch1, tb1) = gx ch tb
    in (k x).runGen ch1 tb1)

------------------------------------------------------------------------------
-- Primitive Choice Operations
------------------------------------------------------------------------------

||| Uniform draw from a validated inclusive `Range`.
public export
pickRange : Range -> Gen Bits64
pickRange r = MkGen (\ch, tb => builderDecide ch tb r Uniform)

||| End-leaning draw from a validated inclusive `Range` (leans toward `lo`,
||| `hi`, and nearby powers of two on ranges wider than 256).
public export
chooseRange : Range -> Gen Bits64
chooseRange r = MkGen (\ch, tb => builderDecide ch tb r Leaning)

||| Draw any 64-bit unsigned word (end-leaning in random search).
public export
pickBits64 : Gen Bits64
pickBits64 = chooseRange (mkRange 0 0xFFFFFFFFFFFFFFFF)

||| Draw a signed 64-bit `Int` in `[lo, hi]`, carrying an erased `lo <= hi` proof.
||| Maps `[lo, hi]` onto unsigned `[0, hi - lo]` so even full-range negative
||| bounds never overflow.
public export
pickIntRange : (lo, hi : Int) -> {auto 0 ok : So (lo <= hi)} -> Gen Int
pickIntRange lo hi =
  let loU : Bits64 = cast lo
      hiU : Bits64 = cast hi
      span : Bits64 = hiU - loU
  in map (\off => cast {to = Int} (loU + off)) (chooseRange (rangeZeroTo span))

0 natPlusZeroRight : (n : Nat) -> n + 0 = n
natPlusZeroRight n = plusZeroRightNeutral n

0 boundFromSpan : (lo, hi, d : Nat) -> LTE lo hi -> LTE d (minus hi lo) -> LTE (lo + d) hi
boundFromSpan lo hi d loHi dBound =
  replace {p = LTE (lo + d)} (trans (plusCommutative lo (minus hi lo)) (plusMinusLte lo hi loHi))
          (plusLteMonotoneLeft lo d (minus hi lo) dBound)

public export
record BoundedNat (lo, hi : Nat) where
  constructor MkBoundedNat
  val : Nat
  0 loOk : LTE lo val
  0 hiOk : LTE val hi

clampNat : (n, hi : Nat) -> Subset Nat (\x => LTE x hi)
clampNat n hi = case isLTE n hi of
  Yes prf => Element n prf
  No _    => Element hi reflexive

||| Draw a `Nat` in `[lo, hi]` paired with erased proofs `LTE lo x` and `LTE x hi`.
public export
pickNatBound : (lo, hi : Nat) -> {auto 0 ok : LTE lo hi} -> Gen (BoundedNat lo hi)
pickNatBound lo hi @{ok} = do
  raw <- chooseRange (rangeZeroTo (cast (minus hi lo)))
  let Element d dLeSpan = clampNat (cast {to = Nat} raw) (minus hi lo)
  pure (MkBoundedNat (lo + d) (lteAddRight lo) (boundFromSpan lo hi d ok dLeSpan))

||| Draw a `Nat` in `[lo, hi]`, statically rejecting `lo > hi`.
public export
pickNatRange : (lo, hi : Nat) -> {auto 0 ok : LTE lo hi} -> Gen Nat
pickNatRange lo hi @{ok} = map val (pickNatBound lo hi @{ok})

||| Uniform draw of `Fin n`, statically rejecting `n = 0`.
public export
genFin : (n : Nat) -> {auto 0 nz : NonZero n} -> Gen (Fin n)
genFin Z     @{nz} = void (uninhabited nz)
genFin (S Z)       = pure FZ
genFin (S k)       = do
  raw <- pickRange (rangeZeroTo (cast k))
  let idx = cast {to = Nat} raw
  pure (fromMaybe FZ (checkIndex (S k) idx))

||| Alias for `genFin`.
public export
pickFin : (n : Nat) -> {auto 0 nz : NonZero n} -> Gen (Fin n)
pickFin = genFin

||| Uniform draw of a `Bool` (`False` is simplest for shrinking).
public export
genBool : Gen Bool
genBool = map (== 1) (pickRange (mkRange 0 1))

||| Uniform draw from any non-empty `Finite` vocabulary.
public export
genFinite : Finite a => {auto 0 nz : NonZero (count {a})} -> Gen a
genFinite {a} @{_} @{nz} = map (fromFin {a}) (genFin (count {a}) @{nz})

||| Open a labeled structural span on the tape.
public export
openSpan : SpanLabel -> Gen ()
openSpan lbl = MkGen (\ch, tb => ((), ch, builderOpenSpan tb lbl))

||| Close the innermost open structural span on the tape.
public export
closeSpan : Gen ()
closeSpan = MkGen (\ch, tb => ((), ch, builderCloseSpan tb))

||| Run `g` inside a balanced structural span `lbl`.
public export
withSpan : SpanLabel -> Gen a -> Gen a
withSpan lbl g = do
  openSpan lbl
  x <- g
  closeSpan
  pure x

vectLen : {0 m : Nat} -> Vect m a -> Subset Nat (\k => k = m)
vectLen []        = Element Z Refl
vectLen (_ :: xs) = let Element k eq = vectLen xs in Element (S k) (cong S eq)

||| Weighted choice among `S n` arms, statically proving the total weight is
||| nonzero. Records one choice value per arm (`0..n`), so enumeration visits
||| each arm once and shrinking moves toward arm `0`.
public export
weigh : {0 n : Nat} -> (ws : Vect (S n) Nat) -> {auto 0 nz : NonZero (sumWeights ws)} -> Gen (Fin (S n))
weigh [_] = pure FZ
weigh (w1 :: w2 :: rest) @{nz} =
  let Element k eq = vectLen rest
  in MkGen (\ch, tb =>
       let (raw, ch1, tb1) = builderDecide ch tb (rangeZeroTo (cast (S k))) (Weighted (w1 :: w2 :: rest) nz)
           idx = case checkIndex (S (S k)) (cast {to = Nat} raw) of
                   Just fi => replace {p = Fin} (cong (S . S) eq) fi
                   Nothing => FZ
       in (idx, ch1, tb1))

||| Record an SUT-chosen value on the tape and check whether a replay matched it.
public export
observe : Bits64 -> Gen Observed
observe v = MkGen (\ch, tb => builderObserve ch tb v)

------------------------------------------------------------------------------
-- Dependent Combinators
------------------------------------------------------------------------------

||| Generate a fixed-length `Vect n a`, each element wrapped in `ElementSpan`.
public export
genVect : (n : Nat) -> Gen a -> Gen (Vect n a)
genVect n elem = withSpan (CustomSpan "vect") (go n)
  where
    go : (k : Nat) -> Gen (Vect k a)
    go Z     = pure []
    go (S k) = do
      x <- withSpan ElementSpan elem
      xs <- go k
      pure (x :: xs)

||| Generate a variable-length `List a` with length in `[lo, hi]`, wrapped in
||| `ArraySpan` with each element in `ElementSpan` so shrinking deletes items
||| while decrementing the enclosing count decision and sorts items.
public export
genListRange : (lo, hi : Nat) -> {auto 0 ok : LTE lo hi} -> Gen a -> Gen (List a)
genListRange lo hi @{ok} elem = withSpan ArraySpan $ do
  len <- pickNatRange lo hi @{ok}
  go len
  where
    go : Nat -> Gen (List a)
    go Z     = pure []
    go (S k) = do
      x <- withSpan ElementSpan elem
      xs <- go k
      pure (x :: xs)

||| Witness that a `Vect n Nat` is non-decreasing. Erased `LTE` proofs cost
||| zero bytes and zero checks at runtime.
public export
data Sorted : Vect n Nat -> Type where
  SNil  : Sorted []
  SOne  : Sorted [x]
  SCons : (0 ok : LTE x y) -> Sorted (y :: ys) -> Sorted (x :: y :: ys)

record SortedFrom (n, lo : Nat) where
  constructor MkSortedFrom
  xs : Vect (S n) Nat
  sorted : Sorted xs
  0 headGe : LTE lo (head xs)

genSortedFrom : (n : Nat) -> (lo, hi : Nat) -> (0 ok : LTE lo hi) -> Gen (SortedFrom n lo)
genSortedFrom Z lo hi ok = do
  MkBoundedNat x loLeX _ <- withSpan ElementSpan (pickNatBound lo hi @{ok})
  pure (MkSortedFrom [x] SOne loLeX)
genSortedFrom (S k) lo hi ok = do
  MkBoundedNat x loLeX xLeHi <- withSpan ElementSpan (pickNatBound lo hi @{ok})
  MkSortedFrom (y :: ys) sRest xLeY <- genSortedFrom k x hi xLeHi
  pure (MkSortedFrom (x :: y :: ys) (SCons xLeY sRest) loLeX)

||| Constructively generate a sorted vector of length `n` in `[lo, hi]` paired
||| with its `Sorted` proof — never filters, succeeds on every single draw.
public export
genSorted : (n : Nat) -> (lo, hi : Nat) -> {auto 0 ok : LTE lo hi}
         -> Gen (xs : Vect n Nat ** Sorted xs)
genSorted Z     _  _  = pure ([] ** SNil)
genSorted (S k) lo hi @{ok} = withSpan (CustomSpan "sorted") $ do
  MkSortedFrom xs s _ <- genSortedFrom k lo hi ok
  pure (xs ** s)

||| Uniformly choose among a non-empty vector of generators.
public export
genOneOf : {0 n : Nat} -> Vect (S n) (Gen a) -> Gen a
genOneOf gs = withSpan ChoiceSpan $ do
  let Element len eq = vectLen gs
  case len of
    Z => void (uninhabited eq)
    S k => do
      i <- genFin (S k)
      index (replace {p = Fin} eq i) gs

||| Choose among weighted generators, statically proving total weight > 0.
public export
genFreq : {0 n : Nat}
       -> (ws : Vect (S n) (Nat, Gen a))
       -> {auto 0 nz : NonZero (sumWeights (map Builtin.fst ws))}
       -> Gen a
genFreq ws @{nz} = withSpan ChoiceSpan $ do
  i <- weigh (map Builtin.fst ws) @{nz}
  Builtin.snd (index i ws)

deleteAtFin : {0 n : Nat} -> Fin (S n) -> Vect (S n) a -> (a, Vect n a)
deleteAtFin FZ     (x :: xs)      = (x, xs)
deleteAtFin (FS i) (x :: y :: xs) = let (picked, rest) = deleteAtFin i (y :: xs) in (picked, x :: rest)

||| Generate a uniformly random permutation of `Vect n a` (Fisher-Yates over
||| choice stream; simplest choice keeps the original order).
public export
genShuffle : {0 n : Nat} -> Vect n a -> Gen (Vect n a)
genShuffle [] = pure []
genShuffle xs@(_ :: _) = withSpan (CustomSpan "shuffle") $ do
  let Element len eq = vectLen xs
  case len of
    Z => void (uninhabited eq)
    S k => do
      i <- genFin (S k)
      let (picked, rest) = deleteAtFin (replace {p = Fin} eq i) xs
      tailPerm <- genShuffle rest
      pure (picked :: tailPerm)

------------------------------------------------------------------------------
-- Execution, Replay, Sampling, and Small-Scope Enumeration
------------------------------------------------------------------------------

||| Run a generator against a `Chooser`, returning its value and frozen `Tape`.
public export
generate : Gen a -> Chooser -> (a, Tape)
generate (MkGen g) ch =
  let (val, _, tb) = g ch emptyBuilder
  in (val, freezeBuilder tb)

||| Run a generator from a deterministic `Words` state.
public export
generateWith : Gen a -> Words -> (a, Tape)
generateWith g w = generate g (RandomChooser w)

||| Replay a generator from a raw list of `Bits64` decisions.
public export
replayGen : Gen a -> List Bits64 -> (a, Tape)
replayGen g xs = generate g (forcedList xs)

||| Replay a generator from a compact base-36 `ReplayToken`.
public export
replayToken : Gen a -> ReplayToken -> Maybe (a, Tape)
replayToken g tok = map (replayGen g) (decodeToken tok)

||| Draw `count` independent values from a typed stream `Seed`.
public export
sample : Gen a -> Seed k -> Nat -> List a
sample g seed count = go 0 count [<]
  where
    go : Nat -> Nat -> SnocList a -> List a
    go _ Z acc = acc <>> []
    go idx (S left) acc =
      let (v, _) = generateWith g (caseSeed seed idx)
      in go (S idx) left (acc :< v)

nextBranchWithin : (maxChoices : Nat) -> Tape -> Maybe (List Bits64)
nextBranchWithin maxChoices t =
  let limit = min maxChoices t.len
  in go limit
  where
    go : Nat -> Maybe (List Bits64)
    go Z = Nothing
    go (S k) = case checkIndex t.len k of
      Nothing => go k
      Just fk =>
        let d = index1 t.decisions fk
        in if d.val < d.range.hi
             then
               let pref = take k (tapeValuesList t)
               in Just (pref ++ [d.val + 1])
             else go k

||| Exact small-scope enumeration over the choice stream: yields every distinct
||| execution branch in smallest-first order up to `maxChoices` decision depth
||| and `maxCases` total cases.
public export
enumerate : (maxChoices : Nat) -> (maxCases : Nat) -> Gen a -> List (a, Tape)
enumerate maxChoices maxCases g = go maxCases [] [<]
  where
    go : Nat -> List Bits64 -> SnocList (a, Tape) -> List (a, Tape)
    go Z _ acc = acc <>> []
    go (S left) branch acc =
      let res@(val, tape) = generate g (prefixList branch SimplestChooser)
          acc1 = acc :< res
      in case nextBranchWithin maxChoices tape of
           Nothing    => acc1 <>> []
           Just nextB => go left nextB acc1
