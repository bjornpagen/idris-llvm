-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Choice-stream generator monad (`Gen a`) with dependent combinators and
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

public export
record Gen (a : Type) where
  constructor MkGen
  runGen : Chooser -> TapeBuilder -> (a, Chooser, TapeBuilder)

public export
Functor Gen where
  map f (MkGen g) = MkGen (\ch, tb => let (x, ch1, tb1) = g ch tb in (f x, ch1, tb1))

public export
Applicative Gen where
  pure x = MkGen (\ch, tb => (x, ch, tb))
  (MkGen gf) <*> (MkGen gx) = MkGen (\ch, tb =>
    let (f, ch1, tb1) = gf ch tb
        (x, ch2, tb2) = gx ch1 tb1
    in (f x, ch2, tb2))

public export
Monad Gen where
  (MkGen gx) >>= k = MkGen (\ch, tb => let (x, ch1, tb1) = gx ch tb in (k x).runGen ch1 tb1)

public export pickRange : Range -> Gen Bits64
pickRange r = MkGen (\ch, tb => builderDecide ch tb r Uniform)

public export chooseRange : Range -> Gen Bits64
chooseRange r = MkGen (\ch, tb => builderDecide ch tb r Leaning)

public export pickBits64 : Gen Bits64
pickBits64 = chooseRange (mkRange 0 0xFFFFFFFFFFFFFFFF)

public export
pickIntRange : (lo, hi : Int) -> {auto 0 ok : So (lo <= hi)} -> Gen Int
pickIntRange lo hi =
  let loU : Bits64 = cast lo
      span : Bits64 = cast hi - loU
  in map (\off => cast {to = Int} (loU + off)) (chooseRange (rangeZeroTo span))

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

public export
pickNatBound : (lo, hi : Nat) -> {auto 0 ok : LTE lo hi} -> Gen (BoundedNat lo hi)
pickNatBound lo hi @{ok} = do
  raw <- chooseRange (rangeZeroTo (cast (minus hi lo)))
  let n = cast {to = Nat} raw
      Element d dLeSpan = the (Subset Nat (\k => LTE k (minus hi lo)))
                            (case isLTE n (minus hi lo) of Yes p => Element n p; No _ => Element (minus hi lo) reflexive)
  pure (MkBoundedNat (lo + d) (lteAddRight lo) (boundFromSpan lo hi d ok dLeSpan))

public export
pickNatRange : (lo, hi : Nat) -> {auto 0 ok : LTE lo hi} -> Gen Nat
pickNatRange lo hi @{ok} = map val (pickNatBound lo hi @{ok})

public export
genFin : (n : Nat) -> {auto 0 nz : NonZero n} -> Gen (Fin n)
genFin Z     @{nz} = void (uninhabited nz)
genFin (S Z)       = pure FZ
genFin (S k)       = map (fromMaybe FZ . checkIndex (S k) . cast {to = Nat}) (pickRange (rangeZeroTo (cast k)))

public export pickFin : (n : Nat) -> {auto 0 nz : NonZero n} -> Gen (Fin n)
pickFin = genFin

public export genBool : Gen Bool
genBool = map (== 1) (pickRange (mkRange 0 1))

public export genFinite : Finite a => {auto 0 nz : NonZero (count {a})} -> Gen a
genFinite {a} @{_} @{nz} = map (fromFin {a}) (genFin (count {a}) @{nz})

public export openSpan : SpanLabel -> Gen ()
openSpan lbl = MkGen (\ch, tb => ((), ch, builderOpenSpan tb lbl))

public export closeSpan : Gen ()
closeSpan = MkGen (\ch, tb => ((), ch, builderCloseSpan tb))

public export withSpan : SpanLabel -> Gen a -> Gen a
withSpan lbl g = openSpan lbl *> g <* closeSpan

vectLen : {0 m : Nat} -> Vect m a -> Subset Nat (\k => k = m)
vectLen []        = Element Z Refl
vectLen (_ :: xs) = let Element k eq = vectLen xs in Element (S k) (cong S eq)

public export
weigh : {0 n : Nat} -> (ws : Vect (S n) Nat) -> {auto 0 nz : NonZero (sumWeights ws)} -> Gen (Fin (S n))
weigh [_] = pure FZ
weigh (w1 :: w2 :: rest) @{nz} =
  let Element k eq = vectLen rest
  in MkGen (\ch, tb =>
       let (raw, ch1, tb1) = builderDecide ch tb (rangeZeroTo (cast (S k))) (Weighted (w1 :: w2 :: rest) nz)
           idx = maybe FZ (\i => replace {p = Fin} (cong (S . S) eq) i) (checkIndex (S (S k)) (cast {to = Nat} raw))
       in (idx, ch1, tb1))

0 nzAddLeft : (w, rest : Nat) -> NonZero w -> NonZero (w + rest)
nzAddLeft Z     _ nz = void (uninhabited nz)
nzAddLeft (S _) _ _  = ItIsSucc

public export
pickWeighted : (x : a) -> (w : Nat) -> (0 nz : NonZero w) -> List (a, Nat) -> Gen a
pickWeighted x w nz rest =
  let rv = fromList rest
  in map (\i => Builtin.fst (index i ((x, w) :: rv)))
         (weigh (w :: map Builtin.snd rv) @{nzAddLeft w (sumWeights (map Builtin.snd rv)) nz})

public export observe : Bits64 -> Gen Observed
observe v = MkGen (\ch, tb => builderObserve ch tb v)

public export
genVect : (n : Nat) -> Gen a -> Gen (Vect n a)
genVect n elem = withSpan (CustomSpan "vect") (go n)
  where
    go : (k : Nat) -> Gen (Vect k a)
    go Z     = pure []
    go (S k) = [| withSpan ElementSpan elem :: go k |]

public export
genListRange : (lo, hi : Nat) -> {auto 0 ok : LTE lo hi} -> Gen a -> Gen (List a)
genListRange lo hi @{ok} elem = withSpan ArraySpan (pickNatRange lo hi @{ok} >>= go)
  where
    go : Nat -> Gen (List a)
    go Z     = pure []
    go (S k) = [| withSpan ElementSpan elem :: go k |]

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

public export
genSorted : (n : Nat) -> (lo, hi : Nat) -> {auto 0 ok : LTE lo hi}
         -> Gen (xs : Vect n Nat ** Sorted xs)
genSorted Z     _  _  = pure ([] ** SNil)
genSorted (S k) lo hi @{ok} = withSpan (CustomSpan "sorted") $ do
  MkSortedFrom xs s _ <- genSortedFrom k lo hi ok
  pure (xs ** s)

public export
genOneOf : {0 n : Nat} -> Vect (S n) (Gen a) -> Gen a
genOneOf gs = withSpan ChoiceSpan $ do
  let Element len eq = vectLen gs
  case len of
    Z   => void (uninhabited eq)
    S k => genFin (S k) >>= \i => index (replace {p = Fin} eq i) gs

public export
genFreq : {0 n : Nat} -> (ws : Vect (S n) (Nat, Gen a))
       -> {auto 0 nz : NonZero (sumWeights (map Builtin.fst ws))} -> Gen a
genFreq ws @{nz} = withSpan ChoiceSpan (weigh (map Builtin.fst ws) @{nz} >>= \i => Builtin.snd (index i ws))

deleteAtFin : {0 n : Nat} -> Fin (S n) -> Vect (S n) a -> (a, Vect n a)
deleteAtFin FZ     (x :: xs)      = (x, xs)
deleteAtFin (FS i) (x :: y :: xs) = let (picked, rest) = deleteAtFin i (y :: xs) in (picked, x :: rest)

public export
genShuffle : {0 n : Nat} -> Vect n a -> Gen (Vect n a)
genShuffle [] = pure []
genShuffle xs@(_ :: _) = withSpan (CustomSpan "shuffle") $ do
  let Element len eq = vectLen xs
  case len of
    Z   => void (uninhabited eq)
    S k => do
      i <- genFin (S k)
      let (picked, rest) = deleteAtFin (replace {p = Fin} eq i) xs
      map (picked ::) (genShuffle rest)

public export
generate : Gen a -> Chooser -> (a, Tape)
generate (MkGen g) ch = let (val, _, tb) = g ch emptyBuilder in (val, freezeBuilder tb)

public export generateWith : Gen a -> Words -> (a, Tape)
generateWith g w = generate g (RandomChooser w)

public export replayGen : Gen a -> List Bits64 -> (a, Tape)
replayGen g xs = generate g (forcedList xs)

public export replayToken : Gen a -> ReplayToken -> Maybe (a, Tape)
replayToken g tok = map (replayGen g) (decodeToken tok)

public export
sample : Gen a -> Seed k -> Nat -> List a
sample g seed count = go 0 count [<]
  where
    go : Nat -> Nat -> SnocList a -> List a
    go _ Z acc = acc <>> []
    go idx (S left) acc = go (S idx) left (acc :< fst (generateWith g (caseSeed seed idx)))

nextBranchWithin : (maxChoices : Nat) -> Tape -> Maybe (List Bits64)
nextBranchWithin maxChoices t = go (min maxChoices t.len)
  where
    go : Nat -> Maybe (List Bits64)
    go Z = Nothing
    go (S k) = case checkIndex t.len k of
      Nothing => go k
      Just fk =>
        let d = index1 t.decisions fk
        in if d.val < d.range.hi then Just (take k (tapeValuesList t) ++ [d.val + 1]) else go k

public export
enumerate : (maxChoices : Nat) -> (maxCases : Nat) -> Gen a -> List (a, Tape)
enumerate maxChoices maxCases g = go maxCases [] [<]
  where
    go : Nat -> List Bits64 -> SnocList (a, Tape) -> List (a, Tape)
    go Z _ acc = acc <>> []
    go (S left) branch acc =
      let res@(_, tape) = generate g (prefixList branch SimplestChooser)
          acc1 = acc :< res
      in maybe (acc1 <>> []) (\nb => go left nb acc1) (nextBranchWithin maxChoices tape)
