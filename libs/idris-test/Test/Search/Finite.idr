-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed finite vocabularies with machine-checked bijections to `Fin count`.
|||
||| Replacing string feature names, command tags, and refusal labels with
||| `Finite` types makes misspelt keys, missing lookups, and dynamic noisy-TV
||| keys unrepresentable: every tally, swarm weight vector, and witness table
||| is a dense array indexed directly by `Fin (count {a})`.
module Test.Search.Finite

import Array
import Data.Fin
import Data.Fin.Split
import Data.Vect

%default total

||| A closed finite type in bijection with `Fin count`. The type parameter `a`
||| and both bijection proofs are erased (`0`) so they vanish at runtime while
||| guaranteeing that `toFin` and `fromFin` lose no distinction and invent no
||| phantom slots.
public export
interface Finite (0 a : Type) where
  count : Nat
  toFin : a -> Fin count
  fromFin : Fin count -> a
  0 toFrom : (x : a) -> fromFin (toFin x) = x
  0 fromTo : (i : Fin count) -> toFin (fromFin i) = i

||| Canonical human-readable label for a finite value.
public export
labelOf : Show a => a -> String
labelOf = show

||| Equality induced by a `Finite` bijection.
public export
finiteEq : {0 a : Type} -> Finite a => a -> a -> Bool
finiteEq x y = toFin x == toFin y

||| Total ordering induced by a `Finite` bijection.
public export
finiteCompare : {0 a : Type} -> Finite a => a -> a -> Ordering
finiteCompare x y = compare (toFin x) (toFin y)

||| All elements of a finite type in canonical `Fin` order.
public export
allFiniteVect : (0 a : Type) -> Finite a => Vect (Finite.count {a}) a
allFiniteVect a = map (fromFin {a}) (allFins (Finite.count {a}))

||| All elements of a finite type as a list in canonical `Fin` order.
public export
allFiniteList : (0 a : Type) -> Finite a => List a
allFiniteList a = toList (allFiniteVect a)

||| All labels of a finite `Show` type in canonical `Fin` order.
public export
allLabels : (0 a : Type) -> (Finite a, Show a) => Vect (Finite.count {a}) String
allLabels a = map labelOf (allFiniteVect a)

||| Build a dense 1D array indexed by a `Finite` key type.
public export
tabulateFinite : {0 k : Type} -> Finite k => (k -> v) -> Array [<Finite.count {a = k}] v
tabulateFinite {k} f = tabulate [<Finite.count {a = k}] (\([<i]) => f (fromFin i))

||| Total O(1) lookup into a dense array indexed by a `Finite` key type.
public export
indexFinite : {0 k : Type} -> Finite k => Array [<Finite.count {a = k}] v -> k -> v
indexFinite arr key = index1 arr (toFin key)

------------------------------------------------------------------------------
-- Standard Instances
------------------------------------------------------------------------------

public export
Finite Void where
  count = 0
  toFin x = absurd x
  fromFin i = absurd i
  toFrom x = absurd x
  fromTo i = absurd i

public export
Finite () where
  count = 1
  toFin () = FZ
  fromFin FZ = ()
  toFrom () = Refl
  fromTo FZ = Refl

public export
Finite Bool where
  count = 2
  toFin False = FZ
  toFin True  = FS FZ
  fromFin FZ      = False
  fromFin (FS FZ) = True
  toFrom False = Refl
  toFrom True  = Refl
  fromTo FZ      = Refl
  fromTo (FS FZ) = Refl

public export
Finite Ordering where
  count = 3
  toFin LT = FZ
  toFin EQ = FS FZ
  toFin GT = FS (FS FZ)
  fromFin FZ           = LT
  fromFin (FS FZ)      = EQ
  fromFin (FS (FS FZ)) = GT
  toFrom LT = Refl
  toFrom EQ = Refl
  toFrom GT = Refl
  fromTo FZ           = Refl
  fromTo (FS FZ)      = Refl
  fromTo (FS (FS FZ)) = Refl

public export
{n : Nat} -> Finite (Fin n) where
  count = n
  toFin = id
  fromFin = id
  toFrom _ = Refl
  fromTo _ = Refl

public export
{0 a : Type} -> Finite a => Finite (Maybe a) where
  count = S (Finite.count {a})
  toFin Nothing  = FZ
  toFin (Just x) = FS (toFin x)
  fromFin FZ     = Nothing
  fromFin (FS i) = Just (fromFin i)
  toFrom Nothing  = Refl
  toFrom (Just x) = cong Just (toFrom x)
  fromTo FZ     = Refl
  fromTo (FS i) = cong FS (fromTo i)

0 eitherToFrom : {0 a, b : Type} -> (Finite a, Finite b) => (x : Either a b)
              -> bimap (fromFin {a}) (fromFin {a = b})
                       (splitSum {m = Finite.count {a}} (indexSum (bimap (toFin {a}) (toFin {a = b}) x))) = x
eitherToFrom {a} {b} (Left l) =
  rewrite splitOfIndexSumInverse {m = Finite.count {a}} {n = Finite.count {a = b}} (Left (toFin l)) in
  cong Left (toFrom l)
eitherToFrom {a} {b} (Right r) =
  rewrite splitOfIndexSumInverse {m = Finite.count {a}} {n = Finite.count {a = b}} (Right (toFin r)) in
  cong Right (toFrom r)

0 eitherFromTo : {0 a, b : Type} -> (Finite a, Finite b)
              => (i : Fin (Finite.count {a} + Finite.count {a = b}))
              -> indexSum {m = Finite.count {a}}
                          (bimap (toFin {a}) (toFin {a = b})
                                 (bimap (fromFin {a}) (fromFin {a = b}) (splitSum {m = Finite.count {a}} i))) = i
eitherFromTo {a} {b} i with (splitSum {m = Finite.count {a}} {n = Finite.count {a = b}} i) proof eq
  eitherFromTo {a} {b} i | Left l =
    rewrite fromTo {a} l in
    trans (cong (indexSum {m = Finite.count {a}} {n = Finite.count {a = b}}) (sym eq))
          (indexOfSplitSumInverse {m = Finite.count {a}} {n = Finite.count {a = b}} i)
  eitherFromTo {a} {b} i | Right r =
    rewrite fromTo {a = b} r in
    trans (cong (indexSum {m = Finite.count {a}} {n = Finite.count {a = b}}) (sym eq))
          (indexOfSplitSumInverse {m = Finite.count {a}} {n = Finite.count {a = b}} i)

public export
{0 a, b : Type} -> (Finite a, Finite b) => Finite (Either a b) where
  count = Finite.count {a} + Finite.count {a = b}
  toFin x = indexSum {m = Finite.count {a}} (bimap (toFin {a}) (toFin {a = b}) x)
  fromFin i = bimap (fromFin {a}) (fromFin {a = b}) (splitSum {m = Finite.count {a}} i)
  toFrom = eitherToFrom
  fromTo = eitherFromTo

0 pairToFrom : {0 a, b : Type} -> (Finite a, Finite b) => (x : (a, b))
            -> bimap (fromFin {a}) (fromFin {a = b})
                     (splitProd {m = Finite.count {a}} {n = Finite.count {a = b}}
                                (indexProd (toFin (fst x)) (toFin (snd x)))) = x
pairToFrom {a} {b} (x, y) =
  rewrite splitOfIndexProdInverse {m = Finite.count {a}} {n = Finite.count {a = b}} (toFin x) (toFin y) in
  cong2 MkPair (toFrom x) (toFrom y)

public export
{0 a, b : Type} -> (Finite a, Finite b) => Finite (a, b) where
  count = Finite.count {a} * Finite.count {a = b}
  toFin (x, y) = indexProd {n = Finite.count {a = b}} (toFin x) (toFin y)
  fromFin i = bimap (fromFin {a}) (fromFin {a = b}) (splitProd {m = Finite.count {a}} {n = Finite.count {a = b}} i)
  toFrom (x, y) = pairToFrom (x, y)
  fromTo i with (splitProd {m = Finite.count {a}} {n = Finite.count {a = b}} i) proof eq
    fromTo i | (l, r) =
      rewrite fromTo {a} l in
      rewrite fromTo {a = b} r in
      trans (cong (uncurry (indexProd {m = Finite.count {a}} {n = Finite.count {a = b}})) (sym eq))
            (indexOfSplitProdInverse {m = Finite.count {a}} {n = Finite.count {a = b}} i)
