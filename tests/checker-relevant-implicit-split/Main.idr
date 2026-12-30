-- expect-stdout: 42\n3\n1\n1\n2\n0\n(0, (0, 0))\n(2, (3, 2))\n
module Main

-- Definitions that run, whose clauses leave a relevant list index, `ws`, to
-- the elaborator: the patterns of the explicit argument fix it. The pinned
-- Idris splits `ws` first in the coverage check's case tree, finds `A :: _`
-- and `B :: _` unmatched, and cannot see that `All IsF (A :: _)` is empty,
-- so it reports each not covering and refuses the module. The checker's
-- coverage check splits `ws` after the patterns that fix it. The tree each
-- definition keeps is the program that runs, and it splits `ws` as the
-- pinned Idris's does: `sumF` reads at run time the `w` that only `ws`
-- holds, and `fp4` passes on its tail.
-- The stock Idris still has the bug; the type checker fixes it as its own
-- code, and this test checks that fix.

import Prelude

%default total

-- As base's Data.List.Quantifiers.All, with the same quantities.
data All : (0 p : a -> Type) -> List a -> Type where
  Nil : All p []
  (::) : {0 xs : List a} -> p x -> All p xs -> All p (x :: xs)

data W = A | F Integer | B

data IsF : W -> Type where
  ItIsF : IsF (F w)

data Pr : W -> Type where
  M1 : Pr (F w)
  M2 : Pr B

-- `ws` relevant, bound in the type.
fp4 : {ws : List W} -> All IsF ws -> All Pr ws
fp4 [] = []
fp4 (ItIsF :: fs) = M1 :: fp4 fs

-- `w` is erased in `ItIsF`; the right-hand side reads it from `ws`.
sumF : {ws : List W} -> All IsF ws -> Integer
sumF [] = 0
sumF (ItIsF {w} :: fs) = w + sumF fs

-- A case block and a with block, whose environment holds `ws`.
cb : {ws : List W} -> All IsF ws -> Nat
cb xs = case xs of
  [] => 0
  (ItIsF :: _) => 1

wb : {ws : List W} -> All IsF ws -> Bool -> Nat
wb xs b with (b)
  wb [] b | True = 0
  wb (ItIsF :: _) b | True = 1
  wb _ b | False = 2

-- A later argument's type computes on the index the clauses leave out, so
-- the case tree has to split the index before that argument.
Rel : Type -> Type
Rel a = a -> a -> Type

Lift : Rel a -> a -> Rel a
Lift r x = \y, z => Either (r y z) (r x y)

Lifted : Rel a -> List a -> Rel a
Lifted r [] = r
Lifted r (x :: xs) = Lift (Lifted r xs) x

New : Rel a -> List a -> a -> Type
New r xs x = All (\y => Not (r y x)) xs

namespace Bad
  public export
  data Bad : Rel a -> List a -> Type where
    Nil : Bad r []
    (::) : New r xs x -> Bad r xs -> Bad r (x :: xs)

liftedBad : {0 r : Rel a} -> Bad r xs -> New r xs y -> Lifted r xs y z -> r y z
liftedBad [] [] l = l
liftedBad (nx :: bxs) (ny :: nys) (Left l) = liftedBad bxs nys l
liftedBad (nx :: bxs) (ny :: nys) (Right l) = absurd (ny (liftedBad bxs nx l))

-- The proofs `fp4` builds, counted.
count : {ws : List W} -> All Pr ws -> Nat
count [] = 0
count (_ :: ps) = S (count ps)

-- Its tree reduces in a type.
sumTwo : sumF (ItIsF {w = 1} :: ItIsF {w = 2} :: []) = 3
sumTwo = Refl

-- Each Match fixes a delayed group before its own pattern is checked.
-- The item index ys ++ xs is inferred in both patterns, never a test.
data Item : List Nat -> Type where
  Wrap : Nat -> Item xs

data Group : List Nat -> Type where
  GroupOf : {ys : List Nat} -> List (Item (ys ++ xs)) -> Group xs

data Matches : Group xs -> Type where
  Match : Matches (GroupOf {ys} (Wrap n :: more))
  NoMatch : Matches g

both : (a, b : Group xs) -> Matches a -> Matches b -> Nat
both (GroupOf (Wrap n :: rest)) (GroupOf (Wrap m :: more)) Match Match = n + m
both _ _ _ _ = 0

paired : both (GroupOf {ys=[]} {xs=[]} [Wrap 3]) (GroupOf {ys=[]} [Wrap 4]) Match Match = 7
paired = Refl

-- The helper requires the proof of the original comparison, whereas
-- same still requires a reflexive proof about the branch value.
remember : Bool -> Bool
remember b with (not b) proof seen
  _ | True  = False
  _ | False = True

same : (b : Bool) -> b = b -> Bool
same True _ = True
same False _ = False

0 remembered : (b : Bool) -> b = False ->
               (remember b, same (not b) Refl) = (False, True)
remembered b eq with (not b) proof val
  _ | True  = Refl
  _ | False = absurd (trans (sym val) (cong not eq))

failing "Mismatch between"
  0 invalid : (b : Bool) -> b = False ->
                 (remember b, same (not b) Refl) = (False, True)
  invalid b eq with (not b) proof val
    _ | True  = Refl
    _ | False = absurd (the (False = True) Refl)

-- The pair binds its fields. Its erased List argument does not bind a.
repack : (List a, Nat) -> (List a, Nat)
repack = \(xs, n) => (xs, n)

0 repacked : (xs : List a) -> repack (xs, 0) = (xs, 0)
repacked xs = Refl

failing "Mismatch between"
  0 wrongTag : (xs : List a) -> repack (xs, 0) = (xs, 1)
  wrongTag xs = Refl

main : IO ()
main = do
  let xs = the (All IsF [F 40, F 1, F 1]) [ItIsF, ItIsF, ItIsF]
  printLn (sumF xs)
  printLn (count (fp4 xs))
  printLn (cb xs)
  printLn (wb xs True)
  printLn (wb xs False)
  printLn (cb [])
  -- The empty list, and one whose elements are negative and zero.
  let ys = the (All IsF [F (-5), F 0, F 7]) [ItIsF, ItIsF, ItIsF]
  printLn (sumF (the (All IsF []) []), count (fp4 (the (All IsF []) [])), wb (the (All IsF []) []) True)
  printLn (sumF ys, count (fp4 ys), wb ys False)
