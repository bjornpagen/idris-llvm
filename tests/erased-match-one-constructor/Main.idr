-- case: empty		3\n0\n0\n
-- case: two	ab\n	5\n2\n0\n
module Main

import Prelude
import Control.WellFounded
import Data.Nat

-- An erased proof of a type with one constructor, matched beside clauses
-- that leave it a variable (the shape of the checker's `pisAt`): the tree
-- matches `Access` where the first clause binds `rec`, its default the
-- clauses after. Every value of the type is built with `Access`, so the
-- match takes its alternative with no runtime value to choose by, and the
-- default is never reached. The tree is read off stdin, so no call's
-- argument is known.

%default total

data Node = Bin Node Node | Leaf Nat | Tip

size : Node -> Nat
size (Bin l r) = S (size l + size r)
size _ = 0

smaller : {0 m : Nat} -> {l, r : Node} -> (0 _ : m = size (Bin l r)) -> Nat.LT (size l) m
smaller Refl = LTESucc (lteAddRight (size l))

-- The leftmost leaf's value, 0 at a tip.
leftmost : (0 m : Nat) -> (0 _ : Accessible Nat.LT m) -> (nd : Node) -> (0 _ : m = size nd) -> Nat
leftmost m (Access rec) (Bin l r) laid = leftmost (size l) (rec (size l) (smaller laid)) l Refl
leftmost m acc (Leaf k) _ = k
leftmost m acc nd _ = 0

run : Node -> Nat
run t = leftmost (size t) (wellFounded (size t)) t Refl

-- A left spine `k` deep over a leaf of `v`.
spine : Nat -> Nat -> Node
spine v Z = Leaf v
spine v (S k) = Bin (spine v k) Tip

-- The leaf under the input's length of branches, a tip under as many, and
-- a leaf beside a tip.
main : IO ()
main = do
  line <- getLine
  let k = length line
  printLn (run (spine (k + 3) k))
  printLn (run (Bin (spine k k) (Leaf 9)))
  printLn (run (Bin Tip (Leaf k)))
