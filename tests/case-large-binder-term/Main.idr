-- stdin:
-- expect-stdout: 6\n
module Main

%default total

data Tree : Type where
  Leaf : Nat -> Tree
  Node : (Nat -> Tree) -> (Nat -> Tree) -> Tree

mkTree : Nat -> Nat -> Tree
mkTree Z x = Leaf x
mkTree (S k) x = let t = mkTree k x in Node (\_ => t) (\_ => t)

consInj : {a : Type} -> {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> (x = y, xs = ys)
consInj Refl = (Refl, Refl)

-- Regression test for O(N^2) substName / fixParts blowup on large binder-heavy terms
-- (from Grizzle.Desc.Canonical.layersWritten): mkTree 13 has 16,382 Bind nodes.
impossibleTree : (x : Nat) -> the (List Tree) [] = [mkTree 13 x] -> Nat
impossibleTree x prf = case prf of Refl impossible

pairTree : (x, y : Nat) -> [mkTree 13 x] = [mkTree 13 y] -> Nat
pairTree x y prf = let (h, t) = consInj prf in x + y

evalTree : Tree -> Nat
evalTree (Leaf n) = n
evalTree (Node l _) = evalTree (l 0)

main : IO ()
main = do
  let n = pairTree 3 3 Refl
  let v = evalTree (mkTree 4 n)
  putStrLn (show v)
