-- expect-stdout: 12\n
module Main

import Prelude

-- A traversal in IO of a tree whose results carry erased proofs in pairs:
-- a branch takes its two results out of their pairs, carries the first's
-- proof past the second bind, and gives both to a lemma. The compiled
-- action applies a closure whose first field, an action used once, is run
-- while a field of its second is lent after it: the loan is held by that
-- second field, never by the closure the run ended, so the action is
-- moved, never copied, and the program prints the leaves' sum.
record Sub (a : Type) (p : a -> Type) where
  constructor Element
  fst : a
  0 snd : p fst

data Tree = Leaf Int | Node Tree Tree

size : Tree -> Nat
size (Leaf _) = 1
size (Node a b) = size a + size b

Alike : Tree -> Tree -> Type
Alike t' t = (k : Int) -> size t' = size t

0 nodeAlike : Alike a' a -> Alike b' b -> Alike (Node a' b') (Node a b)
nodeAlike x y k = rewrite x k in rewrite y k in Refl

trav : Monad m => (Int -> m (Either String Int)) -> (t : Tree) -> m (Either String (Sub Tree (\t' => Alike t' t)))
trav f (Leaf v) = do
  Right w <- f v
    | Left e => pure (Left e)
  pure (Right (Element (Leaf w) (\k => Refl)))
trav f (Node a b) = do
  Right (Element a' pa) <- trav f a
    | Left e => pure (Left e)
  Right (Element b' pb) <- trav f b
    | Left e => pure (Left e)
  pure (Right (Element (Node a' b') (nodeAlike pa pb)))

sumOf : Tree -> Int
sumOf (Leaf v) = v
sumOf (Node a b) = sumOf a + sumOf b

main : IO ()
main = do
  r <- trav (\v => pure (Right (v * 2))) (Node (Leaf 1) (Node (Leaf 2) (Leaf 3)))
  case r of
    Right s => printLn (sumOf s.fst)
    Left e => putStrLn e
