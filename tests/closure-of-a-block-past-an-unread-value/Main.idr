-- case: leaf	9\n	9\n
-- case: zero	0\n	0\n
module Main

import Prelude
import Data.DPair

-- `defRun`'s callback binds a lookup's result by a pattern with an
-- alternative: a block Idris lifts out of the callback and gives the
-- callback's environment, the proof `ran` among it, which the block never
-- reads. The callback is fixed by `defRun`'s call, so `walkTree`'s instance
-- holds its form, where the block, partially applied, is given no value
-- for `ran`. The leaf's number comes from stdin.

Scoped : Type
Scoped = List Nat -> Type

record Leaves (t : Scoped) where
  constructor MkLeaves
  leafHead : {0 vs : List Nat} -> t vs -> IO (Maybe String)

data Tree : Scoped -> List Nat -> Type where
  Leaf : Nat -> t vs -> Tree t vs
  Node : Tree t vs -> Tree t vs -> Tree t vs

data A : Scoped where
  MkA : String -> A vs

walkTree : Tree A args -> ({0 t : Scoped} -> Leaves t -> Tree t args -> IO r) -> IO r
walkTree ct k = k (MkLeaves (\(MkA n) => pure (Just n))) ct

data Runs : Nat -> Type where
  Ran : (n : Nat) -> Runs n
  Stuck : Runs 0

data Positive : Nat -> Type where
  IsPositive : Positive (S k)

positive : (n : Nat) -> Maybe (Positive n)
positive Z = Nothing
positive (S k) = Just IsPositive

leafOf : Tree t vs -> IO (Maybe Nat)
leafOf (Leaf n _) = pure (Just n)
leafOf (Node _ _) = pure Nothing

defRun : (k : Nat) -> Tree A args -> {0 r : Nat -> Type} -> (0 lift : {v : Nat} -> Runs v -> r v) -> IO (Subset Nat r)
defRun k body lift = case positive k of
  Nothing => pure (Element 0 (lift Stuck))
  Just ran => walkTree body (\leaf, tree => do
                Just n <- leafOf tree
                  | Nothing => pure (Element 0 (lift Stuck))
                pure (Element n (lift (Ran n))))

main : IO ()
main = do
  line <- getLine
  let n : Nat = cast line
  Element v _ <- defRun {r = Runs} n {args = []} (Leaf n (MkA "a")) id
  printLn v
