-- case: leaf	7\n	7\n
-- case: node	0\n	2\n
module Main

import Prelude

-- `walkTree` gives its callback a record of a polymorphic function, made
-- by a pattern-matching lambda: a block Idris lifts out of `walkTree`,
-- given `walkTree`'s environment, the callback among it, which the block
-- never reads. The callback is fixed by `countLeaves`'s call, so the block
-- is called with no value for it; nothing chooses it at run time. The
-- tree's shape comes from stdin.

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

countLeaves : Tree A args -> IO Nat
countLeaves body = walkTree body (\leaf, tree => case tree of
                     Leaf k _ => pure k
                     Node _ _ => pure 2)

main : IO ()
main = do
  line <- getLine
  let n : Nat = cast line
  printLn !(countLeaves {args = []} (if n == 0 then Node (Leaf 0 (MkA "a")) (Leaf 1 (MkA "b")) else Leaf n (MkA "c")))
