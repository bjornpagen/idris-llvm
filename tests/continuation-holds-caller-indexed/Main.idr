-- stdin: 5\n
-- expect-stdout: []\n
module Main

-- A continuation that closes over values of indexed types, passed to a
-- function that takes it at any scope (`Core.Context.walkTree`'s shape,
-- reached from `Core.Unify.unknownsOf`'s `through`). The instance of
-- `walkTree` at the continuation holds what it closes over: a `Term vars`
-- of the caller's and a `Body as` of the `where` block's, whose indices
-- are the caller's levels. The instance keys by the values' types as they
-- name no level of the caller's, so its parameter that holds them names
-- none either: written over the caller's levels, it named a level the
-- instance does not bind ("names level 1 where 1 index variables are in
-- scope").

import Prelude

Scoped : Type
Scoped = List Nat -> Type

data Term : Scoped where
  Var : Int -> Term vs

data Tree : Scoped -> Scoped where
  Leaf : t vs -> Tree t vs
  Node : Tree t vs -> Tree t vs -> Tree t vs

data Root : Scoped where
  MkRoot : Int -> Root vs

data Body : Scoped where
  Live : Tree Root args -> Body args

record Leaves (t : Scoped) where
  constructor MkLeaves
  leaf : {0 vs : List Nat} -> t vs -> Int

walkTree : Body args -> ({0 t : Scoped} -> Leaves t -> Tree t args -> IO r) -> IO r
walkTree (Live ct) k = k (MkLeaves (\(MkRoot i) => i)) ct

termInt : Term vars -> Int
termInt (Var i) = i

unknownsOf : Term vars -> Int -> IO (List Int)
unknownsOf tm i = through (the (Body [1, 2]) (Live (Node (Leaf (MkRoot i)) (Leaf (MkRoot 3)))))
  where
    through : Body as -> IO (List Int)
    through body
        = walkTree body (\lv, tree => case tree of
                           Leaf x => pure [lv.leaf x + i + termInt tm]
                           _ => pure [])

main : IO ()
main = do
  line <- getLine
  ns <- unknownsOf (the (Term [0]) (Var (cast line))) (cast line)
  printLn ns
