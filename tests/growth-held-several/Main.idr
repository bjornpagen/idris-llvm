-- expect-stdout: 3\n10\n15\ncomputes\n
module Main

import Prelude

-- A rank-2 callback closing over k values of its writer's scope, its case
-- block holding all of them, given to a walk that hands it on to its own
-- case block, for k = 2, 4 and 5; and a callback that recurs through the
-- walk again, holding the values its round adds. Every instance's key
-- holds a callback's values as one variable each, which the growth check
-- bounds: the program compiles, and each call prints what it finds.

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

data B : Scoped where
  MkB : String -> B vs

data Body : List Nat -> Type where
  Live : Tree A args -> Body args
  Stored : Tree B args -> Body args

walkTree : Body args -> ({0 t : Scoped} -> Leaves t -> Tree t args -> IO r) -> IO r
walkTree (Live ct) k = k (MkLeaves (\(MkA n) => pure (Just n))) ct
walkTree (Stored ct) k = k (MkLeaves (\(MkB s) => pure (if s == "" then Nothing else Just s))) ct

withTwo : String -> Body [] -> IO Nat
withTwo s body = walkTree body (\leaf, tree => case tree of
                                   Leaf k _ => pure (length s + k)
                                   _ => pure 0)

withFour : String -> Nat -> Nat -> Body [] -> IO Nat
withFour s a b body = walkTree body (\leaf, tree => case tree of
                                        Leaf k _ => pure (length s + a + b + k)
                                        _ => pure 0)

withFive : String -> Nat -> Nat -> Nat -> Body [] -> IO Nat
withFive s a b c body = walkTree body (\leaf, tree => case tree of
                                          Leaf k _ => pure (length s + a + b + c + k)
                                          _ => pure 0)

defs : String -> Maybe (Body [])
defs "a" = Just (Live (Leaf 0 (MkA "b")))
defs "b" = Just (Stored (Leaf 1 (MkB "c")))
defs _ = Nothing

data Computing = Computes | NoType

computesType : List String -> Maybe String -> IO Computing
computesType seen Nothing = pure NoType
computesType seen (Just n)
    = if n `elem` seen then pure NoType else do
        Just body <- pure (defs n)
          | Nothing => pure Computes
        walkTree body (\leaf, tree => case tree of
                         Leaf _ tm => leafHead leaf tm >>= computesType (n :: seen)
                         _ => pure NoType)

main : IO ()
main = do
  let body = Live (Leaf 1 (MkA "x"))
  printLn !(withTwo "ab" body)
  printLn !(withFour "ab" 3 4 body)
  printLn !(withFive "ab" 3 4 5 body)
  c <- computesType [] (Just "a")
  putStrLn (case c of Computes => "computes"; NoType => "no")
