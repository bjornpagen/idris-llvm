-- expect-stdout: [0, 2, 3]\n[1]\n[4]\n["live 2", "live 1", "stored abc", "undefined", "missing"]\n
module Main

-- A walk of a tree whose leaves are held in one of two forms, given a
-- callback that each form instantiates: the callback is polymorphic in the
-- form. Each call gives it a lambda whose body is a match, which Idris
-- lifts to a case block of the definition the lambda is written in, and
-- the lambda applies that block to its own arguments. The definitions
-- recurse in ways Idris does not prove end, so neither do their blocks:
-- the lambda is still a value, fixed where it is written.

import Prelude

data Live : List Nat -> Type where
  MkLive : Nat -> Live vs

data Stored : List Nat -> Type where
  MkStored : String -> Stored vs

data Tree : (List Nat -> Type) -> List Nat -> Type where
  Leaf : t vs -> Tree t vs
  Missing : Tree t vs

record Leaves (t : List Nat -> Type) where
  constructor MkLeaves
  leafHead : {0 vs : List Nat} -> t vs -> Nat
  leafText : {0 vs : List Nat} -> t vs -> String

data Body : List Nat -> Type where
  LiveBody : Tree Live args -> Body args
  StoredBody : Tree Stored args -> Body args

liveHead : Live vs -> Nat
liveHead (MkLive n) = n

liveText : Live vs -> String
liveText (MkLive n) = "live " ++ show n

storedHead : Stored vs -> Nat
storedHead (MkStored s) = length s

storedText : Stored vs -> String
storedText (MkStored s) = "stored " ++ s

walk : Body args -> ({0 t : List Nat -> Type} -> Leaves t -> Tree t args -> r) -> r
walk (LiveBody tree) k = k (MkLeaves liveHead liveText) tree
walk (StoredBody tree) k = k (MkLeaves storedHead storedText) tree

data Def : Type where
  Defined : (args : List Nat) -> Body args -> Def
  Undefined : Def

-- Definition 0 leads to 2, 2 to 3 (stored, "abc"), and 3 is undefined;
-- 1 leads back to itself.
defOf : Nat -> Def
defOf 0 = Defined [] (LiveBody (Leaf (MkLive 2)))
defOf 1 = Defined [] (LiveBody (Leaf (MkLive 1)))
defOf 2 = Defined [0] (StoredBody (Leaf (MkStored "abc")))
defOf 4 = Defined [] (LiveBody Missing)
defOf _ = Undefined

-- The definitions a chain of leaves reaches from `n`, each followed once:
-- the lambda's block calls `chain` again.
chain : List Nat -> Nat -> List Nat
chain seen n =
  if n `elem` seen then reverse seen else
    case defOf n of
      Defined _ body => walk body (\leaves, tree => case tree of
                                     Leaf l => chain (n :: seen) (leafHead leaves l)
                                     Missing => reverse (n :: seen))
      Undefined => reverse (n :: seen)

-- What each definition from `n` to 4 shows: `describe` recurses after the
-- walk, and the lambda's block does not.
describe : Nat -> List String
describe n =
  let shown = case defOf n of
                Defined _ body => walk body (\leaves, tree => case tree of
                                               Leaf l => leafText leaves l
                                               Missing => "missing")
                Undefined => "undefined"
  in if n >= 4 then [shown] else shown :: describe (S n)

main : IO ()
main = do
  printLn (chain [] 0)
  printLn (chain [] 1)
  printLn (chain [] 4)
  printLn (describe 0)
