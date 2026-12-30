-- case: empty		[(0, 1)]\nTrue\n[]\nTrue\nFalse\n
-- case: one	a\n	False\nFalse\nFalse\n
module Main

-- Two walks of bodies whose leaves are held in one of two forms, the
-- second inside the callback the first is given: each callback is
-- polymorphic in the form, so each is a member of its type's choice. The
-- outer callback holds the second body and the scope it is over, a value
-- whose type names another value the callback holds, which no index of
-- the callback's type is: the member holds both, the body's type over the
-- scope it holds.

import Prelude

data Live : List Nat -> Type where
  MkLive : Nat -> Live vs

data Stored : List Nat -> Type where
  MkStored : String -> Stored vs

data Tree : (List Nat -> Type) -> List Nat -> Type where
  Leaf : t vs -> Tree t vs
  Node : Nat -> List (Tree t vs) -> Tree t vs
  Missing : Tree t vs

record Leaves (t : List Nat -> Type) where
  constructor MkLeaves
  leafHead : {0 vs : List Nat} -> t vs -> IO Nat

data Body : List Nat -> Type where
  LiveBody : Tree Live args -> Body args
  StoredBody : Tree Stored args -> Body args

liveHead : Live vs -> IO Nat
liveHead (MkLive n) = pure n

storedHead : Stored vs -> IO Nat
storedHead (MkStored s) = pure (length s)

walk : Body args -> ({0 t : List Nat -> Type} -> Leaves t -> Tree t args -> IO r) -> IO r
walk (LiveBody tree) k = k (MkLeaves liveHead) tree
walk (StoredBody tree) k = k (MkLeaves storedHead) tree

mutual
  matchingAll : {0 t, t' : List Nat -> Type} -> {args, args' : List Nat} ->
                Leaves t -> Leaves t' -> List (Nat, Nat) ->
                List (Tree t args) -> List (Tree t' args') -> IO (Maybe (List (Nat, Nat)))
  matchingAll lv lv' ms [] [] = pure (Just ms)
  matchingAll lv lv' ms (a :: as) (b :: bs) = do
    Just ms <- matching lv lv' ms a b
      | Nothing => pure Nothing
    matchingAll lv lv' ms as bs
  matchingAll _ _ _ _ _ = pure Nothing

  matching : {0 t, t' : List Nat -> Type} -> {args, args' : List Nat} ->
             Leaves t -> Leaves t' -> List (Nat, Nat) ->
             Tree t args -> Tree t' args' -> IO (Maybe (List (Nat, Nat)))
  matching lv lv' ms (Leaf l) (Leaf l') = do
    a <- leafHead lv l
    b <- leafHead lv' l'
    pure (if a == b then Just ms else Nothing)
  matching lv lv' ms (Node p as) (Node p' bs) = matchingAll lv lv' ((p, p') :: ms) as bs
  matching _ _ ms Missing Missing = pure (Just ms)
  matching _ _ _ _ _ = pure Nothing

data Def : Type where
  Defined : (info : String) -> (args : List Nat) -> Body args -> Def
  Undefined : Def

defOf : Nat -> Maybe Def
defOf 0 = Just (Defined "zero" [0] (LiveBody (Node 0 [Leaf (MkLive 3)])))
defOf 1 = Just (Defined "one" [1, 2] (StoredBody (Node 1 [Leaf (MkStored "abc")])))
defOf 2 = Just (Defined "two" [] (LiveBody Missing))
defOf 3 = Just Undefined
defOf _ = Nothing

same : Nat -> Nat -> IO Bool
same n n' = do
  Just (Defined _ args body) <- pure (defOf n)
    | _ => pure False
  Just (Defined _ args' body') <- pure (defOf n')
    | _ => pure False
  Just ms <- walk body (\lv, ct => walk body' (\lv', ct' => matching lv lv' [] ct ct'))
    | Nothing => pure False
  printLn ms
  pure True

main : IO ()
main = do
  x <- getLine
  let n = length x
  printLn !(same n (S n))
  printLn !(same (S (S n)) (S (S n)))
  printLn !(same n (S (S (S n))))
