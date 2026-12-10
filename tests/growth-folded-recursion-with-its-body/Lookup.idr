module Lookup

import Prelude
import Data.DPair

%default covering

-- A map as a tree of known depth, traversed by an action that keeps, at
-- quantity 0, that the map made holds at every key what the action made
-- of the value there. That evidence is a type that applies `treeLookup`,
-- a recursion this module exports with its body, to the trees the
-- traversal takes apart: every type a caller sees unfolds it as far as
-- the tree's constructors go, though it compares keys by `keyEq`, which
-- Idris cannot prove ends.

public export
data Tree : Nat -> Type -> Type where
  Leaf : Int -> v -> Tree Z v
  Branch : Tree n v -> Int -> Tree n v -> Tree (S n) v

-- Two keys are equal when counting up from the first reaches the second.
keyEq : Int -> Int -> Bool
keyEq a b = if a < b then keyEq (a + 1) b else a == b

public export
treeLookup : Int -> Tree n v -> Maybe v
treeLookup k (Leaf k' v) = if keyEq k k' then Just v else Nothing
treeLookup k (Branch t1 k' t2) = if k <= k' then treeLookup k t1 else treeLookup k t2

public export
data Map : Type -> Type where
  Empty : Map v
  M : (n : Nat) -> Tree n v -> Map v

export
lookup : Int -> Map v -> Maybe v
lookup _ Empty = Nothing
lookup k (M _ t) = treeLookup k t

public export
0 Alike : (p : b -> c) -> (q : a -> c) -> Map b -> Map a -> Type
Alike p q m' m = (k : Int) -> map p (lookup k m') = map q (lookup k m)

0 TreeAlike : (p : b -> c) -> (q : a -> c) -> Tree n b -> Tree n a -> Type
TreeAlike p q t' t = (k : Int) -> map p (treeLookup k t') = map q (treeLookup k t)

0 leafAlike : {0 p : b -> c} -> {0 q : a -> c} -> {k' : Int} -> p y = q x -> TreeAlike p q (Leaf k' y) (Leaf k' x)
leafAlike same k with (keyEq k k')
  _ | True = cong Just same
  _ | False = Refl

0 branchAlike : {k' : Int} -> TreeAlike p q t1' t1 -> TreeAlike p q t2' t2 ->
                TreeAlike p q (Branch t1' k' t2') (Branch t1 k' t2)
branchAlike a1 a2 k with (k <= k')
  _ | True = a1 k
  _ | False = a2 k

treeTraverseAlike : Monad m => {0 p : b -> c} -> {0 q : a -> c} ->
                    ((x : a) -> m (Either e (Subset b (\y => p y = q x)))) -> (t : Tree n a) ->
                    m (Either e (Subset (Tree n b) (\t' => TreeAlike p q t' t)))
treeTraverseAlike f (Leaf k v) = do
  Right (Element y same) <- f v
    | Left err => pure (Left err)
  pure (Right (Element (Leaf k y) (leafAlike same)))
treeTraverseAlike f (Branch t1 k t2) = do
  Right (Element t1' a1) <- treeTraverseAlike f t1
    | Left err => pure (Left err)
  Right (Element t2' a2) <- treeTraverseAlike f t2
    | Left err => pure (Left err)
  pure (Right (Element (Branch t1' k t2') (branchAlike a1 a2)))

export
traverseAlike : Monad m => {0 p : b -> c} -> {0 q : a -> c} ->
                ((x : a) -> m (Either e (Subset b (\y => p y = q x)))) -> (t : Map a) ->
                m (Either e (Subset (Map b) (\t' => Alike p q t' t)))
traverseAlike f Empty = pure (Right (Element Empty (\_ => Refl)))
traverseAlike f (M n t) = do
  Right (Element t' alike) <- treeTraverseAlike f t
    | Left err => pure (Left err)
  pure (Right (Element (M n t') alike))
