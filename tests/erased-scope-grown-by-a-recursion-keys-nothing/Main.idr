-- case: a-name	a\n	4\nJust 8\nNothing\n
-- case: no-input		4\nJust 8\nNothing\n
module Main

import Prelude

-- A term over a scope of names, its binders growing the scope by one, by
-- two, or by a list of names the term holds, and a traversal in any
-- applicative that recurses under binders: the scope is erased and grows
-- at each binder the recursion goes under, by a type-level `++` under a
-- list of names known only at run time, as the frontend's own traversals
-- of case trees (`traverseAlt`'s `n :: n :: vars`) and terms do. No type of
-- the traversal computes on the scope: a term has one representation
-- whatever its scope, the applicative is given a term whole, `++` matches
-- on the names, not the scope, and a literal's type is a synonym that
-- names the scope and matches on nothing (`Scoped`). So each function is
-- one instance for every scope the recursion reaches.

Scoped : List String -> Type -> Type
Scoped _ a = a

data Term : List String -> Type where
  Var : Nat -> Term vs
  Lit : Scoped vs Int -> Term vs
  Lam : (x : String) -> Term (x :: vs) -> Term vs
  Lam2 : (x, y : String) -> Term (x :: y :: vs) -> Term vs
  Lets : (xs : List String) -> Term (xs ++ vs) -> Term vs
  App : Term vs -> Term vs -> Term vs

traverseLits : Applicative f => (Int -> f Int) -> Term vs -> f (Term vs)
traverseLits g (Var i) = pure (Var i)
traverseLits g (Lit n) = Lit <$> g n
traverseLits g (Lam x b) = Lam x <$> traverseLits g b
traverseLits g (Lam2 x y b) = Lam2 x y <$> traverseLits g b
traverseLits g (Lets xs b) = Lets xs <$> traverseLits g b
traverseLits g (App a b) = App <$> traverseLits g a <*> traverseLits g b

sumLits : Term vs -> Int
sumLits (Var _) = 0
sumLits (Lit n) = n
sumLits (Lam _ b) = sumLits b
sumLits (Lam2 _ _ b) = sumLits b
sumLits (Lets _ b) = sumLits b
sumLits (App a b) = sumLits a + sumLits b

-- `n` rounds of binders deep, a literal `k + n` at the bottom.
nested : Nat -> List String -> Int -> Term vs
nested Z names k = Lit k
nested (S n) names k = Lam "x" (App (Lam2 "y" "z" (Lets names (nested n names (k + 1)))) (Var n))

positive : Int -> Maybe Int
positive n = if n > 0 then Just (n * 2) else Nothing

main : IO ()
main = do
  line <- getLine
  let names = if line == "" then [] else [line, line]
  let t = the (Term []) (nested 3 names 1)
  printLn (sumLits t)
  printLn (map sumLits (traverseLits positive t))
  printLn (map sumLits (traverseLits positive (the (Term []) (nested 2 names (-5)))))
