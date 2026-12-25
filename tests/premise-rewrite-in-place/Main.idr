module Main

-- An empty vector rewritten to a vector of two by an equation a lemma
-- Idris cannot prove terminating gives, at a length the program fixes, so
-- its type lays it out in place, two words: the re-pack into that layout
-- relies on the vector holding two cells, which the presumption tests, and
-- the run ends with the premise's crash on the input that asks for the
-- rewritten vector. A cast between two kinds of function ends there too, and
-- a list of its own whose eliminator is `partial` keeps an ordinary layout.

import Prelude
import Data.Vect

claim : (n, m : t) -> n = m
claim n m = claim n m

pairOf : Int -> Vect 2 Int
pairOf x = rewrite claim (the Nat 2) 0 in []

data Row : Type -> Nat -> Type where
  Nil : {0 a : Type} -> Row a Z
  (::) : {0 a : Type} -> {0 n : Nat} -> a -> Row a n -> Row a (S n)

partial
elimRow : {0 a : Type} -> {0 n : Nat} -> (0 p : (0 k : Nat) -> Row a k -> Type) ->
          p Z Main.Nil -> ((0 k : Nat) -> (x : a) -> (xs : Row a k) -> p k xs -> p (S k) (x :: xs)) ->
          (r : Row a n) -> p n r
elimRow p z s [] = z
elimRow p z s ((::) {n} x xs) = s n x xs (elimRow p z s xs)

unread : (0 _ : Nat) -> Int
unread = replace {p = \t => t} (claim (Nat -> Int) ((0 _ : Nat) -> Int)) cast

partial
main : IO ()
main = do
  c <- getChar
  putStrLn "start"
  case c of
    'y' => printLn (head (pairOf 1) + last (pairOf 2))
    'f' => printLn (unread 3)
    'r' => printLn (elimRow (\_, _ => Int) 0 (\_, x, _, acc => x + acc) (the (Row Int 2) [ord c, 2]))
    _ => putStrLn "kept"
