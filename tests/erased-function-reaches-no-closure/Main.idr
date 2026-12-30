-- case: a	a\n	1\n1234\n
-- case: b	b\n	2\n1234\n
-- case: other	other\n	0\n6170\n
module Main

-- What Idris erased is no value of the module, so a ghost reaches nothing
-- at run time: an erased argument of a function type (elemMap's function,
-- Accessible's relation) is no closure past the higher stage, where
-- idr-defunctionalize has made each closure a sum. Each input's position
-- in an Elem built through elemMap prints, then a number through a
-- recursion on Accessible LT.
--
-- The self host found it: the dialect's specification (compiler/spec,
-- Spec/Runtime/Endings.idr's closed sets, Spec/Generator/Render.idr's
-- decimal) was refused for the ghosts' function types.

import Prelude
import Data.List
import Data.List.Elem
import Data.Nat
import Control.WellFounded

data Inner = A | B

data Outer = Other | Wrap Inner

inners : List Inner
inners = [A, B]

innerElem : (i : Inner) -> Elem i Main.inners
innerElem A = Here
innerElem B = There Here

-- elemMap's function is erased: a ghost of a function type.
outerElem : (o : Outer) -> Elem o (Other :: map Wrap Main.inners)
outerElem Other = Here
outerElem (Wrap i) = There (elemMap Wrap (innerElem i))

position : Elem x xs -> Nat
position Here = 0
position (There e) = S (position e)

-- Accessible's relation is erased: a ghost of a function type.
heldBelow : (k, q : Nat) -> Nat
heldBelow k q = minus k (minus k q)

0 minusAtMost : (k, j : Nat) -> LTE (minus k j) k
minusAtMost Z _ = LTEZero
minusAtMost (S k) Z = reflexive
minusAtMost (S k) (S j) = lteSuccRight (minusAtMost k j)

0 heldIsBelow : (k, q : Nat) -> LT (heldBelow k q) (S k)
heldIsBelow k q = LTESucc (minusAtMost k (minus k q))

digits : (m : Nat) -> (0 _ : Accessible LT m) -> List Char -> List Char
digits Z _ out = out
digits m@(S k) (Access rec) out =
  let i = natToInteger m
      d = integerToNat (i `div` 10)
  in digits (heldBelow k d) (rec (heldBelow k d) (heldIsBelow k d))
            (chr (48 + cast (i `mod` 10)) :: out)

decimal : Nat -> String
decimal Z = "0"
decimal n = pack (digits n (wellFounded n) [])

main : IO ()
main = do
  input <- getLine
  let o = case input of
            "a" => Wrap A
            "b" => Wrap B
            _ => Other
  putStrLn (decimal (position (outerElem o)))
  putStrLn (decimal (cast (length input) * 1234))
