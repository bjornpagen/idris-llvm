-- expect-stdout: 2\n
module Main

import Prelude
import Data.List.Quantifiers

-- base's mapProperty over a family whose value matches on the element:
-- `\t => Ix (sortOf t)` in, `\t => Maybe (Ix (sortOf t))` out, as the
-- frontend's Types.atOperands maps Just over its operands (`ghostSort`).
-- mapProperty's recursion passes both families on to itself as they are.
-- sortOf's match on the family's argument takes one of its two
-- alternatives wherever an instance applies the family, so the family's
-- value computes nothing the growth check does not bound, and the program
-- compiles.
data Sort = SA | SB

data Ix : Sort -> Type where
  IA : Ix SA
  IB : Nat -> Ix SB

data Tag = TA | TB

sortOf : Tag -> Sort
sortOf TA = SA
sortOf TB = SB

count : All (\t => Maybe (Ix (sortOf t))) ts -> Nat
count [] = 0
count (Just _ :: rest) = S (count rest)
count (Nothing :: rest) = count rest

given : {0 ts : List Tag} -> All (\t => Ix (sortOf t)) ts -> Nat
given ops = count (mapProperty Just ops)

main : IO ()
main = printLn (given {ts = [TA, TB]} [IA, IB 3])
