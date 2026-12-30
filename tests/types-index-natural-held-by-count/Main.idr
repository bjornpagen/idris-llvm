-- stdin:
-- expect-stdout: 0\n
module Main

-- A type whose index is a closed natural doubled 64 times, 2^64. The
-- checker's evaluator holds a closed natural by its count, so normalising
-- the type, as the frontend does to read every definition it reaches,
-- costs the count's digits; a natural held as its chain of successors
-- would cost 2^64 steps, and the compile would never end. The doubling is
-- `2 * capacity d`: each step names its recursion once.

import Prelude
import Data.Fin

capacity : Nat -> Nat
capacity Z = 1
capacity (S d) = 2 * capacity d

Address : Type
Address = Fin (capacity 64)

first : Address
first = FZ

main : IO ()
main = printLn (finToNat first)
