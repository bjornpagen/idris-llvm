-- stdin:
-- expect-stdout: 1\n
module Main

-- A constructor's field of a type indexed by 2^64, as the frontend's own
-- `Heading` holds an `Address`. The checker checks every data type for
-- strict positivity, taking each field's type apart: its evaluator holds
-- the index by its count, which holds no name, so the check answers from
-- the count at once; taken apart a successor at a time, the index would
-- cost 2^64 steps, and the check would never end.

import Prelude
import Data.Fin

capacity : Nat -> Nat
capacity Z = 1
capacity (S d) = 2 * capacity d

Address : Type
Address = Fin (capacity 64)

data Heading = Headless | HeadedBy Address

number : Heading -> Nat
number Headless = 0
number (HeadedBy a) = S (finToNat a)

main : IO ()
main = printLn (number (HeadedBy FZ))
