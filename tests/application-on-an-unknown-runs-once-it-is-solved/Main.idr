-- expect-stdout: 3\n
module Main

-- The first vector's length is `h k`, a function that matches on its
-- argument applied to the unknown k, which only the second vector fixes,
-- at k = 2, where `h k` is 3: the program checks, and prints `h k`.

import Prelude
import Data.Vect

h : Nat -> Nat
h Z = 1
h (S m) = S (S m)

pairUp : (k : Nat) -> Vect (h k) () -> Vect k () -> Nat
pairUp k _ _ = h k

main : IO ()
main = printLn (pairUp _ [(), (), ()] [(), ()])
