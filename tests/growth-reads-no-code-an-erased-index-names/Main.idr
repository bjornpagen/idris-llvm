-- expect-stdout: 1\n
module Main

import Prelude
import Data.Vect

-- `grown` passes its type argument on as a pair of itself at every call, so
-- a program that ran it would ask for an instance at every depth. Here only
-- an erased index names it, the length of `xs` stuck on the erased `n`: the
-- translation reads the types of the binders of what that index applies,
-- never its code, so the growth check reads nothing more of it either.
grown : (n : Nat) -> a -> Nat
grown Z _ = 0
grown (S k) x = S (grown k (x, x))

count : (0 m : Nat) -> Vect m () -> Nat
count _ xs = length xs

go : (0 n : Nat) -> Vect (grown n ()) () -> Nat
go n xs = count (grown n ()) xs

main : IO ()
main = printLn (go 1 [()])
