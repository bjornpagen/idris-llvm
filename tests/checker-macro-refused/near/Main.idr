module Main
import Prelude

-- The refused program without the %macro.

twice : Nat -> Nat
twice n = n + n

main : IO ()
main = printLn (twice 2)
