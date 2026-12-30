-- expect-stdout: 3\n
module Main

-- The refused program at the index no constructor builds.

import Prelude

%default total

data Tag = A | B

data Only : Tag -> Type where
  OnlyB : Only B

probe : Either (Only A) Nat -> Nat
probe (Right n) = n

main : IO ()
main = printLn (probe (Right 3))
