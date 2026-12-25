-- expect: elaboration
-- message: Inconsistent usage of
module Main
%default total
data T = A | B | C

count : (1 x : T) -> Nat
count x = case x of { A => 0; y => 0 }

main : IO ()
main = printLn (count C)
