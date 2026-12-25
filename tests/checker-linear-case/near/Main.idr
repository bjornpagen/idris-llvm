module Main
%default total
data T = A | B | C

consume : (1 y : T) -> Nat
consume A = 1
consume B = 2
consume C = 3

count : (1 x : T) -> Nat
count x = case x of { A => 0; y => consume y }

main : IO ()
main = printLn (count C)
