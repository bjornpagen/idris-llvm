-- expect: elaboration
-- message: 0 uses of linear name v
module Main
%default total
data T : Type where
  L : T
  N : (1 l : T) -> T

count : (1 t : T) -> Nat
count t = case t of { v@(N l) => 1; L => 0 }

main : IO ()
main = printLn (count (N L))
