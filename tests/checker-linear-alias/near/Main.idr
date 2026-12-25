module Main
%default total
data T : Type where
  L : T
  N : (1 l : T) -> T

size : (1 t : T) -> Nat -> Nat
size L n = n
size (N l) n = size l (S n)

after : (1 _ : Bool) -> (1 t : T) -> Nat
after True t = size t 0
after False t = size t 1

part, whole, bound, back : (1 t : T) -> Nat
part t = case t of { v@(N w@(N l)) => size v 0; N v@L => size v 0; v@L => size v 0 }
whole t = case t of { v@w => size v 0 }
bound t = let v@(N l) = t | v@_ => size v 0 in size v 0
back t = after (case t of { v@_ => True }) t

main : IO ()
main = printLn [part (N (N L)), part (N L), part L, whole (N L), bound (N L), bound L, back (N L)]
