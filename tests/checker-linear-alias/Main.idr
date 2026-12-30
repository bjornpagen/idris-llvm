-- expect-stdout: [2, 0, 0, 1, 1, 1, 0, 1, 1, 1]\n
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

part, whole, nested, bound, back : (1 t : T) -> Nat
part t = case t of { v@(N w@(N l)) => size v 0; N v@L => size v 0; v@L => size v 0 }
whole t = case t of { v@w => size v 0 }
nested t = case t of { v@(w@_) => size v 0 }
bound t = let v@(N l) = t | v@_ => size v 0 in size v 0
back t = after (case t of { v@_ => True }) t

erased : (0 e : T) -> (1 t : T) -> Nat
erased e@_ t = case t of { v@_ => size v 0 }

failing "There are 0 uses of linear name v"
  dropped : (1 t : T) -> Nat
  dropped t = case t of { v@(N l) => 1; L => 0 }

failing "Inconsistent usage of"
  one : (1 t : T) -> Nat
  one t = case t of { L => 0; v => 0 }

burn : (1 u, w : ()) -> a -> a
burn () () z = z

on : (a -> (1 u, w : ()) -> Nat) -> List a -> a -> Nat
on f _ z = f z () ()

-- The type of `z` is known only after the match on it was tried once: the
-- second try counts the uses of `w` afresh.
late : Nat
late = on (\z, u, w => case burn u (let 1 v = (case () of _ => w) in the (const () w) v) z of r => r) (case () of _ => [the Nat 1]) 1

failing "There are 2 uses of linear name w"
  twice : Nat
  twice = on (\z, u, w => case burn u (let 1 v = (case () of _ => w) in burn v w ()) z of r => r) (case () of _ => [the Nat 1]) 1

main : IO ()
main = printLn [part (N (N L)), part (N L), part L, whole (N L), nested (N L), bound (N L), bound L, back (N L), erased L (N L), late]
