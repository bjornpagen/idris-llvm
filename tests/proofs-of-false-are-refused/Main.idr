module Main
%default total
data Box : Nat -> Type -> Type where MkBox : (len : Nat) -> a -> Box len a
-- `Refl` gives `s`, so a constructor of its type may stand there.
get : {0 s : Type} -> (1 x : s) -> (0 eq : s = Box len a) -> a
get (MkBox _ y) Refl = y
main : IO ()
main = printLn (get (MkBox 2 (the Nat 7)) Refl)
