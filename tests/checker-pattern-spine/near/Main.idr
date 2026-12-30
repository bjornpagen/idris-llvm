-- expect-stdout: 3\n
module Main

pick : {0 f : Nat -> Nat -> Nat} -> ((x, y, z : Nat) -> f x z = x) ->
       ((x, y, z : Nat) -> f z x = z) -> Nat
pick _ _ = 3

main : IO ()
main = printLn (pick (\x,y,z => Refl) (\x,y,z => Refl))
