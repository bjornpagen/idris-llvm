-- expect: elaboration, line 10
module Main

-- Skipping y selects two binders. Their order in the second use is reversed.
pick : {0 f : Nat -> Nat -> Nat} -> ((x, y, z : Nat) -> f x z = x) ->
       ((x, y, z : Nat) -> f z x = x) -> Nat
pick _ _ = 3

main : IO ()
main = printLn (pick (\x,y,z => Refl) (\x,y,z => Refl))
