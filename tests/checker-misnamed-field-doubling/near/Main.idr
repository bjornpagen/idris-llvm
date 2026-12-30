-- expect-stdout: 0\n
module Main

-- Only the first argument gives `g` its `k`, so the second, refused before
-- the first is known, is checked again after it.
at : (t : Nat -> Type) -> (t 0 -> Nat) -> Nat
at t f = 0

main : IO ()
main = printLn (at (\n => {k : Nat} -> Nat -> Nat) (\g => g {k = 1} 2))
