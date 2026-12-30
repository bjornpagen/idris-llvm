-- SPDX-License-Identifier: 0BSD
module DelayedErased

%default total

data Tag : Nat -> Type where
  MkTag : (v : Nat) -> {0 pf : v = v} -> Tag v

readDelayed : (t : Tag n) -> (0 _ : n = n) -> Nat
readDelayed (MkTag v) _ = v

main : IO ()
main = printLn (readDelayed (MkTag 42 {pf = Refl}) Refl)
