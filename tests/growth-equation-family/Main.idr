-- expect-stdout: 0\n
module Main

import Prelude

-- `Summed`'s equation is `unwrap (wrapped xs)`, stuck on the erased `xs`,
-- so the frontend reads it as an index at the sorts of `unwrap`'s binders
-- at its arguments when it reads `T`'s constructors: `Wrap Nat`, a family
-- nothing the program runs makes or names. The growth check bounds it
-- through the equation, which runs nowhere.
record Wrap a where
  constructor MkWrap
  unwrap : a

wrapped : List Nat -> Wrap Nat
wrapped [] = MkWrap 0
wrapped (x :: xs) = MkWrap (x + unwrap (wrapped xs))

data T : Nat -> Type where
  None : T 0
  Summed : (0 xs : List Nat) -> T (unwrap (wrapped xs))

size : T n -> Nat
size None = 0
size (Summed _) = 1

main : IO ()
main = printLn (size None)
