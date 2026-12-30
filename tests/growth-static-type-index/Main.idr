-- expect-stdout: 2\n
module Main

import Prelude

-- `pass`'s type argument is `tm (unwrap (wrapped xs))`, and at `tm = Tm`
-- the instance's ghost for `Tm`'s index is given `unwrap (wrapped xs)`,
-- which the frontend reads as an index at the sorts of `unwrap`'s binders:
-- `Wrap Nat`, a family nothing the program runs makes or names. The growth
-- check reads a static type argument's indices, and bounds it.
record Wrap a where
  constructor MkWrap
  unwrap : a

wrapped : List Nat -> Wrap Nat
wrapped [] = MkWrap 0
wrapped (x :: xs) = MkWrap (x + unwrap (wrapped xs))

data Tm : Nat -> Type where
  V : Tm n

interface Sized (0 tm : Nat -> Type) where
  size : tm n -> Nat

Sized Tm where
  size V = 0

pass : (0 ty : Type) -> Nat -> Nat
pass _ n = n

go : Sized tm => (xs : List Nat) -> tm 0 -> Nat
go {tm} xs t = pass (tm (unwrap (wrapped xs))) (size t + length xs)

main : IO ()
main = printLn (go {tm = Tm} [1, 2] V)
