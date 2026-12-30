-- stdin:
-- expect-stdout: 1\n
module Main

import Prelude

-- A constructor whose field's index a function computes from another
-- field (`Bind`'s body is at `kindOf i :: s`, as `Lam`'s body is at
-- `inputKind input :: s`), built with that field a constant: the index
-- the field's type gives there is no stuck application over the constant,
-- which may compute, but a position no type fixes.

data K = V | W

data In = ValueIn Nat | WorldIn

kindOf : In -> K
kindOf (ValueIn _) = V
kindOf WorldIn = W

data T : List K -> Type where
  Leaf : T s
  Bind : (i : In) -> T (kindOf i :: s) -> T s
  Seq : T s -> T s -> T s

size : T s -> Nat
size Leaf = 0
size (Bind _ b) = S (size b)
size (Seq a b) = size a + size b

mk : T s -> T s
mk t = Bind WorldIn (let u = Leaf in Seq u u)

main : IO ()
main = printLn (size {s = []} (mk Leaf))
