-- expect-stdout: 2\n3\n
module Main

import Prelude

-- A tuple of constraints whose first value is built over its second at
-- each call, while its second is always the one constant: `walk` at
-- `(Sz a, Sz b)` calls itself at `(Sz (Wrap b), Sz Int)`. Each value of
-- the tuple is a position of its own, as its constraints one by one would
-- be, so the first grows only by what the second is, which a constant
-- feeds: the instances are finitely many, and the program compiles and
-- runs. Read as one position, the tuple would be fed by itself, wrapped,
-- at every call.
interface Sz a where
  sz : a -> Nat

Sz Int where
  sz _ = 1

data Wrap a = MkWrap a

Sz a => Sz (Wrap a) where
  sz (MkWrap x) = S (sz x)

walk : (Sz a, Sz b) => Nat -> a -> b -> Nat
walk Z x y = sz x + sz y
walk {b} (S k) x y = walk {a = Wrap b} {b = Int} k (MkWrap y) 0

main : IO ()
main = do
  printLn (walk 0 (the Int 5) (the Int 7))
  printLn (walk 3 (the Int 5) (the Int 7))
