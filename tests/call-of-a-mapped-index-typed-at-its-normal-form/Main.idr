-- case: a	a\n	1\n
-- case: b	b\n	2\n
module Main

-- A call whose result's index is a function of the indices it is given:
-- `elemMap E` proves `Elem (E x) (map E xs)`, here at `xs = [A, B]`, which
-- Idris checks as `Elem (E x) [E A, E B]`. The call's value is of the type
-- Idris checked of it, read once where the call is written; the callee's
-- result with its levels given those constants would leave `map E [A, B]`
-- a stuck term no comparison relates to the list it computes, and
-- idris-llvm refused the program at its frontend's module so. The
-- record's proof of each member is the shape our own specification gives
-- its exit statuses (Spec.Runtime.Endings), where self-hosting met it.

import Prelude
import Data.List1
import Data.List.Elem

%default total

record Closed (a : Type) where
  constructor MkClosed
  every : List1 a
  complete : (x : a) -> Elem x (forget every)

data U = A | B

data F = R | E U

us : Closed U
us = MkClosed
  { every = A ::: [B]
  , complete = \case
      A => Here
      B => There Here
  }

fs : Closed F
fs = MkClosed
  { every = R ::: map E (forget us.every)
  , complete = \case
      R => Here
      E u => There (elemMap E (us.complete u))
  }

main : IO ()
main = do
  s <- getLine
  printLn (elemToNat (fs.complete (if s == "a" then E A else E B)))
