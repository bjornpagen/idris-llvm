-- stdin: 4
-- expect-stdout: 4\n
module Main

-- An erased binder (`g`) a field's type names only beside a part no term
-- fixes (`Elem (g, k) js`, where `k` is a runtime field, so the pair is
-- no index term a declaration holds) and inside an index the constructor
-- computes (`length g`): no declaration holds it, so it is no binder of
-- the constructor, which still computes `length g` from each
-- construction's own `g`.

import Prelude
import Data.Vect
import Data.List.Elem

data T : List (List Bool, Nat) -> Type where
  J : {0 g : List Bool} -> {k : Nat} -> Elem (g, k) js -> Vect (length g) Nat -> T js

sumT : T js -> Nat
sumT (J _ v) = sum v

main : IO ()
main = do
  c <- getChar
  let n = cast {to = Nat} (ord c - ord '0')
  printLn (sumT (J {js = [([True], 1)]} {g = [True]} {k = 1} Here [n]))
