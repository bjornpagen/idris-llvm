-- case: empty-line	\n	0\n
-- case: three-letters	abc\n	4\n
module Main

-- An array of numerals as a type's index: `Within xs` is indexed by the
-- vector `xs` itself, whose type fixes its extent and its elements' bound,
-- a family applied to a constant (`Fin 3`). The family's index is a ghost
-- of that type at its open view, every index `?`, and the value's own term,
-- of its closed type, fills it, so the program compiles and runs as
-- written, the extent and the bound read off the value where it is read.

import Prelude
import Array
import Data.Fin

data Within : Vector 2 (Fin 3) -> Type where
  MkWithin : Nat -> Within xs

within : (xs : Vector 2 (Fin 3)) -> Within xs
within xs = MkWithin (finToNat (xs !! [<FZ]) + finToNat (xs !! [<FS FZ]))

unwithin : Within xs -> Nat
unwithin (MkWithin n) = n

main : IO ()
main = do
  line <- getLine
  let k = length line
      xs = tabulate [<2] (\[<i] => if k > 2 then last else FZ)
  printLn (unwithin (within xs))
