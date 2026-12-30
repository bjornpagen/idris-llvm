-- case: empty-line	\n	2\n
-- case: three-letters	abc\n	5\n
module Main

-- A constructor's erased binder named only in a field's type, at a
-- position of a record whose parameter types only an erased field:
-- `SizeOf`'s `xs` chooses nothing at run time, so the type `SizeOf above`
-- holds `above` as written, an index of its family all the same, and the
-- constructor `MkBase` keeps `above` as the ghost that index names, given
-- `[0, 1]` as written where `baseOf` builds one, so the program compiles
-- and runs as written.

import Prelude

%default total

record SizeOf (xs : List Nat) where
  constructor MkSizeOf
  size : Nat
  0 hasLength : length xs = size

two : SizeOf [0, 1]
two = MkSizeOf 2 Refl

record Run (vs : List Nat) where
  constructor MkRun
  items : List Nat

record Base (vs : List Nat) where
  constructor MkBase
  {0 above : List Nat}
  aboveSize : SizeOf above
  run : Run vs

baseOf : Run vs -> Base vs
baseOf r = MkBase two r

main : IO ()
main = do
  line <- getLine
  let b = baseOf (MkRun {vs = [1]} [length line])
  printLn (b.aboveSize.size + sum b.run.items)
