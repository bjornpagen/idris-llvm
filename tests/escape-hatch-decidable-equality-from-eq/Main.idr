-- expect: escape hatch, line 24
-- message: Builtin.believe_me
module Main

import Prelude
import Decidable.Equality
import Decidable.Decidable

-- base's `FromEq` decides equality by a type's `==` and proves both
-- answers by `believe_me`. The runtime's equality makes those proofs good
-- for a primitive type (decidable-equality-primitive); a type of the
-- user's has a `==` of the user's, which need not be equality, so a
-- program that decides its equality by `FromEq` reaches the `believe_me`,
-- and is refused there. The decision written by matching compiles
-- (near/).

data Colour = Red | Green

Eq Colour where
  Red == Red = True
  Green == Green = True
  _ == _ = False

alike : Colour -> Colour -> Bool
alike a b = isYes (decEq @{FromEq} a b)

main : IO ()
main = printLn (alike Red Green)
