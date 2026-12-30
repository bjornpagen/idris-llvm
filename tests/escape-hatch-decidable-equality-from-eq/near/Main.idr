-- expect-stdout: False\n
module Main

import Prelude
import Decidable.Equality
import Decidable.Decidable

-- Its parent's program, with the decision of `Colour`'s equality written
-- by matching, whose proofs are the constructors'.

data Colour = Red | Green

redIsNotGreen : Red = Green -> Void
redIsNotGreen Refl impossible

greenIsNotRed : Green = Red -> Void
greenIsNotRed Refl impossible

DecEq Colour where
  decEq Red Red = Yes Refl
  decEq Green Green = Yes Refl
  decEq Red Green = No redIsNotGreen
  decEq Green Red = No greenIsNotRed

alike : Colour -> Colour -> Bool
alike a b = isYes (decEq a b)

main : IO ()
main = printLn (alike Red Green)
