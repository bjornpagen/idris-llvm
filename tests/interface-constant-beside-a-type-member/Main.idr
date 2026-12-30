-- expect-stdout: 250\n[3, 0, 64]\n64\n
module Main

import Data.Bits
import Prelude

-- A machine-number constant of a dictionary (`one` here, `zeroBits` in
-- `Bits`) is a literal, not work to run, so the dictionary stays known and
-- `Key` with it. Built as a value, it would lay out a field of no known type.
interface Has a where
  0 Key : Type
  one : a

interface Has a => Wide a where
  toKey : Nat -> Key {a}
  weight : a -> Nat

Has Bits8 where
  Key = Fin 8
  one = 255

Wide Bits8 where
  toKey _ = 3
  weight x = cast (one - x)

main : IO ()
main = do
  printLn (weight (the Bits8 5))
  printLn (map popCount [the Bits64 7, zeroBits, oneBits])
  printLn (popCount (the Int (-1)))
