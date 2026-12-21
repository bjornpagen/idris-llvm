module Main

-- Mutually co-recursive CAF streams form a multi-root suspension cycle whose
-- frontier grows across both streams. Checked exit teardown must detach both
-- cyclic chains iteratively on the frame stack, including at deep depths.

import Data.Stream
import Data.String

mutual
  evens : Stream Int
  evens = 0 :: Delay (map (+ 1) odds)

  odds : Stream Int
  odds = 1 :: Delay (map (+ 1) evens)

atS : Nat -> Stream Int -> Int
atS Z     (x :: _)  = x
atS (S k) (_ :: xs) = atS k xs

parseNat : String -> Nat
parseNat s = maybe Z (cast . max 0) (parseInteger {a = Integer} (trim s))

main : IO ()
main = do
  n <- parseNat <$> getLine
  printLn (atS n evens, atS n odds)
