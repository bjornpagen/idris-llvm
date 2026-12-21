module Main

-- Cyclic CAF streams reached through acyclic CAF containers (List and Maybe)
-- alongside an unforced cyclic CAF in the same module. Checked teardown must
-- detach shared cyclic frontiers without touching unforced CAF atoms.

import Data.Stream
import Data.String

addS : Stream Int -> Stream Int -> Stream Int
addS (x :: xs) (y :: ys) = (x + y) :: Delay (addS xs ys)

fibs : Stream Int
fibs = 0 :: Delay (1 :: Delay (addS fibs (tail fibs)))

powers : Stream Int
powers = 1 :: Delay (map (* 2) powers)

unforcedCaf : Stream Int
unforcedCaf = 7 :: Delay (map (+ 1) unforcedCaf)

cafList : Lazy (List (Stream Int))
cafList = Delay [fibs, powers, fibs]

cafOpt : Lazy (Maybe (Stream Int))
cafOpt = Delay (Just powers)

atS : Nat -> Stream Int -> Int
atS Z     (x :: _)  = x
atS (S k) (_ :: xs) = atS k xs

parseNat : String -> Nat
parseNat s = maybe Z (cast . max 0) (parseInteger {a = Integer} (trim s))

main : IO ()
main = do
  n <- parseNat <$> getLine
  case (force cafList, force cafOpt) of
    ([a, b, c], Just d) => printLn (atS n a, atS n b, atS n c, atS n d)
    _ => putStrLn "bad"
