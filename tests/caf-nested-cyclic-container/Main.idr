-- case: 0	0\n	(0, (1, (0, (1, 7))))\n
-- case: 10	10\n	(55, (1024, (55, (1024, 7))))\n
-- case: 30	30\n	(832040, (1073741824, (832040, (1073741824, 7))))\n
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

data DTree = DLeaf Int (Lazy DTree) | DNode DTree DTree

mkDag : Nat -> DTree -> DTree
mkDag Z t = t
mkDag (S k) t = let sub = mkDag k t in DNode sub sub

cycDag : Lazy DTree
cycDag = Delay (mkDag 30 (DLeaf 7 cycDag))

leftmost : DTree -> Int
leftmost (DLeaf x _) = x
leftmost (DNode l _) = leftmost l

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
    ([a, b, c], Just d) => printLn (atS n a, atS n b, atS n c, atS n d, leftmost (force cycDag))
    _ => putStrLn "bad"
