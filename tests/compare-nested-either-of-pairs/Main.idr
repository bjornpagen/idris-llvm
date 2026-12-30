-- expect-stdout: LT\nLT\nGT\nTrue\n
module Main

import Prelude
import Data.Fin

-- The prelude's `Ord` of `Either` and of pairs, each given its parts as one
-- pair of constraints, at a sum five levels deep whose leaves are pairs
-- (the shape of the compiler's own `Proof.Forms.compare`). The program
-- fixes every dictionary, and the `Eq` parent of each `Ord` is read from
-- the part it came from, never from another pair's: no instance grows, and
-- each comparison is upstream's lexicographic order.

data Shape = A | B | C

Eq Shape where
  A == A = True
  B == B = True
  C == C = True
  _ == _ = False

Ord Shape where
  compare a b = compare (ix a) (ix b)
    where
      ix : Shape -> Nat
      ix A = 0
      ix B = 1
      ix C = 2

data Sign = Pos | Neg

Eq Sign where
  Pos == Pos = True
  Neg == Neg = True
  _ == _ = False

Ord Sign where
  compare Pos Pos = EQ
  compare Pos Neg = LT
  compare Neg Pos = GT
  compare Neg Neg = EQ

Glyph : Type
Glyph = (Fin 8, Fin 4)

Sum : Type
Sum = Either Shape (Either (Shape, (Fin 3, Sign)) (Either (Fin 14, Sign) (Either (Fin 14) (Either Glyph Glyph))))

main : IO ()
main = do
  printLn (compare (the Sum (Left A)) (Right (Right (Left (3, Neg)))))
  printLn (compare (the Sum (Right (Left (B, (2, Pos))))) (Right (Left (B, (2, Neg)))))
  printLn (compare (the Sum (Right (Right (Right (Right (Right (7, 3))))))) (Right (Right (Right (Right (Left (7, 3)))))))
  printLn (the Sum (Right (Right (Right (Left 9)))) == Right (Right (Right (Left 9))))
