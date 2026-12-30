-- stdin: 4
-- expect-stdout: 5\n7\n11\n
module Main

-- A match on a constructor's runtime field (`Leveled k (InNormal t)`)
-- beside a proof whose type an index equation ties to that field
-- (`LeveledWithin : LTE k n -> SignedWithin n (Leveled k t)`): Idris's
-- case tree matches the proof's erased copy of the field (`t`, which the
-- equation fixes inside `Leveled`) against `InNormal` again. The path to
-- that match already found the field, so the match takes its one
-- alternative with no run-time test.

import Prelude
import Data.Nat
import Data.Vect

data Norm : Nat -> Type where
  InNormal : Nat -> Norm k
  Unnormalised : Nat -> Norm k
  WithNormal : Nat -> Nat -> Norm k

data SignedType : Type where
  Unleveled : Nat -> SignedType
  Leveled : (k : Nat) -> Norm k -> SignedType

data SignedWithin : Nat -> SignedType -> Type where
  ClosedWithin : SignedWithin n (Unleveled t)
  LeveledWithin : LTE k n -> SignedWithin n (Leveled k t)

prefixOf : (k : Nat) -> (0 _ : LTE k n) -> Vect n a -> Vect k a
prefixOf Z _ _ = []
prefixOf (S k) (LTESucc le) (x :: xs) = x :: prefixOf k le xs

resultOver : Vect n Nat -> (t : SignedType) -> (0 _ : SignedWithin n t) -> Nat
resultOver vs (Unleveled t) _ = t
resultOver vs (Leveled k (InNormal t)) (LeveledWithin within) = t + sum (prefixOf k within vs)
resultOver vs (Leveled k (WithNormal _ t)) (LeveledWithin within) = t * 2 + sum (prefixOf k within vs)
resultOver vs t@(Leveled _ _) within = 7

main : IO ()
main = do
  c <- getChar
  let n = cast {to = Nat} (ord c - ord '0')
  printLn (resultOver [1, 2] (Leveled 1 (InNormal n)) (LeveledWithin (LTESucc LTEZero)))
  printLn (resultOver [1, 2] (Leveled 1 (Unnormalised n)) (LeveledWithin (LTESucc LTEZero)))
  printLn (resultOver [1, 2] (Leveled 2 (WithNormal n n)) (LeveledWithin (LTESucc (LTESucc LTEZero))))
