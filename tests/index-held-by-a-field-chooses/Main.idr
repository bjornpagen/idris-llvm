-- expect-stdout: 2\n7\n
module Main

-- A family index a constructor holds as a field, and which an erased
-- proof's type names too (`fits : LTE n n`), is an index of the family:
-- the constructor takes a value there, so the position is no parameter
-- that types only erased fields. Read as one that chooses nothing, the
-- family would keep no index where the constructor binds one, and the
-- module would not verify.

import Prelude
import Data.Nat

data V : Nat -> Type -> Type where
  MkV : (n : Nat) -> (0 fits : LTE n n) -> (fill : a) -> (cells : List a) -> V n a

size : V n a -> Nat
size (MkV n _ _ _) = n

fillOf : V n a -> a
fillOf (MkV _ _ x _) = x

main : IO ()
main = do
  printLn (size (MkV 2 (LTESucc (LTESucc LTEZero)) (the Int 7) []))
  printLn (fillOf (MkV 0 LTEZero (the Int 7) [1, 2]))
