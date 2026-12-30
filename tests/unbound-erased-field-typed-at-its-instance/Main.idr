-- expect-stdout: Just 1\n
module Main

import Prelude
import Data.Fin
import Data.Nat

-- Evidence held erased in a family whose key does not hold its type
-- (`Holds`, as Core.TT.Stored's arenaOf holds `(r : Fin d) -> LTE ...`):
-- a match on `Holding` binds the proof as a ghost no term fixes, which the
-- family types by its parameter `p`, no type at the family. The match reads
-- it at the instance the matched value's type states, a function type here,
-- so the proof the first bind took, passed through the second bind's
-- continuation to a reader that matches on it, is of the type that
-- continuation takes.

data Holds : Type -> Type where
  Holding : (0 _ : p) -> Holds p

0 finLT : (i : Fin n) -> LT (finToNat i) n
finLT FZ = LTESucc LTEZero
finLT (FS i) = LTESucc (finLT i)

bounded : (n : Nat) -> Maybe (Holds ((i : Fin n) -> LT (finToNat i) n))
bounded n = Just (Holding (\i => finLT i))

-- A reader of the proof, as natToFinLT reads its `prf`: it matches on it.
toFin : (x : Nat) -> (0 prf : LT x n) -> Fin n
toFin Z (LTESucc _) = FZ
toFin (S k) (LTESucc q) = FS (toFin k q)

both : Nat -> Maybe Nat
both n = do
  Holding small <- bounded (S n)
  Holding large <- bounded (S (S n))
  pure (finToNat (toFin 0 (small FZ)) + finToNat (toFin 1 (large (FS FZ))))

main : IO ()
main = printLn (both 3)
