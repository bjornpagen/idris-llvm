-- stdin:
-- expect-stdout: 7\n8\n
module Main

-- A value whose type is indexed by a proof of a numbered family (`LTE`,
-- numbered by its left index), passed through functions whose types name
-- the proof: the index a call gives the callee's ghost, read off the
-- binder's type, must be the index the argument's own type reads, given a
-- literal proof and a proof that is the caller's own ghost.

import Prelude
import Data.Nat

data Tagged : LTE a b -> Type where
  Tag : Int -> Tagged p

same : (0 p : LTE 3 5) -> Tagged p -> Tagged p
same _ t = t

-- The caller's own ghost passed on.
passed : (0 q : LTE 3 5) -> Tagged q -> Tagged q
passed q t = same q t

-- A proof computed at the call.
untag : Tagged p -> Int
untag (Tag i) = i

main : IO ()
main = do
  printLn (untag (same (lteAddRight 3) (Tag 7)))
  printLn (untag (passed (lteAddRight 3) (Tag 8)))
