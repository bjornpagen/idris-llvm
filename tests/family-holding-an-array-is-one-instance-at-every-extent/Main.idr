-- stdin: 1\n
-- expect-stdout: p1:\nq1:10,11,12,13,14,15\n
module Main

-- A family whose one field is an array of its index's extent: the field is
-- the family's buffer, which carries its own size, so the family's layout
-- reads no extent and a value of it is laid out alike at every index.
-- `psay` takes one apart at the indices 0 and 6, each known where it is
-- called, and is one function: a key holds only the indices a layout
-- reads, and the frontend reads the family's layout as the
-- lowering does. The records are built from the input.

import Prelude
import Array
import Data.String

data Pack : Nat -> Type -> Type where
  MkPack : String -> Array [<n] e -> Pack n e

seededPack : Int -> (n : Nat) -> String -> Pack n Int
seededPack k n name = MkPack name (tabulate [<n] (\i => case i of [<j] => k * 10 + cast (finToNat j)))

psay : Pack n Int -> String
psay (MkPack name x) = name ++ ":" ++ joinBy "," (map show (toList x))

main : IO ()
main = do
  input <- getLine
  let k : Int = cast input
  putStrLn (psay (seededPack k 0 ("p" ++ show k)))
  putStrLn (psay (seededPack k 6 ("q" ++ show k)))
