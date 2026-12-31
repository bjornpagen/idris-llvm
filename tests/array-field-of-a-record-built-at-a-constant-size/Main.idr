-- stdin: 1\n
-- expect-stdout: p1:\nq1:10,11,12,13,14,15\n
module Main

-- A record whose array field is built by a function of its size, called at
-- a constant: 0, an empty tabulate held in a record, and 6. Once the size
-- is known, the constructor's field, a fresh buffer whose type leaves its
-- extent `?`, is as long as the record's binder says: the extent the
-- tabulation's empty destination states, the own term of the natural it
-- was sized by, is the binder's constant, one term, which the
-- constructor's verifier reads. The empty array prints its record's name
-- alone. `psay` takes the record apart at both sizes and is one function:
-- the array carries its own size, so the layout reads no extent, and a key
-- holds only the indices a layout reads.
--
-- prop-programs found it as seededPack k 0 in a record of a seed's program,
-- and at 6 once a thawed record's array was no longer refused.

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
