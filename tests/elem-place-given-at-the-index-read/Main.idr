-- case: d	d	0\n
-- case: s	s	2\n
module Main

import Prelude
import Data.List.Elem

-- Each cause's place in the list is a proof built at the indices that fix
-- it, which holds no reference there; the match gives it at the place its
-- cause has at run time, where a proof may hold references. Given on at
-- that index, a proof that holds none is still data nothing frees, so the
-- match's result takes it as static data, and each place counts the same.

data Cause = DivisionByZero | IndexOutOfBounds | NotAString | ExitOutOfRange

causes : List Cause
causes = [DivisionByZero, IndexOutOfBounds, NotAString, ExitOutOfRange]

placeOf : (c : Cause) -> Elem c Main.causes
placeOf DivisionByZero = Here
placeOf IndexOutOfBounds = There Here
placeOf NotAString = There (There Here)
placeOf ExitOutOfRange = There (There (There Here))

depth : Elem x xs -> Nat
depth Here = 0
depth (There p) = S (depth p)

causeOf : Char -> Cause
causeOf 'd' = DivisionByZero
causeOf 'i' = IndexOutOfBounds
causeOf 's' = NotAString
causeOf _ = ExitOutOfRange

main : IO ()
main = do
  c <- getChar
  printLn (depth (placeOf (causeOf c)))
