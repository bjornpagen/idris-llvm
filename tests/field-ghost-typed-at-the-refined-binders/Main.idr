-- case: five	5\n	not three\n
-- case: three	3\n	three\n
-- case: zero	0\n	not three\n
module Main

-- `decEq` on naturals (base's DecEq Nat) builds its proof with
-- decEqCong, whose `Yes prf` passes the field `prf` erased to `cong`: the
-- field's own term, read off the matched value, is of Equal at the binders
-- the match refined the value to (Nat and Nat), which states more than the
-- field's type at the ghosts the match binds. Each answer prints which way
-- the decision went.
--
-- A fuzzer found it: the frontend's module was refused where it was
-- read, the read's type the frontend's view of the field.

import Prelude
import Decidable.Equality

answer : Nat -> String
answer n = case decEq n 3 of
  Yes _ => "three"
  No _ => "not three"

main : IO ()
main = do
  input <- getLine
  putStrLn (answer (cast input))
