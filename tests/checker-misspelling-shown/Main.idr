-- expect: elaboration, line 15
-- message: Did you mean: show?
module Main
import Prelude

-- A name with no definition is refused, and the message lists the names
-- in scope spelled like it. They are found where the message is shown,
-- not where the error is thrown: an error caught on the way, as a search
-- or a unification catches many, is never shown, and what it is (an
-- undefined name, which no retry can mend) does not depend on what else
-- happens to be spelled like the name.

main : IO ()
main = do
  putStrLn (shw (the Nat 5))
