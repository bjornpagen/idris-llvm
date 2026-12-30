-- expect-stdout: yes\nno\nyes\nno\nyes\nno\nyes\nno\nfour\nmissed\nthree\nmissed\n
module Main

import Prelude
import Data.SortedMap.Dependent
import Decidable.Equality

-- base decides the equality of two values of a primitive type by the
-- type's `==` and proves both answers by `believe_me`, which the runtime's
-- equality makes good: equal values are one value, and no proof of an
-- equation the runtime decided false ever reaches the refutation. Its
-- calls are that decision: here at Int, String, Char and Bits8, a proof
-- it gives matched (`moved`), and `lookupPrecise` reading a family at an
-- Int key by one.

decided : Dec a -> String
decided (Yes _) = "yes"
decided (No _) = "no"

data Entry : Int -> Type where
  Named : String -> Entry i

-- An entry at one key, moved to another the decision proves equal.
moved : (i, j : Int) -> Entry i -> Maybe (Entry j)
moved i j e = case decEq i j of
  Yes Refl => Just e
  No _ => Nothing

name : Maybe (Entry i) -> String
name (Just (Named s)) = s
name Nothing = "missed"

main : IO ()
main = do
  putStrLn (decided (decEq (the Int 3) 3))
  putStrLn (decided (decEq (the Int 3) (-3)))
  putStrLn (decided (decEq "abc" "abc"))
  putStrLn (decided (decEq "abc" "abd"))
  putStrLn (decided (decEq 'x' 'x'))
  putStrLn (decided (decEq 'x' 'y'))
  putStrLn (decided (decEq (the Bits8 255) 255))
  putStrLn (decided (decEq (the Bits8 0) 1))
  putStrLn (name (moved 4 4 (Named "four")))
  putStrLn (name (moved 4 5 (Named "four")))
  let table = insert 7 (Named "seven") (insert 3 (Named "three") (empty {v = Entry}))
  putStrLn (name (lookupPrecise 3 table))
  putStrLn (name (lookupPrecise 5 table))
