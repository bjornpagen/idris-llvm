-- expect-stdout: 6\n7\n
module Main

import Prelude
import Data.Nat

-- A proof Idris finds by search (`auto`) of a type that is no interface's:
-- `LTE` is a data type, so a value of it is a value wherever a site binds
-- or passes it, never a choice of implementation the running program
-- makes. `twice` binds the proof it was given in a `let` and passes it on
-- twice; the program compiles and runs.
headBelow : (xs : List Int) -> {auto ok : LTE 1 (length xs)} -> Int
headBelow (x :: _) = x
headBelow [] {ok = LTEZero} impossible
headBelow [] {ok = (LTESucc _)} impossible

twice : (xs : List Int) -> {auto ok : LTE 1 (length xs)} -> Int
twice xs = let p = ok in headBelow xs {ok = p} + headBelow xs {ok = p}

main : IO ()
main = do
  printLn (twice [3, 4])
  printLn (headBelow [7])
