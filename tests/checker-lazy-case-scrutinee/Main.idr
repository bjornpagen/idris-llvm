module Main

-- An expression where a delayed value is expected is delayed whole, a scrutinee
-- or a `let`'s value with the rest, as an argument and as a function's result.
-- A `let` around a `Delay` the program writes is outside it and is computed, as
-- an unused strict `let` is. What is computed at 1 crashes.

import Prelude

partial
boom : Int -> Int
boom 0 = 5

pick : Lazy Int -> Int
pick _ = 1

later : Lazy Int -> Int
later x = x + 1

partial
byLet, byLets, inBranch, written : Int -> Lazy Int
byLet n = let x = boom n in x + 1
byLets n = let x = boom n; y = x + n in y
inBranch 1 = let x = boom 1 in x + 1
inBranch n = n
written n = let x = boom n in Delay (x + 1)

-- Applied to two of its three arguments, an `if` is still a function.
partly : Bool -> Lazy Int -> Int
partly b = ifThenElse b 10

partial
main : IO ()
main = do
  line <- getLine
  let unused = boom (cast line)
  printLn [pick (case boom 1 of { 5 => 1; _ => 2 }), ifThenElse True 1 (if boom 1 == 5 then 2 else 3)]
  printLn [later (case boom 0 of { 5 => 10; _ => 20 }), later (if boom 0 == 5 then 30 else 40)]
  printLn [pick (byLet 1), pick (byLets 1), pick (inBranch 1), later (byLet 0), later (written 0), partly False 20]
  printLn (pick (written 1))
