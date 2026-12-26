-- expect: elaboration, line 11
-- message: turn is not total
module Main

%default total

more : Nat
more = 9

-- The first call decreases one, but the second permutes them for ever.
turn : (kind, a, b, c : Nat) -> Nat
turn 0 (S a) b c = turn more b a c
turn 1 a b c = turn more b c a
turn _ a _ _ = a

covering
main : IO ()
main = printLn (turn 0 1 2 3)
