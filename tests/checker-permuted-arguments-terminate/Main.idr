-- expect-stdout: 2\n
module Main

%default total

more : Nat
more = 9

-- Every call decreases one argument and permutes them all, so every loop ends.
-- A check that keeps each order the calls can bring them in keeps ten factorial.
turn : (kind, a, b, c, d, e, f, g, h, i, j : Nat) -> Nat
turn 0 (S a) b c d e f g h i j = turn more b a c d e f g h i j
turn 1 (S a) b c d e f g h i j = turn more b c d e f g h i j a
turn _ a _ _ _ _ _ _ _ _ _ = a

main : IO ()
main = printLn (turn 0 1 2 3 4 5 6 7 8 9 10)
