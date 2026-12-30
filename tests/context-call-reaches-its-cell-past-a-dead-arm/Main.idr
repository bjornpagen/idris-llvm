-- case: empty		0\n
-- case: hello	hello\n	5\n
module Main

import Prelude

-- mk's self call stands in tail position modulo the cell C it fills, and
-- show x runs after the call, before the cell: inlined, it compares two
-- constant precedences inside a join point, and the comparison's match has
-- an arm that ends the process. Only the end lies ahead of that arm,
-- wherever it stands, so nothing is given up there, and the call's result
-- goes into its cell alone.
data L = N | C L String

mk : Nat -> Int -> L
mk Z x = N
mk (S f) x = C (mk f (x + 1)) (show x)

size : L -> Nat
size N = 0
size (C rest _) = S (size rest)

main : IO ()
main = do
  s <- getLine
  printLn (size (mk (length s) 1))
