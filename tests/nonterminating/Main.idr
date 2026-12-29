module Main
import Prelude

-- The verifier gives this covering loop one second of CPU time.
covering
spin : Int -> Int
spin x = spin x

main : IO ()
main = printLn (spin 0)
