-- expect-stdout: 12\n
module Main
import Prelude

-- The refused program without its %nomangle and %export.

twice : Int -> Int
twice n = n + n

thrice : Int -> Int
thrice n = n + n + n

main : IO ()
main = printLn (twice (thrice 2))
