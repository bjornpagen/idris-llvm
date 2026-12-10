-- expect: pragma, line 11
-- message: %nomangle
module Main
import Prelude

-- `%export` names a function's symbol for a foreign language to call, and
-- `%nomangle` is its old spelling. This compiler has no foreign interface,
-- so either is refused where it is written, as the pragma it is: the first
-- in the source is the one named.

%nomangle "C:thrice"
thrice : Int -> Int
thrice n = n + n + n

%export "C:twice"
twice : Int -> Int
twice n = n + n

main : IO ()
main = printLn (twice (thrice 2))
