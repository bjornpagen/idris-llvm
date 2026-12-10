-- expect: elaboration, line 18
-- message: is not a prefix operator
module Main
import Prelude

-- A backticked name with no fixity of its own is an infix operator,
-- non-associative at precedence 1. Written before its operand, as
-- `f` 5, it is no prefix operator, and the prefix side of a backticked
-- name without a fixity is refused where it is written, as a symbol with
-- no prefix fixity is. Given an infix precedence where a prefix one goes,
-- the operator would be met by the resolution of operators with one
-- operand where an infix operator takes two, an internal error.

f : Integer -> Integer
f x = x + 1

y : Integer
y = `f` 5

main : IO ()
main = printLn y
