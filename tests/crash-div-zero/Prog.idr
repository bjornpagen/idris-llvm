module Prog

-- An Integer's quotient is unused; the division must still crash, before
-- anything after it is printed: a crash is an effect, kept in order. It
-- crashes exactly when the divisor is 0, whether that is read at run time
-- or written in a closed call.
export partial
divide : Integer -> Integer -> Int
divide a b = let q = prim__div_Integer a b in 3

export partial
result : Int
result = divide 10 0
