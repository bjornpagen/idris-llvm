module Prog

-- Both branches of the case divide by 0 once `divide` is written in its
-- caller's place, so a crash is certain wherever control goes: no branch
-- gives the case its value, so the case ends its block where it is
-- reached, the ops around it with it, and nothing after it runs. Which
-- branch runs is read from the input, and only a pass sees the divisor.
export partial
divide : Int -> Int -> Int
divide a b = prim__div_Int a b

export partial
pick : Int -> Int
pick x = if x > 0 then divide x 0 else divide (0 - x) 0
