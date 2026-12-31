-- expect: elaboration, line 8 of A.idr
-- message: A.B.there is already defined
module Main

-- A goal belongs to the module that leaves it open. Only code never run reads
-- this one, so nothing but the clause in A can be refused.

import A.B
import A

main : IO ()
main = putStrLn "ran"
