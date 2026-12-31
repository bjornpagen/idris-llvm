-- expect: cycle, line 2 of B.idr
-- message: A -> B -> A
module Main
import A
