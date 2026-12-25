-- expect: cycle: A -> B -> A
-- message: where: B.idr:2:1
module Main
import A
