-- case: 0	0	125250\n0\n0\n
-- case: 5	5	125250\n125250\n15687562500\n
-- case: 9	9	125250\n405450\n164389702500\n
-- case: minus-one	/	125250\n0\n0\n
module Main

-- A sum of naturals, 500 levels deep, `tri 500` and `tri m` with m read at
-- run time; both run at run time, a closed call as any other. Each
-- `+` is Nat's plus and `printLn` shows through natToInteger: both are
-- arithmetic on Nat's representation, a big, so the program neither
-- recurses once per unit (natToInteger of 125250 would overflow the
-- stack) nor takes time quadratic in the sum.

import Prelude

tri : Nat -> Nat
tri Z = Z
tri (S k) = S k + tri k

main : IO ()
main = do
  c <- getChar
  let m = the Nat (cast (the Int (cast (ord c) - 48)) * 100)
  printLn (tri 500)
  printLn (tri m)
  printLn (tri m * tri m)
