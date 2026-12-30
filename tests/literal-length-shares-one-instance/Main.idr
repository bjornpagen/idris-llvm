-- expect-stdout: ([0, 1, 2], 3000)\n
module Main

-- A length written as a number takes one instance of `fins`, the one every
-- other length takes. An instance for each number below it would give the
-- functions stored here types that never meet.

import Data.Fin

fins : (n : Nat) -> List (Fin n)
fins 0 = []
fins (S k) = FZ :: map FS (fins k)

main : IO ()
main = printLn (map finToNat (fins 3), length (fins 3000))
