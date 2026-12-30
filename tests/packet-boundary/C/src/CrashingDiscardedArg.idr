-- SPDX-License-Identifier: 0BSD
module CrashingDiscardedArg

import Sequence
import System.File

%default covering

partial
boom : Int -> Int
boom n = prim__div_Int n 0

-- Extra runtime argument `boom` with side-effecting/crashing evaluation: MUST NOT be elided.
copyWithBoom : (extra : Int) -> Packet a n -> List a
copyWithBoom _ Empty = []
copyWithBoom extra (Cons x xs) = x :: copyWithBoom extra xs

partial
main : IO ()
main = do
  putStrLn "before-crash"
  ignore (fflush stdout)
  printLn (copyWithBoom (boom 1) (remember [True, False]))
