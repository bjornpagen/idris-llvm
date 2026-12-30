-- SPDX-License-Identifier: 0BSD
module UnicodeWorkers

import System

%default total

workerα : Nat -> Nat
workerα Z = 10
workerα (S n) = S (workerα n)

workerβ : Nat -> Nat
workerβ Z = 20
workerβ (S n) = S (workerβ n)

main : IO ()
main = do
  args <- getArgs
  let k = length args
  putStrLn ("left:λ:" ++ show (workerα k))
  putStrLn ("right:π:" ++ show (workerβ k))
