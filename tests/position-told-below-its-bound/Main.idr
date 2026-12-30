-- stdin: 42\n3\n97\n250\n
-- expect-stdout: 45\n47\n
module Main

-- A position among 100, a `Fin 100`, is one word, and its type states that
-- the word lies below 100. LLVM is told that range, which only the type
-- holds: the function the lowering makes of `up` is told it of the
-- position it takes and of the one it gives. `up` steps round its count in
-- tail position, a loop, and is a recursion called from outside it, so it
-- stays a function of its own; every position and count comes from the
-- input, so no call is made again at a constant. The program prints the
-- position each walk reaches.

import Prelude
import Data.Fin

%default total

-- One place higher, the last wrapping round to the first.
next : Fin 100 -> Fin 100
next i = case natToFin (S (finToNat i)) 100 of
  Just j => j
  Nothing => FZ

-- The position `k` places above `i`, wrapping round.
up : Fin 100 -> Nat -> Fin 100
up i Z = i
up i (S k) = up (next i) k

-- The position a line names, its number taken modulo 100.
positionOf : String -> Fin 100
positionOf line = case natToFin (integerToNat (mod (cast line) 100)) 100 of
  Just i => i
  Nothing => FZ

main : IO ()
main = do
  a <- getLine
  j <- getLine
  b <- getLine
  k <- getLine
  printLn (finToNat (up (positionOf a) (cast j)))
  printLn (finToNat (up (positionOf b) (cast k)))
