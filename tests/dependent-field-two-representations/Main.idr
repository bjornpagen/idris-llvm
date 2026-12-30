-- expect-stdout: 5\n'x'\n
module Main

import Prelude

-- Held's field is a `Box n` at the index its constructor binds: an `Int`
-- at zero and a `Char` past it, a representation per value of `n`. Each
-- value the program gives `n` lays Held's constructor out at the one
-- representation `Box n` reduces to there.

Box : Nat -> Type
Box Z = Int
Box (S _) = Char

data Held : Nat -> Type where
  MkHeld : {0 n : Nat} -> Box n -> Held n

atZero : Held 0 -> Int
atZero (MkHeld x) = x

atOne : Held 1 -> Char
atOne (MkHeld c) = c

main : IO ()
main = do
  printLn (atZero (MkHeld 5))
  printLn (atOne (MkHeld 'x'))
