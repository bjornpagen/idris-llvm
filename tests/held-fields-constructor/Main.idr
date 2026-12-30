-- case: abc	abc\n	(["abc"], ["abc", "abc"])\n(["abc!"], ["3"])\nabc,abc?\n
-- case: empty		([""], ["", ""])\n(["!"], ["0"])\n,?\n
module Main

-- A constructor applied to several implementations the program fixes,
-- each a lambda given at a field of a polymorphic function's type that
-- closes over a value read at run time, so each field is the values it
-- holds: four such fields in one application, and two whose type names
-- the field before them, a length read at run time. Each field is read at
-- its own parameter's type where the call gives it, and each is applied
-- at two types where it is held.

import Prelude
import Data.Vect

record Fours where
  constructor MkFours
  one : {0 a : Type} -> a -> List String
  two : {0 a : Type} -> a -> List String
  three : {0 a : Type} -> a -> List String
  four : {0 a : Type} -> a -> List String

fours : String -> Fours
fours s = MkFours (\_ => [s]) (\_ => [s, s]) (\_ => [s ++ "!"]) (\_ => [show (length s)])

data Sized : Type where
  MkSized : (n : Nat) -> ({0 a : Type} -> Vect n a -> String) -> ({0 a : Type} -> Vect n a -> String) -> Sized

sized : String -> Sized
sized s = MkSized (length s) (\_ => s) (\_ => s ++ "?")

use : Sized -> String
use (MkSized n f g) = f (replicate n 'x') ++ "," ++ g (replicate n True)

main : IO ()
main = do
  line <- getLine
  let f = fours line
  printLn (f.one 'c', f.two (the Nat 3))
  printLn (f.three "x", f.four True)
  putStrLn (use (sized line))
